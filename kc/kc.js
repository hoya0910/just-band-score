/* JUST PDF — 키 변경 (key change)
   Reads a printed score picture on the device itself (no server, no AI service) and writes it in a new key:
   note heads move, stems/beams/flags are redrawn (B line and higher: stems down), ledger lines, ties and dots follow,
   accidentals are re-spelled for the new key, the key signature is replaced and chord symbols are transposed.
   Chord symbols are read with Tesseract (self-hosted, runs in the browser). */
(function(){
"use strict";
const KC={version:"1.0"};
const LET="CDEFGAB",NAT=[0,2,4,5,7,9,11];
const nat=D=>12*Math.floor(D/7)+NAT[((D%7)+7)%7];
const mod=(a,m)=>((a%m)+m)%m;
const tick=()=>new Promise(r=>setTimeout(r,0));

/* ---------- binary image helpers (1 = ink) ---------- */
function erodeH(src,W,H,a,b){const out=new Uint8Array(W*H),ps=new Int32Array(W+1),need=b-a+1;
  for(let y=0;y<H;y++){const o=y*W;for(let x=0;x<W;x++)ps[x+1]=ps[x]+src[o+x];
    for(let x=0;x<W;x++){const L=Math.max(0,x+a),R=Math.min(W-1,x+b);const inside=R>=L?R-L+1:0;const c=(inside?ps[R+1]-ps[L]:0)+(need-inside);out[o+x]=c===need?1:0}}return out}
function dilateH(src,W,H,a,b){const out=new Uint8Array(W*H),ps=new Int32Array(W+1);
  for(let y=0;y<H;y++){const o=y*W;for(let x=0;x<W;x++)ps[x+1]=ps[x]+src[o+x];
    for(let x=0;x<W;x++){const L=Math.max(0,x+a),R=Math.min(W-1,x+b);out[o+x]=(R>=L&&ps[R+1]-ps[L]>0)?1:0}}return out}
function erodeV(src,W,H,a,b){const out=new Uint8Array(W*H),ps=new Int32Array(H+1),need=b-a+1;
  for(let x=0;x<W;x++){for(let y=0;y<H;y++)ps[y+1]=ps[y]+src[y*W+x];
    for(let y=0;y<H;y++){const L=Math.max(0,y+a),R=Math.min(H-1,y+b);const inside=R>=L?R-L+1:0;const c=(inside?ps[R+1]-ps[L]:0)+(need-inside);out[y*W+x]=c===need?1:0}}return out}
function dilateV(src,W,H,a,b){const out=new Uint8Array(W*H),ps=new Int32Array(H+1);
  for(let x=0;x<W;x++){for(let y=0;y<H;y++)ps[y+1]=ps[y]+src[y*W+x];
    for(let y=0;y<H;y++){const L=Math.max(0,y+a),R=Math.min(H-1,y+b);out[y*W+x]=(R>=L&&ps[R+1]-ps[L]>0)?1:0}}return out}
function openH(src,W,H,k){const a=Math.floor(k/2);return dilateH(erodeH(src,W,H,-a,k-1-a),W,H,-(k-1-a),a)}
function openV(src,W,H,k){const a=Math.floor(k/2);return dilateV(erodeV(src,W,H,-a,k-1-a),W,H,-(k-1-a),a)}
function openRect(src,W,H,kw,kh){let t=src;if(kw>1)t=erodeH(t,W,H,-Math.floor(kw/2),kw-1-Math.floor(kw/2));if(kh>1)t=erodeV(t,W,H,-Math.floor(kh/2),kh-1-Math.floor(kh/2));
  if(kw>1)t=dilateH(t,W,H,-(kw-1-Math.floor(kw/2)),Math.floor(kw/2));if(kh>1)t=dilateV(t,W,H,-(kh-1-Math.floor(kh/2)),Math.floor(kh/2));return t}
function dilateRect(src,W,H,kw,kh){let t=src;if(kw>1)t=dilateH(t,W,H,-(kw-1-Math.floor(kw/2)),Math.floor(kw/2));if(kh>1)t=dilateV(t,W,H,-(kh-1-Math.floor(kh/2)),Math.floor(kh/2));return t}
/* OpenCV-style elliptic structuring element as row segments */
function ellipseSegs(kw,kh){const r=Math.floor(kh/2),c=Math.floor(kw/2),segs=[],inv=r?1/(r*r):0;
  for(let i=0;i<kh;i++){const dy=i-r;let j1=0,j2=0;if(Math.abs(dy)<=r){const dx=Math.round(c*Math.sqrt((r*r-dy*dy)*inv));j1=Math.max(c-dx,0);j2=Math.min(c+dx+1,kw)}
    if(j2>j1)segs.push({dy,a:j1-c,b:j2-1-c})}return segs}
function openEllipse(src,W,H,kw,kh){const segs=ellipseSegs(kw,kh);
  const er=new Uint8Array(W*H).fill(1);
  for(const s of segs){const h=erodeH(src,W,H,s.a,s.b);for(let y=0;y<H;y++){const yy=y+s.dy;if(yy<0||yy>=H)continue;const o=y*W,oo=yy*W;for(let x=0;x<W;x++)if(!h[oo+x])er[o+x]=0}}
  const out=new Uint8Array(W*H);
  for(const s of segs){const h=dilateH(er,W,H,-s.b,-s.a);for(let y=0;y<H;y++){const yy=y-s.dy;if(yy<0||yy>=H)continue;const o=y*W,oo=yy*W;for(let x=0;x<W;x++)if(h[oo+x])out[o+x]=1}}
  return out}
/* 8-connected components */
function cc(bin,W,H){const lab=new Int32Array(W*H);let par=new Int32Array(1024),n=1;
  const find=a=>{while(par[a]!==a){par[a]=par[par[a]];a=par[a]}return a};
  const uni=(a,b)=>{a=find(a);b=find(b);if(a!==b){if(a<b)par[b]=a;else par[a]=b}};
  for(let y=0;y<H;y++){const o=y*W;for(let x=0;x<W;x++){if(!bin[o+x])continue;let l=0;
    const nb=[x>0?lab[o+x-1]:0,y>0&&x>0?lab[o-W+x-1]:0,y>0?lab[o-W+x]:0,y>0&&x<W-1?lab[o-W+x+1]:0];
    for(const q of nb)if(q){if(!l)l=q;else uni(l,q)}
    if(!l){if(n>=par.length){const p2=new Int32Array(par.length*2);p2.set(par);par=p2}par[n]=n;l=n++}lab[o+x]=l}}
  const map=new Int32Array(n);let m=0;for(let i=1;i<n;i++){const r=find(i);if(!map[r])map[r]=++m;map[i]=map[r]}
  const st=[];for(let i=0;i<=m;i++)st.push({x:1e9,y:1e9,x1:-1,y1:-1,a:0,sx:0,sy:0});
  for(let y=0;y<H;y++){const o=y*W;for(let x=0;x<W;x++){let l=lab[o+x];if(!l)continue;l=map[l];lab[o+x]=l;const s=st[l];
    if(x<s.x)s.x=x;if(y<s.y)s.y=y;if(x>s.x1)s.x1=x;if(y>s.y1)s.y1=y;s.a++;s.sx+=x;s.sy+=y}}
  for(const s of st){s.w=s.x1-s.x+1;s.h=s.y1-s.y+1;s.cx=s.sx/Math.max(1,s.a);s.cy=s.sy/Math.max(1,s.a)}
  return {lab,n:m,st}}
/* components of a small window */
function ccWin(bin,W,x0,y0,w,h){const sub=new Uint8Array(w*h);for(let y=0;y<h;y++)for(let x=0;x<w;x++){const X=x0+x,Y=y0+y;sub[y*w+x]=(X>=0&&X<W&&Y>=0&&bin[Y*W+X])?1:0}return Object.assign(cc(sub,w,h),{sub,w,h})}
const median=a=>{if(!a.length)return 0;const s=[...a].sort((p,q)=>p-q);return s[Math.floor(s.length/2)]};

/* ---------- reading the score ---------- */
KC.analyze=async function(g,W,H,opt={}){
  const prog=opt.progress||(()=>{});
  const bw=new Uint8Array(W*H);for(let i=0;i<W*H;i++)bw[i]=g[i]<160?1:0;
  prog("오선 찾는 중",.05);await tick();
  const hk=openH(bw,W,H,Math.floor(W/6));
  const lines=[];for(let y=0;y<H;y++){let s=0;const o=y*W;for(let x=0;x<W;x++)s+=hk[o+x];if(s/W>.35){const L=lines[lines.length-1];if(L&&y-L[L.length-1]<=1)L.push(y);else lines.push([y])}}
  const ly=lines.map(l=>l.reduce((a,b)=>a+b,0)/l.length);const lt=Math.max(1,...lines.map(l=>l.length));
  const staves=[];for(let i=0;i+4<ly.length;){const g5=ly.slice(i,i+5),d=g5.slice(1).map((v,k)=>v-g5[k]);if(Math.max(...d)-Math.min(...d)<3){staves.push(g5);i+=5}else i++}
  if(!staves.length)throw new Error("오선을 찾지 못했어요");
  const sp=median(staves.map(s=>(s[4]-s[0])/4));
  const xs=staves.map(s=>{const y=Math.round(s[0]);let a=-1,b=-1;for(let x=0;x<W;x++)if(hk[y*W+x]){if(a<0)a=x;b=x}return[a,b]});
  const M={W,H,sp,lt,staves,xs};
  /* staff lines out (only where nothing crosses them) */
  const ns=bw.slice();for(const s of staves)for(const yl of s){const y0=Math.round(yl-lt/2);for(let x=0;x<W;x++){const ab=(y0-2>=0)?bw[(y0-2)*W+x]:0,be=(y0+lt+1<H)?bw[(y0+lt+1)*W+x]:0;if(!ab||!be)for(let y=y0;y<=y0+lt;y++)if(y>=0&&y<H)ns[y*W+x]=0}}
  const hz=openH(ns,W,H,Math.floor(sp*1.5));const ledg=new Uint8Array(W*H);
  for(let i=0;i<W*H;i++)if(hz[i]){const y=Math.floor(i/W),x=i%W;const up=y-2>=0?ns[(y-2)*W+x]:0,dn=y+lt+1<H?ns[(y+lt+1)*W+x]:0;if(!up||!dn)ledg[i]=1}
  const ns2=ns.slice();for(let i=0;i<W*H;i++)if(ledg[i])ns2[i]=0;
  const staffOf=(cx,cy,mx)=>{for(let si=0;si<staves.length;si++){const s=staves[si];if(s[0]-2.35*sp<cy&&cy<s[4]+2.35*sp&&xs[si][0]+mx*sp<cx&&cx<xs[si][1])return si}return -1};
  /* outside the staff a note sits on ledger lines; chord letters and lyrics there do not */
  const nearLedger=(cx,cy)=>{const r=Math.ceil(sp*.9);for(let y=Math.max(0,Math.floor(cy-r));y<Math.min(H,cy+r);y++)for(let x=Math.max(0,Math.floor(cx-sp));x<Math.min(W,cx+sp);x++)if(ledg[y*W+x])return true;return false};
  const inReach=(si,cx,cy)=>{const s=staves[si];return(cy>s[0]-1.15*sp&&cy<s[4]+1.15*sp)||nearLedger(cx,cy)};
  /* filled note heads */
  prog("음표 찾는 중",.15);await tick();
  const op=openEllipse(ns,W,H,Math.floor(sp*.8),Math.floor(sp*.62));const C1=cc(op,W,H);const heads=[];
  for(let i=1;i<=C1.n;i++){const s=C1.st[i];const si=staffOf(s.cx,s.cy,2.6);if(si<0)continue;const inSpace=staves[si].slice(0,4).some((L,k)=>Math.abs(s.cy-(L+staves[si][k+1])/2)<.18*sp);
    /* a head in a staff space loses its top and bottom rows with the lines, so it may look flatter */
    if(!(.85*sp<s.w&&s.w<1.7*sp&&(.75*sp<s.h||(inSpace&&.6*sp<s.h&&s.w<2.1*s.h&&s.a>.7*s.w*s.h))&&s.h<1.25*sp))continue;
    if(!inReach(si,s.cx,s.cy))continue;heads.push({s:si,x:s.cx,y:s.cy,w:s.w,h:s.h,hollow:false})}
  /* hollow heads (half / whole notes): template match */
  prog("빈 음표 찾는 중",.3);await tick();
  const hw=heads.length?median(heads.map(h=>h.w)):sp*1.25;
  const Th=Math.floor(sp*1.3),Tw=Math.floor(hw*1.15);
  const tc=(typeof OffscreenCanvas!=="undefined")?new OffscreenCanvas(Tw,Th):Object.assign(document.createElement("canvas"),{width:Tw,height:Th});
  const tx=tc.getContext("2d");tx.fillStyle="#000";tx.fillRect(0,0,Tw,Th);tx.fillStyle="#fff";
  tx.beginPath();tx.ellipse(Math.floor(Tw/2)+.5,Math.floor(Th/2)+.5,Math.floor(hw*.52)+.5,Math.floor(sp*.47)+.5,-22*Math.PI/180,0,7);tx.fill();
  tx.fillStyle="#000";tx.beginPath();tx.ellipse(Math.floor(Tw/2)+.5,Math.floor(Th/2)+.5,Math.floor(hw*.34)+.5,Math.floor(sp*.2)+.5,-30*Math.PI/180,0,7);tx.fill();
  const td=tx.getImageData(0,0,Tw,Th).data;const T=new Uint8Array(Tw*Th);let tn=0;for(let i=0;i<Tw*Th;i++){T[i]=td[i*4]>127?1:0;tn+=T[i]}
  const N=Tw*Th,mT=tn/N,tA=1-mT,tB=-mT,sT2=tn*tA*tA+(N-tn)*tB*tB;const toff=[];for(let y=0;y<Th;y++)for(let x=0;x<Tw;x++)if(T[y*Tw+x])toff.push(y*W+x);
  const II=new Int32Array((W+1)*(H+1));for(let y=0;y<H;y++){let r=0;for(let x=0;x<W;x++){r+=ns[y*W+x];II[(y+1)*(W+1)+x+1]=II[y*(W+1)+x+1]+r}}
  const sumW=(x,y)=>II[(y+Th)*(W+1)+x+Tw]-II[y*(W+1)+x+Tw]-II[(y+Th)*(W+1)+x]+II[y*(W+1)+x];
  const cands=[];
  for(let si=0;si<staves.length;si++){const s=staves[si];const y0=Math.max(0,Math.floor(s[0]-2.35*sp-Th/2)),y1=Math.min(H-Th,Math.ceil(s[4]+2.35*sp-Th/2));const x0=Math.max(0,Math.floor(xs[si][0]+6*sp-Tw/2)),x1=Math.min(W-Tw,xs[si][1]);
    for(let y=y0;y<=y1;y++)for(let x=x0;x<=x1;x++){const S=sumW(x,y);if(S<tn*.2||S>tn*2.6)continue;
      const base=y*W+x;let Si=0;for(const o of toff)Si+=ns[base+o];
      const num=tA*Si+tB*(S-Si);const vI=S-S*S/N;if(vI<=0)continue;const R=num/Math.sqrt(sT2*vI);if(R>.45)cands.push([R,x+Tw/2,y+Th/2])}}
  cands.sort((a,b)=>b[0]-a[0]);
  for(const [R,cx,cy] of cands){const si=staffOf(cx,cy,2.6);if(si<0||cx<xs[si][0]+6*sp)continue;if(heads.some(h=>Math.abs(h.x-cx)<.9*sp&&Math.abs(h.y-cy)<.7*sp))continue;if(!inReach(si,cx,cy))continue;
    heads.push({s:si,x:cx,y:cy,w:Math.round(hw),h:Math.round(sp),hollow:true})}
  M.heads=heads;M.dbgT={Tw,Th,T:Array.from(T),hw};
  /* masks used below */
  prog("기둥·빔 읽는 중",.42);await tick();
  const headmask=new Uint8Array(W*H);for(const h of heads)fillEllipse(headmask,W,H,h.x,h.y,Math.floor(h.w/2)+2,Math.floor(sp*.55),1);
  const stems=openV(ns,W,H,Math.floor(sp*1.4));
  Object.assign(M,{bw,hk,ns,ns2,ledg,headmask,stems});
  const posOf=h=>Math.round((staves[h.s][4]-h.y)/(sp/2));
  /* clef, key signature and bar lines per staff */
  const keyAcc=[];M.clef=[];M.keyComps=[];M.bars=[];
  for(let si=0;si<staves.length;si++){const s=staves[si],x0=xs[si][0];
    const by0=Math.floor(s[0]-2*sp),bh=Math.floor(s[4]+2*sp)-by0,bwid=Math.floor(12*sp);
    const C=ccWin(ns2,W,x0,by0,bwid,bh);const comps=[];for(let i=1;i<=C.n;i++)comps.push(Object.assign({i},C.st[i]));comps.sort((a,b)=>a.x-b.x);
    let clef=comps.find(c=>c.x<2*sp&&c.h>2.5*sp);const clefR=clef?x0+clef.x1+4:x0+Math.floor(3.3*sp);const bass=clef?clef.h<5*sp:false;
    const cps=clef?comps.filter(c=>c===clef||(c.a>4&&c.x>=clef.x-1&&c.x1<=clef.x1+1&&c.y>=clef.y-1&&c.y1<=clef.y1+1)):[];
    const cbox=cps.length?{x:x0+Math.min(...cps.map(c=>c.x)),y:by0+Math.min(...cps.map(c=>c.y)),x1:x0+Math.max(...cps.map(c=>c.x1)),y1:by0+Math.max(...cps.map(c=>c.y1))}:null;
    M.clef.push({r:clefR,bass,box:cbox,parts:cps.map(c=>({x:x0+c.x,y:by0+c.y,w:c.w,h:c.h,m:maskOf(C.lab,C.w,c)}))});
    const ks=[];let last=clefR-x0;
    for(const c of comps){if(c.x+x0<clefR-1||c.a<6)continue;if(c.x>last+1.2*sp)break;
      const acc=c.h>1.4*sp&&c.h<3.6*sp&&c.w>.3*sp&&c.w<1.5*sp;
      const pair=comps.some(o=>o!==c&&o.a>6&&o.x<c.x1&&o.x1>c.x&&(o.y>c.y1||o.y1<c.y)&&o.h>1.2*sp);
      let overHead=false;for(const h of heads)if(h.s===si&&Math.abs(h.x-(x0+c.cx))<.7*sp&&Math.abs(h.y-(by0+c.cy))<1.6*sp)overHead=true;
      if(!acc||pair||overHead)break;
      const kind=strokeKind(C.lab,C.w,c);ks.push({x:x0+c.x,y:by0+c.y,w:c.w,h:c.h,kind,mask:maskOf(C.lab,C.w,c)});last=c.x1}
    const fl=ks.filter(k=>k.kind==="flat").length,sh=ks.filter(k=>k.kind!=="flat").length;
    M.keyComps.push(ks);keyAcc.push(fl>sh?-fl:sh);
    /* bar lines: ink through the whole staff, nothing just above/below, no head next to it */
    const bars=[];let run=-9;const y0=Math.round(s[0]),y1=Math.round(s[4]);
    for(let x=xs[si][0];x<=xs[si][1];x++){let c=0;for(let y=y0;y<=y1;y++)c+=ns[y*W+x];
      const isBar=c>=.88*(y1-y0+1)&&!ns[(y0-4)*W+x]&&!ns[(y1+4)*W+x]&&!heads.some(h=>h.s===si&&Math.abs(h.x-x)<.9*sp);
      if(isBar){if(x-run>2)bars.push(x);run=x}}
    M.bars.push(bars)}
  M.key=median(keyAcc.length?keyAcc:[0]);
  /* every staff carries the same key signature: keep only that many marks of that kind (a rest right after the clef is not part of it) */
  M.keyRaw=M.keyComps;KC.setKey(M,M.key);
  const clefOf=si=>M.clef[si]||{bass:false};
  M.Dof=h=>posOf(h)+(clefOf(h.s).bass?18:30);
  M.posOf=posOf;
  /* accidentals and dots next to heads */
  const rest=ns2.slice();for(let i=0;i<W*H;i++)if(headmask[i]||stems[i])rest[i]=0;
  const RC=cc(rest,W,H);M.restCC=RC;const dots=[];
  for(let i=1;i<=RC.n;i++){const s=RC.st[i];if(s.w<.6*sp&&s.h<.6*sp&&s.a>4&&s.w>=.2*sp&&s.h>=.2*sp&&s.w<1.6*s.h&&s.h<1.6*s.w&&s.a>.55*s.w*s.h){for(const h of heads){if(dots.some(d=>d.h===h))continue;if(.1*sp<s.cx-(h.x+h.w/2)&&s.cx-(h.x+h.w/2)<1.3*sp&&Math.abs(s.cy-h.y)<.6*sp){dots.push({i,h});break}}}}
  M.dots=dots;
  const acc=[];
  for(const hd of heads){const x0=Math.floor(hd.x-hd.w/2-1.5*sp),x1=Math.floor(hd.x-hd.w/2-1),y0=Math.floor(hd.y-1.9*sp),y1=Math.floor(hd.y+1.4*sp);
    const w=x1-x0,h=y1-y0;if(w<=0||h<=0)continue;const sub=new Uint8Array(w*h);
    for(let y=0;y<h;y++)for(let x=0;x<w;x++){const X=x0+x,Y=y0+y;if(X<0||Y<0||X>=W||Y>=H)continue;const i=Y*W+X;sub[y*w+x]=ns2[i]&&!headmask[i]?1:0}
    const S=cc(sub,w,h);
    for(let j=1;j<=S.n;j++){const c=S.st[j];if(!(1.5*sp<c.h&&c.h<3.4*sp&&.35*sp<c.w&&c.w<1.3*sp&&c.y<hd.y-y0&&c.y1+1>hd.y-y0))continue;
      const s_=staves[hd.s];let bar=false;
      for(let cx=x0+c.x;cx<=x0+c.x1;cx++){let n=0,t=0;for(let y=Math.floor(s_[0]);y<=Math.floor(s_[4]);y++){n+=ns[y*W+cx];t++}if(n/t>.88&&!ns[(Math.floor(s_[0])-4)*W+cx]&&!ns[(Math.floor(s_[4])+4)*W+cx]){bar=true;break}}
      if(bar)continue;
      const cols=[];for(let x=c.x;x<=c.x1;x++){let n=0;for(let y=c.y;y<=c.y1;y++)if(S.lab[y*w+x]===j)n++;cols.push(n)}
      if(Math.max(...cols)<.78*c.h)continue;
      let strokes=0;for(let k=0;k<cols.length;k++)if(cols[k]>.55*c.h&&(k===0||cols[k-1]<=.55*c.h))strokes++;
      const kind=strokes>=2?(c.w>.72*sp?"sharp":"natural"):"flat";
      if(kind==="flat"){/* a flat has a thin stem on top and a round belly below; a stem with a beam piece does not */
        const wid=(r0,r1)=>{let n=0;for(let x=c.x;x<=c.x1;x++){for(let y=r0;y<=r1;y++)if(S.lab[y*w+x]===j){n++;break}}return n};
        const t=wid(c.y,c.y+Math.floor(c.h*.35)),b=wid(c.y1-Math.floor(c.h*.4),c.y1);if(!(b>=.4*sp&&t<=.3*sp))continue}
      acc.push({hd,x:x0+c.x,y:y0+c.y,w:c.w,h:c.h,kind,mask:maskOf(S.lab,w,Object.assign({i:j},c))})}}
  M.acc=acc;
  /* stems of each head */
  prog("기둥·빔 읽는 중",.52);await tick();
  for(const h of heads){const r=Math.floor(h.x+h.w/2),l=Math.floor(h.x-h.w/2),cy=Math.floor(h.y);
    const colMax=(x0,x1,y0,y1)=>{let best=0,bx=x0;for(let x=x0;x<=x1;x++){let n=0;for(let y=Math.max(0,y0);y<Math.min(H,y1);y++)n+=stems[y*W+x];if(n>best){best=n;bx=x}}return[best,bx]};
    const [um,ux]=colMax(r-4,r+1,cy-Math.floor(2.5*sp),cy),[dm,dx]=colMax(l-2,l+3,cy,cy+Math.floor(2.5*sp));
    const thAt=(x,y)=>{let n=0;for(let k=-3;k<=3;k++)n+=stems[y*W+x+k];return Math.max(2,n)};
    if(um>=dm&&um>sp)h.stem={d:"up",sx:ux,th:thAt(ux,cy-Math.floor(sp*1.5))};
    else if(dm>sp)h.stem={d:"down",sx:dx,th:thAt(dx,cy+Math.floor(sp*1.5))};
    if(!h.stem&&!h.hollow){const cm=(x0,x1,y0,y1)=>{let best=0,bx=x0;for(let x=Math.max(0,x0);x<=Math.min(W-1,x1);x++){let n=0,run=0,gap=0;const st=y0<y1?1:-1;for(let y=y0;y!==y1&&y>=0&&y<H;y+=st){if(bw[y*W+x]){run++;gap=0}else if(++gap>2)break}n=run;if(n>best){best=n;bx=x}}return[best,bx]};
      const a=Math.floor(sp*.3),[u2,ux2]=cm(r-4,r+1,cy-a,cy-Math.floor(4*sp)),[d2,dx2]=cm(l-2,l+3,cy+a,cy+Math.floor(4*sp));
      const tb=x=>{let n=0;for(let k=-3;k<=3;k++)n+=bw[(cy+(u2>=d2?-1:1)*Math.floor(sp*1.5))*W+x+k]||0;return Math.max(2,Math.min(n,Math.ceil(sp*.2)))};
      if(u2>=d2&&u2>1.8*sp)h.stem={d:"up",sx:ux2,th:tb(ux2)};else if(d2>1.8*sp)h.stem={d:"down",sx:dx2,th:tb(dx2)}}}
  /* stem units (one stem may carry several heads), tips, beams, flags */
  const beamL=ns.slice();for(let i=0;i<W*H;i++)if(stems[i]||headmask[i])beamL[i]=0;
  const beamT=openRect(beamL,W,H,Math.max(3,Math.floor(sp*.7)),Math.max(3,Math.floor(sp*.28)));
  const BC=cc(beamT,W,H);M.beamLab=BC.lab;
  const units=[];
  for(const h of heads){if(!h.stem)continue;const u=units.find(u=>u.d===h.stem.d&&Math.abs(u.sx-h.stem.sx)<=3&&u.s===h.s&&Math.abs(u.heads[0].y-h.y)<3.2*sp);
    if(u){u.heads.push(h);h.unit=u}else{const nu={s:h.s,d:h.stem.d,sx:h.stem.sx,th:h.stem.th,heads:[h]};units.push(nu);h.unit=nu}}
  for(const u of units){const sg=u.d==="up"?-1:1;const sx=u.sx;const cy=Math.floor(sg<0?Math.max(...u.heads.map(h=>h.y)):Math.min(...u.heads.map(h=>h.y)));
    const ext=Math.floor(sg<0?Math.min(...u.heads.map(h=>h.y)):Math.max(...u.heads.map(h=>h.y)));
    const col=y=>{for(let k=-2;k<=2;k++){const x=sx+k;if(x>=0&&x<W&&stems[y*W+x])return 1}return 0};
    let y=ext+sg*Math.floor(sp*.8);while(y>0&&y<H-1&&!col(y)&&Math.abs(y-ext)<sp*2)y+=sg;while(y>0&&y<H-1&&col(y+sg))y+=sg;y+=sg*2;
    u.tip=y;u.base=cy;u.beams=[];u.ids=new Set();
    for(const side of[-1,1]){const cx=sx+side*Math.floor(u.th/2+3);if(cx<0||cx>=W)continue;const ya=Math.min(y,cy),yb=Math.max(y,cy);const r=[],ids=[];let inr=false;
      const seq=[];for(let k=ya;k<=yb;k++)seq.push(k);if(u.d!=="up")seq.reverse();
      for(const k of seq){const v=beamT[k*W+cx];if(v&&!inr){r.push(k);ids.push(BC.lab[k*W+cx]);inr=true}else if(!v)inr=false}
      for(const b of ids)u.ids.add(b);if(r.length>u.beams.length)u.beams=r}
    u.nb=u.beams.length;u.flag=null;
    if(u.nb===0){const x0=sx+Math.floor(u.th/2)+1,x1=sx+Math.floor(1.6*sp),ya=u.d==="up"?y:Math.floor(y-3.2*sp),yb=u.d==="up"?Math.floor(y+3.2*sp):y+1;
      const m=new Uint8Array((x1-x0)*(yb-ya));let s=0;for(let yy=ya;yy<yb;yy++)for(let xx=x0;xx<x1;xx++){const v=(yy>=0&&yy<H&&xx<W)?beamL[yy*W+xx]:0;m[(yy-ya)*(x1-x0)+xx-x0]=v;s+=v}
      if(s>sp*2)u.flag={m,w:x1-x0,h:yb-ya,ox:x0-sx,oy:ya-y}}}
  /* a "stem" much shorter than a real one, with no beam or flag, means it was not a note (time signature digits and the like) */
  {const bad=new Set();for(let k=units.length-1;k>=0;k--){const u=units[k];const ys=u.heads.map(h=>h.y);const near=u.d==="up"?Math.min(...ys):Math.max(...ys);
      if(u.nb===0&&Math.abs(u.tip-near)<2.1*sp){for(const h of u.heads)bad.add(h);units.splice(k,1)}}
    for(let k=units.length-1;k>=0;k--){const u=units[k];if((u.nb>0||units.some(v=>v!==u&&v.s===u.s&&Math.abs(v.sx-u.sx)<=4&&!v.heads.some(h=>h.hollow)))&&u.heads.some(h=>h.hollow)){for(const h of u.heads)if(h.hollow)bad.add(h);u.heads=u.heads.filter(h=>!h.hollow);if(!u.heads.length)units.splice(k,1)}}
    if(bad.size){for(let k=heads.length-1;k>=0;k--)if(bad.has(heads[k]))heads.splice(k,1);if(M.acc)M.acc=M.acc.filter(q=>!bad.has(q.hd))}}
  M.units=units;
  const bgs=[];for(const u of units)if(u.beams.length>=2)bgs.push(Math.abs(u.beams[1]-u.beams[0]));
  M.BG=bgs.length?median(bgs):.75*sp;M.BT=Math.max(3,Math.round(M.BG*.62));
  /* beamed groups */
  const par=units.map((_,i)=>i);const fd=a=>{while(par[a]!==a)a=par[a];return a};const own=new Map();
  units.forEach((u,i)=>{for(const b of u.ids){if(!b)continue;if(own.has(b))par[fd(i)]=fd(own.get(b));else own.set(b,i)}});
  const gm=new Map();units.forEach((u,i)=>{const r=fd(i);if(!gm.has(r))gm.set(r,[]);gm.get(r).push(u)});M.groups=[...gm.values()].map(g=>g.sort((a,b)=>a.sx-b.sx));
  /* ties between neighbouring heads */
  prog("붙임줄 찾는 중",.62);await tick();
  const nsn=ns2.slice();for(let i=0;i<W*H;i++)if(hk[i]||ledg[i]||stems[i]||headmask[i])nsn[i]=0;
  /* chords first (their text is not a tie) */
  M.chords=[];
  if(opt.ocr){prog("코드 읽는 중",.66);await tick();M.chords=await readChords(M,g,opt.ocr,prog)}
  for(const c of M.chords)for(let y=Math.max(0,c.y0-3);y<=Math.min(H-1,c.y1+3);y++)for(let x=Math.max(0,c.x0-3);x<=Math.min(W-1,c.x1+3);x++)nsn[y*W+x]=0;
  for(const s of staves)for(let y=Math.floor(s[4]+2.7*sp);y<Math.min(H,Math.floor(s[4]+6*sp));y++)nsn.fill(0,y*W,y*W+W);
  const ties=[];
  for(let si=0;si<staves.length;si++){const hs=heads.filter(h=>h.s===si).sort((a,b)=>a.x-b.x);
    for(let k=0;k<hs.length;k++){const h=hs[k],nx=hs[k+1]||null;if(nx&&Math.abs(nx.x-h.x)<sp*.3)continue;
      const xa=Math.floor(h.x+h.w*.2),xb=nx?Math.floor(nx.x-nx.w*.2):xs[si][1];if(xb-xa<sp*.8)continue;
      const yb=nx?Math.max(h.y,nx.y):h.y,ya=nx?Math.min(h.y,nx.y):h.y;
      for(const side of[1,-1]){let r0=Math.floor((side>0?yb:ya)+side*sp*.25),r1=Math.floor((side>0?yb:ya)+side*sp*1.9);if(r0>r1)[r0,r1]=[r1,r0];
        const w=xb-xa,hh=r1-r0;if(w<=0||hh<=0)continue;const sub=new Uint8Array(w*hh);for(let y=0;y<hh;y++)for(let x=0;x<w;x++){const Y=r0+y,X=xa+x;if(Y>=0&&Y<H&&X<W)sub[y*w+x]=nsn[Y*W+X]}
        const dl=dilateRect(sub,w,hh,5,7);const D=cc(dl,w,hh);if(!D.n)continue;let j=1;for(let q=2;q<=D.n;q++)if(D.st[q].w>D.st[j].w)j=q;
        if(D.st[j].w/w<=.42)continue;
        const reg=new Uint8Array(w*hh);for(let i=0;i<w*hh;i++)reg[i]=(D.lab[i]===j&&sub[i])?1:0;
        let mid=0;for(let y=0;y<hh;y++)for(let x=Math.floor(w/3);x<Math.floor(2*w/3);x++)mid+=reg[y*w+x];if(!mid)continue;
        const pts=[];let thick=false;for(let x=0;x<w;x++){let n=0,sy=0;for(let y=0;y<hh;y++)if(reg[y*w+x]){n++;sy+=y}if(n){if(n>.5*sp)thick=true;pts.push([x,sy/n])}}
        if(thick)continue;
        if(pts.length>4){const n=pts.length;let mx=0,my=0;for(const[x,y]of pts){mx+=x;my+=y}mx/=n;my/=n;let sxx=0,sxy=0;for(const[x,y]of pts){sxx+=(x-mx)**2;sxy+=(x-mx)*(y-my)}const b=sxx?sxy/sxx:0;let lo=1e9,hi=-1e9;for(const[x,y]of pts){const r=y-(my+b*(x-mx));lo=Math.min(lo,r);hi=Math.max(hi,r)}if(hi-lo<.12*sp)continue}
        ties.push({h,nx,side,xa,xb,r0,r1,si});break}}}
  /* a real tie bends; ledger lines and beam edges found between two heads are straight */
  M.ties=ties.filter(t=>{const xa=t.xa,xb=t.xb,ya=t.r0,yb=t.r1;if(xb-xa<4||yb<ya)return false;const cs=[];
    for(let x=xa;x<=xb;x++){let n=0,sy=0;for(let y=ya;y<=yb;y++){const i=y*W+x;if(bw[i]&&!hk[i]&&!stems[i]&&!headmask[i]){n++;sy+=y}}if(n)cs.push(sy/n)}
    if(cs.length<(xb-xa+1)*.5)return false;const mid=cs[Math.floor(cs.length/2)],ends=(cs[0]+cs[cs.length-1])/2;return Math.abs(mid-ends)>=Math.max(1.5,sp*.09)});
  prog("읽기 완료",1);
  return M};

function fillEllipse(a,W,H,cx,cy,rx,ry,v){for(let y=Math.max(0,Math.floor(cy-ry));y<=Math.min(H-1,Math.ceil(cy+ry));y++){const dy=(y-cy)/ry;if(Math.abs(dy)>1)continue;const dx=rx*Math.sqrt(1-dy*dy);for(let x=Math.max(0,Math.ceil(cx-dx));x<=Math.min(W-1,Math.floor(cx+dx));x++)a[y*W+x]=v}}
function maskOf(lab,w,c){const m=new Uint8Array(c.w*c.h);for(let y=0;y<c.h;y++)for(let x=0;x<c.w;x++)m[y*c.w+x]=lab[(c.y+y)*w+c.x+x]===c.i?1:0;return m}
function strokeKind(lab,w,c){const cols=[];for(let x=c.x;x<=c.x1;x++){let n=0;for(let y=c.y;y<=c.y1;y++)if(lab[y*w+x]===c.i)n++;cols.push(n)}
  let s=0;for(let k=0;k<cols.length;k++)if(cols[k]>.55*c.h&&(k===0||cols[k-1]<=.55*c.h))s++;return s>=2?"sharp":"flat"}

/* ---------- chord symbols ---------- */
const CH=/([A-G])(#|b)?((?:maj|M|m|dim|aug|sus|add|\d|[b#](?=\d)|\+|-|\(|\))*)(?:\/([A-G])(#|b)?)?/g;
const CHS=/^(?:[A-G](?:#|b)?(?:maj|M|m|dim|aug|sus|add|\d|[b#](?=\d)|\+|-|\(|\))*(?:\/[A-G](?:#|b)?)?)+$/;
/* common OCR slips in chord names: a sharp read as 4 or H, a flat read as 6 */
function chordOK(t){const ds=t.match(/\d+/g)||[];return ds.every(d=>/^(2|4|5|6|7|9|11|13|69)$/.test(d))&&t.length<=12}
function chordFix(t){t=t.replace(/[♯]/g,"#").replace(/[♭]/g,"b");
  t=t.replace(/^([A-G])(?:3?21?(?=\d)|2?(?:4|H|i|a|s(?!us)|1(?=[679m])|\+(?=\d|m)))(?=\d|m|M|$|\/)/,"$1#").replace(/\/([A-G])4$/,"/$1#");
  t=t.replace(/m7[6]5$/,"m7b5").replace(/m7-5$/,"m7b5");return t}
async function readChords(M,g,ocr,prog){const {W,H,sp,staves,xs,bw,heads}=M;const out=[];const groups=[];
  for(let si=0;si<staves.length;si++){const s=staves[si];const y0=Math.floor(s[0]-4.4*sp),y1=Math.floor(s[0]-1.4*sp);if(y0<0)continue;const x0=xs[si][0],x1=xs[si][1]+10;
    const C=ccWin(bw,W,x0,y0,x1-x0,y1-y0);
    const comps=[];for(let i=1;i<=C.n;i++){const c=C.st[i];if(c.a>6&&c.h>.35*sp&&c.x>1.6*sp&&!heads.some(h=>Math.abs(h.x-(x0+c.cx))<sp&&Math.abs(h.y-(y0+c.cy))<sp))comps.push(c)}
    comps.sort((a,b)=>a.x-b.x);const gs=[];
    for(const c of comps){const L=gs[gs.length-1];if(L&&c.x-Math.max(...L.map(q=>q.x1+1))<.95*sp)L.push(c);else gs.push([c])}
    for(const G of gs){const gx0=Math.min(...G.map(c=>c.x)),gx1=Math.max(...G.map(c=>c.x1+1)),gy0=Math.min(...G.map(c=>c.y)),gy1=Math.max(...G.map(c=>c.y1+1));
      if(gx0<2.2*sp&&G.length===1)continue;groups.push({si,x0:x0+gx0,y0:y0+gy0,x1:x0+gx1,y1:y0+gy1})}}
  let k=0;
  for(const G of groups){k++;if(k%4===0)prog(`코드 읽는 중 ${k}/${groups.length}`,.66+.3*k/groups.length);
    const votes=new Map();
    const hh=Math.max(8,G.y1-G.y0),s0=Math.max(1.2,Math.min(4,46/hh));for(const sc of[s0,s0*1.4,s0*1.2]){const raw=(await ocr(cropCanvas(g,W,H,G.x0-6,G.y0-6,G.x1+6,G.y1+6,sc))||"").replace(/\s/g,"");const t=chordFix(raw);
      if(CHS.test(t)&&chordOK(t))votes.set(t,(votes.get(t)||0)+1);if(sc===s0*1.4&&votes.size===1&&[...votes.values()][0]===2)break}
    if(!votes.size)continue;let best=null,bv=0;for(const[t,v]of votes)if(v>bv){best=t;bv=v}
    out.push({s:G.si,x0:G.x0,y0:G.y0,x1:G.x1,y1:G.y1,text:best})}
  return out}
function cropCanvas(g,W,H,x0,y0,x1,y1,sc){const w=x1-x0,h=y1-y0,P=12;const c=document.createElement("canvas");c.width=Math.round((w+2*P)*sc);c.height=Math.round((h+2*P)*sc);
  const s=document.createElement("canvas");s.width=w+2*P;s.height=h+2*P;const sx=s.getContext("2d");const id=sx.createImageData(s.width,s.height);
  for(let y=0;y<s.height;y++)for(let x=0;x<s.width;x++){const X=x0+x-P,Y=y0+y-P;const v=(X>=0&&Y>=0&&X<W&&Y<H&&x>=P&&y>=P&&x<w+P&&y<h+P)?g[Y*W+X]:255;const o=(y*s.width+x)*4;id.data[o]=id.data[o+1]=id.data[o+2]=v;id.data[o+3]=255}
  sx.putImageData(id,0,0);const cx=c.getContext("2d");cx.imageSmoothingQuality="high";cx.drawImage(s,0,0,c.width,c.height);return c}

/* ---------- keys ---------- */
const SH_ORDER=["F","C","G","D","A","E","B"],FL_ORDER=["B","E","A","D","G","C","F"];
KC.KEYS=[{n:"C",m:"Am",k:0},{n:"G",m:"Em",k:1},{n:"D",m:"Bm",k:2},{n:"A",m:"F♯m",k:3},{n:"E",m:"C♯m",k:4},{n:"B",m:"G♯m",k:5},{n:"F♯",m:"D♯m",k:6},
  {n:"F",m:"Dm",k:-1},{n:"B♭",m:"Gm",k:-2},{n:"E♭",m:"Cm",k:-3},{n:"A♭",m:"Fm",k:-4},{n:"D♭",m:"B♭m",k:-5},{n:"G♭",m:"E♭m",k:-6}];
const TONIC={0:0,1:7,2:2,3:9,4:4,5:11,6:6,7:1,"-1":5,"-2":10,"-3":3,"-4":8,"-5":1,"-6":6,"-7":11};
const TLET={0:0,1:4,2:1,3:5,4:2,5:6,6:3,7:0,"-1":3,"-2":6,"-3":2,"-4":5,"-5":1,"-6":4,"-7":0};
KC.TONIC=TONIC;
/* set (or correct) the key the picture is written in */
KC.setKey=function(M,k){M.key=k;if(!M.keyRaw)return;const n=Math.abs(k),fl=k<0;M.keyComps=M.keyRaw.map(ks=>ks.filter(q=>(q.kind==="flat")===fl).slice(0,n))};
KC.keyName=k=>(KC.KEYS.find(o=>o.k===k)||{n:"?"}).n;
const keyAlter=(k,L)=>k>0?(SH_ORDER.slice(0,k).includes(L)?1:0):k<0?(FL_ORDER.slice(0,-k).includes(L)?-1:0):0;
KC.interval=(from,to,dir)=>{let semi=mod(TONIC[to]-TONIC[from],12),steps=mod(TLET[to]-TLET[from],7);
  if(semi===0)return{semi:0,steps:0};
  if(dir==="down"||(dir!=="up"&&semi>6)){semi-=12;steps-=7}
  return{semi,steps}};

/* ---------- drawing the new key ---------- */
KC.render=function(M,toKey,dir,iv){
  const {W,H,sp,lt,staves,xs,heads,ns,ns2,ledg,hk,bw,stems}=M;
  const from=M.key;const {semi,steps}=iv||KC.interval(from,toKey,dir);const dy=-steps*sp/2;
  const g=M.gray;const out=g.slice();
  const lineY=(si,p)=>staves[si][4]-p*sp/2;
  const clr=(x0,y0,x1,y1,cond)=>{for(let y=Math.max(0,y0);y<Math.min(H,y1);y++)for(let x=Math.max(0,x0);x<Math.min(W,x1);x++){const i=y*W+x;if(!cond||cond(i,x,y))out[i]=255}};
  const report={heads:heads.length,chords:M.chords.length,flipped:0,accidentals:0,semi,steps,from,to:toKey};
  /* 1. old heads + their ledger lines */
  for(const h of heads){const x0=Math.floor(h.x-h.w/2-5),x1=Math.floor(h.x+h.w/2+5),y0=Math.floor(h.y-sp*.7),y1=Math.floor(h.y+sp*.7);
    h.patch={x:x0,y:y0,w:x1-x0,h:y1-y0,m:new Uint8Array((x1-x0)*(y1-y0))};
    for(let y=y0;y<y1;y++)for(let x=x0;x<x1;x++){if(x<0||y<0||x>=W||y>=H)continue;const i=y*W+x;if(M.headmask[i]&&ns2[i])h.patch.m[(y-y0)*(x1-x0)+x-x0]=1}
    const rx=Math.floor(h.w/2)+4,ry=Math.ceil(sp*.72);for(let y=y0;y<y1;y++)for(let x=x0;x<x1;x++){const ex=(x-Math.floor(h.x))/rx,ey=(y-Math.floor(h.y))/ry;if(ex*ex+ey*ey<=1&&x>=0&&y>=0&&x<W&&y<H&&out[y*W+x]<254)out[y*W+x]=255}
    const lx0=Math.floor(h.x-h.w/2-.6*sp),lx1=Math.floor(h.x+h.w/2+.6*sp),p0=M.posOf(h);
    const ps=[];for(let p=10;p<=p0;p+=2)ps.push(p);for(let p=-2;p>=p0;p-=2)ps.push(p);
    for(const p of ps){const yy=Math.round(lineY(h.s,p));clr(lx0,yy-lt,lx1,yy+lt+1,i=>out[i]<250)}
    const ya=y0-Math.floor(sp),yb=y1+Math.floor(sp);for(let y=Math.max(0,ya);y<Math.min(H,yb);y++)for(let x=Math.max(0,lx0);x<Math.min(W,lx1);x++){let near=false;for(let a=-1;a<=1&&!near;a++)for(let b=-1;b<=1;b++){const Y=y+a,X=x+b;if(Y>=0&&Y<H&&X>=0&&X<W&&ledg[Y*W+X]){near=true;break}}if(near&&out[y*W+x]<245)out[y*W+x]=255}}
  /* 2. accidentals, key signatures, dots */
  const eraseMask=(m,w,h,x,y)=>{for(let yy=-2;yy<h+2;yy++)for(let xx=-2;xx<w+2;xx++){let on=false;for(let a=-2;a<=2&&!on;a++)for(let b=-2;b<=2;b++){const Y=yy+a,X=xx+b;if(Y>=0&&Y<h&&X>=0&&X<w&&m[Y*w+X]){on=true;break}}if(on){const Y=y+yy,X=x+xx;if(Y>=0&&Y<H&&X>=0&&X<W&&out[Y*W+X]<254)out[Y*W+X]=255}}};
  for(const a of M.acc)eraseMask(a.mask,a.w,a.h,a.x,a.y);
  for(const ks of M.keyComps)for(const a of ks)eraseMask(a.mask,a.w,a.h,a.x,a.y);
  const RC=M.restCC;
  for(const d of M.dots){const s=RC.st[d.i];const m=new Uint8Array(s.w*s.h);for(let y=0;y<s.h;y++)for(let x=0;x<s.w;x++)m[y*s.w+x]=RC.lab[(s.y+y)*W+s.x+x]===d.i?1:0;d.m=m;d.s=s;eraseMask(m,s.w,s.h,s.x,s.y)}
  /* 3. each note's stem + beams + flags is one connected shape: lift it off whole; it is put back moved with its notes,
        or drawn fresh when the stem has to turn over (B line and higher: stems down) */
  const units=M.units;
  /* only real note heads are left out of the shape (a flag's thick part can look like a head to the head finder) */
  const TH=new Uint8Array(W*H);for(const h of heads){const rx=h.w/2+2,ry=sp*.62;for(let y=Math.floor(h.y-ry);y<=Math.ceil(h.y+ry);y++)for(let x=Math.floor(h.x-rx);x<=Math.ceil(h.x+rx);x++){if(x<0||y<0||x>=W||y>=H)continue;const ex=(x-h.x)/rx,ey=(y-h.y)/ry;if(ex*ex+ey*ey<=1&&M.headmask[y*W+x])TH[y*W+x]=1}}
  const SM=new Uint8Array(W*H);for(let i=0;i<W*H;i++)if(bw[i]&&(!hk[i]||stems[i])&&!TH[i])SM[i]=1;
  const SC=cc(SM,W,H);
  for(const u of units){u.labs=new Set();const ys=u.heads.map(h=>h.y);const lo=Math.min(u.tip,...ys),hi=Math.max(u.tip,...ys);
    for(let y=Math.max(0,Math.floor(lo));y<Math.min(H,Math.ceil(hi));y++)for(let x=Math.max(0,u.sx-2);x<=Math.min(W-1,u.sx+2);x++){const i=y*W+x;if(stems[i]&&SC.lab[i])u.labs.add(SC.lab[i])}
    /* a shape far bigger than the note group (a slur or a line touching it) is not lifted */
    for(const l of [...u.labs]){const t=SC.st[l];if(t.h>9*sp||t.w>24*sp)u.labs.delete(l)}}
  /* notes whose shapes touch (one beam over them all) are one group; beams are counted on the shape itself */
  {const par=units.map((_,i)=>i);const fd=a=>{while(par[a]!==a)a=par[a];return a};const own=new Map();
    units.forEach((u,i)=>{for(const l of u.labs){if(own.has(l))par[fd(i)]=fd(own.get(l));else own.set(l,i)}});
    const gm=new Map();units.forEach((u,i)=>{const r=fd(i);if(!gm.has(r))gm.set(r,[]);gm.get(r).push(u)});
    M.groups=[...gm.values()].map(g=>g.sort((a,b)=>a.sx-b.sx));
    for(const g of M.groups){if(g.length<2)continue;for(const u of g){const ys=u.heads.map(h=>h.y);const near=u.d==="up"?Math.min(...ys):Math.max(...ys);const reach=Math.min(Math.abs(near-u.tip)-sp*.6,2.4*sp);const a=u.d==="up"?u.tip:u.tip-reach,b=u.d==="up"?u.tip+reach:u.tip;let best=0;
      for(const side of[-1,1]){const x=u.sx+side*Math.ceil(u.th/2+2);if(x<0||x>=W)continue;let r=0,inr=false;for(let y=Math.max(0,Math.floor(a));y<Math.min(H,Math.ceil(b));y++){const l=SC.lab[y*W+x];const v=(l&&u.labs.has(l))||(inr&&hk[y*W+x]);if(v&&!inr){r++;inr=true}else if(!v)inr=false}best=Math.max(best,r)}
      u.nb=Math.max(1,Math.min(4,best))}}}
  const liftLab=new Set();for(const u of units)for(const l of u.labs)liftLab.add(l);
  const lifted=new Uint8Array(W*H);for(let i=0;i<W*H;i++)if(liftLab.has(SC.lab[i]))lifted[i]=1;
  for(let y=0;y<H;y++)for(let x=0;x<W;x++){const i=y*W+x;if(hk[i]&&!lifted[i])continue;let on=lifted[i];if(!on)for(let a=-1;a<=1&&!on;a++)for(let b=-1;b<=1;b++){const Y=y+a,X=x+b;if(Y>=0&&Y<H&&X>=0&&X<W&&lifted[Y*W+X]){on=1;break}}if(on)out[i]=255}
  /* 4. old ties */
  for(const t of M.ties){const xa=t.xa-Math.floor(sp*.6),xb=t.xb+Math.floor(sp*.6),ya=t.r0-2,yb=t.r1+2;const w=xb-xa,h=yb-ya;if(w<=0||h<=0)continue;
    const src=new Uint8Array(w*h);for(let y=0;y<h;y++)for(let x=0;x<w;x++){const Y=ya+y,X=xa+x;if(Y>=0&&Y<H&&X>=0&&X<W){const i=Y*W+X;src[y*w+x]=bw[i]&&!hk[i]&&!stems[i]?1:0}}
    const d=dilateRect(src,w,h,5,5);for(let y=0;y<h;y++)for(let x=0;x<w;x++){if(!d[y*w+x])continue;const Y=ya+y,X=xa+x;if(Y>=0&&Y<H&&X>=0&&X<W&&out[Y*W+X]<254)out[Y*W+X]=255}}
  if(KC.fontOK)for(const cl of M.clef)for(const p of cl.parts)eraseMask(p.m,p.w,p.h,p.x,p.y);
  /* small leftovers near the staves (bits of old stems, ties, heads) go */
  {const bin=new Uint8Array(W*H);for(const s of staves){const y0=Math.max(0,Math.floor(s[0]-4*sp)),y1=Math.min(H,Math.ceil(s[4]+2.6*sp));for(let y=y0;y<y1;y++)for(let x=0;x<W;x++){const i=y*W+x;if(out[i]<160&&!hk[i])bin[i]=1}}
    staves.forEach((s,si)=>{for(const bx of M.bars[si]||[])for(let y=Math.floor(s[0]-1);y<=Math.ceil(s[4]+1);y++)for(let x=bx-1;x<=bx+4;x++)bin[y*W+x]=0});
    const C=cc(bin,W,H);const kill=new Uint8Array(C.n+1);
    /* specks left next to the old heads (ends of old ties, old dots, rims of old heads) */
    const nearHead=(x,y)=>heads.some(h=>Math.abs(h.x-x)<1.9*sp&&Math.abs(h.y-y)<1.4*sp);
    for(let i=1;i<=C.n;i++){const t=C.st[i];if(t.a<14||(Math.min(t.w,t.h)<=3&&t.a<sp*6))kill[i]=1;
      else if(t.w<=.62*sp&&t.h<=.62*sp&&t.a<.3*sp*sp&&nearHead(t.cx,t.cy))kill[i]=1}
    for(let i=0;i<W*H;i++){const l=C.lab[i];if(l&&kill[l])out[i]=255}
    for(let i=0;i<W*H;i++)if(!bin[i]&&out[i]<255&&out[i]>=160&&!hk[i]){const y=(i/W)|0;if(staves.some(s=>y>s[0]-4*sp&&y<s[4]+2.6*sp))out[i]=255}}
  /* staff lines back */
  for(let i=0;i<W*H;i++)if(hk[i]&&out[i]>128)out[i]=0;
  /* 5. new ledger lines, heads, dots */
  /* stem direction: B line and higher -> down */
  const newDir=new Map();const plan=[];
  for(const grp of M.groups){const ps=[];for(const u of grp)for(const h of u.heads)ps.push(M.posOf(h)+steps-4);/* keep each group's stem side: flipping breaks beams and leaves stray stems */let far=0;for(const q of ps)if(Math.abs(q)>Math.abs(far)||(Math.abs(q)===Math.abs(far)&&q>far))far=q;const nd=far>=0?"down":"up";
    for(const u of grp){newDir.set(u,nd);if(u.d!==nd)report.flipped+=u.heads.length}
    const sgn=nd==="down"?1:-1;const th=grp[0].th;
    const geo=grp.map(u=>{const ny=u.heads.map(h=>h.y+dy);const x=nd==="down"?Math.min(...u.heads.map(h=>h.x-h.w/2))+th/2+.5:Math.max(...u.heads.map(h=>h.x+h.w/2))-th/2-.5;
      return{u,x,ref:nd==="down"?Math.max(...ny):Math.min(...ny),base:nd==="down"?Math.min(...ny):Math.max(...ny)}});
    if(geo.length===1){const G=geo[0];G.tip=G.ref+sgn*(3.5*sp+Math.max(0,G.u.nb-1)*M.BG*.9)}
    else{const a=geo[0],b=geo[geo.length-1];const t0=a.ref+sgn*3.5*sp,t1=b.ref+sgn*3.5*sp;const sl=Math.max(-sp,Math.min(sp,t1-t0));const line=x=>t0+sl*(x-a.x)/Math.max(1,b.x-a.x);
      let need=0;for(const G of geo){const mn=2.6*sp+Math.max(0,G.u.nb-1)*M.BG;need=Math.max(need,mn-(line(G.x)-G.ref)*sgn)}for(const G of geo)G.tip=line(G.x)+sgn*need}
    {const mid=staves[grp[0].s][2];if(geo.length===1){const G=geo[0];if(sgn>0&&G.tip<mid)G.tip=mid;if(sgn<0&&G.tip>mid)G.tip=mid}
      else{let sh=0;for(const G of geo){if(sgn>0)sh=Math.max(sh,mid-G.tip);else sh=Math.min(sh,mid-G.tip)}if(sh*sgn>0)for(const G of geo)G.tip+=sh}}
    plan.push({grp,geo,nd,sgn,th})}
  for(const t of M.ties){const u=t.h.unit;if(u&&newDir.has(u))t.side=newDir.get(u)==="down"?-1:1}
  /* groups that keep their side: the printed shape moves with the notes (stems, beams, flags exactly as printed) */
  const DY=Math.round(dy);
  for(const P of plan){P.flip=P.grp.some(u=>u.d!==P.nd);if(P.flip)continue;const labs=new Set();for(const u of P.grp)for(const l of u.labs)labs.add(l);
    if(!labs.size){/* nothing printed to move: draw it, unless another note's stem is already there */
      P.flip=!units.some(v=>!P.grp.includes(v)&&v.s===P.grp[0].s&&v.labs.size&&P.grp.some(u=>Math.abs(u.sx-v.sx)<=Math.max(4,u.th+2)));P.skip=!P.flip;continue}
    for(const l of labs){const t=SC.st[l];for(let y=Math.max(0,t.y-lt-3);y<Math.min(H,t.y+t.h+lt+3);y++)for(let x=t.x;x<t.x+t.w;x++){if(SC.lab[y*W+x]!==l){const i=y*W+x;if(!(hk[i]&&bw[i]))continue;const R=lt+3;let up=0,dn=0;for(let k=1;k<=R;k++){if(y-k>=0&&labs.has(SC.lab[i-k*W]))up=1;if(y+k<H&&labs.has(SC.lab[i+k*W]))dn=1}if(!(up&&dn))continue}const Y=y+DY;if(Y>=0&&Y<H)out[Y*W+x]=Math.min(out[Y*W+x],M.gray[y*W+x])}}}
  /* -> canvas */
  const cv=document.createElement("canvas");cv.width=W;cv.height=H;const ctx=cv.getContext("2d",{willReadFrequently:true});const id=ctx.createImageData(W,H);
  for(let i=0;i<W*H;i++){const o=i*4;id.data[o]=id.data[o+1]=id.data[o+2]=out[i];id.data[o+3]=255}ctx.putImageData(id,0,0);ctx.fillStyle="#000";ctx.strokeStyle="#000";
  /* stems: printed tip down (or up) to the moved heads */
  {const BT=M.BT,BG=M.BG;
    for(const P of plan){if(!P.flip)continue;const {geo,sgn,th}=P;
      for(const G of geo){const y0=Math.round(Math.min(G.tip,G.base)),y1=Math.round(Math.max(G.tip,G.base));ctx.fillRect(Math.round(G.x-th/2),y0,th,y1-y0+1)}
      if(geo.length>1){const yAt=(a,b,x,k)=>{const t=a.tip+(b.tip-a.tip)*(x-a.x)/Math.max(1,b.x-a.x);return t-sgn*k*BG};
        const bar=(a,b,xa,xb,k)=>{const ya=yAt(a,b,xa,k),yb=yAt(a,b,xb,k);const o=-sgn*BT;ctx.beginPath();ctx.moveTo(xa,ya);ctx.lineTo(xb,yb);ctx.lineTo(xb,yb+o);ctx.lineTo(xa,ya+o);ctx.closePath();ctx.fill()};
        const A=geo[0],Z=geo[geo.length-1],L=x=>x-th/2,R=x=>x+th/2;
        bar(A,Z,L(A.x),R(Z.x),0);
        const nb=G=>Math.max(1,G.u.nb);const maxK=Math.max(...geo.map(nb));
        for(let k=1;k<maxK;k++)for(let i=0;i<geo.length;i++){const G=geo[i];if(nb(G)<=k)continue;const nx=geo[i+1],pv=geo[i-1];
          if(nx&&nb(nx)>k){bar(A,Z,L(G.x),R(nx.x),k)}else if(!(pv&&nb(pv)>k)){const len=sp*1.1;if(nx)bar(A,Z,L(G.x),Math.min(G.x+len,nx.x),k);else bar(A,Z,Math.max(G.x-len,pv?pv.x:G.x-len),R(G.x),k)}}}
      else{const G=geo[0],f=G.u.flag;if(f){let nf=0;{const cx=Math.min(f.w-1,Math.max(0,2));let inr=false;for(let y=0;y<f.h;y++){const v=f.m[y*f.w+cx];if(v&&!inr){nf++;inr=true}else if(!v)inr=false}}nf=Math.max(1,Math.min(3,nf));
        const X=G.x+th/2-.5,dir=-sgn;/* up stem: flags hang down from the tip, down stem: they rise */
        for(let k=0;k<nf;k++){const Y=G.tip+dir*k*.85*sp;const q=(dx,dy)=>[X+dx*sp,Y+dir*dy*sp];
          ctx.beginPath();ctx.moveTo(...q(0,0));ctx.bezierCurveTo(...q(.15,.9),...q(1.25,1.1),...q(.95,2.7));ctx.bezierCurveTo(...q(1.05,1.6),...q(.3,1.15),...q(0,.75));ctx.closePath();ctx.fill()}}}}}
  /* clefs: one clean shape for every staff */
  if(KC.fontOK)for(let si=0;si<staves.length;si++){const cl=M.clef[si];if(!cl.box)continue;const b=cl.box;drawGlyph(ctx,cl.bass?"𝄢":"𝄞",b.x,b.y,b.x1-b.x+1,b.y1-b.y+1,"box")}
  /* dots */
  for(const d of M.dots){const h=d.h,np=M.posOf(h)+steps;const onLine=mod(np,2)===0;const ny=h.y+dy-(onLine?sp/2:0);ctx.beginPath();ctx.arc(d.s.cx,ny,sp*.2,0,7);ctx.fill()}
  /* note heads, drawn clean */
  const hwd=median(heads.map(h=>h.w))||sp*1.25;
  for(const h of heads){const cx=h.x,cy=h.y+dy,rx=Math.max(h.w,hwd*.9)*.52,ry=sp*.47;ctx.fillStyle="#000";ctx.beginPath();ctx.ellipse(cx,cy,rx,ry,-22*Math.PI/180,0,7);ctx.fill()}
  for(const h of heads)if(h.hollow){const cx=h.x,cy=h.y+dy;ctx.fillStyle="#fff";ctx.beginPath();ctx.ellipse(cx,cy,Math.max(h.w,hwd*.9)*.34,sp*.2,-30*Math.PI/180,0,7);ctx.fill()}
  ctx.fillStyle="#000";
  for(const h of heads){const np=M.posOf(h)+steps,lx0=Math.floor(h.x-h.w/2-.45*sp),lx1=Math.floor(h.x+h.w/2+.45*sp);const ps=[];for(let p=10;p<=np;p+=2)ps.push(p);for(let p=-2;p>=np;p-=2)ps.push(p);
    for(const p of ps)ctx.fillRect(lx0,Math.round(lineY(h.s,p)-lt/2),lx1-lx0,lt)}
  /* ties */
  for(const t of M.ties){const h=t.h,nx=t.nx,off=t.side*sp*.55;const x1=h.x+h.w*.15,y1=h.y+dy+off;let x2,y2;if(nx){x2=nx.x-nx.w*.15;y2=nx.y+dy+off}else{x2=t.xb-4;y2=y1}
    if(!nx&&x2-x1<sp*1.6)continue;const L=x2-x1,sag=Math.min(sp*.75,Math.max(sp*.35,L*.12))*t.side,th=sp*.13;ctx.beginPath();const n=40;
    for(let i=0;i<=n;i++){const q=i/n;ctx.lineTo(x1+L*q,y1+(y2-y1)*q+sag*4*q*(1-q))}
    for(let i=n;i>=0;i--){const q=i/n;ctx.lineTo(x1+L*q,y1+(y2-y1)*q+sag*4*q*(1-q)+th*4*q*(1-q)*t.side)}ctx.closePath();ctx.fill()}
  /* accidentals for the new key */
  const tieTo=new Set(M.ties.filter(t=>t.nx).map(t=>t.nx));
  const accOf=new Map();for(const a of M.acc)accOf.set(a.hd,a);
  const byStaff=staves.map((_,si)=>heads.filter(h=>h.s===si).sort((a,b)=>a.x-b.x));
  const altOf=new Map();
  byStaff.forEach((hs,si)=>{const src=new Map(),tgt=new Map();const bars=M.bars[si]||[];
    for(const h of hs){const meas=bars.filter(b=>b<h.x).length;const D=M.Dof(h),L=LET[mod(D,7)];const key=meas+":"+D;
      let alt;const a=accOf.get(h);
      if(a){alt=a.kind==="flat"?-1:a.kind==="sharp"?1:0;src.set(key,alt)}else alt=src.has(key)?src.get(key):keyAlter(from,L);
      const prevTie=M.ties.find(t=>t.nx===h);if(prevTie&&altOf.has(prevTie.h))alt=altOf.get(prevTie.h).src;
      const nD=D+steps,nL=LET[mod(nD,7)],nAlt=alt+semi-(nat(nD)-nat(D));const tkey=meas+":"+nD;
      const cur=tgt.has(tkey)?tgt.get(tkey):keyAlter(toKey,nL);
      altOf.set(h,{src:alt,nAlt});
      if(nAlt!==cur&&!tieTo.has(h)){drawAcc(ctx,nAlt,h.x-h.w/2-.85*sp,h.y+dy,sp);report.accidentals++}
      tgt.set(tkey,nAlt)}});
  drawChords(ctx,M.chords,semi,toKey,sp,steps);
  /* key signature: replace the old one; make room after the clef if needed */
  const n=Math.abs(toKey),kind=toKey>0?1:-1;
  const SHP=[8,5,9,6,3,7,4],FLP=[4,7,3,6,2,5,1];
  for(let si=0;si<staves.length;si++){const s=staves[si],cl=M.clef[si];const clefR=cl.r,x1=xs[si][1]+3;const bass=cl.bass?-2:0;
    let gap=99;{const y0=Math.floor(s[0]-2*sp),y1=Math.floor(s[4]+2*sp);const d=ctx.getImageData(clefR,y0,Math.min(Math.floor(6*sp),W-clefR),y1-y0).data,w=Math.min(Math.floor(6*sp),W-clefR);
      for(let x=0;x<w&&gap===99;x++)for(let y=0;y<y1-y0;y++){const yy=y0+y;if(staves[si].some(L=>Math.abs(yy-L)<=lt))continue;if(d[(y*w+x)*4]<128){gap=x;break}}}
    const need=n?n*.95*sp+.9*sp:0;const SH=Math.max(0,Math.round(need-gap+.4*sp));
    if(SH>0){const top=Math.floor(Math.max(0,s[0]-4.7*sp)),bot=Math.floor(Math.min(H,s[4]+7.3*sp)),mid=Math.floor(s[0]-1.4*sp);
      let cutTop=clefR;for(const c of M.chords)if(c.x0<clefR&&clefR<c.x1+4&&c.y0>=top&&c.y0<mid)cutTop=Math.min(cutTop,c.x0-3);
      /* columns right of the clef with nothing but staff lines in them */
      const rw=x1-clefR,rh=bot-top,D=ctx.getImageData(clefR,top,rw,rh).data;const isStaff=y=>s.some(L=>Math.abs(top+y-L)<=lt);const empty=new Uint8Array(rw);
      for(let x=0;x<rw;x++){let e=1;for(let y=0;y<rh;y++){if(isStaff(y))continue;if(D[(y*rw+x)*4]<200){e=0;break}}empty[x]=e}
      const pick=[];for(let x=Math.round(sp*.5);x<rw-1;x++)if(empty[x-1]&&empty[x]&&empty[x+1])pick.push(x);
      if(pick.length>=SH){const rm=new Set();for(let k=0;k<SH;k++)rm.add(pick[Math.floor((k+.5)*pick.length/SH)]);
        for(const [ya,yb,cut] of [[top,mid,cutTop],[mid,bot,clefR]]){const w=x1-cut,h=yb-ya,src=ctx.getImageData(cut,ya,w,h),dst=ctx.createImageData(w,h);dst.data.fill(255);
          const keep=[];for(let x=0;x<w;x++)if(!rm.has(cut+x-clefR))keep.push(x);const off=w-keep.length;
          for(let y=0;y<h;y++)for(let k=0;k<keep.length;k++){const so=(y*w+keep[k])*4,d=(y*w+k+off)*4;dst.data[d]=src.data[so];dst.data[d+1]=src.data[so+1];dst.data[d+2]=src.data[so+2];dst.data[d+3]=255}
          ctx.putImageData(dst,cut,ya)}}
      else for(const [ya,yb] of [[top,mid],[mid,bot]]){const cut=ya===top?cutTop:clefR;
        const tmp=document.createElement("canvas");tmp.width=x1-cut;tmp.height=yb-ya;tmp.getContext("2d").drawImage(cv,cut,ya,x1-cut,yb-ya,0,0,x1-cut,yb-ya);
        ctx.fillStyle="#fff";ctx.fillRect(cut,ya,x1-cut,yb-ya);ctx.imageSmoothingQuality="high";ctx.drawImage(tmp,0,0,tmp.width,tmp.height,cut+SH,ya,tmp.width-SH,yb-ya)}
            ctx.fillStyle="#000";for(const yl of s)ctx.fillRect(clefR-2,Math.round(yl-lt/2),SH+4,lt)}
    ctx.fillStyle="#000";
    for(let k=0;k<n;k++){const p=(kind>0?SHP:FLP)[k]+bass;drawAcc(ctx,kind,clefR+.35*sp+k*.95*sp+.45*sp,lineY(si,p),sp)}}
  /* staff lines drawn whole again, so nothing is broken */
  ctx.fillStyle="#000";
  const LT=Math.max(lt,2,Math.round(sp*.1));
  for(let si=0;si<staves.length;si++){const [a,b]=xs[si];for(const yl of staves[si])ctx.fillRect(a,Math.round(yl-LT/2),b-a+1,LT)}
  /* crisp black and white: faint leftovers go, grey edges turn solid */
  const fin=ctx.getImageData(0,0,W,H),fd=fin.data;for(let i=0;i<fd.length;i+=4){const v=fd[i];const n=v>=205?255:v<=120?0:Math.round((v-120)*3);fd[i]=fd[i+1]=fd[i+2]=n}ctx.putImageData(fin,0,0);
  report.chordList=M.chords.map(c=>[c.text,c.newText]);
  return{canvas:cv,report}};

/* chord names in the new key, drawn over the old ones */
function drawChords(ctx,chords,semi,toKey,sp,steps){
  const NMf=["C","D♭","D","E♭","E","F","G♭","G","A♭","A","B♭","B"],NMs=["C","C♯","D","D♯","E","F","F♯","G","G♯","A","A♯","B"],NMc=["C","D♭","D","E♭","E","F","F♯","G","A♭","A","B♭","B"];
  const NM=toKey<0?NMf:toKey>0?NMs:NMc;const PC={C:0,D:2,E:4,F:5,G:7,A:9,B:11};
  const tr=(n,a)=>{const pc=mod(PC[n]+(a==="#"?1:a==="b"?-1:0)+semi,12);
    /* spell by letter steps so F# up a minor 3rd is A, C# is E — like the notes */
    if(steps!=null){const L=LET[mod(LET.indexOf(n)+steps,7)];let d=mod(pc-PC[L],12);if(d>6)d-=12;if(Math.abs(d)<=1){const nm=L+(d===1?"♯":d===-1?"♭":"");return nm}}
    return NM[pc]};
  const trs=t=>{const r=[];t.replace(CH,(m,R,a,q,b,ba)=>{r.push(tr(R,a)+(q||"").replace(/b/g,"♭").replace(/#/g,"♯")+(b?"/"+tr(b,ba):""));return m});return r.join(" ")};
  const caps=chords.filter(c=>/^[A-G]$/.test(c.text)).map(c=>c.y1-c.y0);const CAP=caps.length?median(caps):median(chords.map(c=>c.y1-c.y0))||sp*.8;
  ctx.textBaseline="alphabetic";
  for(const c of chords){ctx.fillStyle="#fff";ctx.fillRect(c.x0-3,c.y0-3,c.x1-c.x0+7,c.y1-c.y0+7);ctx.fillStyle="#000";
    const px=Math.round(CAP/.66);let x=c.x0;const base=c.y0+CAP;c.newText=trs(c.text);
    const fw=ch=>{if(ch===" ")return px*.55;ctx.font=`${"♭♯".includes(ch)?Math.round(px*.85):px}px "Times New Roman",Times,"Liberation Serif",serif`;return ctx.measureText(ch).width+px*.12};
    let tw=0;for(const ch of c.newText)tw+=fw(ch);const ow=c.x1-c.x0,sx=tw>ow*1.3+sp?(ow*1.3+sp)/tw:1;ctx.save();ctx.translate(c.x0,0);ctx.scale(sx,1);ctx.translate(-c.x0,0);
    for(const ch of c.newText){if(ch===" "){x+=px*.55;continue}const isA="♭♯".includes(ch);ctx.font=`${isA?Math.round(px*.85):px}px "Times New Roman",Times,"Liberation Serif",serif`;ctx.fillText(ch,x,base);x+=ctx.measureText(ch).width+px*.12}ctx.restore()}}
/* chord-only: when the notes can't be read, find the chord names anywhere on the page and change only those */
KC.prepareChords=async function(canvas,opt={}){const prog=opt.progress||(()=>{});const W=canvas.width,H=canvas.height;
  const d=canvas.getContext("2d",{willReadFrequently:true}).getImageData(0,0,W,H).data,g=new Uint8Array(W*H);for(let i=0;i<W*H;i++)g[i]=(d[i*4]*.299+d[i*4+1]*.587+d[i*4+2]*.114)|0;
  prog("코드 이름을 찾는 중",.2);await tick();
  const words=await opt.page(canvas);const cand=[];
  for(const w of words){const t=(w.text||"").replace(/♯/g,"#").replace(/♭/g,"b").replace(/[\s,.;:]/g,"");if(!t||w.confidence<30||!CHS.test(t))continue;cand.push({x0:w.bbox.x0,y0:w.bbox.y0,x1:w.bbox.x1,y1:w.bbox.y1,text:t})}
  const hs=cand.map(c=>c.y1-c.y0);const mh=median(hs)||20;
  /* lone chord letters the page reader skipped: look for word-sized marks on the same rows as the chords already found */
  if(cand.length){const bw=new Uint8Array(W*H);for(let i=0;i<W*H;i++)bw[i]=g[i]<160?1:0;const C=cc(bw,W,H);const rows=[...new Set(cand.map(c=>Math.round(c.y0)))];
    const parts=[];for(let i=1;i<=C.n;i++){const t=C.st[i];if(t.h<mh*.55||t.h>mh*1.5||t.w>mh*3)continue;if(!rows.some(r=>Math.abs(t.y-r)<mh*.35))continue;parts.push(t)}
    parts.sort((a,b)=>a.y-b.y||a.x-b.x);const boxes=[];
    for(const t of parts){const B=boxes.find(b=>Math.abs(b.y0-t.y)<mh*.4&&t.x-b.x1<mh*.55&&t.x>=b.x0-2);if(B){B.x1=Math.max(B.x1,t.x1);B.y0=Math.min(B.y0,t.y);B.y1=Math.max(B.y1,t.y1)}else boxes.push({x0:t.x,y0:t.y,x1:t.x1,y1:t.y1})}
    for(const b of boxes){if(cand.some(c=>c.x0<b.x1&&b.x0<c.x1&&c.y0<b.y1&&b.y0<c.y1))continue;cand.push({...b,text:""})}}
  const chords=[];let k=0;
  for(const c of cand){k++;prog(`코드 확인 중 ${k}/${cand.length}`,.4+.55*k/Math.max(1,cand.length));if(c.y1-c.y0>mh*1.8||c.y1-c.y0<mh*.5)continue;
    const votes=new Map();for(const sc of[2,3]){const t=(await opt.ocr(cropCanvas(g,W,H,c.x0-4,c.y0-4,c.x1+4,c.y1+4,sc))||"").replace(/\s/g,"");if(CHS.test(t))votes.set(t,(votes.get(t)||0)+1)}
    if(!votes.size)continue;let best=null,bv=0;for(const[t,v]of votes)if(v>bv){best=t;bv=v}
    if(/^[A-G]$/.test(best)&&bv<2)continue;   /* a lone capital letter must be read the same way twice */
    chords.push({...c,text:best})}
  /* key guess: the last chord is usually the home chord */
  let key=0;const last=chords.length?[...chords].sort((a,b)=>a.y0===b.y0?a.x0-b.x0:a.y0-b.y0).pop():null;
  if(last){const m=/^([A-G])(#|b)?(m(?!aj))?/.exec(last.text);if(m){const PC={C:0,D:2,E:4,F:5,G:7,A:9,B:11};let pc=mod(PC[m[1]]+(m[2]==="#"?1:m[2]==="b"?-1:0)+(m[3]?3:0),12);
    const f=KC.KEYS.find(o=>TONIC[o.k]===pc&&(m[2]==="#"?o.k>=0:m[2]==="b"?o.k<=0:true))||KC.KEYS.find(o=>TONIC[o.k]===pc);if(f)key=f.k}}
  prog("읽기 완료",1);
  return{chordOnly:true,gray:g,W,H,sp:mh/.8,chords,key,heads:[]}};
KC.renderChords=function(M,toKey,dir,iv){const {semi,steps}=iv||KC.interval(M.key,toKey,dir);
  const cv=document.createElement("canvas");cv.width=M.W;cv.height=M.H;const ctx=cv.getContext("2d");const id=ctx.createImageData(M.W,M.H);
  for(let i=0;i<M.W*M.H;i++){const o=i*4;id.data[o]=id.data[o+1]=id.data[o+2]=M.gray[i];id.data[o+3]=255}ctx.putImageData(id,0,0);
  drawChords(ctx,M.chords,semi,toKey,M.sp,steps);
  return{canvas:cv,report:{heads:0,chords:M.chords.length,flipped:0,accidentals:0,semi,steps:0,from:M.key,to:toKey,chordOnly:true,chordList:M.chords.map(c=>[c.text,c.newText])}}};
/* vector accidentals, centred vertically on y, right edge near x+.4sp */
function drawGlyph(ctx,ch,x,y,w,h,mode){ctx.save();ctx.fillStyle="#000";ctx.textBaseline="alphabetic";ctx.font="100px KCMusic";const m=ctx.measureText(ch);
  const gh=m.actualBoundingBoxAscent+m.actualBoundingBoxDescent,gw=m.actualBoundingBoxLeft+m.actualBoundingBoxRight;if(!gh){ctx.restore();return false}
  const k=h/gh;ctx.font=`${100*k}px KCMusic`;const L=m.actualBoundingBoxLeft*k,A=m.actualBoundingBoxAscent*k,ww=gw*k;
  if(mode==="box")ctx.fillText(ch,x+L,y+A);else ctx.fillText(ch,x-ww/2+L,y+A);ctx.restore();return true}
function drawAcc(ctx,alt,x,y,sp){
  if(KC.fontOK){const ch={"-2":"𝄫","-1":"♭","0":"♮","1":"♯","2":"𝄪"}[alt];const cx=x+.1*sp;
    if(alt<0){if(drawGlyph(ctx,ch,cx,y+.55*sp-2.3*sp,0,2.3*sp,"c"))return}else if(alt===2){if(drawGlyph(ctx,ch,cx,y-.45*sp,0,.9*sp,"c"))return}
    else if(drawGlyph(ctx,ch,cx,y-1.35*sp,0,2.7*sp,"c"))return}
  ctx.save();ctx.fillStyle="#000";ctx.strokeStyle="#000";ctx.lineCap="butt";
  const flat=(x)=>{ctx.fillRect(x-.3*sp,y-1.75*sp,.13*sp,2.25*sp);ctx.beginPath();ctx.moveTo(x-.3*sp,y+.5*sp);
    ctx.bezierCurveTo(x+.25*sp,y+.1*sp,x+.75*sp,y-.35*sp,x+.45*sp,y-.62*sp);ctx.bezierCurveTo(x+.2*sp,y-.85*sp,x-.12*sp,y-.55*sp,x-.24*sp,y-.32*sp);
    ctx.lineTo(x-.24*sp,y-.1*sp);ctx.bezierCurveTo(x-.05*sp,y-.42*sp,x+.22*sp,y-.55*sp,x+.3*sp,y-.38*sp);ctx.bezierCurveTo(x+.42*sp,y-.12*sp,x+.05*sp,y+.2*sp,x-.24*sp,y+.36*sp);ctx.closePath();ctx.fill()};
  if(alt===-1)flat(x);
  else if(alt===-2){flat(x-.55*sp);flat(x+.05*sp)}
  else if(alt===1){const w=.12*sp;ctx.fillRect(x-.3*sp,y-1.25*sp,w,2.6*sp);ctx.fillRect(x+.12*sp,y-1.4*sp,w,2.6*sp);
    for(const o of[-.4,.4]){ctx.beginPath();ctx.moveTo(x-.55*sp,y+o*sp+.12*sp);ctx.lineTo(x+.45*sp,y+o*sp-.12*sp);ctx.lineTo(x+.45*sp,y+o*sp-.38*sp);ctx.lineTo(x-.55*sp,y+o*sp-.14*sp);ctx.closePath();ctx.fill()}}
  else if(alt===2){ctx.lineWidth=.16*sp;ctx.beginPath();ctx.moveTo(x-.38*sp,y-.38*sp);ctx.lineTo(x+.38*sp,y+.38*sp);ctx.moveTo(x+.38*sp,y-.38*sp);ctx.lineTo(x-.38*sp,y+.38*sp);ctx.stroke()}
  else if(alt===0){const w=.12*sp;ctx.fillRect(x-.25*sp,y-1.3*sp,w,1.75*sp);ctx.fillRect(x+.2*sp,y-.45*sp,w,1.75*sp);
    for(const o of[-.32,.42]){ctx.beginPath();ctx.moveTo(x-.25*sp,y+o*sp);ctx.lineTo(x+.32*sp,y+o*sp-.16*sp);ctx.lineTo(x+.32*sp,y+o*sp-.4*sp);ctx.lineTo(x-.25*sp,y+o*sp-.24*sp);ctx.closePath();ctx.fill()}}
  ctx.restore()}

/* ---------- Tesseract (self-hosted, loaded only when needed) ---------- */
let worker=null;
KC.fontOK=false;
KC.loadFont=async function(base){if(KC.fontOK)return true;try{const f=new FontFace("KCMusic",`url(${new URL(base+"NotoMusic.woff2",location.href).href})`);await f.load();document.fonts.add(f);KC.fontOK=true}catch(e){console.warn("music font",e)}return KC.fontOK};
KC.ocr=async function(base){if(!worker){if(!window.Tesseract)await new Promise((ok,no)=>{const s=document.createElement("script");s.src=base+"tesseract.min.js";s.onload=ok;s.onerror=()=>no(new Error("코드 인식기를 불러오지 못했어요"));document.head.appendChild(s)});
    let lp=new URL(base+"lang",location.href).href;try{const r=await fetch(lp+"/eng.traineddata.gz",{method:"HEAD"});if(!r.ok)throw 0}catch(e){lp="https://hoya0910.github.io/just-band-score/kc/lang"}
    worker=await Tesseract.createWorker("eng",1,{workerPath:new URL(base+"worker.min.js",location.href).href,corePath:new URL(base+"core/",location.href).href,langPath:lp,gzip:true,logger:()=>{}});
    await worker.setParameters({tessedit_char_whitelist:"ABCDEFGmMajsudi0123456789/#b()+-",tessedit_pageseg_mode:"7"})}
  const f=async c=>{const r=await worker.recognize(c);return r.data.text.trim()};
  f.page=async c=>{await worker.setParameters({tessedit_char_whitelist:"",tessedit_pageseg_mode:"11"});
    try{const r=await worker.recognize(c,{},{blocks:true});const out=[];for(const b of r.data.blocks||[])for(const p of b.paragraphs||[])for(const l of p.lines||[])for(const w of l.words||[])out.push(w);return out}
    finally{await worker.setParameters({tessedit_char_whitelist:"ABCDEFGmMajsudi0123456789/#b()+-",tessedit_pageseg_mode:"7"})}};
  return f};

/* one call for the app: picture in, picture out */
KC.prepare=async function(canvas,opt={}){let c=canvas;const read=cv=>{const W=cv.width,H=cv.height,d=cv.getContext("2d").getImageData(0,0,W,H).data,g=new Uint8Array(W*H);for(let i=0;i<W*H;i++)g[i]=(d[i*4]*.299+d[i*4+1]*.587+d[i*4+2]*.114)|0;return{g,W,H}};
  let {g,W,H}=read(c);
  /* keep the staff spacing near 16px so every size rule fits */
  const probe=quickSp(g,W,H);if(probe&&(probe<13||probe>20)){const f=16/probe;const c2=document.createElement("canvas");c2.width=Math.round(W*f);c2.height=Math.round(H*f);const x=c2.getContext("2d");x.fillStyle="#fff";x.fillRect(0,0,c2.width,c2.height);x.imageSmoothingQuality="high";x.drawImage(c,0,0,c2.width,c2.height);c=c2;({g,W,H}=read(c))}
  const M=await KC.analyze(g,W,H,opt);M.gray=g;return M};
function quickSp(g,W,H){const rows=[];for(let y=0;y<H;y++){let n=0,run=0,best=0;const o=y*W;for(let x=0;x<W;x+=1){if(g[o+x]<160){run++;if(run>best)best=run}else run=0}rows.push(best>W/6?1:0);void n}
  const ls=[];for(let y=0;y<H;y++)if(rows[y]&&(!y||!rows[y-1]))ls.push(y);const d=[];for(let i=1;i<ls.length;i++){const v=ls[i]-ls[i-1];if(v>4&&v<60)d.push(v)}return d.length?median(d):0}
window.KC=KC;
})();
