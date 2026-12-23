/* JUST PDF — 악보 (handwritten notes → clean engraved score), all on the device.
   SE.open({data, base, onDone(blobs, data)}) opens the editor. */
(function(){
"use strict";
const SE={};window.SE=SE;
const PW=595.28,PH=841.89,TY=72;
const DUR={w:4,h:2,q:1,e:.5,s:.25,t:.125};
const FLAGS={w:0,h:0,q:0,e:1,s:2,t:3};
const ORDER=["w","h","q","e","s","t"];
const NUMKEY={"7":"w","6":"h","5":"q","4":"e","3":"s","2":"t"};
const DNAME={w:"온음표",h:"2분음표",q:"4분음표",e:"8분음표",s:"16분음표",t:"32분음표"};
const DGLYPH={w:"\u{1D15D}",h:"\u{1D15E}",q:"\u{1D15F}",e:"\u{1D160}",s:"\u{1D161}",t:"\u{1D162}"};
const KEYS=[[0,"C"],[1,"G"],[2,"D"],[3,"A"],[4,"E"],[5,"B"],[6,"F♯"],[-1,"F"],[-2,"B♭"],[-3,"E♭"],[-4,"A♭"],[-5,"D♭"],[-6,"G♭"]];
const SHARP_T=[38,35,39,36,33,37,34],FLAT_T=[34,37,33,36,32,35,31];
const TIMES=[["C","C (4/4)",[4,4]],["4/4","4/4",[4,4]],["3/4","3/4",[3,4]],["2/4","2/4",[2,4]],["6/8","6/8",[6,8]],["12/8","12/8",[12,8]],["¢","¢ (2/2)",[2,2]],["2/2","2/2",[2,2]]];
const SEL="#2F7BEA",FAINT="#B9BEC7";
let D=null,OPT=null,W=null,PAGES=[],HIT=[],fontOK=false;
const st={zoom:1,dur:"q",dot:false,rest:false,mode:"pen",sel:null,undo:[],redo:[],strokes:[],cur:null,timer:null,pg:-1,finger:false};

/* ---------- data ---------- */
function blank(clef){return{v:1,id:"sc"+Date.now().toString(36),title:"",clef:clef||"treble",time:[4,4],key:0,mpl:4,gap:8,sp:8,ts:"C",measures:Array.from({length:8},()=>({t:[],b:[]}))}}
function fixD(){if(!D.ts)D.ts=D.time&&D.time[0]===4&&D.time[1]===4?"C":D.time.join("/")}
function staves(){return D.clef==="piano"?[{k:"t",c:"G"},{k:"b",c:"F"}]:[{k:"t",c:D.clef==="bass"?"F":"G"}]}
const bot=c=>c==="G"?30:18;
const measLen=()=>D.time[0]*4/D.time[1];
const evLen=e=>DUR[e.d]*(e.dot?1.5:1);
const beatLen=()=>D.time[1]===8&&D.time[0]%3===0?1.5:D.time[1]===2?2:1;
const evsOf=(mi,k)=>{const m=D.measures[mi];if(!m[k])m[k]=[];return m[k]};
let drT=null,lvT=null,lvBusy=false;function changed(){clearTimeout(drT);drT=setTimeout(()=>{try{OPT.onDraft&&OPT.onDraft(JSON.parse(JSON.stringify(D)))}catch(e){}},400);
  clearTimeout(lvT);lvT=setTimeout(live,1600)}
async function live(){if(!W||!OPT.onLive||lvBusy)return;if(st.cur||st.strokes.length){lvT=setTimeout(live,1200);return}const has=D.measures.some(m=>(m.t||[]).length||(m.b||[]).length)||(D.tink||[]).length;if(!has)return;
  lvBusy=true;try{const blobs=await exportPNG(2);await OPT.onLive(blobs,JSON.parse(JSON.stringify(D)))}catch(e){console.warn(e)}lvBusy=false;if(W)render(true)}
const SEMI=[0,2,4,5,7,9,11],SH_L=[3,0,4,1,5,2,6],FL_L=[6,2,5,1,4,0,3];
function midiOf(q){const L=((q.s%7)+7)%7,o=Math.floor(q.s/7);let a=q.a;if(a==null){a=0;if(D.key>0&&SH_L.slice(0,D.key).includes(L))a=1;if(D.key<0&&FL_L.slice(0,-D.key).includes(L))a=-1}return 12*(o+1)+SEMI[L]+a}
function sound(e){if(!e||e.r||!OPT.play)return;try{OPT.play(e.ks.map(midiOf))}catch(x){}}
function push(){changed();st.undo.push(JSON.stringify(D));if(st.undo.length>80)st.undo.shift();st.redo=[]}
function undo(){if(!st.undo.length)return;st.redo.push(JSON.stringify(D));D=JSON.parse(st.undo.pop());st.sel=null;syncUI();render()}
function redo(){if(!st.redo.length)return;st.undo.push(JSON.stringify(D));D=JSON.parse(st.redo.pop());st.sel=null;syncUI();render()}

/* ---------- layout ---------- */
function keyW(){return Math.abs(D.key)*D.sp*1.05+(D.key?D.sp*.6:0)}
function layout(){
  const sp=D.sp,sts=staves(),stH=4*sp,inner=sts.length>1?7*sp:0,sysH=stH*sts.length+inner*(sts.length-1),gap=D.gap*sp;
  const L=46,R=PW-34,pages=[];let page=null,y=0;const n=D.measures.length,mpl=D.mpl;
  for(let i=0;i<n;i+=mpl){
    const first=i===0;
    if(!page||y+sysH>PH-46){page={systems:[]};pages.push(page);y=pages.length===1?122:60}
    const xh=L+(sts.length>1?sp*1.4:0)+sp*3.6+keyW()+(first?sp*2.8:sp*.4);
    const mw=(R-xh)/mpl,cnt=Math.min(mpl,n-i);
    const sys={y,first,i0:i,xL:L,xh,stH,sysH,staves:sts.map((s,j)=>({...s,y:y+j*(stH+inner)})),ms:[]};
    {const full=cnt===mpl||i+mpl<n?R-xh:mw*cnt;const need=[];for(let m=0;m<cnt;m++)need.push(mGrid(i+m).w);const tot=need.reduce((a,b)=>a+b,0);
     const fit=tot>full?full/tot:1;let x=xh;const extra=tot<full?(full-tot)/cnt:0;
     for(let m=0;m<cnt;m++){const w=need[m]*fit+extra;sys.ms.push({i:i+m,a:x,b:x+w});x+=w}}
    page.systems.push(sys);y+=sysH+gap;
  }
  return pages;
}
/* the shared onset grid of a bar (both staves of a piano score line up) and how much room each onset needs */
const space=d=>D.sp*(1.55+1.35*Math.sqrt(d));
function mGrid(mi){const sp=D.sp,m=D.measures[mi],keys=staves().map(s=>s.k),starts=new Map();let end=measLen();
  for(const k of keys){let on=0;for(const e of (m[k]||[])){const l=evLen(e);const key=+on.toFixed(4);starts.set(key,Math.min(starts.get(key)??9,l)+0);on+=l}end=Math.max(end,on)}
  const ons=[...starts.keys()].sort((a,b)=>a-b);const pos=new Map();let x=sp*1.9;
  for(let j=0;j<ons.length;j++){pos.set(ons[j],x);const gap=(ons[j+1]??end)-ons[j];const d=Math.min(starts.get(ons[j]),gap);x+=Math.max(space(d)*(gap/d>1?Math.min(2.2,1+Math.log2(gap/d)*.45):1),sp*1.9)}
  const w=Math.max(x+sp*1.2,ons.length?0:sp*7,sp*6);return{pos,w,raw:x}}
function evPos(m,k){const evs=evsOf(m.i,k),g=mGrid(m.i),sc=(m.b-m.a)/g.w,sp=D.sp;let on=0;
  return evs.map((e,ix)=>{const key=+on.toFixed(4);const x=m.a+(g.pos.get(key)??sp*1.9)*sc;const r={e,ix,on,x};on+=evLen(e);return r})}
const sy=(stf,s)=>stf.y+4*D.sp-(s-bot(stf.c))*D.sp/2;

/* ---------- drawing ---------- */
function glyph(ctx,ch,x,y,h,mode,col){ctx.save();ctx.fillStyle=col||"#000";ctx.textBaseline="alphabetic";const fam=fontOK?"SEMusic":"serif";ctx.font=`100px ${fam}`;const m=ctx.measureText(ch);
  const gh=m.actualBoundingBoxAscent+m.actualBoundingBoxDescent,gw=m.actualBoundingBoxLeft+m.actualBoundingBoxRight;if(!gh){ctx.restore();return 0}
  const k=h/gh;ctx.font=`${100*k}px ${fam}`;const Lb=m.actualBoundingBoxLeft*k,A=m.actualBoundingBoxAscent*k,ww=gw*k;
  if(mode==="c")ctx.fillText(ch,x-ww/2+Lb,y-h/2+A);else if(mode==="r")ctx.fillText(ch,x-ww+Lb,y-h/2+A);else ctx.fillText(ch,x+Lb,y+A);ctx.restore();return ww}
/* note heads drawn to engraving proportions (black/half 1.18 spaces wide, tilted), so stems meet the head edge exactly */
const HR=.59;/* half head width in spaces */
function head(ctx,x,y,d,col){const sp=D.sp;ctx.save();ctx.translate(x,y);ctx.fillStyle=col;
  if(d==="w"){ctx.beginPath();ctx.ellipse(0,0,sp*.8,sp*.49,0,0,7);ctx.ellipse(0,0,sp*.36,sp*.27,-1.05,0,7,true);ctx.fill("evenodd")}
  else{ctx.rotate(-.35);ctx.beginPath();ctx.ellipse(0,0,sp*.62,sp*.4,0,0,7);if(d==="h"){ctx.ellipse(0,0,sp*.5,sp*.17,0,0,7,true);ctx.fill("evenodd")}else ctx.fill()}
  ctx.restore()}
/* eighth-note flag: thick at the stem, sweeping out and back toward the head */
function flag(ctx,x,y,up,n,col){const sp=D.sp,s=up?1:-1;ctx.save();ctx.fillStyle=col;
  for(let i=0;i<n;i++){const yy=y+s*i*sp*.78;ctx.beginPath();ctx.moveTo(x-sp*.06,yy);
    ctx.bezierCurveTo(x+sp*.05,yy+s*sp*.75,x+sp*.95,yy+s*sp*1.05,x+sp*1.02,yy+s*sp*2.05);
    ctx.bezierCurveTo(x+sp*1.06,yy+s*sp*2.55,x+sp*.86,yy+s*sp*2.95,x+sp*.7,yy+s*sp*3.15);
    ctx.bezierCurveTo(x+sp*.82,yy+s*sp*2.75,x+sp*.9,yy+s*sp*2.35,x+sp*.74,yy+s*sp*1.95);
    ctx.bezierCurveTo(x+sp*.55,yy+s*sp*1.5,x+sp*.18,yy+s*sp*1.3,x-sp*.06,yy+s*sp*1.2);ctx.closePath();ctx.fill()}ctx.restore()}
function restG(ctx,stf,x,d,col){const sp=D.sp,top=stf.y,mid=top+2*sp;ctx.save();ctx.fillStyle=col;
  if(d==="w"){ctx.fillRect(x-sp*.6,top+sp,sp*1.2,sp*.5)}else if(d==="h"){ctx.fillRect(x-sp*.6,mid-sp*.5,sp*1.2,sp*.5)}
  else{const g={q:"\u{1D13D}",e:"\u{1D13E}",s:"\u{1D13F}",t:"\u{1D140}"}[d],h={q:3,e:2,s:3,t:4}[d]*sp,yc={q:mid,e:mid,s:mid+sp*.5,t:mid}[d];glyph(ctx,g,x,yc,h,"c",col)}
  ctx.restore()}
function ledgers(ctx,stf,x,s,col){const sp=D.sp,b=bot(stf.c);ctx.save();ctx.strokeStyle=col;ctx.lineWidth=sp*.14;
  for(let l=b-2;l>=s;l-=2){const y=sy(stf,l);ctx.beginPath();ctx.moveTo(x-sp*1.05,y);ctx.lineTo(x+sp*1.05,y);ctx.stroke()}
  for(let l=b+10;l<=s;l+=2){const y=sy(stf,l);ctx.beginPath();ctx.moveTo(x-sp*1.05,y);ctx.lineTo(x+sp*1.05,y);ctx.stroke()}ctx.restore()}
function fillRests(evs){const L=measLen();let on=evs.reduce((a,e)=>a+evLen(e),0);const out=[];if(!evs.length){return[{d:"w",r:true,on:0,whole:true}]}
  let guard=0;while(on<L-1e-6&&guard++<40){const r=L-on;let d=null;for(const k of ["h","q","e","s","t"]){const v=DUR[k];if(v<=r+1e-6&&Math.abs(on/v-Math.round(on/v))<1e-6){d=k;break}}if(!d)d="t";out.push({d,r:true,on});on+=DUR[d]}return out}

function drawPage(ctx,pi,k,exp){const pg=PAGES[pi];const sp=D.sp;ctx.save();ctx.scale(k,k);ctx.fillStyle="#fff";ctx.fillRect(0,0,PW,PH);ctx.strokeStyle="#000";ctx.fillStyle="#000";
  if(pi===0){ctx.save();ctx.strokeStyle="#777";ctx.lineWidth=.6;ctx.beginPath();ctx.moveTo(PW/2-130,TY);ctx.lineTo(PW/2+130,TY);ctx.stroke();ctx.textAlign="center";ctx.textBaseline="alphabetic";
    ctx.restore();
    /* handwritten title */
    ctx.save();ctx.strokeStyle="#000";ctx.lineCap="round";ctx.lineJoin="round";ctx.lineWidth=1.7;for(const t of D.tink||[]){ctx.beginPath();t.forEach((q,j)=>j?ctx.lineTo(q[0],q[1]):ctx.moveTo(q[0],q[1]));if(t.length===1)ctx.lineTo(t[0][0]+.1,t[0][1]);ctx.stroke()}ctx.restore()}
  for(const sys of pg.systems){ctx.strokeStyle="#000";ctx.fillStyle="#000";
    const last=sys.ms[sys.ms.length-1];
    /* staff lines */
    ctx.lineWidth=sp*.11;for(const stf of sys.staves)for(let l=0;l<5;l++){const y=stf.y+l*sp;ctx.beginPath();ctx.moveTo(sys.xL,y);ctx.lineTo(last.b,y);ctx.stroke()}
    const top=sys.staves[0].y,bt=sys.staves[sys.staves.length-1].y+4*sp;
    if(sys.staves.length>1){ctx.lineWidth=sp*.16;ctx.beginPath();ctx.moveTo(sys.xL,top);ctx.lineTo(sys.xL,bt);ctx.stroke()}
    if(sys.staves.length>1)glyph(ctx,"\u{1D114}",sys.xL-sp*.5,(top+bt)/2,bt-top+sp*.4,"r");
    /* clef, key, time */
    for(const stf of sys.staves){let x=sys.xL+sp*.5;
      if(stf.c==="G")glyph(ctx,"\u{1D11E}",x,stf.y-sp*1.55,sp*7.3,"b");else glyph(ctx,"\u{1D122}",x,stf.y-sp*.05,sp*3.3,"b");
      x=sys.xL+sp*3.5;const ac=D.key>0?SHARP_T:FLAT_T,off=stf.c==="G"?0:-14;
      for(let i=0;i<Math.abs(D.key);i++){const s=ac[i]+off;glyph(ctx,D.key>0?"\u266F":"\u266D",x+i*sp*1.05+sp*.5,D.key>0?sy(stf,s):sy(stf,s)-sp*.55,D.key>0?sp*2.7:sp*2.5,"c")}
      if(sys.first){const tx=sys.xL+sp*3.6+keyW()+sp*1.35,ts=D.ts||D.time.join("/");
        if(ts==="C"||ts==="¢"){const cy=stf.y+2*sp,r=sp*.86;ctx.save();ctx.strokeStyle="#000";ctx.fillStyle="#000";ctx.lineWidth=sp*.34;ctx.lineCap="butt";ctx.beginPath();ctx.arc(tx,cy,r,Math.PI*.3,Math.PI*1.7);ctx.stroke();ctx.beginPath();ctx.arc(tx+r*Math.cos(Math.PI*.3)-sp*.02,cy-r*Math.sin(Math.PI*.3)+sp*.05,sp*.2,0,7);ctx.fill();if(ts==="¢"){ctx.lineWidth=sp*.14;ctx.beginPath();ctx.moveTo(tx,cy-sp*1.45);ctx.lineTo(tx,cy+sp*1.45);ctx.stroke()}ctx.restore()}
        else{const num=(t,yc)=>{ctx.save();ctx.font=`900 100px Georgia,'Times New Roman',serif`;const m=ctx.measureText(t),h=m.actualBoundingBoxAscent+m.actualBoundingBoxDescent,k=(sp*1.98)/h;ctx.font=`900 ${100*k}px Georgia,'Times New Roman',serif`;
          const mm=ctx.measureText(t);ctx.fillStyle="#000";ctx.textBaseline="alphabetic";ctx.fillText(t,tx-(mm.actualBoundingBoxRight-mm.actualBoundingBoxLeft)/2+mm.actualBoundingBoxLeft,yc+(mm.actualBoundingBoxAscent-mm.actualBoundingBoxDescent)/2);ctx.restore()};
          num(String(D.time[0]),stf.y+sp);num(String(D.time[1]),stf.y+3*sp)}}}
    /* measure number */
    ctx.save();ctx.font=`italic ${sp*1.3}px Georgia,serif`;ctx.fillStyle="#555";ctx.fillText(String(sys.i0+1),sys.xL,top-sp*1.2);ctx.restore();
    for(const m of sys.ms){ctx.strokeStyle="#000";ctx.fillStyle="#000";
      const end=m.i===D.measures.length-1;
      if(st.sel&&st.sel.m===m.i&&st.sel.ix==null&&!exp){ctx.save();ctx.fillStyle="rgba(47,123,234,.10)";ctx.fillRect(m.a,top-sp*1.5,m.b-m.a,bt-top+sp*3);ctx.restore()}
      ctx.lineWidth=sp*.13;ctx.beginPath();ctx.moveTo(end?m.b-sp*.75:m.b,top);ctx.lineTo(end?m.b-sp*.75:m.b,bt);ctx.stroke();
      if(end){ctx.lineWidth=sp*.5;ctx.beginPath();ctx.moveTo(m.b-sp*.25,top);ctx.lineTo(m.b-sp*.25,bt);ctx.stroke()}
      for(const stf of sys.staves){const ps=evPos(m,stf.k);drawVoice(ctx,sys,stf,m,ps,exp);
        const tot=ps.reduce((a,p)=>a+evLen(p.e),0);
        if(tot>measLen()+1e-6&&!exp){ctx.save();ctx.fillStyle="#E5484D";ctx.font=`bold ${sp*1.2}px system-ui`;ctx.fillText("박자 넘침",m.a+sp*.3,stf.y+6.2*sp);ctx.restore()}}
    }
  }
  ctx.restore()}

function drawVoice(ctx,sys,stf,m,ps,exp){const sp=D.sp,mid=bot(stf.c)+4;
  /* beam groups */
  const groups=[];let g=null;const B=beatLen();
  for(const p of ps){const e=p.e;const beamable=!e.r&&FLAGS[e.d]>0;const bi=Math.floor(p.on/B+1e-6),be=Math.floor((p.on+evLen(e))/B-1e-6);
    if(beamable&&bi===be&&g&&g.bi===bi)g.list.push(p);else{g=beamable&&bi===be?{bi,list:[p]}:null;if(g)groups.push(g)}}
  const inBeam=new Map();for(const gr of groups)if(gr.list.length>1)for(const p of gr.list)inBeam.set(p,gr);
  const done=new Set();
  for(const p of ps){const e=p.e;const col=!exp&&st.sel&&st.sel.m===m.i&&st.sel.k===stf.k&&st.sel.ix===p.ix?SEL:"#000";
    HIT.push({pg:PAGES.indexOf(PAGES.find(pp=>pp.systems.includes(sys))),m:m.i,k:stf.k,ix:p.ix,x:p.x,y0:e.r?stf.y:Math.min(...e.ks.map(q=>sy(stf,q.s))),y1:e.r?stf.y+4*sp:Math.max(...e.ks.map(q=>sy(stf,q.s)))});
    if(e.r){restG(ctx,stf,p.x+sp*.2,e.d,col);if(e.dot){ctx.fillStyle=col;ctx.beginPath();ctx.arc(p.x+sp*1.3,stf.y+1.5*sp,sp*.2,0,7);ctx.fill()}continue}
    const ks=e.ks.slice().sort((a,b)=>a.s-b.s),gr=inBeam.get(p);
    const avg=gr?gr.list.reduce((a,q)=>a+q.e.ks.reduce((x,y)=>x+y.s,0)/q.e.ks.length,0)/gr.list.length:ks.reduce((a,q)=>a+q.s,0)/ks.length;
    const up=avg<mid;p.up=up;
    /* heads (seconds pushed to the other side) */
    let prev=null;for(const q of (up?ks:ks.slice().reverse())){let x=p.x;if(prev!=null&&Math.abs(q.s-prev.s)===1&&!prev.side){x+=up?sp*(HR*2-.12):-sp*(HR*2-.12);q.side=1}else q.side=0;
      ledgers(ctx,stf,x,q.s,col);head(ctx,x,sy(stf,q.s),e.d,col);
      if(q.a!=null){const ch=q.a===1?"\u266F":q.a===-1?"\u266D":q.a===2?"\u{1D12A}":"\u266E";glyph(ctx,ch,p.x-sp*.85,q.a===-1?sy(stf,q.s)-sp*.55:sy(stf,q.s),q.a===-1?sp*2.4:q.a===2?sp*1:sp*2.6,"r",col)}
      if(e.dot){const yy=sy(stf,q.s)-((q.s-bot(stf.c))%2===0?sp*.5:0);ctx.fillStyle=col;ctx.beginPath();ctx.arc(x+sp*1.05,yy,sp*.19,0,7);ctx.fill()}
      prev=q}
    ks.forEach(q=>delete q.side);
    if(e.d==="w")continue;
    const sx=up?p.x+sp*(HR-.06):p.x-sp*(HR-.06),yTop=sy(stf,ks[ks.length-1].s),yBot=sy(stf,ks[0].s);
    p.sx=sx;p.yh=up?yBot:yTop;p.yfar=up?yTop:yBot;p.col=col;
    if(!gr){const len=sp*(3.5+Math.max(0,FLAGS[e.d]-1)*.75);let ye=up?yTop-len:yBot+len;
      /* stems reach the middle line when notes are far off the staff */
      const midY=sy(stf,mid);if(up&&ye>midY)ye=midY;if(!up&&ye<midY)ye=midY;
      ctx.strokeStyle=col;ctx.lineWidth=sp*.13;ctx.beginPath();ctx.moveTo(sx,up?yBot-sp*.12:yTop+sp*.12);ctx.lineTo(sx,ye);ctx.stroke();
      if(FLAGS[e.d])flag(ctx,sx,ye,up,FLAGS[e.d],col)}
  }
  /* beams */
  for(const gr of groups){if(gr.list.length<2)continue;const L=gr.list,up=L[0].up,s=up?-1:1;
    let y1=L[0].yfar+s*sp*3.4,y2=L[L.length-1].yfar+s*sp*3.4;const x1=L[0].sx,x2=L[L.length-1].sx;
    const maxd=sp*.9;if(Math.abs(y2-y1)>maxd)y2=y1+Math.sign(y2-y1)*maxd;
    const at=x=>y1+(y2-y1)*(x-x1)/((x2-x1)||1);let shift=0;
    for(const p of L){const need=p.yfar+s*sp*2.9,y=at(p.sx);if(up&&y>need)shift=Math.min(shift,need-y);if(!up&&y<need)shift=Math.max(shift,need-y)}
    y1+=shift;y2+=shift;const bt=sp*.5;
    for(const p of L){ctx.strokeStyle=p.col;ctx.lineWidth=sp*.13;ctx.beginPath();ctx.moveTo(p.sx,p.yh+(up?-1:1)*sp*.15);ctx.lineTo(p.sx,at(p.sx)+shift*0);ctx.stroke()}
    const col=L.every(p=>p.col===SEL)?SEL:"#000";
    const beam=(xa,xb,lvl)=>{const o=-s*lvl*sp*.78;ctx.fillStyle=col;ctx.beginPath();ctx.moveTo(xa,at(xa)+o);ctx.lineTo(xb,at(xb)+o);ctx.lineTo(xb,at(xb)+o-s*bt);ctx.lineTo(xa,at(xa)+o-s*bt);ctx.closePath();ctx.fill()};
    beam(x1-sp*.06,x2+sp*.06,0);
    for(let lvl=1;lvl<3;lvl++){for(let i=0;i<L.length;i++){if(FLAGS[L[i].e.d]<=lvl)continue;const nx=L[i+1]&&FLAGS[L[i+1].e.d]>lvl;const pv=L[i-1]&&FLAGS[L[i-1].e.d]>lvl;
      if(nx)beam(L[i].sx,L[i+1].sx,lvl);else if(!pv){const d=i===L.length-1?-sp*1.1:sp*1.1;beam(Math.min(L[i].sx,L[i].sx+d),Math.max(L[i].sx,L[i].sx+d),lvl)}}}
  }
}

/* ---------- editor rendering ---------- */
function render(quiet){if(!W)return;if(!quiet)changed();PAGES=layout();HIT=[];const box=W.querySelector(".se-pages");
  while(box.children.length>PAGES.length)box.lastChild.remove();
  const cw=Math.round(Math.min(box.clientWidth-24,980)*st.zoom),k=cw/PW,ch=PH*k,dpr=Math.max(.6,Math.min(2,devicePixelRatio||1,Math.sqrt(6e6/(cw*ch))));
  PAGES.forEach((pg,i)=>{let el=box.children[i];if(!el){el=document.createElement("div");el.className="se-pg";el.innerHTML='<canvas class="se-c"></canvas><canvas class="se-i"></canvas>';el.dataset.i=i;box.appendChild(el);bindPage(el)}
    el.dataset.i=i;el.style.width=cw+"px";el.style.height=(PH*k)+"px";
    for(const c of el.querySelectorAll("canvas")){const w=Math.round(cw*dpr),h=Math.round(PH*k*dpr);if(c.width!==w||c.height!==h){c.width=w;c.height=h}}
    const ctx=el.querySelector(".se-c").getContext("2d");drawPage(ctx,i,k*dpr,false);drawInk(i)});
  syncInfo()}
function pageK(i){const el=W.querySelector(`.se-pg[data-i="${i}"]`);return el?el.querySelector(".se-c").width/PW:1}
function drawInk(i){const el=W.querySelector(`.se-pg[data-i="${i}"]`);if(!el)return;const c=el.querySelector(".se-i"),ctx=c.getContext("2d"),k=c.width/PW;ctx.clearRect(0,0,c.width,c.height);
  ctx.save();ctx.scale(k,k);ctx.lineCap="round";ctx.lineJoin="round";ctx.strokeStyle="#000";ctx.lineWidth=1.5;
  if(st.ghost&&st.ghost.pg===i){const L=locate(i,st.ghost.x,st.ghost.y);if(L){const col="rgba(47,123,234,.9)",y=sy(L.stf,L.s),x=st.ghost.x,sp=D.sp;
      if(st.rest)restG(ctx,L.stf,x,st.dur,col);else{ledgers(ctx,L.stf,x,L.s,col);head(ctx,x,y,st.dur,col);if(st.dur!=="w"){const up=L.s<bot(L.stf.c)+4,sx=up?x+sp*.58:x-sp*.58,ye=up?y-sp*3.4:y+sp*3.4;ctx.strokeStyle=col;ctx.lineWidth=sp*.13;ctx.beginPath();ctx.moveTo(sx,y);ctx.lineTo(sx,ye);ctx.stroke();if(FLAGS[st.dur])flag(ctx,sx,ye,up,FLAGS[st.dur],col)}}
      ctx.fillStyle=col;ctx.font=`bold ${sp*1.5}px system-ui`;ctx.fillText("CDEFGAB"[((L.s%7)+7)%7]+Math.floor(L.s/7),x+sp*1.6,y-sp*1.2)}}
  for(const s of st.strokes.concat(st.cur?[st.cur]:[]))if(s.pg===i){ctx.beginPath();s.p.forEach((q,j)=>j?ctx.lineTo(q[0],q[1]):ctx.moveTo(q[0],q[1]));if(s.p.length===1)ctx.lineTo(s.p[0][0]+.1,s.p[0][1]);ctx.stroke()}ctx.restore()}

/* ---------- where a point lands ---------- */
function locate(pi,x,y){const pg=PAGES[pi];if(!pg)return null;let best=null,bd=1e9;
  for(const sys of pg.systems)for(const stf of sys.staves){const c=stf.y+2*D.sp,d=Math.abs(y-c);if(d<bd){bd=d;best={sys,stf}}}
  if(!best||bd>D.sp*9)return null;const{sys,stf}=best;let m=sys.ms.find(mm=>x>=mm.a&&x<mm.b);if(!m)m=x<sys.ms[0].a?sys.ms[0]:sys.ms[sys.ms.length-1];
  const s=Math.round((stf.y+4*D.sp-y)/(D.sp/2))+bot(stf.c);return{sys,stf,m,s}}

/* put one note (or rest) where it was written */
function restsFor(from,len){const out=[];let on=from,left=len,g=0;while(left>1e-6&&g++<40){let d=null;for(const k of ORDER){const v=DUR[k];if(v<=left+1e-6&&Math.abs(on/v-Math.round(on/v))<1e-6){d=k;break}}if(!d)d="t";out.push({d,dot:0,r:true});on+=DUR[d];left-=DUR[d]}return out}
function place(pi,x,y,ev,chord){const L=locate(pi,x,y);if(!L)return false;const{stf,m}=L;const evs=evsOf(m.i,stf.k),ps=evPos(m,stf.k),sp=D.sp;
  if(!ev.r&&chord){const near=ps.find(p=>!p.e.r&&Math.abs(p.x-x)<sp*.8);if(near){if(!near.e.ks.some(q=>q.s===L.s))near.e.ks.push({s:L.s,a:accFor(L.s)});st.sel={m:m.i,k:stf.k,ix:near.ix};return true}}
  if(!ev.r)ev.ks=[{s:L.s,a:accFor(L.s)}];ev.dx=x;
  /* order = where it was written compared with where the other notes were written */
  const ix=ps.filter(p=>(p.e.dx!=null?p.e.dx:p.x)<x).length;evs.splice(ix,0,ev);st.sel={m:m.i,k:stf.k,ix};overflow(m.i,stf.k);return true}
/* removing a note */
function delEv(mi,k,ix){evsOf(mi,k).splice(ix,1)}
function accFor(){return st.acc!=null?st.acc:undefined}
/* notes that no longer fit move on to the next bar */
function overflow(mi,k){let guard=0;while(guard++<30){const evs=evsOf(mi,k);{const T=evs.reduce((a,e)=>a+evLen(e),0);if(T>measLen()+1e-6)while(evs.length>1&&evs[evs.length-1].r&&T-evLen(evs[evs.length-1])>=measLen()-1e-6)evs.pop()}const sum=evs.reduce((a,e)=>a+evLen(e),0);if(evs.length<2||sum<=measLen()+1e-6)break;
  if(mi+1>=D.measures.length)D.measures.push({t:[],b:[]});const e=evs.pop();evsOf(mi+1,k).unshift(e);if(st.sel&&st.sel.m===mi&&st.sel.k===k&&st.sel.ix===evs.length){st.sel={m:mi+1,k,ix:0}}mi++}}

/* ---------- handwriting → notes ---------- */
function feat(s){const p=s.p;let x0=1e9,y0=1e9,x1=-1e9,y1=-1e9,L=0,rev=0,ldx=0;
  for(let i=0;i<p.length;i++){const[x,y]=p[i];if(x<x0)x0=x;if(x>x1)x1=x;if(y<y0)y0=y;if(y>y1)y1=y;if(i){const dx=x-p[i-1][0],dy=y-p[i-1][1];L+=Math.hypot(dx,dy);if(Math.abs(dx)>.4){if(ldx&&Math.sign(dx)!==Math.sign(ldx))rev++;ldx=dx}}}
  const w=x1-x0,h=y1-y0;return{s,x0,y0,x1,y1,w,h,L,rev,cx:(x0+x1)/2,cy:(y0+y1)/2,diag:Math.hypot(w,h),a:p[0],b:p[p.length-1]}}
function coverage(f,list,inner){/* how much of the head's oval is inked */const n=12,sp=D.sp,cw=Math.max(f.w,sp*.5)/n,ch=Math.max(f.h,sp*.4)/n;let tot=0,hit=0;const r=Math.max(.9,sp*.13);
  for(let i=0;i<n;i++)for(let j=0;j<n;j++){const x=f.x0+(i+.5)*cw,y=f.y0+(j+.5)*ch;const ex=(i+.5)/n-.5,ey=(j+.5)/n-.5;if(ex*ex+ey*ey>.25*(inner||1))continue;tot++;
    let near=false;for(const s of list){const p=s.p;for(let k=0;k<p.length;k++){const a=p[k],b=p[Math.min(p.length-1,k+1)];const vx=b[0]-a[0],vy=b[1]-a[1],t=Math.max(0,Math.min(1,((x-a[0])*vx+(y-a[1])*vy)/((vx*vx+vy*vy)||1)));if(Math.hypot(a[0]+vx*t-x,a[1]+vy*t-y)<r){near=true;break}}if(near)break}if(near)hit++}
  return tot?hit/tot:0}
function recognise(pi){const list=st.strokes.filter(s=>s.pg===pi);st.strokes=st.strokes.filter(s=>s.pg!==pi);if(!list.length)return;const sp=D.sp;
  push();const F=list.map(feat),used=new Set();let added=0,removed=0;
  /* scratch-out over notes = delete them */
  for(const f of F){if(f.rev>=3&&f.w>sp*1.1&&f.L>f.w*2.5){const hits=HIT.filter(h=>h.pg===pi&&h.x>f.x0-sp*.6&&h.x<f.x1+sp*.6&&h.y1>f.y0-sp*.6&&h.y0<f.y1+sp*.6);
    if(hits.length){used.add(f);hits.sort((a,b)=>b.ix-a.ix);const seen=new Set();for(const h of hits){const key=h.m+h.k+h.ix;if(seen.has(key))continue;seen.add(key);delEv(h.m,h.k,h.ix);removed++}}}}
  /* split "head + stem" drawn in one go */
  const parts=[];for(const f of F){if(used.has(f))continue;if(f.h>sp*2.2&&f.w<f.h*.8){const p=f.s.p;
      for(const end of ["lo","hi"]){const yE=end==="lo"?f.y1:f.y0;const pts=p.filter(q=>Math.abs(q[1]-yE)<sp*1.25);if(!pts.length)continue;const xs=pts.map(q=>q[0]);const w=Math.max(...xs)-Math.min(...xs);
        if(w>sp*.75){const hf=feat({p:pts,pg:pi});hf.split=true;hf.src=f;parts.push(hf);f.stemOf=hf;break}}}}
  const heads=[],stems=[],beams=[],small=[],dots=[];
  for(const f of F){if(used.has(f))continue;
    const straight=f.L<f.diag*1.25&&f.rev<2;
    if(f.h>sp*1.6&&(f.w<f.h*.45||(straight&&f.w<f.h*.8))){stems.push(f);continue}
    if(f.w>sp*1.4&&f.h<f.w*.7&&f.L<f.diag*1.35&&f.rev<2){beams.push(f);continue}
    if(f.diag<sp*.55){dots.push(f);continue}
    if(Math.max(f.w,f.h)<=sp*3.2&&f.h>=f.w*.28&&!(straight&&f.diag>sp*1.1)){heads.push(f);continue}
    small.push(f)}
  /* an open stroke that starts or ends at a stem's end is a flag, not a note head */
  const ends=stems.flatMap(s=>[[s.cx,s.y0],[s.cx,s.y1]]).concat(parts.map(h=>{const f=h.src;return Math.abs(f.y1-h.cy)<Math.abs(f.y0-h.cy)?[f.cx,f.y0]:[f.cx,f.y1]}));
  for(let i=heads.length-1;i>=0;i--){const f=heads[i];const open=Math.hypot(f.a[0]-f.b[0],f.a[1]-f.b[1])>f.diag*.5&&f.rev<3;
    if(open&&ends.some(e=>Math.min(Math.hypot(f.a[0]-e[0],f.a[1]-e[1]),Math.hypot(f.b[0]-e[0],f.b[1]-e[1]))<sp*1.3)){small.push(f);heads.splice(i,1)}}
  for(const h of parts){heads.push(h);stems.push(Object.assign(h.src,{head:h}));h.stem=h.src}
  for(const h of heads){if(h.small)continue;const cov=h.split?coverage(h,[h.src.s]):coverage(h,list.filter(s=>{const g=feat(s);return g.x1>h.x0-1&&g.x0<h.x1+1&&g.y1>h.y0-1&&g.y0<h.y1+1&&g.diag<sp*2.6}));
    const per=Math.PI*(Math.max(h.w,sp*.4)+Math.max(h.h,sp*.3))/2;/* filled = the middle of the head is inked; a ring with an empty middle is hollow */
    const src=h.split?[h.src.s]:list.filter(s=>{const g=feat(s);return g.x1>h.x0-1&&g.x0<h.x1+1&&g.y1>h.y0-1&&g.y0<h.y1+1&&g.diag<sp*3.4});const mid=coverage(h,src,.3);
    h.filled=mid>.5||h.rev>=2||(!h.split&&h.L>per*1.9);if(!h.split)h.stem=null}
  /* tiny dots: a dot just right of a head = dotted note, otherwise a tapped note */
  for(const d of dots){const hh=heads.find(h=>d.cx>h.x1-sp*.1&&d.cx<h.x1+sp*1.8&&Math.abs(d.cy-h.cy)<sp*.9);if(hh){hh.dot=true;continue}
    /* a small blob with a stem next to it is a (filled) head, not a tap */
    const st0=stems.find(s=>Math.min(Math.abs(s.cx-d.x0),Math.abs(s.cx-d.x1))<sp*1.1&&(Math.abs(s.y1-d.cy)<sp*1.2||Math.abs(s.y0-d.cy)<sp*1.2));
    if(st0)heads.push({...d,filled:true,small:true});else heads.push({...d,tap:true})}
  /* stems belong to the nearest head at either end */
  for(const s of stems){if(s.head)continue;let best=null,bd=1e9;for(const h of heads){if(h.stem||h.tap)continue;const dx=Math.min(Math.abs(s.cx-h.x0),Math.abs(s.cx-h.x1),Math.abs(s.cx-h.cx)),dy=Math.min(Math.abs(s.y1-h.cy),Math.abs(s.y0-h.cy));if(dx<sp*1.2&&dy<sp*1.1&&dx+dy<bd){bd=dx+dy;best=h}}
    if(best){best.stem=s;s.head=best}}
  /* chords: other heads touching the same stem */
  for(const s of stems){if(!s.head)continue;for(const h of heads){if(h===s.head||h.stem||h.tap)continue;if(Math.abs(h.cx-s.head.cx)<sp*1.3&&h.cy>s.y0-sp*.8&&h.cy<s.y1+sp*.8){h.chordOf=s.head}}}
  /* a straight stroke without a head of its own may be a flag on another stem */
  for(const s0 of stems)if(!s0.head)small.push(s0);
  /* flags and beams on stem ends */
  const stemEnd=s=>{const h=s.head;return Math.abs(s.y0-h.cy)>Math.abs(s.y1-h.cy)?[s.cx,s.y0]:[s.cx,s.y1]};
  for(const f of small.concat(beams)){const own=stems.filter(s=>s.head).map(s=>({s,e:stemEnd(s)}));
    if(beams.includes(f)){const a=own.filter(o=>Math.hypot(o.e[0]-f.x0,o.e[1]-(f.a[0]<f.b[0]?f.a[1]:f.b[1]))<sp*1.6||Math.hypot(o.e[0]-f.x0,o.e[1]-f.cy)<sp*1.6),b=own.filter(o=>Math.abs(o.e[0]-f.x1)<sp*1.6&&Math.abs(o.e[1]-f.cy)<sp*2);
      const touched=own.filter(o=>o.e[0]>f.x0-sp*1.2&&o.e[0]<f.x1+sp*1.2&&Math.abs(o.e[1]-(f.y0+(f.h)*((o.e[0]-f.x0)/(f.w||1))))<sp*1.8);
      const tt=touched.length>=2?touched:a.concat(b);if(tt.length>=2){for(const o of tt)o.s.beams=(o.s.beams||0)+1;continue}}
    let best=null,bd=1e9;for(const o of own){const d=Math.hypot(f.a[0]-o.e[0],f.a[1]-o.e[1]);if(d<sp*1.6&&d<bd){bd=d;best=o}}if(best){best.s.flags=(best.s.flags||0)+1}}
  /* heads written one above the other (no stem needed) make a chord */
  const hs=heads.filter(h=>!h.tap&&!h.chordOf).sort((a,b)=>a.cx-b.cx);for(let i=0;i<hs.length;i++)for(let j=i+1;j<hs.length;j++){const a=hs[i],b=hs[j];if(b.chordOf||a.chordOf)continue;if(Math.abs(a.cx-b.cx)<sp*.9&&Math.abs(a.cy-b.cy)>sp*.4&&!(a.stem&&b.stem&&a.stem!==b.stem)){if(!a.stem&&b.stem){a.chordOf=b}else b.chordOf=a}}
  /* stems, flags and beams with no head in this batch belong to notes written just before */
  const now=Date.now();st.recent=(st.recent||[]).filter(r=>now-r.t<6000&&r.pg===pi);
  const recEv=r=>{const ev=r.ev;return evsOf(r.m,r.k).includes(ev)?ev:null};
  for(const s0 of stems){if(s0.head)continue;const r=st.recent.find(r=>!r.stem&&Math.min(Math.abs(s0.cx-(r.x-sp*HR)),Math.abs(s0.cx-(r.x+sp*HR)),Math.abs(s0.cx-r.x))<sp*1.3&&(Math.abs(s0.y1-r.y)<sp*1.3||Math.abs(s0.y0-r.y)<sp*1.3));
    const ev=r&&recEv(r);if(ev&&!ev.r){if(!st.undoMark){push();st.undoMark=1}r.stem=s0;ev.d=r.filled?"q":"h";s0.head={cx:r.x,cy:r.y,rec:r};added++;overflow(r.m,r.k)}}
  const lone=small.concat(beams).filter(f=>!f.head&&!stems.some(s0=>s0.head&&!s0.head.rec&&Math.min(Math.hypot(f.a[0]-s0.cx,f.a[1]-s0.y0),Math.hypot(f.a[0]-s0.cx,f.a[1]-s0.y1))<sp*1.6));
  for(const f of lone){const rs=st.recent.filter(r=>r.stem&&recEv(r));if(!rs.length)continue;const endOf=r=>{const t=r.stem;return Math.abs(t.y0-r.y)>Math.abs(t.y1-r.y)?[t.cx,t.y0]:[t.cx,t.y1]};
    const touch=rs.filter(r=>{const e2=endOf(r);return e2[0]>f.x0-sp*1.4&&e2[0]<f.x1+sp*1.4&&e2[1]>f.y0-sp*1.6&&e2[1]<f.y1+sp*1.6});
    if(!touch.length)continue;if(!st.undoMark){push();st.undoMark=1}
    for(const r of (beams.includes(f)&&touch.length>=2?touch:[touch[0]])){const ev=recEv(r);if(!ev||ev.r)continue;const i=Math.min(5,ORDER.indexOf(ev.d)+1);ev.d=ORDER[Math.max(2,i)];added++;overflow(r.m,r.k)}}
  st.undoMark=0;
  /* make the notes */
  const sel=st.dur;const made=[];
  for(const h of heads){if(h.chordOf)continue;let d;
    if(h.tap)d=sel;else if(!h.stem)d=h.filled?(sel==="w"||sel==="h"?"q":sel):"w";
    else if(!h.filled)d="h";else{const n=Math.min(3,(h.stem.flags||0)+(h.stem.beams||0));d=n?["q","e","s","t"][n]:"q"}
    made.push({h,d})}
  made.sort((a,b)=>a.h.cx-b.h.cx);
  for(const{h,d}of made){const ev={d,dot:h.dot||(h.tap&&st.dot)?1:0};
    /* a pencil tap on a note that is already there plays it instead of adding one */
    if(h.tap){const hh=HIT.find(t=>t.pg===pi&&Math.abs(t.x-h.cx)<sp*.8&&h.cy>t.y0-sp*.7&&h.cy<t.y1+sp*.7);if(hh){sound(evsOf(hh.m,hh.k)[hh.ix]);continue}}
    if(place(pi,h.cx,h.cy,ev,false)){added++;sound(ev);if(!h.tap)st.recent.push({pg:pi,x:h.cx,y:h.cy,filled:!!h.filled,stem:h.stem||null,ev,m:st.sel.m,k:st.sel.k,t:Date.now()})}
    for(const c of heads.filter(x=>x.chordOf===h)){const L=locate(pi,c.cx,c.cy);if(L&&st.sel){const e=evsOf(st.sel.m,st.sel.k)[st.sel.ix];if(e&&!e.r&&!e.ks.some(q=>q.s===L.s))e.ks.push({s:L.s})}}}
  st.sel=null;
  if(!added&&!removed){st.undo.pop();if(made.every(x=>x.h.tap)){render();return}toast("알아보지 못했어요 · 음표 머리를 오선 위에 또렷하게 그려 주세요")}
  else if(removed&&!added)toast(`음표 ${removed}개를 지웠어요`);
  render()}
function schedule(){clearTimeout(st.timer);st.timer=setTimeout(()=>{st.timer=null;if(st.cur)return;const pgs=[...new Set(st.strokes.map(s=>s.pg))];pgs.forEach(recognise)},1000)}

/* ---------- pointer input ---------- */
function bindPage(el){
  const pt=e=>{const r=el.getBoundingClientRect();return[(e.clientX-r.left)/r.width*PW,(e.clientY-r.top)/r.height*PH]};
  el.addEventListener("touchstart",e=>{if([...e.touches].some(t=>t.touchType==="stylus")||st.cur||st.erasing||(e.touches.length===1&&(st.mode==="note"||st.mode==="er")))e.preventDefault()},{passive:false});
  el.addEventListener("touchmove",e=>{if(st.cur||st.erasing||st.ghost)e.preventDefault()},{passive:false});
  el.addEventListener("pointerdown",e=>{const pi=+el.dataset.i,pen=e.pointerType==="pen"||e.pointerType==="mouse",finger=e.pointerType==="touch";
    if(st.strokes.length&&st.strokes[0].pg!==pi)recognise(st.strokes[0].pg);
    /* 지우개: pencil or finger wipes notes it passes over */
    if(st.mode==="er"&&(pen||finger)){e.preventDefault();try{el.setPointerCapture(e.pointerId)}catch(x){}st.erasing={id:e.pointerId,pg:pi,pushed:false};eraseAt(pi,pt(e));return}
    /* 음표 찍기: a touch puts the chosen note (or rest) right there */
    if(st.mode==="note"&&(pen||finger)){el._tap={x:e.clientX,y:e.clientY,t:Date.now(),id:e.pointerId,put:true};return}
    const write=st.mode==="pen"&&pen;
    if(!write){el._tap={x:e.clientX,y:e.clientY,t:Date.now(),id:e.pointerId};return}
    e.preventDefault();try{el.setPointerCapture(e.pointerId)}catch(x){}clearTimeout(st.timer);
    if(st.rest){putAt(pi,pt(e));return}
    st.cur={pg:pi,id:e.pointerId,p:[pt(e)]};drawInk(pi)});
  el.addEventListener("pointermove",e=>{if(st.ghost&&e.pointerId===st.ghost.id){e.preventDefault();const[x,y]=pt(e);st.ghost.x=x;st.ghost.y=y-st.ghost.fy;drawInk(st.ghost.pg);return}
    if(st.erasing&&e.pointerId===st.erasing.id){e.preventDefault();eraseAt(st.erasing.pg,pt(e));return}
    if(!st.cur||e.pointerId!==st.cur.id)return;e.preventDefault();const evs=e.getCoalescedEvents?e.getCoalescedEvents():[e];for(const q of evs)st.cur.p.push(pt(q));drawInk(st.cur.pg)});
  const up=e=>{if(st.ghost&&e.pointerId===st.ghost.id){const g=st.ghost;st.ghost=null;putAt(g.pg,[g.x,g.y]);drawInk(g.pg);return}
    if(st.erasing&&e.pointerId===st.erasing.id){st.erasing=null;return}
    if(el._tap&&e.pointerId===el._tap.id){const t=el._tap;el._tap=null;if(Math.hypot(e.clientX-t.x,e.clientY-t.y)<10&&Date.now()-t.t<600){if(t.put)putAt(+el.dataset.i,pt(e));else tapPlay(+el.dataset.i,pt(e))}return}
    if(!st.cur||e.pointerId!==st.cur.id)return;const c=st.cur;st.cur=null;
    if(c.pg===0&&Math.max(...c.p.map(q=>q[1]))<TY+8&&Math.min(...c.p.map(q=>q[1]))>8){push();(D.tink=D.tink||[]).push(c.p.map(q=>[+q[0].toFixed(1),+q[1].toFixed(1)]));render();return}
    st.strokes.push(c);schedule()};
  el.addEventListener("pointerup",up);el.addEventListener("pointercancel",e=>{if(st.ghost){st.ghost=null;drawInk(+el.dataset.i)}if(st.cur&&e.pointerId===st.cur.id){st.cur=null;drawInk(+el.dataset.i)}st.erasing=null;el._tap=null})}
function putAt(pi,[x,y]){const sp=D.sp,hh=HIT.find(t=>t.pg===pi&&Math.abs(t.x-x)<sp*.7&&y>t.y0-sp*.5&&y<t.y1+sp*.5);if(hh&&!st.rest){sound(evsOf(hh.m,hh.k)[hh.ix]);return}push();{const ev=st.rest?{d:st.dur,dot:st.dot?1:0,r:true}:{d:st.dur,dot:st.dot?1:0};if(place(pi,x,y,ev,true)){sound(ev);st.sel=null;render();changed()}else st.undo.pop()}}
function eraseAt(pi,[x,y]){if(pi==null)return;const sp=D.sp;{const n=st.strokes.length;st.strokes=st.strokes.filter(s=>!(s.pg===pi&&s.p.some(q=>Math.hypot(q[0]-x,q[1]-y)<sp*1.2)));if(st.strokes.length!==n)drawInk(pi)}if(pi===0&&y<TY+10&&(D.tink||[]).length){const i=D.tink.findIndex(t=>t.some(q=>Math.hypot(q[0]-x,q[1]-y)<sp*1.2));if(i>=0){if(!st.erasing||!st.erasing.pushed){push();if(st.erasing)st.erasing.pushed=true}D.tink.splice(i,1);render()}return}const h=HIT.filter(h=>h.pg===pi&&Math.abs(h.x-x)<sp*1.1&&y>h.y0-sp*1.1&&y<h.y1+sp*1.1).sort((a,b)=>Math.abs(a.x-x)-Math.abs(b.x-x))[0];if(!h)return;
  if(!st.erasing||!st.erasing.pushed){push();if(st.erasing)st.erasing.pushed=true}delEv(h.m,h.k,h.ix);st.sel=null;render();changed()}
function tapPlay(pi,[x,y]){const sp=D.sp,h=HIT.filter(h=>h.pg===pi&&Math.abs(h.x-x)<sp*1.1&&y>h.y0-sp*1.3&&y<h.y1+sp*1.3).sort((a,b)=>Math.abs(a.x-x)-Math.abs(b.x-x))[0];if(h)sound(evsOf(h.m,h.k)[h.ix])}
function tapSelect(pi,[x,y]){const sp=D.sp;const h=HIT.filter(h=>h.pg===pi&&Math.abs(h.x-x)<sp*1.1&&y>h.y0-sp*1.3&&y<h.y1+sp*1.3).sort((a,b)=>Math.abs(a.x-x)-Math.abs(b.x-x))[0];
  if(h)st.sel={m:h.m,k:h.k,ix:h.ix};else{const L=locate(pi,x,y);st.sel=L?{m:L.m.i,k:L.stf.k,ix:null}:null}
  if(st.sel&&st.sel.ix!=null){const e=selEv();if(e){st.dur=e.d;st.dot=!!e.dot;syncUI()}}render()}
const selEv=()=>st.sel&&st.sel.ix!=null?(evsOf(st.sel.m,st.sel.k)[st.sel.ix]||null):null;

/* ---------- editing commands ---------- */
function setDur(d){st.dur=d;const e=selEv();if(e){push();e.d=d;overflow(st.sel.m,st.sel.k);render()}syncUI()}
function togDot(){st.dot=!st.dot;const e=selEv();if(e){push();e.dot=st.dot?1:0;overflow(st.sel.m,st.sel.k);render()}syncUI()}
function togRest(){const e=selEv();if(e){push();if(e.r){e.r=false;e.ks=[{s:34}]}else{e.r=true;delete e.ks}render();syncUI();return}st.rest=!st.rest;syncUI();toast(st.rest?"쉼표: 넣을 자리를 펜으로 톡 찍으세요":"쉼표 끔")}
function nextAcc(a){st.acc=st.acc===a?null:a;syncUI();toast(st.acc==null?"임시표 없이 찍어요":`다음 음표에 ${a===1?"♯":a===-1?"♭":"♮"}를 붙여요`)}
function acc(a){const e=selEv();if(!e||e.r){toast("음표를 먼저 고르세요");return}push();for(const q of e.ks)q.a=q.a===a?undefined:a;render()}
function move(dy){const e=selEv();if(!e||e.r)return;push();for(const q of e.ks)q.s+=dy;render()}
function del(){const e=selEv();if(e){push();delEv(st.sel.m,st.sel.k,st.sel.ix);const n=evsOf(st.sel.m,st.sel.k).length;st.sel.ix=n?Math.min(st.sel.ix,n-1):null;render();return}
  if(st.sel&&st.sel.ix==null){delMeasure()}}
function nav(d){if(!st.sel)return;let{m,k,ix}=st.sel;const evs=evsOf(m,k);if(ix==null)ix=d>0?-1:evs.length;ix+=d;
  while(ix<0||ix>=evsOf(m,k).length){if(ix<0){if(m===0){ix=0;break}m--;ix=evsOf(m,k).length-1}else{if(m>=D.measures.length-1){ix=evsOf(m,k).length-1;break}m++;ix=0}if(evsOf(m,k).length)break}
  st.sel={m,k,ix:evsOf(m,k).length?Math.max(0,Math.min(ix,evsOf(m,k).length-1)):null};render()}
function addMeasure(){push();const at=st.sel?st.sel.m+1:D.measures.length;D.measures.splice(at,0,{t:[],b:[]});st.sel={m:at,k:"t",ix:null};render();toast(`${at+1}번째 마디를 넣었어요`)}
function delMeasure(){if(D.measures.length<=1){toast("마디가 하나뿐이에요");return}push();const at=st.sel?st.sel.m:D.measures.length-1;D.measures.splice(at,1);st.sel=null;render();toast(`${at+1}번째 마디를 지웠어요`)}
function letter(L){const idx="CDEFGAB".indexOf(L);const e=selEv();if(!e||e.r||idx<0)return;push();const s0=e.ks[0].s;let best=s0,bd=99;for(let o=-1;o<=1;o++){const s=(Math.floor(s0/7)+o)*7+idx,d=Math.abs(s-s0);if(d<bd){bd=d;best=s}}e.ks=[{s:best}];render()}

/* ---------- export ---------- */
async function exportPNG(kk){const prev=st.sel;st.sel=null;PAGES=layout();const out=[];for(let i=0;i<PAGES.length;i++){const c=document.createElement("canvas"),k=kk||3;c.width=Math.round(PW*k);c.height=Math.round(PH*k);
    HIT=[];drawPage(c.getContext("2d"),i,k,true);out.push(await new Promise(r=>c.toBlob(r,"image/png")))}st.sel=prev;return out}

/* ---------- UI ---------- */
let toastT=null;function toast(t){const el=W&&W.querySelector(".se-toast");if(!el)return;el.textContent=t;el.hidden=false;clearTimeout(toastT);toastT=setTimeout(()=>el.hidden=true,2200)}
function syncInfo(){if(!W)return;const e=selEv();W.querySelector(".se-info").textContent=e?`${st.sel.m+1}마디 · ${e.r?"쉼표":"음표"} ${DNAME[e.d]}${e.dot?" (점)":""}`:st.sel?`${st.sel.m+1}마디 선택 · 마디 추가는 이 뒤에 들어가요`:`마디 ${D.measures.length}개`}
function syncUI(){if(!W)return;W.querySelectorAll("[data-d]").forEach(b=>b.classList.toggle("on",b.dataset.d===st.dur));
  W.querySelector("[data-a=dot]").classList.toggle("on",st.dot);W.querySelector("[data-a=rest]").classList.toggle("on",st.rest);
  W.querySelectorAll("[data-clef]").forEach(b=>b.classList.toggle("on",b.dataset.clef===D.clef));
  W.querySelectorAll("[data-mode]").forEach(b=>b.classList.toggle("on",b.dataset.mode===st.mode));W.querySelectorAll(".se-nonly").forEach(g=>g.hidden=st.mode!=="note");[["sh",1],["fl",-1],["na",0]].forEach(([k,v])=>{const b=W.querySelector(`[data-a=${k}]`);if(b)b.classList.toggle("on",st.acc===v)});
  W.querySelector(".se-time").value=D.ts||D.time.join("/");W.querySelector(".se-key").value=String(D.key);
  W.querySelector(".se-mpl").textContent=D.mpl;W.querySelector(".se-gap").textContent=D.gap;W.querySelector(".se-spn").textContent=D.sp;W.querySelector(".se-zm").textContent=Math.round(st.zoom*100)+"%";syncInfo()}
const CSS=`
.se-wrap{position:fixed;inset:0;z-index:24;box-shadow:0 0 0 1px var(--line,#2C2C31);background:var(--bg,#0B0B0C);color:var(--ink,#eee);display:flex;flex-direction:column;font-family:Pretendard,system-ui,sans-serif;-webkit-user-select:none;user-select:none}
.se-bar{display:flex;flex-wrap:wrap;align-items:center;gap:6px;padding:7px 10px;background:var(--pane,#151517);border-bottom:1px solid var(--line,#2C2C31)}
.se-tools{padding-top:6px;background:var(--bg,#0B0B0C)}.se-l{align-self:center;font-size:11px;opacity:.7;padding-right:4px;white-space:nowrap}.se-wrap .grp{flex:none}.se-wrap [hidden]{display:none!important}
.se-wrap button{height:38px;min-width:38px;padding:0 10px;border-radius:10px;border:1px solid var(--line,#2C2C31);background:var(--chip,#232327);color:inherit;font:700 13px Pretendard,system-ui,sans-serif;display:inline-flex;align-items:center;justify-content:center;gap:4px;touch-action:manipulation}
.se-wrap button.on{background:var(--ac,#F6E08C);color:var(--acInk,#1B1A14);border-color:var(--ac,#F6E08C)}
.se-wrap button.pri{background:var(--ac,#F6E08C);color:var(--acInk,#1B1A14);border-color:transparent;padding:0 14px}
.se-wrap .grp{display:inline-flex;gap:3px;padding:3px;border-radius:12px;background:rgba(255,255,255,.04)}
.se-wrap .grp button{height:34px;min-width:34px}.se-wrap button.big{height:46px!important;min-width:54px!important}.se-zm{min-width:44px}
.se-wrap .nt{font-family:SEMusic,serif;font-size:26px;line-height:1;padding:0 6px;height:44px!important;min-width:42px!important}
.se-wrap .nt small{font:700 9.5px Pretendard,system-ui;opacity:.7}
.se-wrap select,.se-wrap input{height:38px;border-radius:10px;border:1px solid var(--line,#2C2C31);background:var(--chip,#232327);color:inherit;font:600 13px Pretendard,system-ui;padding:0 8px}
.se-title{width:170px}
.se-sp{flex:1}
.se-num{min-width:22px;text-align:center;font-weight:800}
.se-pages{flex:1;overflow:auto;-webkit-overflow-scrolling:touch;padding:14px 12px 120px;background:#3a3b40;overscroll-behavior:contain}.se-pages>.se-pg{margin:0 auto 16px}
.se-pg{position:relative;flex:none;box-shadow:0 6px 24px rgba(0,0,0,.45);touch-action:pan-x pan-y}
.se-pg canvas{position:absolute;inset:0;width:100%;height:100%}
.se-info{font-size:12px;color:var(--mute,#9C9CA3);padding:0 4px;white-space:nowrap}
.se-toast{position:fixed;left:50%;bottom:28px;transform:translateX(-50%);background:rgba(20,20,22,.94);color:#fff;padding:10px 16px;border-radius:12px;font-size:13.5px;font-weight:700;z-index:90;max-width:90vw}
.se-toast[hidden]{display:none}
.se-help{font-size:11.5px;color:var(--mute,#9C9CA3);padding:0 12px 6px;background:var(--pane,#151517);line-height:1.5}
@media (max-width:820px){.se-title{width:120px}.se-wrap button{height:34px;font-size:12px;padding:0 8px}.se-wrap .nt{height:40px!important;min-width:34px!important;font-size:21px}}
`;
function build(){const w=document.createElement("div");w.className="se-wrap";w.innerHTML=`<style>${CSS}</style>
 <div class="se-bar">
  <span class="grp"><button data-clef="treble">높은음자리표</button><button data-clef="bass">낮은음자리표</button><button data-clef="piano">피아노</button></span>
  <select class="se-time" title="박자표">${TIMES.map(t=>`<option value="${t[0]}">${t[1]}</option>`).join("")}</select>
  <select class="se-key" title="조표">${KEYS.map(([v,n])=>`<option value="${v}">${n}${v?` (${v>0?"♯"+v:"♭"+(-v)})`:""}</option>`).join("")}</select>
  <span class="grp"><button data-a="madd">마디 추가</button><button data-a="mdel">마디 삭제</button></span>
  <span class="grp" title="한 줄 마디 수"><button data-a="mpl-">−</button><span class="se-num se-mpl">4</span><button data-a="mpl+">+</button><small class="se-l">마디/줄</small></span>
  <span class="grp" title="줄 간격"><button data-a="gap-">−</button><span class="se-num se-gap">8</span><button data-a="gap+">+</button><small class="se-l">줄 간격</small></span>
  <span class="grp" title="오선 크기"><button data-a="sp-">−</button><span class="se-num se-spn">8</span><button data-a="sp+">+</button><small class="se-l">오선 크기</small></span>
  <span class="se-sp"></span>
  <button data-a="folder" title="악보를 페이지로 넣고 보관함 폴더에 저장">폴더에 저장</button>
  <button data-a="done" class="pri" title="닫기 — 악보는 자동으로 페이지에 남아요">닫기</button>
 </div>
 <div class="se-bar se-tools">
  <span class="grp"><button data-mode="pen" title="펜슬로 그리면 음표로 바뀌어요">✏️ 펜</button><button data-mode="note" title="고른 음표를 톡 찍어 넣어요">🎵 음표 찍기</button><button data-mode="er" title="문지르면 음표가 지워져요">🧽 지우개</button></span>
  <span class="grp se-nonly">${ORDER.map(d=>`<button class="nt" data-d="${d}" title="${DNAME[d]}">${DGLYPH[d]}</button>`).join("")}</span>
  <span class="grp se-nonly"><button data-a="dot" title="점음표">점</button><button data-a="rest" title="쉼표">쉼표</button></span>
  <span class="grp se-nonly"><button data-a="sh" title="다음 음표에 올림표">♯</button><button data-a="fl" title="다음 음표에 내림표">♭</button><button data-a="na" title="다음 음표에 제자리표">♮</button></span>
  <span class="grp"><button data-a="undo" class="big" title="되돌리기 (⌘Z)"><svg viewBox="0 0 24 24" width="26" height="26" fill="none" stroke="currentColor" stroke-width="2.6" stroke-linecap="round" stroke-linejoin="round"><path d="M9 14 4 9l5-5"/><path d="M4 9h10.5a5.5 5.5 0 0 1 0 11H11"/></svg></button><button data-a="redo" class="big" title="다시"><svg viewBox="0 0 24 24" width="26" height="26" fill="none" stroke="currentColor" stroke-width="2.6" stroke-linecap="round" stroke-linejoin="round"><path d="m15 14 5-5-5-5"/><path d="M20 9H9.5a5.5 5.5 0 0 0 0 11H13"/></svg></button></span>
  <span class="grp" title="확대·축소 (두 손가락으로도 돼요)"><button data-a="zo">−</button><span class="se-num se-zm">100%</span><button data-a="zi">+</button></span>
  <span class="se-info"></span>
 </div>
 <div class="se-pages"></div><div class="se-toast" hidden></div>`;
  w.addEventListener("click",e=>{const b=e.target.closest("button");if(!b)return;const a=b.dataset.a;
    if(b.dataset.d){setDur(b.dataset.d);return}
    if(b.dataset.clef){push();D.clef=b.dataset.clef;st.sel=null;syncUI();render();return}
    if(b.dataset.mode){st.mode=b.dataset.mode;st.rest=false;syncUI();toast({pen:"펜: 오선 위에 음표를 그리세요 · 맨 위 가로선 위에는 제목을 쓰세요",note:"음표 찍기: 음표를 고르고 넣을 자리를 톡",er:"지우개: 지울 음표를 문지르세요"}[st.mode]);return}
    const z=(k,lo,hi,d)=>()=>{const v=D[k]+d;if(v<lo||v>hi)return;push();D[k]=v;syncUI();render()};
    ({done:()=>close(true),folder:()=>close(true,"folder"),undo,redo,dot:togDot,rest:togRest,sh:()=>nextAcc(1),fl:()=>nextAcc(-1),na:()=>nextAcc(0),up:()=>move(1),dn:()=>move(-1),del,madd:addMeasure,mdel:delMeasure,
      "mpl-":z("mpl",1,8,-1),"mpl+":z("mpl",1,8,1),"gap-":z("gap",4,20,-1),"gap+":z("gap",4,20,1),"sp-":z("sp",5,12,-1),"sp+":z("sp",5,12,1),zi:()=>zoomTo(st.zoom*1.25),zo:()=>zoomTo(st.zoom/1.25)}[a]||(()=>{}))()});
  w.querySelector(".se-time").onchange=e=>{push();const t=TIMES.find(x=>x[0]===e.target.value);D.ts=t[0];D.time=t[2].slice();render()};
  w.querySelector(".se-key").onchange=e=>{push();D.key=+e.target.value;render()};
  return w}
function onKey(e){if(!W)return;const t=e.target;if(t&&(t.tagName==="INPUT"||t.tagName==="SELECT"||t.isContentEditable)){if(e.key==="Enter"&&t.blur)t.blur();e.stopImmediatePropagation();return}
  const k=e.key;let used=true;
  if(NUMKEY[k])setDur(NUMKEY[k]);else if(k==="."||k===">")togDot();else if(k==="0"||k==="r"||k==="R")togRest();
  else if(k==="+"||k==="=")acc(1);else if(k==="-"||k==="_")acc(-1);else if(k==="n"||k==="N")acc(0);
  else if(k==="ArrowUp")move(e.shiftKey?7:1);else if(k==="ArrowDown")move(e.shiftKey?-7:-1);else if(k==="ArrowLeft")nav(-1);else if(k==="ArrowRight")nav(1);
  else if(k==="Delete"||k==="Backspace")del();else if((e.metaKey||e.ctrlKey)&&(k==="z"||k==="Z"))(e.shiftKey?redo:undo)();
  else if(/^[a-gA-G]$/.test(k)&&!e.metaKey&&!e.ctrlKey)letter(k.toUpperCase());else if(k==="Escape"){st.sel=null;render()}else used=false;
  /* the score window owns the keyboard: page-turner keys must not flip pages behind it */
  if(used)e.preventDefault();e.stopImmediatePropagation()}
async function close(ok,how){if(!W)return;clearTimeout(st.timer);const pgs=[...new Set(st.strokes.map(s=>s.pg))];pgs.forEach(recognise);
  const has=D.measures.some(m=>(m.t||[]).length||(m.b||[]).length);
  if(has&&(st.undo.length||how||!OPT.data||OPT.fresh)){const blobs=await exportPNG();try{await OPT.onDone(blobs,JSON.parse(JSON.stringify(D)),how)}catch(e){console.error(e);toast("페이지로 넣지 못했어요");return}}
  else if(how==="folder"){toast("아직 음표가 없어요");return}
  clearTimeout(drT);removeEventListener("keydown",onKey,true);removeEventListener("resize",onRs);W.remove();W=null;try{OPT.onClose&&OPT.onClose(has)}catch(e){}}
function zoomTo(z,cx,cy){z=Math.max(.6,Math.min(3,z));if(Math.abs(z-st.zoom)<.01){syncUI();return}const box=W.querySelector(".se-pages"),r=box.getBoundingClientRect();
  if(cx==null){cx=r.left+r.width/2;cy=r.top+r.height/2}const fx=(box.scrollLeft+cx-r.left),fy=(box.scrollTop+cy-r.top),k=z/st.zoom;st.zoom=z;render();syncUI();
  box.scrollLeft=fx*k-(cx-r.left);box.scrollTop=fy*k-(cy-r.top)}
/* two fingers: pinch to zoom, move to scroll (any mode) */
function bindPinch(box){let pz=null;const d=t=>Math.hypot(t[0].clientX-t[1].clientX,t[0].clientY-t[1].clientY),mid=t=>[(t[0].clientX+t[1].clientX)/2,(t[0].clientY+t[1].clientY)/2];
  box.addEventListener("touchstart",e=>{if(e.touches.length===2){e.preventDefault();st.cur=null;st.erasing=null;st.ghost=null;const[mx,my]=mid(e.touches);pz={d:d(e.touches)||1,mx,my,sl:box.scrollLeft,stp:box.scrollTop,k:1};box.querySelectorAll(".se-pg").forEach(p=>p.style.transformOrigin="0 0")}},{passive:false,capture:true});
  box.addEventListener("touchmove",e=>{if(!pz||e.touches.length<2)return;e.preventDefault();const[mx,my]=mid(e.touches);pz.k=Math.max(.6/st.zoom,Math.min(3/st.zoom,d(e.touches)/pz.d));
    box.scrollLeft=pz.sl-(mx-pz.mx);box.scrollTop=pz.stp-(my-pz.my);const r=box.getBoundingClientRect();box.querySelectorAll(".se-pg").forEach(p=>{const pr=p.getBoundingClientRect();const ox=mx-pr.left,oy=my-pr.top;p.style.transformOrigin=`${ox}px ${oy}px`;p.style.transform=`scale(${pz.k})`});pz.lx=mx;pz.ly=my},{passive:false,capture:true});
  const end=e=>{if(!pz||(e.touches&&e.touches.length>=2))return;const q=pz;pz=null;box.querySelectorAll(".se-pg").forEach(p=>{p.style.transform="";p.style.transformOrigin=""});if(Math.abs(q.k-1)>.03)zoomTo(st.zoom*q.k,q.lx??q.mx,q.ly??q.my)};
  box.addEventListener("touchend",end,true);box.addEventListener("touchcancel",end,true)}
SE.isOpen=()=>!!W;SE.close=close;
let rsT=null;const onRs=()=>{clearTimeout(rsT);rsT=setTimeout(()=>{place2();render()},150)};
function place2(){if(!W||!OPT.frame)return;const r=OPT.frame();Object.assign(W.style,{left:r.left+"px",top:r.top+"px",width:r.width+"px",height:r.height+"px",right:"auto",bottom:"auto"})}
SE.open=async function(opt){OPT=opt||{};D=opt.data?JSON.parse(JSON.stringify(opt.data)):blank("treble");fixD();st.sel=null;st.undo=[];st.redo=[];st.strokes=[];st.cur=null;st.rest=false;
  if(!fontOK){try{const f=new FontFace("SEMusic",`url(${new URL((opt.base||"kc/")+"NotoMusic.woff2",location.href).href})`);await f.load();document.fonts.add(f);fontOK=true}catch(e){console.warn("music font",e)}}
  W=build();document.body.appendChild(W);place2();bindPinch(W.querySelector(".se-pages"));addEventListener("keydown",onKey,true);addEventListener("resize",onRs);syncUI();requestAnimationFrame(render);
  toast(opt.data?"이어서 고쳐요 · 닫으면 자동으로 페이지에 남아요":"펜슬로 오선 위에 음표를 그려 보세요 · 따로 저장하지 않아도 남아요")};
SE._t={midiOf:q=>midiOf(q),sound:e=>sound(e),get D(){return D},set D(v){D=v},st,recognise,render,layout,get HIT(){return HIT},get PAGES(){return PAGES},place,exportPNG};
})();
