/* JUST PDF — 악보 (handwritten notes → clean engraved score), all on the device.
   SE.open({data, base, onDone(blobs, data)}) opens the editor. */
(function(){
"use strict";
const SE={};window.SE=SE;
const PW=595.28,PH=841.89,TY=72;let CLEFP=null;const CLEF_D="M376 415l25 -145c3 -18 3 -18 29 -18c147 0 241 -113 241 -241c0 -113 -67 -198 -168 -238c-14 -6 -15 -5 -13 -17c11 -62 29 -157 29 -214c0 -170 -130 -200 -197 -200c-151 0 -190 98 -190 163c0 62 40 115 107 115c61 0 96 -47 96 -102c0 -58 -36 -85 -67 -94 c-23 -7 -32 -10 -32 -17c0 -13 26 -29 80 -29c59 0 159 18 159 166c0 47 -15 134 -27 201c-2 12 -4 11 -15 9c-20 -4 -46 -6 -69 -6c-245 0 -364 165 -364 339c0 202 153 345 297 464c12 10 11 12 9 24c-7 41 -14 106 -14 164c0 104 24 229 98 311c20 22 51 48 65 48 c11 0 37 -28 52 -50c41 -60 65 -146 65 -233c0 -153 -82 -280 -190 -381c-6 -6 -8 -7 -6 -19zM470 943c-61 0 -133 -96 -133 -252c0 -32 2 -66 6 -92c2 -13 6 -14 13 -8c79 69 174 159 174 270c0 55 -27 82 -60 82zM361 262l-21 128c-2 11 -4 12 -14 4 c-47 -38 -93 -75 -153 -142c-83 -94 -93 -173 -93 -232c0 -139 113 -236 288 -236c20 0 40 2 56 5c15 3 16 3 14 14l-50 298c-2 11 -4 12 -20 8c-61 -17 -100 -60 -100 -117c0 -46 30 -89 72 -107c7 -3 15 -6 15 -13c0 -6 -4 -11 -12 -11c-7 0 -19 3 -27 6 c-68 23 -115 87 -115 177c0 85 57 164 145 194c18 6 18 5 15 24zM430 103l49 -285c2 -12 4 -12 16 -6c56 28 94 79 94 142c0 88 -67 156 -148 163c-12 1 -13 -2 -11 -14z";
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
const st={dynT:"mf",artT:"acc",hpT:"cresc",zoom:1,dur:"q",dot:false,rest:false,mode:"pen",sel:null,undo:[],redo:[],strokes:[],cur:null,timer:null,pg:-1,finger:false};

/* ---------- data ---------- */
function blank(clef){return{v:1,id:"sc"+Date.now().toString(36),title:"",clef:clef||"treble",time:[4,4],key:0,mpl:4,mpl4:1,gap:8,sp:8,ts:"C",measures:Array.from({length:8},()=>({t:[],b:[]}))}}
function fixD(){if(!D.mpl4){if(!D.mpl||D.mpl===3)D.mpl=4;D.mpl4=1}if(!D.ts)D.ts=D.time&&D.time[0]===4&&D.time[1]===4?"C":D.time.join("/")}
function staves(){return D.clef==="piano"?[{k:"t",c:"G"},{k:"b",c:"F"}]:[{k:"t",c:D.clef==="bass"?"F":"G"}]}
const bot=c=>c==="G"?30:18;
const measLen=()=>D.time[0]*4/D.time[1];
const evLen=e=>DUR[e.d]*(e.dot?1.5:1);
const mFull=i=>{const m=D.measures[i];if(!m)return false;return staves().every(t=>(m[t.k]||[]).reduce((a,e)=>a+evLen(e),0)>=measLen()-1e-6)};
function activeM(){const n=D.measures.length;let a=st.lastM;if(a==null||a>=n){a=0;while(a<n-1&&mFull(a))a++;return a}return mFull(a)&&a<n-1?a+1:a}
const beatLen=()=>D.time[1]===8&&D.time[0]%3===0?1.5:D.time[1]===2?2:1;
const evsOf=(mi,k)=>{const m=D.measures[mi];if(!m[k])m[k]=[];return m[k]};
let drT=null,lvT=null,lvBusy=false;function changed(){clearTimeout(drT);drT=setTimeout(()=>{try{OPT.onDraft&&OPT.onDraft(JSON.parse(JSON.stringify(D)))}catch(e){}},400);
  clearTimeout(lvT);lvT=setTimeout(live,1600)}
async function live(force){if(!W||!OPT.onLive||lvBusy)return;if(!force&&(st.cur||st.strokes.length||Date.now()-(st.lastIn||0)<4000)){lvT=setTimeout(live,1500);return}const has=force||D.measures.some(m=>(m.t||[]).length||(m.b||[]).length)||(D.tink||[]).length;if(!has)return;
  lvBusy=true;try{const blobs=await exportPNG(1.6);await OPT.onLive(blobs,JSON.parse(JSON.stringify(D)))}catch(e){console.warn(e)}lvBusy=false;if(W)render(true)}
let POS=new Map();const nid=()=>"n"+Math.random().toString(36).slice(2,9);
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
     /* every bar on a line has the same width and stays put while you write */
     const ws=need.map(()=>(R-xh)/mpl),sc=1;let x=xh;
     for(let m=0;m<cnt;m++){const w=ws[m]*sc;sys.ms.push({i:i+m,a:x,b:x+w});x+=w}}
    page.systems.push(sys);y+=sysH+gap;
  }
  return pages;
}
/* the shared onset grid of a bar (both staves of a piano score line up) and how much room each onset needs */
const space=d=>D.sp*(1.25+1.05*Math.sqrt(d));
function mGrid(mi){const sp=D.sp,m=D.measures[mi],keys=staves().map(s=>s.k),starts=new Map();let end=measLen();
  for(const k of keys){let on=0;for(const e of (m[k]||[])){const l=evLen(e);const key=+on.toFixed(4);starts.set(key,Math.min(starts.get(key)??9,l)+0);on+=l}end=Math.max(end,on)}
  const ons=[...starts.keys()].sort((a,b)=>a-b);const pos=new Map();let x=sp*1.5;let filled=0;
  for(const k of keys){filled=Math.max(filled,(m[k]||[]).reduce((a,e)=>a+evLen(e),0))}
  for(let j=0;j<ons.length;j++){pos.set(ons[j],x);const nx=ons[j+1]??Math.min(end,filled);const gap=nx-ons[j];const d=Math.min(starts.get(ons[j]),Math.max(gap,1e-3));x+=Math.max(space(d)*(gap/d>1?Math.min(2,1+Math.log2(gap/d)*.4):1),sp*1.6)}
  /* beats not yet written get writing room */
  const left=Math.max(0,measLen()-filled);if(ons.length&&left>1e-6)x+=left*sp*2.6;
  const w=ons.length?x+sp*.9:sp*13;return{pos,w,raw:x,empty:!ons.length}}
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
function flag(ctx,x,y,up,n,col){const sp=D.sp,s=up?1:-1,gap=sp*.82;ctx.save();ctx.fillStyle=col;
  /* engraved flag: firm where it leaves the stem, then a thin curved tail; several flags stack evenly, each a little shorter */
  for(let i=0;i<n;i++){const yy=y+s*i*gap,k=n>1?(i===n-1?.9:.72):1,X=a=>x+sp*a,Y=b=>yy+s*sp*b*k;
    ctx.beginPath();ctx.moveTo(x-sp*.065,yy);
    ctx.bezierCurveTo(X(.02),Y(.62),X(.96),Y(1.02),X(.98),Y(2.02));
    ctx.bezierCurveTo(X(1.0),Y(2.5),X(.84),Y(2.86),X(.62),Y(3.1));
    ctx.bezierCurveTo(X(.76),Y(2.8),X(.84),Y(2.48),X(.8),Y(2.08));
    ctx.bezierCurveTo(X(.74),Y(1.46),X(.3),Y(1.2),x-sp*.065,yy+s*sp*.74);ctx.closePath();ctx.fill()}ctx.restore()}
function restG(ctx,stf,x,d,col){const sp=D.sp,top=stf.y,mid=top+2*sp;ctx.save();ctx.fillStyle=col;
  if(d==="w"){ctx.fillRect(x-sp*.6,top+sp,sp*1.2,sp*.5)}else if(d==="h"){ctx.fillRect(x-sp*.6,mid-sp*.5,sp*1.2,sp*.5)}
  else{const g={q:"\u{1D13D}",e:"\u{1D13E}",s:"\u{1D13F}",t:"\u{1D140}"}[d],h={q:3,e:2,s:3,t:4}[d]*sp,yc={q:mid,e:mid,s:mid+sp*.5,t:mid}[d];glyph(ctx,g,x,yc,h,"c",col)}
  ctx.restore()}
function ledgers(ctx,stf,x,s,col){const sp=D.sp,b=bot(stf.c);ctx.save();ctx.strokeStyle=col;ctx.lineWidth=sp*.14;
  for(let l=b-2;l>=s;l-=2){const y=sy(stf,l);ctx.beginPath();ctx.moveTo(x-sp*1.05,y);ctx.lineTo(x+sp*1.05,y);ctx.stroke()}
  for(let l=b+10;l<=s;l+=2){const y=sy(stf,l);ctx.beginPath();ctx.moveTo(x-sp*1.05,y);ctx.lineTo(x+sp*1.05,y);ctx.stroke()}ctx.restore()}
function fillRests(evs){const L=measLen();let on=evs.reduce((a,e)=>a+evLen(e),0);const out=[];if(!evs.length){return[{d:"w",r:true,on:0,whole:true}]}
  let guard=0;while(on<L-1e-6&&guard++<40){const r=L-on;let d=null;for(const k of ["h","q","e","s","t"]){const v=DUR[k];if(v<=r+1e-6&&Math.abs(on/v-Math.round(on/v))<1e-6){d=k;break}}if(!d)d="t";out.push({d,r:true,on});on+=DUR[d]}return out}

let CURPI=0;function drawPage(ctx,pi,k,exp){CURPI=pi;const pg=PAGES[pi];const sp=D.sp;ctx.save();ctx.scale(k,k);ctx.fillStyle="#fff";ctx.fillRect(0,0,PW,PH);ctx.strokeStyle="#000";ctx.fillStyle="#000";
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
    if(sys.staves.length>1)brace(ctx,sys.xL-sp*.35,top,bt);
    /* clef, key, time */
    for(const stf of sys.staves){let x=sys.xL+sp*.5;
      if(stf.c==="G"){if(!CLEFP)CLEFP=new Path2D(CLEF_D);ctx.save();ctx.fillStyle="#000";ctx.translate(sys.xL+sp*.45,stf.y+3*sp);ctx.scale(sp/250,-sp/250);ctx.fill(CLEFP);ctx.restore()}else glyph(ctx,"\u{1D122}",x,stf.y-sp*.05,sp*3.3,"b");
      x=sys.xL+sp*3.5;const ac=D.key>0?SHARP_T:FLAT_T,off=stf.c==="G"?0:-14;
      for(let i=0;i<Math.abs(D.key);i++){const s=ac[i]+off;glyph(ctx,D.key>0?"\u266F":"\u266D",x+i*sp*1.05+sp*.5,D.key>0?sy(stf,s):sy(stf,s)-sp*.55,D.key>0?sp*2.7:sp*2.5,"c")}
      if(sys.first){const tx=sys.xL+sp*3.6+keyW()+sp*1.35,ts=D.ts||D.time.join("/");
        if(ts==="C"||ts==="¢"){commonC(ctx,tx,stf.y+2*sp,ts==="¢")}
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
  drawExtras(ctx,pi,exp);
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
    if(!e.id)e.id=nid();POS.set(e.id,{pi:CURPI,x:p.x,stf,sys,m,e,up:null,yT:e.r?stf.y:Math.min(...e.ks.map(q=>sy(stf,q.s))),yB:e.r?stf.y+4*sp:Math.max(...e.ks.map(q=>sy(stf,q.s)))});
    if(e.r){restG(ctx,stf,p.x+sp*.2,e.d,col);if(e.dot){ctx.fillStyle=col;ctx.beginPath();ctx.arc(p.x+sp*1.3,stf.y+1.5*sp,sp*.2,0,7);ctx.fill()}continue}
    const ks=e.ks.slice().sort((a,b)=>a.s-b.s),gr=inBeam.get(p);
    const avg=gr?gr.list.reduce((a,q)=>a+q.e.ks.reduce((x,y)=>x+y.s,0)/q.e.ks.length,0)/gr.list.length:ks.reduce((a,q)=>a+q.s,0)/ks.length;
    /* a stem drawn by hand keeps its direction (a beamed group follows what most of its notes were drawn with) */
    let up=avg<mid;if(gr){const u=gr.list.filter(q=>q.e.sd==="u").length,d=gr.list.filter(q=>q.e.sd==="d").length;if(u!==d)up=u>d}else if(e.sd)up=e.sd==="u";p.up=up;
    /* heads (seconds pushed to the other side) */
    let prev=null;for(const q of (up?ks:ks.slice().reverse())){let x=p.x;if(prev!=null&&Math.abs(q.s-prev.s)===1&&!prev.side){x+=up?sp*(HR*2-.12):-sp*(HR*2-.12);q.side=1}else q.side=0;
      ledgers(ctx,stf,x,q.s,col);head(ctx,x,sy(stf,q.s),e.d,col);
      if(q.a!=null){const ch=q.a===1?"\u266F":q.a===-1?"\u266D":q.a===2?"\u{1D12A}":"\u266E";glyph(ctx,ch,p.x-sp*.85,q.a===-1?sy(stf,q.s)-sp*.55:sy(stf,q.s),q.a===-1?sp*2.4:q.a===2?sp*1:sp*2.6,"r",col)}
      if(e.dot){const yy=sy(stf,q.s)-((q.s-bot(stf.c))%2===0?sp*.5:0);ctx.fillStyle=col;ctx.beginPath();ctx.arc(x+sp*1.05,yy,sp*.19,0,7);ctx.fill()}
      prev=q}
    ks.forEach(q=>delete q.side);
    {const P0=POS.get(e.id);P0.up=up;arts(ctx,stf,p.x,up,e,col,ks)}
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

/* common time: a bold C two spaces tall with a ball at the top (as in printed music); ¢ adds the line */
function brace(ctx,x,top,bot){const sp=D.sp,h=bot-top,m=(top+bot)/2,w=Math.min(sp*1.25,h*.06);ctx.save();ctx.fillStyle="#000";ctx.beginPath();
  ctx.moveTo(x,top);ctx.bezierCurveTo(x-w*1.25,top+h*.06,x-w*.05,m-h*.2,x-w*1.05,m);ctx.bezierCurveTo(x-w*.05,m+h*.2,x-w*1.25,bot-h*.06,x,bot);
  ctx.bezierCurveTo(x-w*.75,bot-h*.08,x+w*.35,m+h*.18,x-w*.82,m);ctx.bezierCurveTo(x+w*.35,m-h*.18,x-w*.75,top+h*.08,x,top);ctx.closePath();ctx.fill();ctx.restore()}
function commonC(ctx,cx,cy,cut){const sp=D.sp;ctx.save();ctx.translate(cx,cy);ctx.scale(sp,sp);ctx.fillStyle="#000";ctx.beginPath();
  ctx.moveTo(.46,-.62);ctx.bezierCurveTo(.40,-.92,.12,-1.0,-.06,-1.0);ctx.bezierCurveTo(-.55,-1.0,-.82,-.52,-.82,0);ctx.bezierCurveTo(-.82,.6,-.45,1.0,.05,1.0);ctx.bezierCurveTo(.38,1.0,.6,.82,.72,.52);ctx.lineTo(.64,.46);
  ctx.bezierCurveTo(.52,.70,.34,.80,.13,.80);ctx.bezierCurveTo(-.2,.80,-.34,.45,-.34,0);ctx.bezierCurveTo(-.34,-.5,-.18,-.84,.04,-.84);ctx.bezierCurveTo(.16,-.84,.24,-.78,.26,-.70);ctx.closePath();ctx.fill();
  ctx.beginPath();ctx.arc(.40,-.56,.24,0,7);ctx.fill();if(cut){ctx.fillRect(-.06,-1.45,.13,2.9)}ctx.restore()}
function stemEnds(pi){const sp=D.sp,out=[];for(const P of POS.values()){if(P.pi!==pi||P.e.r||P.e.d==="w"||P.up==null)continue;out.push({P,e:P.e,x:P.up?P.x+sp*(HR-.06):P.x-sp*(HR-.06),y:P.up?P.yT-sp*3.5:P.yB+sp*3.5})}return out}
/* ---------- articulations, ties, slurs, dynamics, notes and handwriting on the score ---------- */
function arts(ctx,stf,x,up,e,col,ks){if(!e.art)return;const sp=D.sp,below=up,yH=below?sy(stf,ks[0].s):sy(stf,ks[ks.length-1].s);ctx.save();ctx.fillStyle=col;ctx.strokeStyle=col;
  if(e.art==="stac"){let y=yH+(below?1:-1)*sp*1.05;const top=stf.y,bt=stf.y+4*sp;if(y>top&&y<bt){const rel=(y-top)/(sp/2);if(Math.round(rel)%2===0)y+=(below?1:-1)*sp*.5}ctx.beginPath();ctx.arc(x,y,sp*.2,0,7);ctx.fill()}
  else if(e.art==="acc"){let y=yH+(below?1:-1)*sp*1.5;if(below)y=Math.max(y,stf.y+4*sp+sp*.8);else y=Math.min(y,stf.y-sp*.8);ctx.lineWidth=sp*.16;ctx.lineJoin="miter";ctx.beginPath();ctx.moveTo(x-sp*.7,y-sp*.4);ctx.lineTo(x+sp*.7,y);ctx.lineTo(x-sp*.7,y+sp*.4);ctx.stroke()}
  ctx.restore()}
function curve(ctx,x1,y1,x2,y2,up,col){const sp=D.sp,s=up?-1:1,h=Math.min(sp*2.2,Math.max(sp*.75,Math.abs(x2-x1)*.12));ctx.save();ctx.fillStyle=col||"#000";ctx.beginPath();ctx.moveTo(x1,y1);
  ctx.bezierCurveTo(x1+(x2-x1)*.25,y1+s*h,x1+(x2-x1)*.75,y2+s*h,x2,y2);ctx.bezierCurveTo(x1+(x2-x1)*.75,y2+s*(h-sp*.22),x1+(x2-x1)*.25,y1+s*(h-sp*.22),x1,y1);ctx.fill();ctx.restore()}
function anchorXY(pi,a){/* where a measure-anchored item sits on this page, or null */const pg=PAGES[pi];if(!pg)return null;for(const sys of pg.systems){const m=sys.ms.find(mm=>mm.i===a.m);if(!m)continue;const stf=sys.staves.find(t=>t.k===a.k)||sys.staves[0];return{x:m.a+a.dx,y:stf.y+a.dy,sys,stf,m}}return null}
function anchorAt(pi,x,y){const pg=PAGES[pi];let best=null,bd=1e9;for(const sys of pg.systems)for(const stf of sys.staves){const d=Math.abs(y-(stf.y+2*D.sp));if(d<bd){bd=d;best={sys,stf}}}if(!best)return null;
  const{sys,stf}=best;let m=sys.ms.find(mm=>x>=mm.a&&x<mm.b);if(!m)m=x<sys.ms[0].a?sys.ms[0]:sys.ms[sys.ms.length-1];return{m:m.i,k:stf.k,dx:+(x-m.a).toFixed(1),dy:+(y-stf.y).toFixed(1)}}
const DYNS=["pp","p","mp","mf","f","ff","sfz"];
function drawExtras(ctx,pi,exp){const sp=D.sp;
  /* ties */
  for(const sf of staves()){const seq=[];D.measures.forEach(mm=>(mm[sf.k]||[]).forEach(e=>seq.push(e)));
    for(let i=0;i<seq.length;i++){const a=seq[i];if(!a.tie||a.r)continue;const b=seq[i+1],A=POS.get(a.id),B=b&&POS.get(b.id);if(!A)continue;const up=A.up===false?true:false;const ya=up?A.yT-sp*.55:A.yB+sp*.55;
      if(B&&B.sys===A.sys){curve(ctx,A.x+sp*.55,ya,B.x-sp*.55,up?B.yT-sp*.55:B.yB+sp*.55,up)}else{const end=A.sys.ms[A.sys.ms.length-1].b;curve(ctx,A.x+sp*.55,ya,Math.min(end,A.x+sp*4),ya,up)}
      if(B&&B.sys!==A.sys){const yb=up?B.yT-sp*.55:B.yB+sp*.55;curve(ctx,Math.max(B.sys.xh-sp,B.x-sp*4),yb,B.x-sp*.55,yb,up)}}}
  /* slurs */
  D.slurs=(D.slurs||[]).filter(s=>[...D.measures].some(mm=>Object.values(mm).some(v=>Array.isArray(v)&&v.some(e=>e.id===s.a)))&&[...D.measures].some(mm=>Object.values(mm).some(v=>Array.isArray(v)&&v.some(e=>e.id===s.b))));
  for(const s of D.slurs){const A=POS.get(s.a),B=POS.get(s.b);if(!A&&!B)continue;const up=s.up;const yOf=P=>up?Math.min(P.yT-sp*.9,P.up?P.yT-sp*1.1:P.yT-sp*.9):Math.max(P.yB+sp*.9,P.up===false?P.yB+sp*1.1:P.yB+sp*.9);
    if(A&&B&&A.sys===B.sys)curve(ctx,A.x,yOf(A),B.x,yOf(B),up);else{if(A)curve(ctx,A.x,yOf(A),A.sys.ms[A.sys.ms.length-1].b,yOf(A),up);if(B)curve(ctx,B.sys.xh-sp*.5,yOf(B),B.x,yOf(B),up)}}
  /* dynamics and hairpins */
  for(const d of D.dyn||[]){const P=anchorXY(pi,d);if(!P)continue;ctx.save();ctx.fillStyle="#000";ctx.strokeStyle="#000";
    if(d.t==="cresc"||d.t==="dim"){const x1=P.x,x2=P.x+(d.w||sp*6),y=P.y,h=sp*.75;ctx.lineWidth=sp*.12;ctx.beginPath();if(d.t==="cresc"){ctx.moveTo(x2,y-h);ctx.lineTo(x1,y);ctx.lineTo(x2,y+h)}else{ctx.moveTo(x1,y-h);ctx.lineTo(x2,y);ctx.lineTo(x1,y+h)}ctx.stroke()}
    else{ctx.font=`italic bold ${sp*2.1}px 'Times New Roman',Georgia,serif`;ctx.textBaseline="middle";ctx.fillText(d.t,P.x,P.y)}ctx.restore()}
  /* typed notes (memo) */
  for(const t of D.texts||[]){const P=anchorXY(pi,t);if(!P||!t.t)continue;ctx.save();ctx.fillStyle=t.c||"#000";ctx.font=`${t.b?"bold ":""}${t.z||12}px Pretendard,'Apple SD Gothic Neo',system-ui,sans-serif`;ctx.textBaseline="top";
    String(t.t).split("\n").forEach((ln,i)=>ctx.fillText(ln,P.x,P.y+i*(t.z||12)*1.25));ctx.restore()}
  /* handwriting kept as written (dynamics, words, signs it could not read) */
  ctx.save();ctx.strokeStyle="#000";ctx.lineCap="round";ctx.lineJoin="round";ctx.lineWidth=1.5;
  for(const w of D.ink||[]){const P=anchorXY(pi,w);if(!P)continue;ctx.beginPath();w.p.forEach((q,j)=>{const X=P.x+q[0],Y=P.y+q[1];j?ctx.lineTo(X,Y):ctx.moveTo(X,Y)});if(w.p.length===1)ctx.lineTo(P.x+w.p[0][0]+.1,P.y+w.p[0][1]);ctx.stroke()}ctx.restore()}
/* reading p, f, m written by hand (no AI): shape rules for each letter */
function yRev(f){const p=f.s.p;let r=0,ld=0;for(let i=1;i<p.length;i++){const d=p[i][1]-p[i-1][1];if(Math.abs(d)>.35){if(ld&&Math.sign(d)!==Math.sign(ld))r++;ld=d}}return r}
function readDyn(list){const sp=D.sp;const bars=list.filter(f=>f.w>f.h*2.2&&f.h<sp*.7&&f.L<f.diag*1.3&&f.w<sp*2.2);const body=list.filter(f=>!bars.includes(f)).sort((a,b)=>a.x0-b.x0);const out=[];
  for(let i=0;i<body.length;i++){const f=body[i],p=f.s.p;
    const top=p.reduce((a,q)=>q[1]<a[1]?q:a),bot=p.reduce((a,q)=>q[1]>a[1]?q:a);
    if(f.w>sp*.7&&yRev(f)>=3&&f.h<sp*2.2&&f.w>f.h*.7){out.push("m");continue}
    /* a straight down-stroke with a small loop on its upper right = p (two strokes) */
    const nx=body[i+1];if(nx&&f.h>sp*1.1&&f.w<f.h*.4&&nx.diag<sp*2&&nx.x0>f.x0-sp*.3&&nx.x0<f.x1+sp*.6&&nx.cy<f.cy){out.push("p");i++;continue}
    if(f.h>sp*1.1&&f.h>f.w*1.05){const cross=bars.some(b=>b.x0<f.x1&&b.x1>f.x0&&b.cy>f.y0&&b.cy<f.y1);const upper=p.filter(q=>q[1]<f.y0+f.h*.55),uR=upper.length?Math.max(...upper.map(q=>q[0])):f.x0;
      /* f: one sweep from the hook at the top down to the tail (or a cross bar); p: goes down the stem and comes back up into the bowl */
      if(cross){out.push("f");continue}
      if(yRev(f)>=1&&uR-bot[0]>sp*.3){out.push("p");continue}
      if(top[0]-bot[0]>f.w*.3){out.push("f");continue}}
    if(f.diag<sp*1.2&&f.rev<=1&&out.length&&out[out.length-1]==="p"&&false)continue;
    return null}
  return out.join("")}
/* what kind of mark a stroke is: slur/tie arc, accent ">", hairpin "<" ">" */
function markKind(f){const sp=D.sp,p=f.s.p;if(p.length<4)return null;const[ax,ay]=f.a,[bx,by]=f.b,len=Math.hypot(bx-ax,by-ay)||1;
  let sag=0,si=0;p.forEach((q,i)=>{const d=Math.abs((bx-ax)*(ay-q[1])-(ax-q[0])*(by-ay))/len;if(d>sag){sag=d;si=i}});
  let imax=0,imin=0;p.forEach((q,i)=>{if(q[0]>p[imax][0])imax=i;if(q[0]<p[imin][0])imin=i});const inner=i=>i>p.length*.15&&i<p.length*.85;
  if(f.w>sp*2.4&&f.h>sp*.5&&f.h<sp*3.2&&f.h<f.w*.6&&len>f.h*.6){if(inner(imin)&&Math.min(ax,bx)>f.x0+f.w*.6)return"cresc";if(inner(imax)&&Math.max(ax,bx)<f.x1-f.w*.6)return"dim"}
  if(f.w>sp*.45&&f.w<sp*2.3&&f.h>sp*.3&&f.h<sp*1.8&&inner(imax)&&Math.max(ax,bx)<f.x1-f.w*.45&&Math.abs(ay-by)>f.h*.55&&f.L<f.diag*2.6)return"acc";
  if(f.w>sp*1.3&&f.h<f.w*.7&&len>f.w*.65&&sag>Math.max(sp*.22,f.w*.045)&&f.rev<=2&&inner(si)&&f.L<len*1.6)return"arc";
  return null}
const evById=id=>{for(const mm of D.measures)for(const k of Object.keys(mm)){const v=mm[k];if(!Array.isArray(v))continue;const e=v.find(x=>x.id===id);if(e)return e}return null};
function nearNote(pi,x,y,dxMax,dyMax){let best=null,bd=1e9;for(const h of HIT){if(h.pg!==pi)continue;const e=evsOf(h.m,h.k)[h.ix];if(!e||e.r)continue;const dx=Math.abs(h.x-x);const dy=y<h.y0?h.y0-y:y>h.y1?y-h.y1:0;if(dx<dxMax&&dy<dyMax&&dx+dy<bd){bd=dx+dy;best={h,e}}}return best}
function attachMark(pi,f){const sp=D.sp;
  if(f.kind==="arc"){const A=nearNote(pi,f.a[0],f.a[1],sp*3,sp*5.5),B=nearNote(pi,f.b[0],f.b[1],sp*3,sp*5.5);if(!A||!B||A.e===B.e)return false;
    let[a,b]=f.a[0]<f.b[0]?[A,B]:[B,A];const up=f.s.p.reduce((m,q)=>Math.min(m,q[1]),1e9)<Math.min(f.a[1],f.b[1])-sp*.2;
    const same=a.e.ks.length===b.e.ks.length&&a.e.ks.every(q=>b.e.ks.some(r=>r.s===q.s));
    const seq=[];D.measures.forEach(mm=>(mm[a.h.k]||[]).forEach(e=>seq.push(e)));const ia=seq.indexOf(a.e),ib=seq.indexOf(b.e);
    if(same&&a.h.k===b.h.k&&ib===ia+1){a.e.tie=true;return true}
    a.e.id=a.e.id||nid();b.e.id=b.e.id||nid();(D.slurs=D.slurs||[]).push({a:a.e.id,b:b.e.id,up});return true}
  if(f.kind==="acc"){const N=nearNote(pi,f.cx,f.cy,sp*1.8,sp*4.5);if(!N)return false;N.e.art="acc";return true}
  if(f.kind==="cresc"||f.kind==="dim"){const a=anchorAt(pi,f.x0,f.cy);if(!a)return false;(D.dyn=D.dyn||[]).push({...a,t:f.kind,w:+f.w.toFixed(1)});return true}
  if(f.kind==="stac"){const N=nearNote(pi,f.cx,f.cy,sp*1,sp*3.4);if(!N)return false;N.e.art="stac";return true}
  return false}
function keepInk(pi,f){const a=anchorAt(pi,f.cx,f.cy);if(!a)return false;const P=anchorXY(pi,a);if(!P)return false;(D.ink=D.ink||[]).push({m:a.m,k:a.k,dx:a.dx,dy:a.dy,p:f.s.p.map(q=>[+(q[0]-P.x).toFixed(1),+(q[1]-P.y).toFixed(1)])});return true}
/* typed memo */
function textAt(pi,x,y){const el=W.querySelector(`.se-pg[data-i="${pi}"]`);if(!el)return;const sp=D.sp;
  let t=(D.texts||[]).find(t=>{const P=anchorXY(pi,t);if(!P)return false;const lines=String(t.t).split("\n"),z=t.z||12,w=Math.max(...lines.map(l=>l.length))*z*.62+8;return x>P.x-4&&x<P.x+w&&y>P.y-4&&y<P.y+lines.length*z*1.25+4});
  if(!t){const a=anchorAt(pi,x,y-6);if(!a)return;t={...a,t:"",z:12};(D.texts=D.texts||[]).push(t)}
  const P=anchorXY(pi,t),k=el.clientWidth/PW;const ta=document.createElement("textarea");ta.className="se-tx";ta.value=t.t;el.appendChild(ta);
  ta.style.cssText=`position:absolute;left:${P.x*k-4}px;top:${P.y*k-4}px;min-width:${120*k}px;width:${Math.max(120,(String(t.t).length+2)*7.5)*k}px;height:${(String(t.t).split("\n").length*1.25*12+10)*k}px;font:${12*k}px Pretendard,system-ui,sans-serif;line-height:1.25;border:2px solid #2F7BEA;border-radius:6px;background:rgba(255,255,255,.95);color:#000;z-index:4;padding:2px;resize:both`;
  ta.oninput=()=>{ta.style.height=(ta.scrollHeight)+"px"};
  ta.onblur=()=>{const v=ta.value.replace(/\s+$/,"");ta.remove();if(v!==t.t){push();t.t=v}if(!t.t)D.texts=D.texts.filter(x=>x!==t);render()};setTimeout(()=>ta.focus(),30)}
function eraseExtras(pi,x,y){const sp=D.sp;let hit=false;
  D.ink=(D.ink||[]).filter(w=>{const P=anchorXY(pi,w);if(!P)return true;const near=w.p.some(q=>Math.hypot(P.x+q[0]-x,P.y+q[1]-y)<sp*1.1);if(near)hit=true;return!near});
  D.texts=(D.texts||[]).filter(t=>{const P=anchorXY(pi,t);if(!P)return true;const near=x>P.x-4&&x<P.x+String(t.t).length*7.5+6&&y>P.y-4&&y<P.y+16*String(t.t).split("\n").length;if(near)hit=true;return!near});
  D.dyn=(D.dyn||[]).filter(d=>{const P=anchorXY(pi,d);if(!P)return true;const w=d.w||sp*3;const near=x>P.x-sp&&x<P.x+w+sp&&Math.abs(y-P.y)<sp*1.5;if(near)hit=true;return!near});
  D.slurs=(D.slurs||[]).filter(s=>{const A=POS.get(s.a),B=POS.get(s.b);if(!A||!B||A.sys!==B.sys)return true;const mx=(A.x+B.x)/2,my=s.up?Math.min(A.yT,B.yT)-sp*1.8:Math.max(A.yB,B.yB)+sp*1.8;const near=x>Math.min(A.x,B.x)&&x<Math.max(A.x,B.x)&&Math.abs(y-my)<sp*1.6;if(near)hit=true;return!near});
  for(const[id,P]of POS){const e=P.e;if(e.tie&&Math.abs(x-(P.x+sp*1.6))<sp*1.4&&(Math.abs(y-P.yT+sp)<sp*1.3||Math.abs(y-P.yB-sp)<sp*1.3)){e.tie=false;hit=true}
    if(e.art&&Math.abs(x-P.x)<sp*.9&&(Math.abs(y-(P.yT-sp*1.3))<sp*.9||Math.abs(y-(P.yB+sp*1.3))<sp*.9)){delete e.art;hit=true}}
  return hit}
/* ---------- editor rendering ---------- */
function render(quiet){if(!W)return;POS=new Map();if(!quiet)changed();PAGES=layout();HIT=[];const box=W.querySelector(".se-pages");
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
  if(st.erPt&&st.erPt.pg===i){ctx.save();ctx.fillStyle="rgba(120,130,145,.28)";ctx.strokeStyle="rgba(80,90,105,.6)";ctx.lineWidth=.8;ctx.beginPath();ctx.arc(st.erPt.x,st.erPt.y,D.sp*1.1,0,7);ctx.fill();ctx.stroke();ctx.restore()}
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
  if(!ev.r)ev.ks=[{s:L.s,a:accFor(L.s)}];ev.dx=x;ev._f=1;st.lastM=m.i;
  /* written right on top of a note or rest that was already there: the new one takes its place */
  {const old=ps.filter(p=>!p.e._f&&Math.abs(p.x-x)<sp*.75).sort((a,b)=>Math.abs(a.x-x)-Math.abs(b.x-x))[0];
   if(old){evs[old.ix]=ev;st.sel={m:m.i,k:stf.k,ix:old.ix};overflow(m.i,stf.k);return true}}
  /* order = where it sits on the page now (notes just written in this same go: where they were written) */
  const ix=ps.filter(p=>(p.e._f&&p.e.dx!=null?p.e.dx:p.x)<x).length;evs.splice(ix,0,ev);st.sel={m:m.i,k:stf.k,ix};overflow(m.i,stf.k);return true}
function unfresh(){for(const m of D.measures)for(const k of ["t","b"])for(const e of (m[k]||[]))delete e._f}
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
  /* the Pencil sends many tiny steps (more when zoomed in or drawing slowly): even the spacing out first, so every
     check below sees the same shape however fast or slow it was drawn */
  for(const s0 of list){const p=s0.p;if(!p||p.length<2)continue;const step=sp*.2,out=[p[0]];let acc=0;
    for(let i=1;i<p.length;i++){let a=out[out.length-1];const b=p[i];let d=Math.hypot(b[0]-p[i-1][0],b[1]-p[i-1][1]);let from=p[i-1];
      while(acc+d>=step){const t=(step-acc)/d,q=[from[0]+(b[0]-from[0])*t,from[1]+(b[1]-from[1])*t];out.push(q);from=q;d=Math.hypot(b[0]-q[0],b[1]-q[1]);acc=0}acc+=d}
    const last=p[p.length-1],lo=out[out.length-1];if(Math.hypot(last[0]-lo[0],last[1]-lo[1])>sp*.05)out.push(last);s0.p=out}
  /* one slanted line across a note may be the first half of an X: wait a little longer for the second line */
  if(list.length===1&&!list[0].xWait){const f=feat(list[0]);if(f.L<f.diag*1.45&&f.w>sp*.5&&f.h>sp*.5&&f.w<f.h*2.6&&f.h<f.w*2.6&&f.diag<sp*6&&
      HIT.some(h=>h.pg===pi&&h.x>f.x0-sp*.3&&h.x<f.x1+sp*.3&&h.y1>f.y0-sp*.3&&h.y0<f.y1+sp*.3)){list[0].xWait=1;st.strokes.push(list[0]);clearTimeout(st.timer);
      st.timer=setTimeout(()=>{st.timer=null;if(st.cur)return;const pgs=[...new Set(st.strokes.map(s=>s.pg))];pgs.forEach(recognise)},1600);return}}
  push();const F=list.map(feat),used=new Set();let added=0,removed=0;
  /* an X (two crossing strokes) over a note or rest deletes it */
  {const diag=F.filter(f=>f.L<f.diag*1.45&&f.w>sp*.5&&f.h>sp*.5&&f.diag<sp*6);
   for(let i=0;i<diag.length;i++)for(let j=i+1;j<diag.length;j++){const f=diag[i],g=diag[j];if(used.has(f)||used.has(g))continue;
     const sl=q=>Math.sign((q.b[0]-q.a[0])*(q.b[1]-q.a[1]));if(sl(f)===sl(g))continue;
     const ox=Math.min(f.x1,g.x1)-Math.max(f.x0,g.x0),oy=Math.min(f.y1,g.y1)-Math.max(f.y0,g.y0);if(ox<Math.min(f.w,g.w)*.35||oy<Math.min(f.h,g.h)*.35)continue;
     const x0=Math.min(f.x0,g.x0),x1=Math.max(f.x1,g.x1),y0=Math.min(f.y0,g.y0),y1=Math.max(f.y1,g.y1);
     const hits=HIT.filter(h=>h.pg===pi&&h.x>x0-sp*.3&&h.x<x1+sp*.3&&h.y1>y0-sp*.3&&h.y0<y1+sp*.3);if(!hits.length)continue;
     used.add(f);used.add(g);hits.sort((a,b)=>b.ix-a.ix);const seen=new Set();for(const h of hits){const key=h.m+"/"+h.k+"/"+h.ix;if(seen.has(key))continue;seen.add(key);delEv(h.m,h.k,h.ix);removed++}}}
  /* scratch-out over notes = delete them */
  for(const f of F){if(f.rev>=3&&f.w>sp*1.1&&f.L>f.w*2.5){const hits=HIT.filter(h=>h.pg===pi&&h.x>f.x0-sp*.6&&h.x<f.x1+sp*.6&&h.y1>f.y0-sp*.6&&h.y0<f.y1+sp*.6);
    if(hits.length){used.add(f);hits.sort((a,b)=>b.ix-a.ix);const seen=new Set();for(const h of hits){const key=h.m+h.k+h.ix;if(seen.has(key))continue;seen.add(key);delEv(h.m,h.k,h.ix);removed++}}}}
  /* slurs, ties, accents, hairpins are read after the notes are in */
  /* short flat lines the writer draws as ledger lines are only guides: skip them */
  for(const f of F){if(used.has(f))continue;if(f.w>sp*.6&&f.w<sp*3.2&&f.h<sp*.32&&f.L<f.diag*1.15){const L=locate(pi,f.cx,f.cy);if(L&&(f.cy<L.stf.y-sp*.6||f.cy>L.stf.y+4*sp+sp*.6)){const st_=Math.round((L.stf.y+4*sp-f.cy)/(sp/2));if(Math.abs((L.stf.y+4*sp-f.cy)/(sp/2)-st_)<.6&&st_%2===0){used.add(f);f.ok=1;f.ledger=1}}}}
  /* writing well clear of the staff (no ledger lines drawn there) is words or dynamics, not notes */
  const writing=[];{const led=F.filter(f=>f.ledger);for(const f of F){if(used.has(f))continue;const L=locate(pi,f.cx,f.cy)||(()=>{const pg=PAGES[pi];let b=null,bd=1e9;for(const sy_ of pg.systems)for(const stf of sy_.staves){const d=Math.abs(f.cy-(stf.y+2*sp));if(d<bd){bd=d;b={stf}}}return b})();if(!L)continue;
    const away=f.y0>L.stf.y+4*sp+sp*1.2||f.y1<L.stf.y-sp*1.2;if(away&&!led.some(l=>l.x0<f.x1+sp*1.5&&l.x1>f.x0-sp*1.5&&Math.abs(l.cy-f.cy)<sp*3)){writing.push(f);used.add(f)}}}
  const post=[];for(const f of F){if(used.has(f))continue;const k=markKind(f);if(k){f.kind=k;post.push(f);used.add(f)}}
  /* hairpins and accents can sit out there too */
  for(let i=writing.length-1;i>=0;i--){const f=writing[i],k=markKind(f);if(k==="cresc"||k==="dim"||k==="acc"||k==="arc"){f.kind=k;post.push(f);writing.splice(i,1)}}
  /* one long stroke can carry a head at one end and a flag (hook) at the other:
     the head end is the dense blob (or where a separately drawn head sits); the other end's hook counts as flags */
  const region=(f,end)=>{const yE=end==="lo"?f.y1:f.y0;const pts=f.s.p.filter(q=>Math.abs(q[1]-yE)<sp*1.25);if(pts.length<2)return null;const xs=pts.map(q=>q[0]);
    let L=0,rv=0,ld=0;for(let i=1;i<pts.length;i++){const dx=pts[i][0]-pts[i-1][0];L+=Math.hypot(dx,pts[i][1]-pts[i-1][1]);if(Math.abs(dx)>.4){if(ld&&Math.sign(dx)!==Math.sign(ld))rv++;ld=dx}}
    const w=Math.max(...xs)-Math.min(...xs);let loop=false;for(let i=0;i<pts.length&&!loop;i++)for(let j=i+6;j<pts.length;j++)if(Math.hypot(pts[i][0]-pts[j][0],pts[i][1]-pts[j][1])<sp*.3){loop=true;break}
    /* a head is scribbled (back and forth) or a closed loop; a flag just sweeps out one way */
    return{pts,w,L,rv,loop,dense:w>sp*.5&&(rv>=3||loop)}};
  const blobs=F.filter(g=>!used.has(g)&&g.diag<sp*3.2&&g.h<sp*2.4&&!(g.L<g.diag*1.3&&g.diag>sp*1.1));
  const parts=[];for(const f of F){if(used.has(f))continue;if(f.h>sp*2.2&&f.w<f.h*.9){
      const lo=region(f,"lo"),hi=region(f,"hi");
      const nearHead=end=>{const yE=end==="lo"?f.y1:f.y0,xE=f.s.p.reduce((a,q)=>Math.abs(q[1]-yE)<Math.abs(a[1]-yE)?q:a)[0];
        return blobs.some(g=>g!==f&&Math.abs(g.cy-yE)<sp*1.3&&g.x1>xE-sp*1.6&&g.x0<xE+sp*1.6)||HIT.some(h=>h.pg===pi&&Math.abs(h.x-xE)<sp*1.6&&yE>h.y0-sp*1.3&&yE<h.y1+sp*1.3)};
      const hookN=r=>r&&r.w>sp*.55&&!r.dense?Math.max(1,Math.min(3,Math.floor(r.rv/2)+1)):0;
      /* flags drawn without lifting the pen (stem, hook, back to the stem, hook again …): count the sweeps out to the right */
      /* where the stem runs: the middle part of the stroke */
      const stemX=(()=>{const p=f.s.p;let best=0,bx=f.cx,dy=0,sx=0,c=0;for(let i=1;i<=p.length;i++){const q=p[i],o=p[i-1];if(q&&Math.abs(q[0]-o[0])<=Math.abs(q[1]-o[1])*.3+.15){dy+=Math.abs(q[1]-o[1]);sx+=q[0]+o[0];c+=2}else{if(dy>best&&c){best=dy;bx=sx/c}dy=0;sx=0;c=0}}return bx})();
      /* flags drawn without lifting the pen (stem, hook, back to the stem, hook again …): count the sweeps that leave from the stem;
         a shaky tail at the end of one flag is not another flag */
      const ok=(from,run)=>run>sp*.45&&from-stemX<sp*.3&&from-stemX>-sp*.3;const hookRuns=end=>{const yE=end==="lo"?f.y1:f.y0;const pts=f.s.p.filter(q=>Math.abs(q[1]-yE)<sp*2.6);let n=0,run=0,from=null;
        for(let i=1;i<pts.length;i++){const dx=pts[i][0]-pts[i-1][0],dy=Math.abs(pts[i][1]-pts[i-1][1]);if(dx>.2&&dx>dy*.25){if(!run)from=pts[i-1][0];run+=dx}else if(dx<-.2||dy>.5){if(ok(from,run))n++;run=0}}if(ok(from,run))n++;return Math.min(3,n)};
      /* a flag never reaches left of the stem; a head drawn on an up-stem does */
      const leftOf=r=>r?Math.max(0,stemX-Math.min(...r.pts.map(q=>q[0]))):0;
      const flagsAt=end=>{const r=end==="lo"?lo:hi;const v=(r&&r.w>sp*.55?hookRuns(end):0)||Math.min(1,hookN(r));return v};
      if(nearHead("lo")||nearHead("hi")){const n=flagsAt(nearHead("lo")?"hi":"lo");if(n){f.inFlags=n}continue}
      let headEnd=null;if(lo&&lo.dense&&hi&&hi.dense&&Math.abs(leftOf(lo)-leftOf(hi))>sp*.35)headEnd=leftOf(lo)>leftOf(hi)?"lo":"hi";
      else if(lo&&lo.dense&&!(hi&&hi.dense&&hi.L>lo.L))headEnd="lo";else if(hi&&hi.dense)headEnd="hi";
      if(headEnd){const r=headEnd==="lo"?lo:hi;const yE=headEnd==="lo"?f.y1:f.y0;const own=r.pts.filter(q=>Math.abs(q[0]-stemX)>sp*.22&&Math.abs(q[1]-yE)<sp*1.05);const hf=feat({p:own.length>=4?own:r.pts,pg:pi});hf.split=true;hf.src=f;parts.push(hf);f.stemOf=hf;const n=flagsAt(headEnd==="lo"?"hi":"lo");if(n)f.inFlags=n}}}
  const heads=[],stems=[],beams=[],small=[],dots=[];
  for(const f of F){if(used.has(f))continue;
    const straight=f.L<f.diag*1.25&&f.rev<2;
    if(f.inFlags||(f.h>sp*1.6&&(f.w<f.h*.45||(straight&&f.w<f.h*.8)))){stems.push(f);continue}
    if(f.w>sp*1.4&&f.h<f.w*.7&&f.L<f.diag*1.35&&f.rev<2){beams.push(f);continue}
    if(f.diag<sp*.55){dots.push(f);continue}
    if(Math.max(f.w,f.h)<=sp*3.2&&f.h>=f.w*.28&&!(straight&&f.diag>sp*1.1)){heads.push(f);continue}
    small.push(f)}
  /* an open stroke that starts or ends at a stem's end is a flag, not a note head */
  const ends=stems.flatMap(s=>[[s.cx,s.y0],[s.cx,s.y1]]).concat(stemEnds(pi).map(o=>[o.x,o.y])).concat((st.recent||[]).filter(r=>r.stem).flatMap(r=>[[r.stem.cx,r.stem.y0],[r.stem.cx,r.stem.y1]])).concat(parts.map(h=>{const f=h.src;return Math.abs(f.y1-h.cy)<Math.abs(f.y0-h.cy)?[f.cx,f.y0]:[f.cx,f.y1]}));
  for(let i=heads.length-1;i>=0;i--){const f=heads[i];const open=Math.hypot(f.a[0]-f.b[0],f.a[1]-f.b[1])>f.diag*.5&&f.rev<3;
    if(open&&ends.some(e=>Math.min(Math.hypot(f.a[0]-e[0],f.a[1]-e[1]),Math.hypot(f.b[0]-e[0],f.b[1]-e[1]))<sp*1.3)){small.push(f);heads.splice(i,1)}}
  for(const h of parts){heads.push(h);stems.push(Object.assign(h.src,{head:h}));h.stem=h.src}
  for(const h of heads){if(h.small)continue;const cov=h.split?coverage(h,[h.src.s]):coverage(h,list.filter(s=>{const g=feat(s);return g.x1>h.x0-1&&g.x0<h.x1+1&&g.y1>h.y0-1&&g.y0<h.y1+1&&g.diag<sp*2.6}));
    const per=Math.PI*(Math.max(h.w,sp*.4)+Math.max(h.h,sp*.3))/2;/* filled = the middle of the head is inked; a ring with an empty middle is hollow */
    const src=h.split?[h.src.s]:list.filter(s=>{const g=feat(s);return g.x1>h.x0-1&&g.x0<h.x1+1&&g.y1>h.y0-1&&g.y0<h.y1+1&&g.diag<sp*3.4});const mid=coverage(h,src,.3);
    h.filled=mid>.5||h.rev>=2||(!h.split&&h.L>per*1.9);if(!h.split)h.stem=null}
  /* tiny dots: a dot just right of a head = dotted note, otherwise a tapped note */
  for(const d of dots){const hh=heads.find(h=>d.cx>h.x1-sp*.1&&d.cx<h.x1+sp*1.8&&Math.abs(d.cy-h.cy)<sp*.9);if(hh){hh.dot=true;d.ok=1;continue}
    /* a dot straight above or below a note = staccato */
    const hv=heads.find(h=>Math.abs(d.cx-h.cx)<sp*1&&Math.abs(d.cy-h.cy)>sp*.8&&Math.abs(d.cy-h.cy)<sp*3.4);if(hv&&!stems.some(s=>s.cx>Math.min(d.cx,hv.cx)-sp*.7&&s.cx<Math.max(d.cx,hv.cx)+sp*.7&&d.cy>s.y0&&d.cy<s.y1)){hv.stac=true;d.ok=1;continue}
    {const N=nearNote(pi,d.cx,d.cy,sp*1,sp*3.4);if(N&&(d.cy<N.h.y0-sp*.6||d.cy>N.h.y1+sp*.6)){d.kind="stac";post.push(d);continue}}
    /* a small blob with a stem next to it is a (filled) head, not a tap */
    const st0=stems.find(s=>Math.min(Math.abs(s.cx-d.x0),Math.abs(s.cx-d.x1))<sp*1.1&&(Math.abs(s.y1-d.cy)<sp*1.2||Math.abs(s.y0-d.cy)<sp*1.2));
    d.ok=1;if(st0)heads.push({...d,filled:true,small:true});else heads.push({...d,tap:true})}
  /* stems belong to the nearest head at either end */
  /* matched best pair first, so two notes written close together each keep their own stem (and don't turn into a chord) */
  {const pairs=[];for(const s of stems){if(s.head)continue;for(const h of heads){if(h.stem||h.tap)continue;const dx=Math.min(Math.abs(s.cx-h.x0),Math.abs(s.cx-h.x1),Math.abs(s.cx-h.cx)),dU=Math.abs(s.y1-h.cy),dD=Math.abs(s.y0-h.cy),dy=Math.min(dU,dD);if(!(dx<sp*1.2&&dy<sp*1.1))continue;
      /* an up-stem leaves the head's right edge, a down-stem its left edge */
      const ex=dU<=dD?Math.abs(s.cx-h.x1):Math.abs(s.cx-h.x0);pairs.push({s,h,c:ex*1.5+dx+dy})}}
    pairs.sort((p,q)=>p.c-q.c);for(const {s,h} of pairs){if(s.head||h.stem)continue;h.stem=s;s.head=h;s.ok=1}}
  /* chords: other heads touching the same stem */
  for(const s of stems){if(!s.head)continue;for(const h of heads){if(h===s.head||h.stem||h.tap)continue;if(Math.abs(h.cx-s.head.cx)<sp*1.3&&h.cy>s.y0-sp*.8&&h.cy<s.y1+sp*.8){h.chordOf=s.head}}}
  /* a straight stroke without a head of its own may be a flag on another stem */
  for(const s0 of stems)if(!s0.head)small.push(s0);
  /* flags and beams on stem ends */
  const stemEnd=s=>{const h=s.head;return Math.abs(s.y0-h.cy)>Math.abs(s.y1-h.cy)?[s.cx,s.y0]:[s.cx,s.y1]};
  for(const f of small.concat(beams)){const own=stems.filter(s=>s.head).map(s=>({s,e:stemEnd(s)}));
    if(beams.includes(f)){const a=own.filter(o=>Math.hypot(o.e[0]-f.x0,o.e[1]-(f.a[0]<f.b[0]?f.a[1]:f.b[1]))<sp*1.6||Math.hypot(o.e[0]-f.x0,o.e[1]-f.cy)<sp*1.6),b=own.filter(o=>Math.abs(o.e[0]-f.x1)<sp*1.6&&Math.abs(o.e[1]-f.cy)<sp*2);
      const pL=f.s.p.reduce((m,q)=>q[0]<m[0]?q:m),pR=f.s.p.reduce((m,q)=>q[0]>m[0]?q:m),yAt=x=>pL[1]+(pR[1]-pL[1])*((x-pL[0])/((pR[0]-pL[0])||1));
      /* the beam's own slant (up or down), not its box */
      const touched=own.filter(o=>o.e[0]>f.x0-sp*1.2&&o.e[0]<f.x1+sp*1.2&&Math.abs(o.e[1]-yAt(o.e[0]))<sp*1.6);
      const tt=touched.length>=2?touched:a.concat(b);if(tt.length>=2){f.ok=1;for(const o of tt)o.s.beams=(o.s.beams||0)+1;continue}}
    let best=null,bd=1e9;for(const o of own){const d=Math.hypot(f.a[0]-o.e[0],f.a[1]-o.e[1]);if(d<sp*1.6&&d<bd){bd=d;best=o}}if(best){best.s.flags=(best.s.flags||0)+1;f.ok=1}}
  /* heads written one above the other (no stem needed) make a chord */
  const hs=heads.filter(h=>!h.tap&&!h.chordOf).sort((a,b)=>a.cx-b.cx);for(let i=0;i<hs.length;i++)for(let j=i+1;j<hs.length;j++){const a=hs[i],b=hs[j];if(b.chordOf||a.chordOf)continue;if(Math.abs(a.cx-b.cx)<sp*.9&&Math.abs(a.cy-b.cy)>sp*.4&&!(a.stem&&b.stem&&a.stem!==b.stem)){if(!a.stem&&b.stem){a.chordOf=b}else b.chordOf=a}}
  /* stems, flags and beams with no head in this batch belong to notes written just before */
  const now=Date.now();st.recent=(st.recent||[]).filter(r=>now-r.t<6000&&r.pg===pi);
  const recEv=r=>{const ev=r.ev;return evsOf(r.m,r.k).includes(ev)?ev:null};
  for(const s0 of stems){if(s0.head)continue;const r=st.recent.find(r=>!r.stem&&Math.min(Math.abs(s0.cx-(r.x-sp*HR)),Math.abs(s0.cx-(r.x+sp*HR)),Math.abs(s0.cx-r.x))<sp*1.3&&(Math.abs(s0.y1-r.y)<sp*1.3||Math.abs(s0.y0-r.y)<sp*1.3));
    const ev=r&&recEv(r);if(ev&&!ev.r){if(!st.undoMark){push();st.undoMark=1}r.stem=s0;s0.ok=1;ev.sd=Math.abs(s0.y1-r.y)<Math.abs(s0.y0-r.y)?"u":"d";ev.d=r.filled||s0.inFlags?(["q","e","s","t"][Math.min(3,s0.inFlags||0)]):"h";s0.head={cx:r.x,cy:r.y,rec:r};added++;overflow(r.m,r.k)}}
  const lone=small.concat(beams).filter(f=>!f.head&&!stems.some(s0=>s0.head&&!s0.head.rec&&Math.min(Math.hypot(f.a[0]-s0.cx,f.a[1]-s0.y0),Math.hypot(f.a[0]-s0.cx,f.a[1]-s0.y1))<sp*1.6));
  for(const f of lone){const se=stemEnds(pi);const hand=st.recent.filter(r=>r.stem&&recEv(r)).map(r=>{const t=r.stem;const e2=Math.abs(t.y0-r.y)>Math.abs(t.y1-r.y)?[t.cx,t.y0]:[t.cx,t.y1];return{e:recEv(r),x:e2[0],y:e2[1],m:r.m,k:r.k}});
    /* where the stems are drawn now counts first; a hand-drawn stem only for notes not drawn with one yet */
    const cand=se.map(o=>({e:o.e,x:o.x,y:o.y,m:o.P.m.i,k:o.P.stf.k})).concat(hand.filter(h=>!se.some(o=>o.e===h.e)));
    const touch=cand.filter(o=>o.x>f.x0-sp*1.4&&o.x<f.x1+sp*1.4&&o.y>f.y0-sp*1.8&&o.y<f.y1+sp*1.8).sort((a,b)=>Math.hypot(a.x-f.a[0],a.y-f.a[1])-Math.hypot(b.x-f.a[0],b.y-f.a[1]));
    if(!touch.length)continue;f.ok=1;if(!st.undoMark){push();st.undoMark=1}
    const isBeam=beams.includes(f)&&touch.length>=2;for(const o of (isBeam?touch:[touch[0]])){const ev=o.e;if(!ev||ev.r)continue;const i=Math.min(5,ORDER.indexOf(ev.d)+1);ev.d=ORDER[Math.max(3,i)];added++;overflow(o.m,o.k)}}
  st.undoMark=0;
  /* make the notes */
  const sel=st.dur;const made=[];
  for(const h of heads){if(h.chordOf)continue;let d;
    if(h.tap)d=sel;else if(!h.stem)d=h.filled?(sel==="w"||sel==="h"?"q":sel):"w";
    else if(!h.filled&&!(h.stem&&(h.stem.inFlags||h.stem.flags||h.stem.beams)))d="h";else{const n=Math.min(3,(h.stem.flags||0)+(h.stem.beams||0)+(h.stem.inFlags||0));d=n?["q","e","s","t"][n]:"q"}
    made.push({h,d})}
  made.sort((a,b)=>a.h.cx-b.h.cx);
  for(const{h,d}of made){const ev={d,dot:h.dot||(h.tap&&st.dot)?1:0};h.ok=1;if(h.stem&&h.stem.y1!=null){const t=h.stem;ev.sd=Math.abs(t.y1-h.cy)<Math.abs(t.y0-h.cy)?"u":"d"}if(h.src)h.src.ok=1;if(h.s)h.s.ok=1;if(h.stac)ev.art="stac";
    /* a pencil tap on a note that is already there plays it instead of adding one */
    if(h.tap){const hh=HIT.find(t=>t.pg===pi&&Math.abs(t.x-h.cx)<sp*.8&&h.cy>t.y0-sp*.7&&h.cy<t.y1+sp*.7);if(hh){sound(evsOf(hh.m,hh.k)[hh.ix]);continue}}
    if(place(pi,h.cx,h.cy,ev,false)){added++;sound(ev);if(!h.tap)st.recent.push({pg:pi,x:h.cx,y:h.cy,filled:!!h.filled,stem:h.stem||null,ev,m:st.sel.m,k:st.sel.k,t:Date.now()})}
    for(const c of heads.filter(x=>x.chordOf===h)){c.ok=1;const L=locate(pi,c.cx,c.cy);if(L&&st.sel){const e=evsOf(st.sel.m,st.sel.k)[st.sel.ix];if(e&&!e.r&&!e.ks.some(q=>q.s===L.s))e.ks.push({s:L.s})}}}
  st.sel=null;
  /* marks need the notes' places, so draw once, then attach them */
  unfresh();render(true);let marks=0;const left=[];
  /* notes move to their rhythmic place: later stems/flags are matched against where they are now */
  for(const r of st.recent||[]){const P=r.ev&&r.ev.id&&POS.get(r.ev.id);if(P){r.x=P.x;r.y=(P.yT+P.yB)/2}}
  for(const f of post){if(attachMark(pi,f)){marks++;f.ok=1}else left.push(f)}
  /* everything else outside the staff lines stays as handwriting (dynamics, words); inside the staff it is dropped */
  const rest=F.filter(f=>!f.ok&&(writing.includes(f)||!(used.has(f)&&!post.includes(f))));
  /* two long lines meeting at one end = hairpin */
  const lines=rest.filter(f=>f.w>sp*2.4&&f.h<f.w*.5&&f.L<f.diag*1.3);for(let i=0;i<lines.length;i++)for(let j=i+1;j<lines.length;j++){const A=lines[i],B=lines[j];if(A.ok||B.ok)continue;
    const L1=A.a[0]<A.b[0]?A.a:A.b,L2=B.a[0]<B.b[0]?B.a:B.b,R1=A.a[0]<A.b[0]?A.b:A.a,R2=B.a[0]<B.b[0]?B.b:B.a;
    const t=Math.hypot(L1[0]-L2[0],L1[1]-L2[1])<sp*1.3?"cresc":Math.hypot(R1[0]-R2[0],R1[1]-R2[1])<sp*1.3?"dim":null;
    if(t){const a=anchorAt(pi,Math.min(A.x0,B.x0),(A.cy+B.cy)/2);if(a){(D.dyn=D.dyn||[]).push({...a,t,w:+Math.max(A.w,B.w).toFixed(1)});A.ok=B.ok=1;marks++}}}
  /* words outside the staff: p / f / m letters → clean dynamics */
  {const out=rest.filter(f=>!f.ok&&(()=>{const L=locate(pi,f.cx,f.cy);return!L||f.cy<L.stf.y-sp*.5||f.cy>L.stf.y+4*sp+sp*.5})()).sort((a,b)=>a.x0-b.x0);const groups=[];
   for(const f of out){const g=groups[groups.length-1];if(g&&f.x0<g.x1+sp*1.4&&f.y0<g.y1+sp&&f.y1>g.y0-sp){g.list.push(f);g.x1=Math.max(g.x1,f.x1);g.y0=Math.min(g.y0,f.y0);g.y1=Math.max(g.y1,f.y1)}else groups.push({list:[f],x0:f.x0,x1:f.x1,y0:f.y0,y1:f.y1})}
   for(const g of groups){const w=readDyn(g.list);if(w&&DYNS.includes(w)){const a=anchorAt(pi,g.x0,(g.y0+g.y1)/2);if(a){(D.dyn=D.dyn||[]).push({...a,t:w});g.list.forEach(f=>f.ok=1);marks++}}}}
  let kept=0,dropped=0;for(const f of rest){if(f.ok)continue;const L=locate(pi,f.cx,f.cy);const out=!L||f.cy<L.stf.y-sp*.7||f.cy>L.stf.y+4*sp+sp*.7;if(out&&keepInk(pi,f))kept++;else dropped++}
  if(marks||kept){added+=marks+kept}
  if(!added&&!removed){st.undo.pop();if(made.every(x=>x.h.tap)){render();return}toast("알아보지 못했어요 · 음표 머리를 오선 위에 또렷하게 그려 주세요")}
  else if(dropped)toast("오선 안에서 알아보지 못한 획은 지웠어요");
  else if(removed&&!added)toast(`음표 ${removed}개를 지웠어요`);
  render()}
function schedule(){clearTimeout(st.timer);st.timer=setTimeout(()=>{st.timer=null;if(st.cur)return;const pgs=[...new Set(st.strokes.map(s=>s.pg))];pgs.forEach(recognise)},1000)}

/* ---------- pointer input ---------- */
function bindPage(el){
  const pt=e=>{const r=el.getBoundingClientRect();return[(e.clientX-r.left)/r.width*PW,(e.clientY-r.top)/r.height*PH]};
  el.addEventListener("touchstart",e=>{if([...e.touches].some(t=>t.touchType==="stylus")||st.cur||st.erasing||(e.touches.length===1&&(st.mode==="note"||st.mode==="er")))e.preventDefault()},{passive:false});
  el.addEventListener("touchmove",e=>{if(st.cur||st.erasing||st.ghost)e.preventDefault()},{passive:false});
  el.addEventListener("pointerdown",e=>{const pi=+el.dataset.i,pen=e.pointerType==="pen"||e.pointerType==="mouse",finger=e.pointerType==="touch";st.lastIn=Date.now();
    if(st.strokes.length&&st.strokes[0].pg!==pi)recognise(st.strokes[0].pg);
    /* 지우개: pencil or finger wipes notes it passes over */
    if(st.mode==="er"&&(pen||finger)){st.erPt={pg:pi,x:pt(e)[0],y:pt(e)[1]};e.preventDefault();try{el.setPointerCapture(e.pointerId)}catch(x){}st.erasing={id:e.pointerId,pg:pi,pushed:false};eraseAt(pi,pt(e));return}
    if(st.mode==="art"&&(pen||finger)){el._tap={x:e.clientX,y:e.clientY,t:Date.now(),id:e.pointerId,mode:"art"};return}
    if(st.mode==="hp"&&(pen||finger)){e.preventDefault();try{el.setPointerCapture(e.pointerId)}catch(x){}const[x,y]=pt(e);const sp=D.sp;
      /* grab the end of an existing hairpin to change its length */
      const ex=(D.dyn||[]).find(d=>(d.t==="cresc"||d.t==="dim")&&(()=>{const P=anchorXY(pi,d);return P&&Math.abs(x-(P.x+(d.w||sp*6)))<sp*1.6&&Math.abs(y-P.y)<sp*1.6})());
      if(ex){push();st.hpd={pg:pi,id:e.pointerId,d:ex,x0:anchorXY(pi,ex).x}}else{const L=locate(pi,x,y);if(!L)return;const a=anchorAt(pi,x,y);push();const yy=Math.max(y-L.stf.y,4*sp+sp*2.2);const d={m:a.m,k:a.k,dx:a.dx,dy:+yy.toFixed(1),t:st.hpT,w:sp*2};(D.dyn=D.dyn||[]).push(d);st.hpd={pg:pi,id:e.pointerId,d,x0:x}}render(true);return}
    if((st.mode==="txt"||st.mode==="dyn")&&(pen||finger)){el._tap={x:e.clientX,y:e.clientY,t:Date.now(),id:e.pointerId,mode:st.mode};return}
    /* 음표 찍기: a touch puts the chosen note (or rest) right there */
    if(st.mode==="note"&&(pen||finger)){el._tap={x:e.clientX,y:e.clientY,t:Date.now(),id:e.pointerId,put:true};return}
    const write=st.mode==="pen"&&pen;
    if(!write){el._tap={x:e.clientX,y:e.clientY,t:Date.now(),id:e.pointerId};return}
    e.preventDefault();try{el.setPointerCapture(e.pointerId)}catch(x){}clearTimeout(st.timer);
    if(st.rest){putAt(pi,pt(e));return}
    st.cur={pg:pi,id:e.pointerId,p:[pt(e)]};drawInk(pi)});
  el.addEventListener("pointermove",e=>{if(st.hpd&&e.pointerId===st.hpd.id){e.preventDefault();const[x]=pt(e);st.hpd.d.w=+Math.max(D.sp*2,x-st.hpd.x0).toFixed(1);render(true);return}
    if(st.mode==="er"){const[x,y]=pt(e);st.erPt={pg:+el.dataset.i,x,y};drawInk(+el.dataset.i)}
    if(st.ghost&&e.pointerId===st.ghost.id){e.preventDefault();const[x,y]=pt(e);st.ghost.x=x;st.ghost.y=y-st.ghost.fy;drawInk(st.ghost.pg);return}
    if(st.erasing&&e.pointerId===st.erasing.id){e.preventDefault();eraseAt(st.erasing.pg,pt(e));return}
    if(!st.cur||e.pointerId!==st.cur.id)return;e.preventDefault();const evs=e.getCoalescedEvents?e.getCoalescedEvents():[e];const c=el.querySelector(".se-i"),cx=c.getContext("2d"),kk=c.width/PW;let last=st.cur.p[st.cur.p.length-1];
    cx.save();cx.scale(kk,kk);cx.lineCap="round";cx.lineJoin="round";cx.strokeStyle="#000";cx.lineWidth=1.5;cx.beginPath();cx.moveTo(last[0],last[1]);for(const q of evs){const P=pt(q);st.cur.p.push(P);cx.lineTo(P[0],P[1])}cx.stroke();cx.restore();st.lastIn=Date.now()});
  const up=e=>{if(st.hpd&&e.pointerId===st.hpd.id){st.hpd=null;render();return}
    if(st.mode==="er"){st.erPt=null;drawInk(+el.dataset.i)}
    if(st.ghost&&e.pointerId===st.ghost.id){const g=st.ghost;st.ghost=null;putAt(g.pg,[g.x,g.y]);drawInk(g.pg);return}
    if(st.erasing&&e.pointerId===st.erasing.id){st.erasing=null;return}
    if(el._tap&&e.pointerId===el._tap.id){const t=el._tap;el._tap=null;if(Math.hypot(e.clientX-t.x,e.clientY-t.y)<10&&Date.now()-t.t<600){if(t.mode==='art')artAt(+el.dataset.i,pt(e));else if(t.mode==='txt')textAt(+el.dataset.i,...pt(e));else if(t.mode==='dyn')dynAt(+el.dataset.i,pt(e));else if(t.put)putAt(+el.dataset.i,pt(e));else tapPlay(+el.dataset.i,pt(e))}return}
    if(!st.cur||e.pointerId!==st.cur.id)return;const c=st.cur;st.cur=null;
    if(c.pg===0&&Math.max(...c.p.map(q=>q[1]))<TY+8&&Math.min(...c.p.map(q=>q[1]))>8){push();(D.tink=D.tink||[]).push(c.p.map(q=>[+q[0].toFixed(1),+q[1].toFixed(1)]));render();return}
    st.strokes.push(c);schedule()};
  el.addEventListener("pointerup",up);el.addEventListener("pointercancel",e=>{if(st.ghost){st.ghost=null;drawInk(+el.dataset.i)}if(st.cur&&e.pointerId===st.cur.id){st.cur=null;drawInk(+el.dataset.i)}st.erasing=null;el._tap=null})}
function artAt(pi,[x,y]){const N=nearNote(pi,x,y,D.sp*1.4,D.sp*4.5);if(!N){toast("음표 가까이를 톡 하세요");return}push();if(N.e.art===st.artT)delete N.e.art;else N.e.art=st.artT;render()}
function dynAt(pi,[x,y]){const L=locate(pi,x,y);if(!L)return;const a=anchorAt(pi,x,y);push();const sp=D.sp;const yy=Math.max(y-L.stf.y,4*sp+sp*2.2);(D.dyn=D.dyn||[]).push({m:a.m,k:a.k,dx:a.dx,dy:+yy.toFixed(1),t:st.dynT,w:st.dynT==='cresc'||st.dynT==='dim'?sp*6:undefined});render()}
function putAt(pi,[x,y]){push();{const ev=st.rest?{d:st.dur,dot:st.dot?1:0,r:true}:{d:st.dur,dot:st.dot?1:0};const ok=place(pi,x,y,ev,false);unfresh();if(ok){sound(ev);st.sel=null;render();changed()}else st.undo.pop()}}
function eraseAt(pi,[x,y]){if(pi==null)return;{const snapD=JSON.stringify(D);if(eraseExtras(pi,x,y)){if(!st.erasing||!st.erasing.pushed){st.undo.push(snapD);if(st.erasing)st.erasing.pushed=true}render();return}}const sp=D.sp;{const n=st.strokes.length;st.strokes=st.strokes.filter(s=>!(s.pg===pi&&s.p.some(q=>Math.hypot(q[0]-x,q[1]-y)<sp*1.2)));if(st.strokes.length!==n)drawInk(pi)}if(pi===0&&y<TY+10&&(D.tink||[]).length){const i=D.tink.findIndex(t=>t.some(q=>Math.hypot(q[0]-x,q[1]-y)<sp*1.2));if(i>=0){if(!st.erasing||!st.erasing.pushed){push();if(st.erasing)st.erasing.pushed=true}D.tink.splice(i,1);render()}return}const h=HIT.filter(h=>h.pg===pi&&Math.abs(h.x-x)<sp*1.1&&y>h.y0-sp*1.1&&y<h.y1+sp*1.1).sort((a,b)=>Math.abs(a.x-x)-Math.abs(b.x-x))[0];if(!h)return;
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
async function exportPNG(kk){const prev=st.sel;st.sel=null;PAGES=layout();POS=new Map();const out=[];for(let i=0;i<PAGES.length;i++){const c=document.createElement("canvas"),k=kk||3;c.width=Math.round(PW*k);c.height=Math.round(PH*k);
    HIT=[];drawPage(c.getContext("2d"),i,k,true);out.push(await new Promise(r=>c.toBlob(r,"image/png")))}st.sel=prev;return out}

/* ---------- UI ---------- */
let toastT=null;function toast(t){const el=W&&W.querySelector(".se-toast");if(!el)return;el.textContent=t;el.hidden=false;clearTimeout(toastT);toastT=setTimeout(()=>el.hidden=true,2200)}
function syncInfo(){if(!W)return;const e=selEv();W.querySelector(".se-info").textContent=e?`${st.sel.m+1}마디 · ${e.r?"쉼표":"음표"} ${DNAME[e.d]}${e.dot?" (점)":""}`:st.sel?`${st.sel.m+1}마디 선택 · 마디 추가는 이 뒤에 들어가요`:`마디 ${D.measures.length}개`}
function syncUI(){if(!W)return;requestAnimationFrame(()=>{try{place2()}catch(e){}});W.querySelectorAll("[data-d]").forEach(b=>b.classList.toggle("on",b.dataset.d===st.dur));
  W.querySelector("[data-a=dot]").classList.toggle("on",st.dot);W.querySelector("[data-a=rest]").classList.toggle("on",st.rest);
  W.querySelectorAll("[data-clef]").forEach(b=>b.classList.toggle("on",b.dataset.clef===D.clef));
  W.querySelectorAll("[data-mode]").forEach(b=>b.classList.toggle("on",b.dataset.mode===st.mode));W.querySelectorAll(".se-nonly").forEach(g=>g.hidden=st.mode!=="note");W.querySelectorAll(".se-donly").forEach(g=>g.hidden=st.mode!=="dyn");W.querySelectorAll(".se-aonly").forEach(g=>g.hidden=st.mode!=="art");W.querySelectorAll(".se-honly").forEach(g=>g.hidden=st.mode!=="hp");W.querySelectorAll("[data-art]").forEach(b=>b.classList.toggle("on",b.dataset.art===st.artT));W.querySelectorAll("[data-hp]").forEach(b=>b.classList.toggle("on",b.dataset.hp===st.hpT));W.querySelectorAll("[data-dyn]").forEach(b=>b.classList.toggle("on",b.dataset.dyn===st.dynT));[["sh",1],["fl",-1],["na",0]].forEach(([k,v])=>{const b=W.querySelector(`[data-a=${k}]`);if(b)b.classList.toggle("on",st.acc===v)});
  W.querySelector(".se-time").value=D.ts||D.time.join("/");W.querySelector(".se-key").value=String(D.key);
  W.querySelector(".se-mpl").textContent="한 줄 "+D.mpl+"마디";W.querySelector(".se-gap").textContent=D.gap;W.querySelector(".se-spn").textContent=D.sp;W.querySelector(".se-zm").textContent=Math.round(st.zoom*100)+"%";syncInfo()}
const CSS=`
.se-wrap{position:fixed;inset:0;z-index:24;box-shadow:0 0 0 1px var(--line,#2C2C31);background:var(--bg,#0B0B0C);color:var(--ink,#eee);display:flex;flex-direction:column;font-family:Pretendard,system-ui,sans-serif;-webkit-user-select:none;user-select:none}
.se-bar{display:flex;flex-wrap:wrap;align-items:center;gap:6px;padding:7px 10px;background:var(--pane,#151517);border-bottom:1px solid var(--line,#2C2C31)}
.se-tools{padding-top:6px;background:var(--bg,#0B0B0C)}.se-l{align-self:center;font-size:11px;opacity:.7;padding-right:4px;white-space:nowrap}.se-wrap .grp{flex:none}.se-wrap [hidden]{display:none!important}.se-wrap .dy{font:italic 800 16px 'Times New Roman',Georgia,serif}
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
.se-num{min-width:22px;text-align:center;font-weight:800;font-size:12px;white-space:nowrap;align-self:center}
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
  <span class="grp" title="마디 간격 — +를 누르면 마디가 넓어지고 한 줄에 마디 수가 줄어요"><button data-a="mw-">−</button><span class="se-num se-mpl">한 줄 4마디</span><button data-a="mw+">+</button><small class="se-l">마디 간격</small></span>
  <span class="grp" title="줄 간격"><button data-a="gap-">−</button><span class="se-num se-gap">8</span><button data-a="gap+">+</button><small class="se-l">줄 간격</small></span>
  <span class="grp" title="오선 크기"><button data-a="sp-">−</button><span class="se-num se-spn">8</span><button data-a="sp+">+</button><small class="se-l">오선 크기</small></span>
  <span class="se-sp"></span>
  <button data-a="folder" title="악보를 페이지로 넣고 보관함 폴더에 저장">폴더에 저장</button>
  <button data-a="done" class="pri" title="닫기 — 악보는 자동으로 페이지에 남아요">닫기</button>
 </div>
 <div class="se-bar se-tools">
  <span class="grp"><button data-mode="pen" title="펜슬로 그리면 음표로 바뀌어요">✏️ 펜</button><button data-mode="note" title="고른 음표를 톡 찍어 넣어요">🎵 음표 찍기</button><button data-mode="dyn" title="셈여림 기호를 톡 찍어 넣어요">𝆑 셈여림</button><button data-mode="art" title="음표를 톡: 악센트·스타카토">&gt; 악센트</button><button data-mode="hp" title="크레셴도: 누른 채 끌어 길이를 정해요">&lt; 크레셴도</button><button data-mode="txt" title="악보 위에 글자 메모">T 메모</button><button data-mode="er" title="문지르면 음표가 지워져요">🧽 지우개</button></span>
  <span class="grp se-donly">${DYNS.map(t=>`<button data-dyn="${t}" class="dy">${t}</button>`).join("")}</span>
  <span class="grp se-aonly"><button data-art="acc" title="악센트">&gt; 악센트</button><button data-art="stac" title="스타카토">• 스타카토</button></span>
  <span class="grp se-honly"><button data-hp="cresc" title="크레셴도">&lt; 크레셴도</button><button data-hp="dim" title="디크레셴도">&gt; 디크레셴도</button></span>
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
    if(b.dataset.dyn){st.dynT=b.dataset.dyn;syncUI();return}
    if(b.dataset.art){st.artT=b.dataset.art;syncUI();return}
    if(b.dataset.hp){st.hpT=b.dataset.hp;syncUI();return}
    if(b.dataset.clef){push();D.clef=b.dataset.clef;st.sel=null;syncUI();render();return}
    if(b.dataset.mode){st.mode=b.dataset.mode;st.rest=false;syncUI();toast({pen:"펜: 오선 위에 음표를 그리세요 · 맨 위 가로선 위에는 제목을 쓰세요",note:"음표 찍기: 음표를 고르고 넣을 자리를 톡",dyn:"셈여림: 기호를 고르고 오선 아래 넣을 자리를 톡",art:"악센트: 고르고 음표를 톡 (한 번 더 톡 하면 빠져요)",hp:"크레셴도: 시작점을 누른 채 오른쪽으로 끌어요 · 있는 것은 끝을 잡고 끌면 길이가 바뀌어요",txt:"메모: 글자를 넣을 자리를 톡 (있는 메모를 톡 하면 고쳐요)",er:"지우개: 지울 음표를 문지르세요"}[st.mode]);return}
    const z=(k,lo,hi,d)=>()=>{const v=D[k]+d;if(v<lo||v>hi)return;push();D[k]=v;syncUI();render()};
    ({done:()=>close(true),folder:()=>close(true,"folder"),undo,redo,dot:togDot,rest:togRest,sh:()=>nextAcc(1),fl:()=>nextAcc(-1),na:()=>nextAcc(0),up:()=>move(1),dn:()=>move(-1),del,madd:addMeasure,mdel:delMeasure,
      "mw+":z("mpl",1,8,-1),"mw-":z("mpl",1,8,1),"gap-":z("gap",4,20,-1),"gap+":z("gap",4,20,1),"sp-":z("sp",5,12,-1),"sp+":z("sp",5,12,1),zi:()=>zoomTo(st.zoom*1.25),zo:()=>zoomTo(st.zoom/1.25)}[a]||(()=>{}))()});
  w.querySelector(".se-time").onchange=e=>{push();const t=TIMES.find(x=>x[0]===e.target.value);D.ts=t[0];D.time=t[2].slice();render()};
  w.querySelector(".se-key").onchange=e=>{push();D.key=+e.target.value;render()};
  return w}
function onKey(e){if(!W)return;const t=e.target;if(t&&(t.tagName==="TEXTAREA"||t.tagName==="INPUT"||t.tagName==="SELECT"||t.isContentEditable)){if(e.key==="Enter"&&t.tagName!=="TEXTAREA"&&t.blur)t.blur();e.stopImmediatePropagation();return}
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
/* 초기화 while drawing: back to the first setting (empty treble-clef score), undo can bring it back */
/* a fresh, empty score for a page made here, drawn without opening the editor */
SE.blankPNG=async function(old){const keep=D,kp=PAGES,kpos=POS,kh=HIT;D=blank("treble");if(old&&old.id)D.id=old.id;fixD();let blobs;try{blobs=await exportPNG(1.6)}finally{}const data=D;D=keep;PAGES=kp;POS=kpos;HIT=kh;return{blobs,data:JSON.parse(JSON.stringify(data))}};
SE.reset=function(){if(!W)return;push();const id=D.id;D=blank("treble");D.id=id;st.sel=null;st.lastM=null;st.strokes=[];st.recent=[];syncUI();render();toast("처음 상태(높은음자리표)로 돌렸어요 · 되돌리기로 살릴 수 있어요")};
SE.isOpen=()=>!!W;SE.close=close;
let rsT=null;const onRs=()=>{clearTimeout(rsT);rsT=setTimeout(()=>{place2();render()},150)};
function place2(){if(!W||!OPT.frame)return;const r=OPT.frame();Object.assign(W.style,{left:r.left+"px",top:r.top+"px",width:r.width+"px",height:r.height+"px",right:"auto",bottom:"auto"});
  /* the round 전체보기 button stays where it is: bars that run under it leave room on the right */
  W.querySelectorAll(".se-bar").forEach(b=>b.style.paddingRight="");const cov=OPT.cover&&OPT.cover();if(!cov)return;
  for(const b of W.querySelectorAll(".se-bar")){const br=b.getBoundingClientRect();if(br.top<cov.bottom+4&&br.bottom>cov.top&&cov.left<br.right){b.style.paddingRight=Math.round(br.right-cov.left+10)+"px"}}}
SE.open=async function(opt){OPT=opt||{};D=opt.data?JSON.parse(JSON.stringify(opt.data)):blank("treble");fixD();st.sel=null;st.undo=[];st.redo=[];st.strokes=[];st.cur=null;st.rest=false;
  if(!fontOK){try{const f=new FontFace("SEMusic",`url(${new URL((opt.base||"kc/")+"NotoMusic.woff2",location.href).href})`);await f.load();document.fonts.add(f);fontOK=true}catch(e){console.warn("music font",e)}}
  W=build();document.body.appendChild(W);place2();bindPinch(W.querySelector(".se-pages"));addEventListener("keydown",onKey,true);addEventListener("resize",onRs);syncUI();requestAnimationFrame(render);
  if(!opt.data||opt.fresh)setTimeout(()=>live(true),400);
  toast(opt.data?"이어서 고쳐요 · 닫으면 자동으로 페이지에 남아요":"펜슬로 음표를 그려 보세요 · 틀린 음표는 X로 그으면 지워져요")};
SE._t={stemEnds:pi=>stemEnds(pi),midiOf:q=>midiOf(q),sound:e=>sound(e),get D(){return D},set D(v){D=v},st,recognise,render,layout,get HIT(){return HIT},get PAGES(){return PAGES},place,exportPNG};
})();
