const C="just-pdf-v423";
const CORE=["./","./index.html","./manifest.webmanifest","./jn3-icon-180.png","./jn3-icon-192.png","./jn3-icon-512.png",
"https://cdnjs.cloudflare.com/ajax/libs/pdf.js/3.11.174/pdf.min.js","https://cdnjs.cloudflare.com/ajax/libs/pdf.js/3.11.174/pdf.worker.min.js",
"https://cdnjs.cloudflare.com/ajax/libs/pdf-lib/1.17.1/pdf-lib.min.js","https://cdn.jsdelivr.net/npm/pretendard@1.3.9/dist/web/static/pretendard.min.css"];
self.addEventListener("install",e=>{e.waitUntil(caches.open(C).then(c=>Promise.all(CORE.map(u=>c.add(new Request(u,{mode:u.startsWith("http")?"no-cors":"same-origin"})).catch(()=>{})))));self.skipWaiting()});
self.addEventListener("activate",e=>{e.waitUntil(caches.keys().then(ks=>Promise.all(ks.filter(k=>k!==C).map(k=>caches.delete(k)))));self.clients.claim()});
/* opening the app: always the newest page, straight from GitHub (the "?fresh" skips GitHub's few-minute CDN copy);
   if the network is slow or gone, the saved copy opens after 3.5 s instead of waiting */
const putIdx=r=>{if(r&&r.ok){const cp=r.clone();caches.open(C).then(c=>c.put("./index.html",cp))}return r};
self.addEventListener("fetch",e=>{if(e.request.method!=="GET")return;const u=new URL(e.request.url);
 if(u.origin===location.origin){
  const nav=e.request.mode==="navigate"||u.pathname.endsWith("/")||u.pathname.endsWith("/index.html");
  if(nav){const net=fetch(new URL("index.html?fresh="+Date.now(),self.registration.scope).href,{cache:"no-store"}).then(putIdx);
   e.respondWith(Promise.race([net.then(r=>r.ok?r:Promise.reject()),new Promise(res=>setTimeout(()=>res(null),3500))])
    .then(r=>r||caches.match("./index.html").then(c=>c||net)).catch(()=>caches.match("./index.html").then(c=>c||net)));return}
  /* other files of the app (sounds, fonts, key-change tools): the saved copy at once, refreshed quietly in the background */
  e.respondWith(caches.open(C).then(c=>c.match(e.request).then(hit=>{const net=fetch(e.request,{cache:"no-cache"}).then(r=>{if(r&&r.ok)c.put(e.request,r.clone());return r});if(hit){net.catch(()=>{});return hit}return net})));return}
 /* only the code libraries are kept; live data (함께 편집) always goes straight to the network */
 if(!/(^|\.)(cdnjs\.cloudflare\.com|cdn\.jsdelivr\.net)$/.test(u.hostname))return;
 e.respondWith(caches.match(e.request).then(r=>r||fetch(e.request).then(res=>{const cp=res.clone();caches.open(C).then(c=>c.put(e.request,cp));return res})))});
