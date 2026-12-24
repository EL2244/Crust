// the price rule under load, with an example payment for trie updates. usage: node load.js
let g,w,at;const Z=Buffer.alloc(16384),seed=n=>{const k=Buffer.alloc(16);k.writeUInt32LE(n);g=require("crypto").createCipheriv("aes-128-ctr",k,Buffer.alloc(16));at=Z.length};seed(12345);
const R=()=>{if(at==Z.length)w=g.update(Z),at=0;at+=4;return w.readUInt32LE(at-4)/2**32};// uniform in [0,1), from AES in counter mode
const price=(e,bm,B)=>{const W=64*B,q=Math.floor(e/W),r=e%W;return Math.floor(bm*2**q*(W+r)/W)};
// exact step bounds
{let up=0,dn=0,r48=0,r64=0,bad=0;for(const bm of [8,10,500,4000])for(const B of [2,7,100]){const W=64*B;for(let e=0;e<6*W;e++){const b=price(e,bm,B);
 up=Math.max(up,price(e+8*B,bm,B)-b-Math.floor(b/8));dn=Math.max(dn,b-price(Math.max(0,e-8*B),bm,B)-Math.floor(b/8));
 if(price(e+48*B,bm,B)>2*b)bad++;r48=Math.max(r48,price(e+48*B,bm,B)/b);r64=Math.max(r64,price(e+64*B,bm,B)-2*b)}}
 console.log("step over floor(b/8): up",up,"down",dn,"max ratio48",r48.toFixed(3),"bad",bad,"b(+64)-2b max",r64)}
// fluid model; unit b_min=4000,B=10000. strat of miner A: honest|empty|fill|displace; example payment: a miner that carries trie updates earns b_min/16 a key, for at most 8 keys a cell, out of the burn
function run(o){const B=10000,bm=4000,N=o.N??20000,warm=o.warm??4000;let e=0,bh=[],Q=new Map(),ripeQ=[],ripe=o.backlog??0;
 let st={arr:0,lost:0,mined:0,rev:0,lb:0,lb2:0,n:0,att:0,maxripe:0,burnneg:0,clear:-1,lastloss:-1,bmax:0};
 for(let t=0;t<N;t++){const dt=-Math.log(1-R());const h=Math.max(0,Math.floor((t-11)/8)*8);const b=bh[h]??bm;
  const l0=(typeof o.l0=="function"?o.l0(t):o.l0);const a=dt*l0*B/2*Math.pow(b/bm,-o.eps);
  let x=Q.get(h)??[0,0];x[0]+=a;const fl=o.flood?o.flood(t)*B*dt:0;x[1]+=fl;Q.set(h,x);
  const on=t>=warm;if(on)st.arr+=a;
  for(const[k,v]of Q)if(k<t-64){if(on){st.lost+=v[0];if(v[0]>1)st.lastloss=t}Q.delete(k)}
  const A=R()<o.a;const free=!A&&R()<(o.f??0)/(1-o.a);let tot=0;for(const v of Q.values())tot+=v[0]+v[1];
  let room=B,own=0;if(free||A&&o.s=="empty")room=0;if(A&&o.s=="displace"){room=0;own=B}
  const take=Math.min(room,tot),fr=tot?take/tot:0;let fee=0;
  for(const[k,v]of Q){const p=2*(bh[k]??bm);if(on){st.mined+=v[0]*fr;st.att+=v[1]*fr*p}fee+=(v[0]+v[1])*fr*p;v[0]*=1-fr;v[1]*=1-fr}
  if(A&&o.s=="fill")own=B-take;
  let pm=1e18;for(let k=h;k>=t-64&&k>=0;k-=8)pm=Math.min(pm,bh[k]??bm);if(pm>1e17)pm=bm;
  const n=take+own;fee+=own*2*pm;ripeQ.push(2*n);if(ripeQ.length>128)ripe+=ripeQ.shift();
  const carry=A?o.ca:(R()<(o.co??0));let k=0;if(carry){k=Math.min(Math.floor(Math.min(ripe,4*B+262144)/256),Math.ceil(8*n/256))*256;ripe-=k}
  if(fee-n*bm-Math.min(k,8*n)*bm/16<-1e-3)st.burnneg++;
  if(A&&on)st.rev+=n*bm+Math.min(k,8*n)*bm/16-own*2*pm;
  e=Math.max(0,e+2*Math.round(n)-B);bh[t]=price(e,bm,B);
  if(on){const l=Math.log(bh[t]/bm);st.lb+=l;st.lb2+=l*l;st.n++;st.maxripe=Math.max(st.maxripe,ripe);st.bmax=Math.max(st.bmax,bh[t]/bm)}
  if(st.clear<0&&ripe<50*B)st.clear=t}
 const m=st.lb/st.n;return{b:+Math.exp(m).toFixed(2),sd:+Math.sqrt(Math.max(0,st.lb2/st.n-m*m)).toFixed(3),lost:+(st.lost/st.arr).toFixed(4),rev:st.rev/st.n/bm/B,ripe:+(ripe/B).toFixed(1),maxripe:+(st.maxripe/B).toFixed(1),att:+(st.att/bm).toFixed(0),neg:st.burnneg,clear:st.clear,lastloss:st.lastloss,bmax:+st.bmax.toFixed(1)}}
const J=JSON.stringify;
console.log("stability, demand 4x target at floor");for(const eps of [.5,1,2,4,6,8])console.log(eps,J(run({l0:4,eps,a:0})));
console.log("cell-free share, l0=4 eps=1");for(const f of [.01,.1,.25,.33,.4,.49,.6])console.log(f,J(run({l0:4,eps:1,a:0,f,N:60000,warm:20000})));
console.log("step 0.5->10x at t=1000, eps 1");for(const f of [0,.1,.25,.33,.49])console.log(f,J(run({l0:t=>t<1000?.5:10,eps:1,a:0,f,N:9000,warm:1000})));
console.log("share lost by cell-free share, five seeds");for(const f of [0,.1,.25,.33,.4,.49]){const o=[],p=[];for(const sd of [1,2,3,4,5]){seed(sd);o.push(run({l0:4,eps:1,a:0,f,N:40000,warm:20000}).lost);seed(sd);let r=run({l0:t=>t<1000?.5:10,eps:1,a:0,f,N:9000,warm:3000});p.push(r.lost)}console.log(f,o.join(" "),"| lost from 2000 blocks after a 20x step",p.join(" "))}
{let g=-1e9;for(let n=0;n<200;n++)for(let k=0;k<=2048;k+=16)for(let j=1;j<70;j++)g=Math.max(g,(Math.min(k,8*(n+j))-Math.min(k,8*n))/16/j+1/8-1);console.log("best marginal stuffing gain per own cell, b_min units",g)}
{const pb=(e,bm,B)=>{const W=64n*B;return bm*(1n<<(e/W))*(W+e%W)/W},em=(bm,B)=>{let q=0n;while(bm<<(q+1n)<1n<<36n)q++;return q*64n*B};let bad=0;const C=[[8n,7174445n],[14n,7174445n],[4000n,9833n],[2000n,15000n],[(1n<<36n)-2n,1n]];
for(let i=0;i<200000;i++){const[bm,B]=C[i%5],M=em(bm,B),e=BigInt(Math.floor(R()*(Number(M)+1))),mn=(x)=>x>M?M:x,b=pb(e,bm,B);if(b<bm||b>=1n<<36n||pb(mn(e+8n*B),bm,B)>b+b/8n+1n||pb(mn(e+48n*B),bm,B)>2n*b||pb(mn(e+64n*B),bm,B)>2n*b+1n)bad++;
 const[m2,B2]=C[Math.floor(R()*5)],M2=em(m2,B2);let lo=0n,hi=M2;while(lo<hi){const m=(lo+hi)/2n;pb(m,m2,B2)>=b?hi=m:lo=m+1n}const b2=pb(lo,m2,B2);if(b2<m2||b2>=1n<<36n||(lo<M2&&b2<b))bad++}console.log("BigInt bounds and seams, 200000 draws, bad",bad)}
console.log("strategies: net fee revenue of A / honest");
for(const[l0,eps,bk,co]of[[.2,1,0,1],[.2,1,1e12,0],[.9,.2,0,0],[.9,.2,1e12,0],[4,1,0,1],[4,1,1e12,0]])for(const a of [.01,.1,.25,.33,.49]){let o={};let h;for(const st of["honest","empty","fill","displace"]){seed(777);const r=run({l0,eps,a,s:st,ca:true,co,backlog:bk,N:30000});if(st=="honest")h=r.rev;o[st]=[+(r.rev/h).toFixed(2),r.b,r.lost,r.neg]}
 seed(777);o.nocarry=+(run({l0,eps,a,s:"honest",ca:false,co,backlog:bk,N:30000}).rev/h).toFixed(2);console.log(l0,eps,bk,co,a,J(o))}
console.log("window vs carrier share (load at 0.9 target); ripe in units of B keys");for(const a of [.01,.1,.2,.25,.3,.33,.49,.999]){const r=run({l0:.9,eps:1,a,s:"honest",ca:true,N:40000});const q=run({l0:.9,eps:1,a,s:"honest",ca:true,N:200000,backlog:9000*10000});console.log(a,r.ripe,r.maxripe,"backlog 10000 blocks clears at",q.clear)}
seed(12345);console.log("flood: attacker broadcasts xB cells a block for L blocks, honest 0.5 target inelastic");for(const x of [1,3,10])for(const L of [64,256,512]){const r=run({l0:.5,eps:0,a:0,flood:t=>t>=1000&&t<1000+L?x:0,N:1000+L+64,warm:1000});console.log(x,L,"cost in b_min",r.att,"lost",r.lost,"bmax",r.bmax)}
console.log("square-wave vs steady: mean price paid per cell at mean load = target, centred on e=4W; lag, period, ratio");for(const lag of [18,64])for(const P of [16,64,128,256]){const B=1000;let e=0,h=[],c=0,n=0;const e0=64*B*4;e=e0-P/4*B;for(let t=0;t<P*40;t++){const f=(t%P)<P/2;if(t>=P*4+64){if(f){let pm=1e18;for(let k=Math.floor((t-11)/8)*8;k>=t-lag;k-=8)pm=Math.min(pm,h[k]);c+=pm;n++}}e+=f?B:-B;h[t]=price(e,4000,B)}console.log(lag,P,(c/n/price(e0,4000,B)).toFixed(3))}
