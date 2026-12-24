// The bound for set W term by term, tuned by random search. Ideal-model readings. Run: node term_count.js
const P=x=>Math.pow(2,x), lg=Math.log2, sq=Math.sqrt;
function lgf(n){let s=0;for(let i=2;i<=n;i++)s+=lg(i);return s}
const lgC=(n,k)=>lgf(n)-lgf(k)-lgf(n-k);
const k=13312,k0=1664,m=1679,A=18366,L=63488,Lb=11,tt=62,b=[18,18,18,18,18,18,20],F=P(128);
const eps=[P((m+1)*(lg(38)-32)+lgC(L,k+2*m+1)-lgC(A-m-1,k+m)),8/F,315/F,155/F,635/F,(k0+16*m)/F,Math.pow((A-1)/L,tt)];
const ehat=Math.max(...eps.map((e,i)=>e*P(-b[i]))), sb=b.reduce((s,x)=>s+P(x),0);
const SETS={W134:{hd:472,hw:480,e:-134},narrow:{hd:456,hw:480,e:-134}};
const LOADS={caps:{N:P(38),TR:P(70)},time:{N:P(34),TR:P(57.3)}};
const mul=(K,a)=>[K*a[0],K*a[1]], add=(...v)=>v.reduce((s,a)=>[s[0]+a[0],s[1]+a[1]]);
function rd(c){ // returns col(t,j), clp(t1,t2,j)
  const lay=c.D>0, pc=P(-c.cap), w=c.w||1, l9=512;
  const a2Y=(t,p)=>lay?3*t[1]*t[1]*t[0]*p:4/3*t[0]*t[0]*t[0]*p;
  const cY=(t1,t2,p)=>{const B=sq(a2Y(t1,p)+2*p),u=3.03*(t2[1]+1)*sq(p);return B*B+6*B*u+3*u*u};
  const aM=(t,p)=>lay?t[1]*sq(t[0]+w)*(2.47*sq(p+pc)+3.52*sq(l9*pc)):sq(1.34*(p+pc))*t[0]*sq(t[0]);
  const uM=(t1,t2,p)=>{if(lay)return (t2[1]+w)*(3.1*sq(p)+2.53*sq(3*l9*(t1[0]+t2[0]+w)*pc));
    const B=p+t1[0]*pc;return 1.74*(2/3)*(B/pc)*sq(B)*Math.expm1(1.5*Math.log1p(t2[0]*pc/B))};
  const cM=(t1,t2,p)=>{const a=aM(t1,p),u=uM(t1,t2,p);return a*a+6*a*u+3*u*u};
  switch(c.rd){
   case'R':return{col:(t,j)=>a2Y(t,P(-j)),clp:(a,b,j)=>Math.pow(a[0]+b[0],1.5)*P(-j/2)};
   case'Y':return{col:(t,j)=>a2Y(t,P(-j)),clp:(a,b,j)=>cY(a,b,P(-j))};
   case'M':return{col:(t,j)=>aM(t,P(-j))**2,clp:(a,b,j)=>cM(a,b,P(-j))};
   case'M2':return{col:(t,j)=>aM(mul(2,t),P(-j))**2,clp:(a,b,j)=>{const s=mul(2,add(a,b));return cM(s,s,P(-j))}};
  }}
function Lv(R,y,t,j){let best=[Infinity];const mm=Math.floor(sq(3*y/4+1)/2);
  const f=x=>{const B=(4*x*x-1)/(3*y),w=1/(B*(1-1.1*B)),T=mul(2*x-1,t),v=w*R.col(T,j);if(v<best[0])best=[v,T,w,x]};
  for(let x=1;x<mm;x=Math.max(x+1,Math.floor(x*1.02)))f(x);f(mm);return best}
function cfg(o){const c={u:8,sf:26,cap:512,h:512,nm:254,cell:256,D:0,Y:0,...SETS[o.set],...LOADS[o.load],...o};return c}
function lev(c,R,tK,rows){const N=c.N;
  const a=Lv(R,16*N,mul(2,tK),c.h),w=Lv(R,4*N,mul(2,tK),c.hw),x1=Lv(R,N*N/2,mul(2,tK),c.h),x2=Lv(R,4*sq(N),mul(2.5*sq(N),tK),c.h);
  const x=x1[0]<x2[0]?x1:x2, out=[['Lv16N h',a,'h'],['Lv2N hw',w,'hw'],[x===x1?'LvN2/2 h':'Lv4rtN h',x,'h']];
  if(rows)for(const[n,r,ty]of out)rows.push({n,ty,t1:r[1][0],w:r[2],v:r[0],m:r[3]});
  return out.reduce((s,r)=>s+r[1][0],0)}
// p: x(lg), l,e,g,z,J,d(lg),B(lg b),C,C2
function bound(c,p,q,rows){
  const N=c.N,Y=c.Y,lay=c.D>0,rt=c.route,read=rt[0]=='r'||rt=='p';
  const x=P(p.x),l=p.l,e=p.e,z=p.z,J=p.J,d=P(p.d),C=p.C,C2=p.C2,cc=1+e/l;
  if(p.x<40||l<=0||e<=0||p.g<=0||z<=0||J<1||p.d>=0||p.B>-2||C<1||C2<1)return Infinity;
  if(cc>4&&rt!='p')return Infinity;
  const e1=e+P(-10),e2=e1+p.g,z1=tt*Math.pow(1.63,-J),z0=1-e2-z1-z-P(-9);
  if(z0<=0||z/(2.25*J*L)>z1/tt/1000)return Infinity;
  const Ts=q+N*P(c.sf)+P(37)+Y,Q=q+N*P(22.5)+Y,qq=lay?sq(q*c.D):q;
  if(lay)c.w=Math.max(q/c.D,c.TR/P(38),(Ts-q)/P(55));
  const R=(lay||!c._R)?(c._R=rd(c)):c._R;
  const T=mul(c.u,lay?[Ts,qq+sq((Ts-q)*P(55))]:[Ts,Ts]),Tp=add(T,mul(c.u,lay?[c.TR,P(19)*sq(c.TR)]:[c.TR,c.TR]));
  const s0=c.u*Math.PI/2*P(128),tK=add([s0,s0],mul(5,Tp));
  const La=2*qq+sq(N*sb+7*N+Y),Lp=2*qq+sq(N*P(22.5)+Y),p0=P(-c.cell),G=rt=='p'?N:1;
  let eZ,eZp,cons;
  if(lay){const S2=(qq+sq((Q-q)*P(55)))**2,Qb=B=>Math.min(1,P(1-B/2)*(1+P(-B/4-.5))**2)*Q,Ll=(P(15.5)+P(13.5))**2;
    eZ=Math.min(64*Q*Q,66*S2)*G*p0*Qb(18);eZp=Math.min(64*8192*Q*Q,80*Ll*S2)*p0*Qb(4);cons=(4*Q+64*S2*Q)*p0}
  else{eZ=64*G*Q*Q*Q*p0;eZp=64*8192*Q*Q*Q*p0;cons=(4*Q+29*Q*Q*Q)*p0}
  const kap=(Lp*P(c.e/2)+sq(eZp))**2+cons;
  let eb=0,sg=0,sig=0,mg=0,mG=0;const ga=[];
  for(let i=0;i<7;i++){const g=1+sq(x*eps[i]/(1+l));ga.push(g);sg+=g;sig+=i*g;mg=Math.max(mg,g);mG=Math.max(mG,sq(x*eps[i]*(1+l)));
    eb=Math.max(eb,P(-b[i])*((sq(eps[i])+sq((1+l)/x))**2+(read&&i==5?1/x:0)))}
  let tmin=1,tmax=0;for(let i=0;i<7;i++){const t=P(b[i])*eb/ga[i];tmin=Math.min(tmin,t);tmax=Math.max(tmax,t)}
  if(tmax>P(-20))return Infinity;
  const xb=x+4+mG,K0=Math.ceil(1.25/Math.asinh(sq(tmin)))+2,n=16*Math.ceil(Math.log(36/d)/(Math.asin(sq(e2/xb))-Math.asin(sq(e1/xb)))/16);
  const U=mul(2*sq(xb),T),tF=mul(3.55*J*J*L/z+4096*(J+2),U),tC=mul(9*n/8+4,T),f2=mul(12.7*J*L/z,U),ent=add(tC,mul(2,Tp));
  let s=0;const row=(n,ty,t1,t2,w,v)=>{s+=w*v;if(rows)rows.push({n,ty,t1:t1&&t1[0],t2:t2&&t2[0],w,v:w*v})};
  const we=1.002/e,e1t=mul(2,Tp),e2t=mul(2*K0+2,T);
  row('main','',0,0,1,we*1.0274*La*La*eb);row('kappa','',0,0,1,kap);row('epsZ','cell',0,0,1,we*1.0274*eZ*mg);
  if(rows)rows.push({n:'(kappa p0 part)',ty:'cell',w:1,v:eZp+cons,x:1});
  row('Col254','nm',Tp,0,1,R.col(Tp,c.nm));
  row('entry hd','hd',e1t,e2t,we*N*sg,R.clp(e1t,e2t,c.hd));
  row('entry h','h',e1t,e2t,we*N*sig,R.clp(e1t,e2t,c.h));
  const y=read?N*cc:N, mm=Math.max(1,Math.floor(sq((3*y*P(p.B)+1)/4))),B=(4*mm*mm-1)/(3*y),W0=-Math.expm1(C*Math.log1p(-B*(1-1.1*B))),den=(1-d)*z0*W0;
  if(!read){const T2=add(mul(2*C*mm,tK),tC,tF);
    row('fill','h',T2,f2,cc*1.63*J*Lb/den,R.clp(T2,f2,c.h));row('find','h',add(T2,Tp,tK),0,4*cc/den,R.col(add(T2,Tp,tK),c.h));row('delta','',0,0,cc/den,d)}
  else{const T2=add(mul(2*C*mm,ent),tF),j=rt=='p'?c.hw:c.h;
    row('fill','h',T2,f2,1.63*J*Lb/den,R.clp(T2,f2,c.h));row('find',rt=='p'?'hw':'h',add(T2,Tp),0,1/den,R.col(add(T2,Tp),j));row('delta','',0,0,C*B*y/den,d)}
  if(rt=='b'||rt=='rb'||rt=='p'){const B2=1/Math.max(4,2*cc),W2=rt=='p'?1-Math.pow(1-B2*(1-1.1*B2),C2):1-Math.pow(.82,C2),dn=(1-d)*z0*W2,T2=add(mul(2*C2,ent),tF);
    row("fill'",'h',T2,f2,1.63*J*Lb/dn,R.clp(T2,f2,c.h));row("find'",'hw',add(T2,Tp),0,1/dn,R.col(add(T2,Tp),c.hw));row("delta'",'',0,0,C2/dn,d+(rt=='p'?P(-63):0))}
  if(rt=='p'){row('Col8w','hw',Tp,0,1,R.col(Tp,c.hw));row('bind','',0,0,1,P(-63))}
  else{ if(rows)s+=lev(c,R,tK,rows); else{ if(c._lev===undefined)c._lev=lev(c,R,tK); s+=c._lev } }
  if(rows)rows.side={z0,z1,cc,lgn:lg(n),lgK0:lg(K0),tmin:lg(tmin),tmax:lg(tmax),h:z/(2.25*J*L),hmax:z1/tt/1000,W0,lgm:lg(mm),eb:lg(eb),ga,lgtK:lg(tK[0]),lgT:lg(T[0]),w:c.w};
  return s}
const FIX={x:116,l:.5,e:.7,g:.005,z:.2,J:15,d:-80,B:-2,C:4,C2:4};
let seed=+(process.env.SEED||1);const rn=()=>(seed=(seed*16807)%2147483647)/2147483647, gs=()=>sq(-2*Math.log(rn()))*Math.cos(6.2831853*rn());
function pert(p){const r={...p},s=P(-7*rn()),ks=['x','l','e','g','z','J','d','B','C','C2'];const all=rn()<.4;
  for(const k of ks){if(!all&&rn()>.25)continue;const g=gs()*s;
    if(k=='x')r.x+=3*g;else if(k=='d')r.d+=15*g;else if(k=='B')r.B=Math.min(-2,r.B+4*g);
    else if(k=='J'){if(rn()<.15)r.J+=rn()<.5?1:-1}else if(k=='C'||k=='C2'){if(rn()<.3)r[k]=Math.max(1,Math.round(r[k]*Math.exp(g)+(rn()<.5?1:-1)*(rn()<.3)))}
    else if(k=='e'){const t=r.e/(1-r.e)*Math.exp(g);r.e=t/(1+t)} else r[k]*=Math.exp(g)}
  if(r.l<r.e/3&&rn()<.7)r.l=r.e/3*1.0000001; return r}
function solve(f,tg,lo,hi){if(!(f(lo)<=tg))return -Infinity;for(let i=0;i<24;i++){const md=(lo+hi)/2;if(f(md)<=tg)lo=md;else hi=md}return lo}
const IT=+(process.env.IT||8000);
function least(f,v0,starts){let bb=[Infinity];for(const s of starts){let p=s,v=f(p,v0);for(let i=0;i<IT;i++){const r=pert(p),w=f(r,v0);if(w<=v){p=r;v=w}}if(v<bb[0])bb=[v,p]}return bb}
function tune(f,tg,v0,hi,p0){let bb=[-Infinity];for(const s of [p0,FIX]){let p=s,v=solve(y=>f(p,y),tg,v0,hi);if(v==-Infinity)continue;
  for(let i=0;i<IT;i++){const r=pert(p);if(f(r,v)<=tg){p=r;v=solve(y=>f(p,y),tg,v,Math.min(hi,v+8))}}if(v>bb[0])bb=[v,p]}return bb}
const ST=[FIX,{...FIX,x:90,e:.3,z:.3,J:12,B:-10},{...FIX,x:70,e:.2,z:.3,J:12,B:-20,C:1}];
const f2=x=>x===undefined||x===0?'-':isFinite(x)?x.toFixed(2):'none';
function line(o,tgs,mode){const c=cfg(o);let f,v0,hi;
  if(mode=='Y'){f=(p,y)=>{c.Y=P(y);return bound(c,p,P(60))};v0=0;hi=120}
  else if(mode=='L'){f=(p,y)=>bound(c,p,P(y)/c.D);v0=2*lg(c.D);hi=140}
  else{f=(p,y)=>bound(c,p,P(y));v0=0;hi=70}
  const lb=least(f,v0,ST);const r=tgs.map(t=>tune(f,P(t),v0,hi,lb[1]));
  console.log(JSON.stringify(o),r.map(x=>f2(x[0])).join(' '),'least',f2(lg(lb[0])))}
const RD=['R','Y','M','M2'];
console.log('-lg eps',eps.map(e=>f2(-lg(e))).join(' '),'lg ehat',f2(lg(ehat)));
for(const r of RD){const rows=[],s=bound(cfg({set:'W134',load:'caps',rd:r,route:'b'}),FIX,P(63),rows);
  console.log('fixed choice, q = 2^63,',r,'sum',s.toPrecision(3),'main/q2e',(rows[0].v/P(126)/ehat).toFixed(2),'| lg t1/t2/weight/term');
  console.log(rows.map(x=>x.n+':'+[x.t1&&lg(x.t1),x.t2&&lg(x.t2),lg(x.w)||undefined,lg(x.v)].map(f2).join('/')).join('; '))}
{const RF={...FIX,x:117,e:.75,g:.05,z:.1,d:-52,C:2},c=r=>cfg({set:'W134',load:'caps',rd:r,route:'rb'}),rows=[];bound(c('R'),RF,P(63),rows);
  console.log('read form at x = 2^117: sums',RD.map(r=>bound(c(r),RF,P(63)).toPrecision(3)).join(' '),'| lg time of Fill',f2(lg(rows.find(x=>x.n=='fill').t1)))}
console.log('routes a, b searched; ra, rb read; p pins. lg q at 1/2, 2^-10, 2^-20');
for(const[set,rs]of[['W134',['a','b','ra','rb','p']],['narrow',['b']]])for(const route of rs)for(const r of RD)line({set,load:'caps',rd:r,route},[-1,-10,-20]);
for(const r of RD)line({set:'W134',load:'time',rd:r,route:'b'},[-1,-10,-20]);
console.log('queries in D layers: lg qD at 1/2, 2^-10');
for(const r of['Y','M'])for(const D of[32,40,48])for(const route of['a','b'])line({set:'W134',load:'caps',rd:r,route,D:P(D)},[-1,-10],'L');
console.log('beside 2^60 queries: lg of the further honest steps at which the bound reaches 1/2');
for(const r of['R','M'])for(const route of['a','b'])line({set:'W134',load:'caps',rd:r,route},[-1],'Y');
console.log('other costs u of a step, or 2^sf steps a transaction: lg q at 1/2, 2^-10');
for(const r of['R','M2'])for(const o of[{u:64},{u:512},{sf:28}])line({set:'W134',load:'caps',rd:r,route:'b',...o},[-1,-10]);
