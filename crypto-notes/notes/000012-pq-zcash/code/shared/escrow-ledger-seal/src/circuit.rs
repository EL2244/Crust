// lane circuit, generic over the wire ring
use crate::base::*;use crate::field16::*;use std::arch::x86_64::*;
pub trait Cx{type T:Copy;fn w(&mut self,i:usize)->Self::T;fn k(&mut self,c:u32)->Self::T;fn x(&mut self,a:&Self::T,b:&Self::T)->Self::T;
 fn rot(&mut self,a:&Self::T,n:u32,mask:u32)->Self::T; // rotl(a,n)&mask
 fn bc(&mut self,a:&Self::T,b:u32)->Self::T;fn prod(&mut self,h:usize,a:&Self::T,b:&Self::T);fn lin(&mut self,h:usize,a:&Self::T);fn fin(&mut self,h:usize);
 fn gv(&mut self,h:usize,b:&Self::T,i:usize){let v=self.w(i);self.prod(h,b,&v);self.fin(h)}
 fn own(&mut self,h:usize)->Self::T{let o=self.w(h);self.lin(h,&o);self.fin(h);o}
 fn carry(&mut self,h:usize,_x:&Self::T,_y:&Self::T,_z:Option<&Self::T>)->Self::T{self.w(h)}fn acar(&mut self,h:usize,_x:&Self::T,_y:&Self::T,_z:&Self::T)->Self::T{self.w(h)}
 fn wm(&mut self,i:usize)->Self::T{self.w(i)}fn lnp(&mut self,h:usize,a:&Self::T,_n:&Self::T){self.lin(h,a)}fn ownm(&mut self,h:usize,m:u32){let o=self.w(h);let o=self.rot(&o,0,m);self.lin(h,&o);self.fin(h)}fn pin(&mut self,h:usize,p:&Self::T){let o=self.w(h);self.prod(h,p,&o);self.fin(h)}}
#[derive(Clone,Default,Debug)] pub struct Lay{pub b:usize,pub rt:usize,pub ne:usize,pub gw:usize,pub nfe:usize,pub xw:usize,pub p0:usize,pub hb:usize,pub o0:usize,pub t0:usize,pub td:usize,pub pq:usize,pub oq:usize,pub tq:usize,pub rg:usize,pub ad:usize,pub key:usize,pub sel:usize,pub on:usize,pub fe:usize,pub xs:usize,pub cw:usize,pub dv:usize,pub gd:usize,pub aa:usize,pub na:usize,pub x:usize,pub pw:usize,
 pub ha:usize,pub hq:usize,pub ca:usize,pub ks:usize,pub tw:usize,pub lf:usize,pub dg:usize,pub ac:usize,pub co:usize,pub ct:usize,pub tl:usize,pub nw:usize,pub ptw:usize,pub pm:usize,pub pv:usize,pub nvw:usize,pub nt:usize}
impl Lay{pub fn new(b:usize,rt:usize,ne:usize,gw:usize,xw:usize)->Lay{let mut l=Lay{b,rt,ne,gw,xw,nfe:b*rt-81,..Default::default()};let mut n=0;let mut al=|k:usize|{n+=k;n-k};
 l.p0=al(8);l.hb=al(16);l.o0=al(8);l.t0=al(1);l.td=al(1);l.pq=al(8);l.tq=al(1);l.rg=al(1);l.ad=al(1);l.oq=al(8);l.key=al(8+ne);l.on=al(1);l.fe=al(l.nfe);l.xs=al(2);l.cw=al(1);l.dv=al(1);l.gd=al(2*gw);l.aa=al(4);l.na=al(4);l.x=al(xw);l.pw=al(0);
 l.ha=al(8);l.hq=al(96);l.ca=al(5*CS);l.ks=al(550*b);l.tw=al(5);l.lf=al(1);l.sel=l.lf;l.ct=al(1);l.dg=al(3);l.ac=al(1);l.co=al(1);l.tl=al(1);l.nw=al(0);l.ptw=al(8);l.pm=al(1);l.nvw=b*rt+1;l.pv=al(l.nvw);l.nt=n.div_ceil(16)*16;l}
 pub fn h(&self,s:usize,j:usize)->usize{if s>0{self.hq+24*(s-1)+j}else if j<8{self.ha+j}else{self.hb+j-8}}
 /// pad word g -> (slot or 9, index)
 pub fn pd(&self,g:usize)->(usize,usize){if g<16{(0,g)}else if g<16+self.nfe{(9,self.fe+g-16)}else if g==16+self.nfe{(9,self.tl)}else{let q=g-17-self.nfe;(1+q/16,q%16)}}
 pub fn vhost(&self,g:usize)->usize{if g==self.b*self.rt{return self.dv}let(s,j)=self.pd(g);if s==9{j}else{self.h(s,8+j)}}}
/// carry words of one BLAKE3 call
pub const CS:usize=336;
pub const FM:[&[usize];4]=[&[2,4],&[3,5],&[0,2],&[1,2,3]];
const IV:[u32;4]=[0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A];const PM:[usize;16]=[2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8];
const GI:[[usize;4];8]=[[0,4,8,12],[1,5,9,13],[2,6,10,14],[3,7,11,15],[0,5,10,15],[1,6,11,12],[2,7,8,13],[3,4,9,14]];
#[inline(always)] fn add<C:Cx>(c:&mut C,h:&mut usize,x:&C::T,y:&C::T,cin:Option<&C::T>)->C::T{let co=c.carry(*h,x,y,cin);let mut ci=c.rot(&co,1,!1);if let Some(z)=cin{ci=c.x(&ci,z)}let a=c.x(x,&ci);let b=c.x(y,&ci);c.prod(*h,&a,&b);let l=c.x(&ci,&co);c.lin(*h,&l);c.fin(*h);*h+=1;c.x(&a,y)}
fn one<C:Cx>(c:&mut C,l:&Lay)->C::T{let s=c.w(l.on);c.bc(&s,16)}
fn pb<C:Cx>(c:&mut C,l:&Lay,b:u32)->C::T{let s=c.w(l.pm);c.bc(&s,b)}
fn ws<C:Cx>(c:&mut C,i:usize,n:usize)->Vec<C::T>{(i..i+n).map(|j|c.w(j)).collect()}
/// link gates of slot s against p
pub fn link<C:Cx>(c:&mut C,l:&Lay,s:usize,p:&[C::T]){let i=if s==0{8}else{8-2*s as u32};let h:Vec<C::T>=(0..24).map(|j|c.wm(l.h(s,j))).collect();let(dg,tt,pu)=(c.w(l.dg),c.w(l.dg+1),c.w(l.dg+2));
 let(b0,b1,t)=(c.bc(&dg,8+i),c.bc(&dg,9+i),c.bc(&tt,8+i));let(q0,q1,qt,q)=(c.bc(&pu,8+i),c.bc(&pu,9+i),c.bc(&pu,18+i),c.bc(&pu,19+i));
 let z=c.x(&q,&q0);let u0=c.x(&z,&q1);let(w3,w5)=(c.x(&q0,&qt),c.x(&q1,&qt));let z=c.x(&b0,&t);let u3=c.x(&z,&w3);let u4=c.x(&b1,&t);let u5=c.x(&t,&qt);let pi=pb(c,l,if s==0{3}else{2});
 for j in 0..4{let g=l.h(s,j);for(u,k)in[(&u0,0),(&u3,3),(&u4,4),(&u5,5)]{let z=c.x(&h[8+j],&h[4*k+j]);c.prod(g,u,&z)}let z=c.x(&h[8+j],&p[j]);c.lin(g,&z);c.fin(g);
  let g=l.h(s,4+j);for(u,k)in[(&w3,3),(&w5,5)]{let z=c.x(&h[4+j],&h[4*k+j]);c.prod(g,u,&z)}c.lin(g,&h[4+j]);if s<2{c.lin(g,&p[4+j])}else{let a=c.w(l.pq+4+j);let z=c.x(&a,&p[4+j]);c.prod(g,&pi,&z);let k=c.k(!0);let n=c.x(&pi,&k);c.lnp(g,&a,&n)}
  if j==3{let k=c.k(!0);let n=c.x(&pi,&k);let a=c.w(if s==0{l.fe}else{l.tl});let a=c.rot(&a,if s==0{24}else{32-8*s as u32},0xff000000);c.prod(g,&n,&a)}c.fin(g)}}
pub fn app<C:Cx>(c:&mut C,l:&Lay,s:usize)->Vec<C::T>{if s<2{let p=ws(c,if s==0{l.p0}else{l.pq},8);link(c,l,s,&p)}let o=one(c,l);let mut v:Vec<C::T>=(0..8).map(|j|c.w(l.h(s,j))).collect();let m:Vec<C::T>=(8..24).map(|j|c.w(l.h(s,j))).collect();
 for i in IV{let t=c.rot(&o,0,i);v.push(t)}let tw=c.w(l.tw+s);let(a,b)=(c.w(if s==0{l.t0}else{l.tq}),c.rot(&tw,6,63));let z=c.x(&a,&b);v.push(z);let mut z=c.rot(&tw,0,0x3ffffff);
 if s==0{let a=c.w(l.td);let a=c.rot(&a,0,0xffff);z=c.x(&z,&a);v.push(z);let f=c.w(l.lf);v.push(c.rot(&f,0,255));v.push(c.rot(&f,24,255))}else{v.push(z);v.push(c.rot(&o,0,64));v.push(c.rot(&o,0,27))}
 let mut h=l.ca+CS*s;let mut q:[usize;16]=std::array::from_fn(|i|i);
 for _ in 0..7{for(g,&[a,b,e,d])in GI.iter().enumerate(){for(z,r1,r2)in[(0,16,20),(1,24,25)]{v[a]=add(c,&mut h,&v[a],&v[b],None);v[a]=add(c,&mut h,&v[a],&m[q[2*g+z]],None);
  let t=c.x(&v[d],&v[a]);v[d]=c.rot(&t,r1,!0);v[e]=add(c,&mut h,&v[e],&v[d],None);let t=c.x(&v[b],&v[e]);v[b]=c.rot(&t,r2,!0);}}q=std::array::from_fn(|i|q[PM[i]])}
 let y:Vec<C::T>=(0..8).map(|j|c.x(&v[j],&v[j+8])).collect();if s%4==0{let o=if s==0{l.o0}else{l.oq};for j in 0..8{c.lin(o+j,&y[j]);c.own(o+j);}}else{link(c,l,s+1,&y)}y}
fn r64<C:Cx>(c:&mut C,a:&C::T,b:&C::T,n:u32)->(C::T,C::T){let(a,b,n)=if n>=32{(b,a,n-32)}else{(a,b,n)};if n==0{return(*a,*b)}let m=!0u32<<n;let(p,q,r,s)=(c.rot(a,n,m),c.rot(b,n,!m),c.rot(b,n,m),c.rot(a,n,!m));(c.x(&p,&q),c.x(&r,&s))}
fn trp<C:Cx>(c:&mut C,a:&[C::T])->Vec<C::T>{let mut p=a[..10].to_vec();for i in 10..50{p[i%10]=c.x(&p[i%10],&a[i])}let mut d=vec![];for x in 0..5{let(u,v)=r64(c,&p[2*((x+1)%5)],&p[2*((x+1)%5)+1],1);d.push(c.x(&u,&p[2*((x+4)%5)]));d.push(c.x(&v,&p[2*((x+4)%5)+1]))}
  let mut b=a.to_vec();for i in 0..25{let(x,y)=(i%5,i/5);let(u,v)=(c.x(&a[2*i],&d[2*x]),c.x(&a[2*i+1],&d[2*x+1]));let j=y+5*((2*x+3*y)%5);(b[2*j],b[2*j+1])=r64(c,&u,&v,RO[i])}
b}
pub fn kin<C:Cx>(c:&mut C,l:&Lay,s:usize)->Vec<C::T>{let o=one(c,l);let z=c.rot(&o,0,0);let mut a=ws(c,l.key,if s==0{8+l.ne}else{8});a.resize(50,z);let t=c.w(l.ct);let(u,k)=(c.rot(&t,0,0xffffff),c.rot(&o,0,(s as u32)<<14|32<<16));a[8+l.ne]=c.x(&u,&k);
 if s==0{a[33]=c.rot(&t,0,1<<31);a[41]=c.rot(&t,1,1<<31)}else{a[l.rt-1]=c.rot(&o,0,1<<31)}a}
pub fn kec<C:Cx>(c:&mut C,l:&Lay,s:usize){let o=one(c,l);let z=c.w(l.lf);let vo=c.bc(&z,16);let mut a=kin(c,l,s);
 for r in 0..12{let b=trp(c,&a);
  for i in 0..if r<11{50}else{l.rt}{let(x,y,q)=(i/2%5,i/10*5,i%2);let g=s*l.rt+i;let h=if r<11{l.ks+550*s+50*r+i}else{l.vhost(g)};let(p1,p2)=(2*(y+(x+1)%5)+q,2*(y+(x+2)%5)+q);c.prod(h,&b[p1],&b[p2]);let t=c.x(&b[i],&b[p2]);c.lin(h,&t);if i<2{let t=c.rot(&o,0,(RC[12+r]>>(32*i))as u32);c.lin(h,&t)}
   if r<11{a[i]=c.own(h)}else{let(z,j)=l.pd(g);if z==9{let t=c.wm(j);c.lin(h,&t)}else{for k in FM[j/4]{let t=c.wm(l.h(z,4*k+j%4));c.lin(h,&t)}}c.gv(h,&vo,l.pv+g)}}}}
pub fn misc<C:Cx>(c:&mut C,l:&Lay){let o=one(c,l);
 for(h,p)in[(l.tw,0),(l.lf,5),(l.ct,6),(l.cw,7)]{let z=c.w(l.ptw+p);c.prod(h,&z,&o);c.own(h);}
 let z=c.w(l.xs);c.prod(l.xs+1,&z,&o);c.own(l.xs+1);let z=c.wm(l.dv);c.lin(l.dv,&z);let z=c.w(l.lf);let vo=c.bc(&z,16);c.gv(l.dv,&vo,l.pv+l.nvw-1);
 for(b,i,n)in[(7,l.x,l.xw),(8,l.key+8,l.ne)]{let p=pb(c,l,b);for j in i..i+n{c.pin(j,&p)}}
 for(b,w,r,m)in[(0,l.rg,0,0xffff),(1,l.rg,24,0xffff),(2,l.tl,8,0xff00),(4,l.fe,16,0x30000)]{let p=pb(c,l,b);let z=c.w(w);let z=c.rot(&z,r,m);c.prod(l.dg,&p,&z)}let z=c.w(l.td);let z=c.rot(&z,0,0x30000);c.lin(l.dg,&z);let dg=c.own(l.dg);
 let(a,b)=(c.rot(&dg,0,0x15500),c.rot(&dg,31,0x15500));c.prod(l.dg+1,&a,&b);let tt=c.own(l.dg+1);
 let(p,q)=(pb(c,l,2),pb(c,l,3));let(p,q)=(c.rot(&p,0,0x03fcff00),c.rot(&q,0,0x0c030000));let p=c.x(&p,&q);let(a,b,e)=(c.rot(&dg,0,0x3ff00),c.rot(&tt,10,0x15500<<10),c.rot(&o,0,0x15500<<11));let a=c.x(&a,&b);let a=c.x(&a,&e);c.prod(l.dg+2,&p,&a);c.own(l.dg+2);
 let mut b=c.rot(&dg,24,3);for i in 1..4{let z=c.rot(&dg,(24+6*i)%32,3<<(8*i));b=c.x(&b,&z)}let ad=c.w(l.ad);let s0=c.rot(&ad,24,255);let c1=c.rot(&o,0,0x01010101);let co=c.acar(l.ac,&s0,&b,&c1);let co=c.rot(&co,0,0x7f7f7f7f);let z=c.rot(&co,1,!0);let ci=c.x(&z,&c1);let e=c.x(&b,&ci);
 let mut a=s0;for i in 1..4{let(y,z)=(c.rot(&s0,8*i,!0),c.rot(&e,8*i,!0<<(8*i)));a=c.x(&a,&y);a=c.x(&a,&z)}let z=c.x(&a,&ci);c.prod(l.ac,&z,&e);let z=c.x(&ci,&co);c.lin(l.ac,&z);c.fin(l.ac);let z=c.x(&a,&e);let z=c.rot(&z,0,0xff000000);c.lin(l.ad,&z);c.ownm(l.ad,0xffff0000);
 let(p,q)=(pb(c,l,5),pb(c,l,6));for s in 1..5{let(h,i)=(l.tw+s,4-s as u32);let z=c.w(l.ptw+s);c.prod(h,&z,&o);let z=c.rot(&a,(40-8*i)%32,0xff00);c.prod(h,&p,&z);let z=c.rot(&dg,8-2*i,0xff00);c.prod(h,&q,&z);c.own(h);}
 let z=c.w(l.on);let e=c.bc(&z,0);for j in l.gd..l.gd+l.gw{let z=c.w(j);c.prod(j+l.gw,&e,&z);c.own(j+l.gw);}
 let(a,b,z)=(c.w(l.aa),c.w(l.aa+1),c.w(l.aa+3));let z=c.rot(&z,0,1);let b=c.x(&b,&o);let mut h=l.co;let s=add(c,&mut h,&a,&b,Some(&z));c.lin(l.aa+2,&s);c.own(l.aa+2);let z=c.w(l.co);let z=c.rot(&z,17,1<<16);c.lin(l.aa+3,&z);c.ownm(l.aa+3,0xffff0000);
 let(a,b)=(c.w(l.na),c.w(l.na+1));c.prod(l.na+2,&a,&b);let z=c.own(l.na+2);let mut f=z;for r in[8,4,2]{let m=(0xffffu32>>r)*0x10001;let y=c.rot(&f,32-r,m);f=c.x(&f,&y)}let f=c.rot(&f,0,0x30003);c.lin(l.na+3,&f);c.own(l.na+3);}
pub fn circ<C:Cx>(c:&mut C,l:&Lay){for s in 0..=5+l.b{piece(c,l,s)}}
/// abstract values: (known mask, public mask, public value); res = gate known apart from wm reads
pub struct Kn<'a>{pub w:&'a mut[u32],pub pv:&'a[u32],pub nw:usize,pub acc:u32,pub res:&'a mut[u32]}
impl Cx for Kn<'_>{type T=[u32;3];fn w(&mut self,i:usize)->[u32;3]{if i>=self.nw&&i-self.nw<self.pv.len(){[!0,!0,self.pv[i-self.nw]]}else{[self.w[i],0,0]}}fn wm(&mut self,_:usize)->[u32;3]{[!0,0,0]}fn k(&mut self,c:u32)->[u32;3]{[!0,!0,c]}
 fn x(&mut self,a:&[u32;3],b:&[u32;3])->[u32;3]{[a[0]&b[0],a[1]&b[1],a[2]^b[2]]}fn rot(&mut self,a:&[u32;3],n:u32,m:u32)->[u32;3]{[a[0].rotate_left(n)|!m,a[1].rotate_left(n)|!m,a[2].rotate_left(n)&m]}
 fn bc(&mut self,a:&[u32;3],b:u32)->[u32;3]{a.map(|x|(x>>b&1).wrapping_neg())}fn prod(&mut self,_:usize,a:&[u32;3],b:&[u32;3]){self.acc|=!(a[0]&b[0]|a[1]&!a[2]|b[1]&!b[2])}fn lin(&mut self,_:usize,a:&[u32;3]){self.acc|=!a[0]}fn fin(&mut self,h:usize){self.res[h]=!self.acc;self.acc=0}
 fn ownm(&mut self,h:usize,m:u32){self.w[h]|=m&!self.acc;self.acc=0}fn own(&mut self,h:usize)->[u32;3]{self.ownm(h,!0);[self.w[h],0,0]}fn pin(&mut self,h:usize,p:&[u32;3]){self.w[h]|=p[1]&p[2]}
 fn carry(&mut self,h:usize,x:&[u32;3],y:&[u32;3],z:Option<&[u32;3]>)->[u32;3]{if x[0]&y[0]&z.map_or(!0,|z|z[0])==!0{self.w[h]=!0}[self.w[h],0,0]}fn acar(&mut self,h:usize,x:&[u32;3],y:&[u32;3],z:&[u32;3])->[u32;3]{if x[0]&y[0]&z[0]==!0{self.w[h]=0x7f7f7f7f}[self.w[h],0,0]}}
/// scalar lane: gen fills defined wires, otherwise counts violated gates
pub struct Sc<'a>{pub w:&'a mut[u32],pub acc:u32,pub gen:bool,pub bad:usize}
impl Cx for Sc<'_>{type T=u32;#[inline] fn w(&mut self,i:usize)->u32{self.w[i]}#[inline] fn k(&mut self,c:u32)->u32{c}#[inline] fn x(&mut self,a:&u32,b:&u32)->u32{a^b}#[inline] fn rot(&mut self,a:&u32,n:u32,m:u32)->u32{a.rotate_left(n)&m}
 #[inline] fn bc(&mut self,a:&u32,b:u32)->u32{(a>>b&1).wrapping_neg()}#[inline] fn prod(&mut self,_:usize,a:&u32,b:&u32){self.acc^=a&b}#[inline] fn lin(&mut self,_:usize,a:&u32){self.acc^=a}#[inline] fn fin(&mut self,_h:usize){if self.acc!=0{self.bad+=1;unsafe{LAST=_h}}self.acc=0}
 fn ownm(&mut self,h:usize,m:u32){if self.gen{self.w[h]=self.w[h]&!m|self.acc&m}self.acc^=self.w[h]&m;self.fin(h)}
 fn acar(&mut self,h:usize,x:&u32,y:&u32,z:&u32)->u32{if self.gen{let(mut a,mut r)=(*x,0);for i in 0..4{let b=y>>(8*i)&255;let s=a+b+(z&1);r|=((s^a^b)>>1&127)<<(8*i);a=s&255}self.w[h]=r}self.w[h]}
 fn own(&mut self,h:usize)->u32{if self.gen{self.w[h]=self.acc}self.acc^=self.w[h];self.fin(h);self.w[h]}
 #[inline] fn carry(&mut self,h:usize,x:&u32,y:&u32,z:Option<&u32>)->u32{if self.gen{let c=x.wrapping_add(*y).wrapping_add(*z.unwrap_or(&0))^x^y;self.w[h]=(x&y)|(c&(x^y))}self.w[h]}}
/// bit-sliced K values at 16 points (plane b = bit b; 32-bit lane = point; bit = wire)
pub struct Ex<'a>{pub w:&'a[[V;16]],pub mp:&'a[u32],pub acc:[V;16],pub c:&'a Mat,pub row:usize}
macro_rules! u16x{($m:ident)=>{$m!(15);$m!(14);$m!(13);$m!(12);$m!(11);$m!(10);$m!(9);$m!(8);$m!(7);$m!(6);$m!(5);$m!(4);$m!(3);$m!(2);$m!(1);$m!(0);}}
impl Cx for Ex<'_>{type T=[V;16];#[inline(always)] fn w(&mut self,i:usize)->[V;16]{self.w[self.mp[i]as usize]}#[inline(always)] fn k(&mut self,c:u32)->[V;16]{let mut r=[vz();16];r[0]=unsafe{_mm512_set1_epi32(c as i32)};r}
 #[inline(always)] fn x(&mut self,a:&[V;16],b:&[V;16])->[V;16]{std::array::from_fn(|i|x2(a[i],b[i]))}
 #[inline(always)] fn rot(&mut self,a:&[V;16],n:u32,m:u32)->[V;16]{unsafe{let(n,k)=(_mm512_set1_epi32(n as i32),_mm512_set1_epi32(m as i32));std::array::from_fn(|i|{let t=_mm512_rolv_epi32(a[i],n);if m==!0{t}else{_mm512_and_si512(t,k)}})}}
 fn bc(&mut self,a:&[V;16],b:u32)->[V;16]{unsafe{let n=_mm512_set1_epi32(31-b as i32);std::array::from_fn(|i|_mm512_srai_epi32::<31>(_mm512_sllv_epi32(a[i],n)))}}
 #[inline(never)] fn prod(&mut self,_:usize,a:&[V;16],b:&[V;16]){unsafe{let mut r=[vz();16];
  macro_rules! st{($i:expr)=>{let t=r[$i];r[($i+2)%16]=x2(r[($i+2)%16],t);r[($i+3)%16]=x2(r[($i+3)%16],t);r[($i+5)%16]=x2(r[($i+5)%16],t);let ai=a[$i];
   macro_rules! q{($j:expr)=>{r[($i+$j)%16]=_mm512_ternarylogic_epi64(r[($i+$j)%16],ai,b[$j],0x78);}} u16x!(q);}} u16x!(st);for i in 0..16{self.acc[i]=x2(self.acc[i],r[i])}}}
 #[inline(always)] fn lin(&mut self,_:usize,a:&[V;16]){for i in 0..16{self.acc[i]=x2(self.acc[i],a[i])}}
 #[inline(never)] fn fin(&mut self,h:usize){unsafe{let m=_mm512_set1_epi32(0xffff);let(mut l,mut u)=(vz(),vz());for j in(0..16).rev(){let r=self.acc[j];self.acc[j]=vz();l=_mm512_ternarylogic_epi64(_mm512_add_epi32(l,l),r,m,0x78);u=x2(_mm512_add_epi32(u,u),_mm512_srli_epi32::<16>(r))}
  for(q,mut v)in[(0,l),(1,u)]{for _ in 0..2{let t=_mm512_srli_epi32::<16>(v);v=x3(x3(_mm512_and_si512(v,m),t,_mm512_slli_epi32::<2>(t)),_mm512_slli_epi32::<3>(t),_mm512_slli_epi32::<5>(t))}
   let p=self.c.at(2*h+q,self.row);_mm_storeu_si128(p as *mut _,_mm512_cvtepi32_epi8(v));_mm_storeu_si128(p.add(64) as *mut _,_mm512_cvtepi32_epi8(_mm512_srli_epi32::<8>(v)))}}}}
/// values in F. ab=None: phi[p]=sum beta_u(ab+c). ab=Some: collect the factors, phi = linear part, disclosed terms skipped
pub struct Fx<'a>{pub w:&'a[F],pub acc:[F;32],pub phi:Vec<F>,pub ab:Option<(Vec<F>,Vec<F>,Vec<usize>)>}
impl Cx for Fx<'_>{type T=[F;32];#[inline] fn w(&mut self,i:usize)->[F;32]{self.w[32*i..32*i+32].try_into().unwrap()}fn k(&mut self,c:u32)->[F;32]{std::array::from_fn(|i|(c>>i&1)as F)}
 #[inline] fn x(&mut self,a:&[F;32],b:&[F;32])->[F;32]{std::array::from_fn(|i|a[i]^b[i])}
 #[inline] fn rot(&mut self,a:&[F;32],n:u32,m:u32)->[F;32]{let mut r=*a;r.rotate_right(n as usize);let mut z=!m;while z!=0{r[z.trailing_zeros()as usize]=0;z&=z-1}r}fn bc(&mut self,a:&[F;32],b:u32)->[F;32]{[a[b as usize];32]}
 fn prod(&mut self,h:usize,a:&[F;32],b:&[F;32]){if let Some(v)=&mut self.ab{v.0.extend(a);v.1.extend(b);v.2.push(h)}else{for i in 0..32{self.acc[i]^=mul(a[i],b[i])}}}
 #[inline] fn lin(&mut self,_:usize,a:&[F;32]){for i in 0..32{self.acc[i]^=a[i]}}
 fn fin(&mut self,h:usize){let be=&kt().be;for q in 0..2{let mut s=Acc::new();for u in 0..16{s.add(be[u],self.acc[16*q+u])}self.phi[2*h+q]=s.red()}self.acc=[0;32]}
 fn gv(&mut self,h:usize,b:&[F;32],i:usize){if self.ab.is_none(){let v=self.w(i);self.prod(h,b,&v)}self.fin(h)}}
/// tape for the transposed linear layer
#[derive(Default)] pub struct Tape{pub op:Vec<(u8,u32,u32,u32)>,pub pr:Vec<(usize,u32,u32)>,pub li:Vec<(usize,u32)>}
impl Tape{fn p(&mut self,o:(u8,u32,u32,u32))->u32{self.op.push(o);self.op.len() as u32-1}
 /// seeds adj (32 per node) -> weights on wires, constant
 pub fn back(&self,adj:&mut[[F;32]],nt:usize)->(Vec<F>,F){let mut w=vec![0;32*nt];let mut k=0;for n in(0..self.op.len()).rev(){let(o,a,b,m)=self.op[n];let g=adj[n];let a=a as usize;match o{
  0=>for i in 0..32{w[32*a+i]^=g[i]},1=>for i in 0..32{if b>>i&1==1{k^=g[i]}},2=>{for i in 0..32{adj[a][i]^=g[i]}for i in 0..32{adj[b as usize][i]^=g[i]}},
  3=>for i in 0..32{if m>>i&1==1{adj[a][(i+32-b as usize)&31]^=g[i]}},_=>{adj[a][b as usize]^=g.iter().fold(0,|s,x|s^x)}}}(w,k)}}
impl Cx for Tape{type T=u32;fn w(&mut self,i:usize)->u32{self.p((0,i as u32,0,0))}fn k(&mut self,c:u32)->u32{self.p((1,0,c,0))}fn x(&mut self,a:&u32,b:&u32)->u32{self.p((2,*a,*b,0))}fn rot(&mut self,a:&u32,n:u32,m:u32)->u32{self.p((3,*a,n,m))}
 fn bc(&mut self,a:&u32,b:u32)->u32{self.p((4,*a,b,0))}fn prod(&mut self,h:usize,a:&u32,b:&u32){self.pr.push((h,*a,*b))}fn lin(&mut self,h:usize,a:&u32){self.li.push((h,*a))}fn fin(&mut self,_:usize){}fn gv(&mut self,_:usize,_:&u32,_:usize){}}
pub fn piece<C:Cx>(c:&mut C,l:&Lay,s:usize){if s<5{app(c,l,s);}else if s<5+l.b{kec(c,l,s-5)}else{misc(c,l)}}

pub static mut LAST:usize=0;
