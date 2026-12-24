// The one-challenge grid of Section E: shape, lane circuit, wallet and verifier.
use crate::{base::*,field16::*};use std::arch::x86_64::*;
pub const DEP:usize=10;pub const X0:usize=1024;pub const NO:u16=0xffff;
const IV8:[u32;8]=[0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19];
pub struct Ip{pub d:usize,pub nv:usize,pub c:Vec<u16>,sc:Vec<u16>}
impl Ip{pub fn new(d:usize)->Ip{let k=kt();let nv=d.next_power_of_two();let z=|y:u16|(0..d).filter(|&j|k.om[j]!=y).map(|j|k.lg[(y^k.om[j])as usize]as usize).sum::<usize>()%65535;
  Ip{d,nv,c:(0..d).map(|j|k.ex[65535-z(k.om[j])]).collect(),sc:(nv..2*nv).map(|j|k.ex[z(k.om[j])]).collect()}}
 /// Lagrange weights at om[v]
 pub fn lam(&self,v:usize)->Vec<u16>{let k=kt();if v<self.d{let mut o=vec![0;self.d];o[v]=1;return o}let y=k.om[v];let l:Vec<usize>=(0..self.d).map(|j|k.lg[(y^k.om[j])as usize]as usize).collect();let z=l.iter().sum::<usize>()%65535;(0..self.d).map(|j|k.ex[(z+k.lg[self.c[j]as usize]as usize+65535-l[j])%65535]).collect()}
 /// values on om[0..d) -> novel coefficients, in place (m.n = d)
 #[inline(never)] pub fn run(&self,m:&mut Mat){let k=kt();let(w,nv)=(m.w,self.nv);let lg=nv.trailing_zeros();
  let inv=|t:&mut[V],b0:usize,lim:usize|for i in 0..lg{for b in(0..lim).step_by(2<<i){let c=Cm::new(k,k.om[(b0+b)>>i]);let(u,v)=t[4*b..4*(b+(2<<i))].split_at_mut(4<<i);for(u,v)in u.chunks_exact_mut(2).zip(v.chunks_exact_mut(2)){v[0]=x2(v[0],u[0]);v[1]=x2(v[1],u[1]);(u[0],u[1])=c.ma(u[0],u[1],v[0],v[1])}}};
  let mp=P(m as *mut Mat);par(|ti,nt|{let m=unsafe{&mut*mp.g()};let mut t=vec![vz();4*nv];for g in(4*ti..w).step_by(4*nt){let cw=4.min(w-g);t.fill(vz());for j in 0..self.d{let c=Cm::new(k,self.c[j]);for q in(0..cw).step_by(2){(t[4*j+q],t[4*j+q+1])=c.ma(vz(),vz(),m.d[j*w+g+q],m.d[j*w+g+q+1])}}inv(&mut t,0,self.d);
   for i in(0..lg).rev(){for b in(0..nv).step_by(2<<i){let c=Cm::new(k,k.om[(nv+b)>>i]);let(u,v)=t[4*b..4*(b+(2<<i))].split_at_mut(4<<i);for(u,v)in u.chunks_exact_mut(2).zip(v.chunks_exact_mut(2)){(u[0],u[1])=c.ma(u[0],u[1],v[0],v[1]);v[0]=x2(v[0],u[0]);v[1]=x2(v[1],u[1])}}}
   for j in 0..nv{let c=Cm::new(k,self.sc[j]);for q in[0,2]{(t[4*j+q],t[4*j+q+1])=c.ma(vz(),vz(),t[4*j+q],t[4*j+q+1])}}inv(&mut t,nv,nv);for j in 0..self.d{m.d[j*w+g..j*w+g+cw].copy_from_slice(&t[4*j..4*j+cw])}}})}}
/// novel-basis matrix at points om[v]
#[inline(never)] pub fn evaln(m:&Mat,vs:&[usize])->Vec<V>{let(k,w)=(kt(),m.w);let mut o=vec![vz();w*vs.len()];let xs:Vec<Vec<u16>>=vs.iter().map(|&v|{let mut x=vec![1u16];let mut t=0;while x.len()<m.n{let s=k.om[v>>t];for i in 0..x.len(){x.push(km(x[i],s))}t+=1}x}).collect();
 let op=P(&mut o as *mut Vec<V>);par(|ti,nt|for g in(48*ti..w).step_by(48*nt){let o=unsafe{&mut*op.g()};let n=48.min(w-g);for e in 0..m.n{let r=&m.d[e*w+g..][..n];for(a,x)in xs.iter().enumerate(){let c=Cm::new(k,x[e]);for(u,v)in o[a*w+g..][..n].chunks_exact_mut(2).zip(r.chunks_exact(2)){(u[0],u[1])=c.ma(u[0],u[1],v[0],v[1])}}}});o}
/// Words of 32 wires over any ring of characteristic 2.
pub trait Cx{type T:Copy;fn w(&mut self,i:usize)->Self::T;fn k(&mut self,c:u32)->Self::T;fn x(&mut self,a:&Self::T,b:&Self::T)->Self::T;
 /// rotate left by n and keep the bits of mask
 fn rot(&mut self,a:&Self::T,n:u32,mask:u32)->Self::T;
 /// bit b in all 32 places
 fn bc(&mut self,a:&Self::T,b:u32)->Self::T;fn mul(&mut self,a:&Self::T,b:&Self::T)->Self::T;
 /// 32 gates, packed into positions 2h and 2h + 1
 fn gate(&mut self,h:usize,a:&Self::T);
 /// the wire word i that holds s + j, or that is passed on; a prover fills it here
 fn sum(&mut self,i:usize,_s:&Self::T,_j:&Self::T)->Self::T{self.w(i)}fn next(&mut self,i:usize,_v:&Self::T)->Self::T{self.w(i)}}
/// Wire words: the message, the value passed on, the bus, the direction, and the results of 224 sums. Two public words follow.
pub const NXT:usize=16;pub const BUS:usize=24;pub const DIR:usize=32;pub const SUMS:usize=33;pub const NW:usize=257;
/// Gate words: 40 for the wiring, then one for each sum. Outputs follow, from word GATES on.
pub const G_PUB:usize=32;pub const G_SUMS:usize=40;pub const GATES:usize=264;
/// Public bits: a value arrives, path step, right half on the bus, right half zero, public output, pass on the left half.
pub const IN:u32=0;pub const PATH:u32=1;pub const ON_BUS:u32=2;pub const ZERO:u32=3;pub const PUB:u32=4;pub const NF:u32=5;
const PM:[usize;16]=[2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8];
const GI:[[usize;4];8]=[[0,4,8,12],[1,5,9,13],[2,6,10,14],[3,7,11,15],[0,5,10,15],[1,6,11,12],[2,7,8,13],[3,4,9,14]];
/// Lemma E5: o + s + j must be the carries of s + j.
fn add<C:Cx>(c:&mut C,h:&mut usize,s:&C::T,j:&C::T)->C::T{let o=c.sum(SUMS+*h,s,j);let(a,b)=(c.x(&o,j),c.x(&o,s));let k=c.x(&a,s);let t=c.mul(&a,&b);let t=c.x(&t,&k);let t=c.rot(&t,1,!1);let t=c.x(&t,&k);c.gate(G_SUMS+*h,&t);*h+=1;o}
fn add3<C:Cx>(c:&mut C,h:&mut usize,a:&C::T,b:&C::T,m:&C::T)->C::T{let(p,q)=(c.x(a,b),c.x(a,m));let s=c.x(&p,m);let t=c.mul(&p,&q);let t=c.x(&t,a);let j=c.rot(&t,1,!1);add(c,h,&s,&j)}
/// One call of the demonstration payment; returns the hash.
pub fn lane<C:Cx>(c:&mut C)->Vec<C::T>{let m:Vec<C::T>=(0..16).map(|j|c.w(j)).collect();let(p0,p1)=(c.w(NW),c.w(NW+1));
 let mut v:Vec<C::T>=(0..12).map(|i|c.k(IV8[i%8])).collect();v.extend([p0,c.k(0),c.k(64),c.k(11)]);let mut s:[usize;16]=std::array::from_fn(|i|i);let mut h=0;
 for _ in 0..7{for(g,&[a,b,e,d])in GI.iter().enumerate(){for(q,r1,r2)in[(0,16,20),(1,24,25)]{v[a]=add3(c,&mut h,&v[a],&v[b],&m[s[2*g+q]]);
  let t=c.x(&v[d],&v[a]);v[d]=c.rot(&t,r1,!0);v[e]=add(c,&mut h,&v[e],&v[d]);let t=c.x(&v[b],&v[e]);v[b]=c.rot(&t,r2,!0);}}s=std::array::from_fn(|i|s[PM[i]])}
 let[i,p,b,z,u,f]=[IN,PATH,ON_BUS,ZERO,PUB,NF].map(|b|c.bc(&p1,b));let d=c.w(DIR);let d=c.bc(&d,0);let right=c.mul(&p,&d);
 (0..8).map(|j|{let(lo,hi,bus,o)=(m[j],m[8+j],c.w(BUS+j),c.x(&v[j],&v[j+8]));
  let(t,y)=(c.mul(&i,&lo),c.x(&lo,&hi));let y=c.mul(&right,&y);let t=c.x(&t,&y);c.gate(j,&t);let t=c.mul(&i,&bus);c.gate(8+j,&t);
  let t=c.x(&bus,&hi);let(t,y)=(c.mul(&b,&t),c.mul(&z,&hi));let t=c.x(&t,&y);c.gate(16+j,&t);
  let t=c.x(&o,&lo);let t=c.mul(&f,&t);let t=c.x(&t,&o);let n=c.next(NXT+j,&t);let t=c.x(&t,&n);c.gate(24+j,&t);
  let t=c.mul(&u,&o);c.gate(G_PUB+j,&t);c.gate(GATES+j,&n);c.gate(GATES+8+j,&bus);o}).collect()}
pub struct Sh{pub m:usize,pub tr:usize,pub tc:usize,pub ny:usize,pub nx:usize,pub y0:usize,pub g:u32,pub nw:usize,pub kw:usize,pub k0:usize,pub p:usize,pub k:usize,pub dw:usize,pub dp:usize,pub dq:usize,pub ntp:usize,
 pub o:Vec<usize>,pub src:Vec<Vec<u16>>,pub pb:Vec<[u32;2]>,pub ce:Vec<(u16,u16,u32)>,pub gw:usize,pub gt:usize,pub rv:usize,pub rq:usize,pub rb:usize,pub cb:usize,
 pub mo:[usize;6],pub ctx:[u8;32],pub iw:Ip,pub ip:Ip,pub pv:Vec<V>,pub tm:Vec<[u8;64]>,tt:Vec<V>}
impl Sh{
 /// A payment with ns spends of 36 calls and two outputs; tr rows of ny and tc columns of nx are opened; g zero bits.
 /// The first message mu holds ctx, the statement, the top nodes of both trees, padding and the nonce.
 pub fn new(ns:usize,tr:usize,tc:usize,ny:usize,nx:usize,g:u32,net:&[u8])->Sh{let m=36*ns+2;let(nw,k0,p,o)=(NW,2*GATES,32,vec![0]);
  let(mut src,mut pb,mut ce,mut np)=(vec![vec![NO;m]],vec![[0u32;2];m],vec![],0);
  for l in 0..m{let i=l%36;let role=if l>=36*ns{5}else{i.min(4)};let public=role==5||i==0||i==35;
   pb[l]=[role as u32,[1<<ON_BUS|1<<NF,1<<IN|1<<ZERO,1<<IN|1<<ON_BUS,1<<IN,1<<IN|1<<PATH,0][role]|(public as u32)<<PUB];
   if pb[l][1]>>IN&1==1{src[0][l]=l as u16-1}if public{for q in 0..16{ce.push((l as u16,(2*G_PUB+q)as u16,(32+32*np+2*q)as u32))}np+=1}}
  let c0=32+32*np;let cp=c0+64*(ny+nx)/1024;let e=cp.div_ceil(136)*136;let mo=[32,c0,c0+ny/16,cp,e,e+8];
  let(dw,ntp,kw)=(m+tr,tc,2*nw);let dp=3*(dw-1)+1;let(gw,gt)=((16*(kw+tc)).div_ceil(64),(tc+ntp).div_ceil(64));let rv=m+16*tr;let mut ctx=[0;32];gx(&[b"pq-gridctx".to_vec(),format!("{:?}",(ns,tr,tc,ny,nx,g)).into_bytes(),net.to_vec()].concat(),&mut ctx);
  let iw=Ip::new(dw);let mut pm=Mat::new(m,64);for l in 0..m{pm.d[2*l]=unsafe{_mm512_maskz_set1_epi8(pb[l][0]as u64|(pb[l][1]as u64)<<32,1)}}Ip::new(m).run(&mut pm);let mut pv=vec![vz();2<<16];nttr(&pm,0,65536,&mut pv,|_,_|{});
  let mut r=Rng::new(&[&ctx[..],b"T"].concat());let tm:Vec<[u8;64]>=(0..768).map(|_|{let mut x=[0;64];r.fill(&mut x);x}).collect();let mut tt=vec![vz();3072];for n in 0..192{for v in 1..16usize{tt[16*n+v]=x2(tt[16*n+(v&v-1)],unsafe{std::mem::transmute(tm[4*n+v.trailing_zeros()as usize])})}}
  let y0=m.div_ceil(64)*64;assert!(y0+ny<=65536&&X0+nx<=65536&&tr<=32&&tc<=32&&ny%1024+nx%1024==0);
  Sh{m,tr,tc,ny,nx,y0,g,nw,kw,k0,p,k:k0+ntp,dw,dp,dq:dp-m,ntp,o,src,pb,ce,gw,gt,rv,rq:rv+dw,rb:128*(gw+gt),cb:128*(rv+dw+dp-m).div_ceil(64),mo,ctx,iw,ip:Ip::new(dp),pv,tm,tt}}
 /// Follows the wiring from the free inputs, with the error d(l) added to the gates of lane l's sums, and writes the statement.
 pub fn fill(&self,w:&mut[u32],mu:&mut[u8],d:&dyn Fn(usize)->Vec<u16>){let n=NW+2;let mut phi=vec![0;self.k0+self.p];
  for l in 0..self.m{let(prev,z)=w.split_at_mut(l*n);let f=self.pb[l][1];z[NW..n].copy_from_slice(&self.pb[l]);
   if f>>IN&1==1{let(q,e)=(&prev[(l-1)*n..],(f>>PATH&z[DIR]&1)as usize);z[8*e..8*e+8].copy_from_slice(&q[NXT..NXT+8]);z[BUS..BUS+8].copy_from_slice(&q[BUS..BUS+8])}else if f>>ON_BUS&1==1{z.copy_within(8..16,BUS)}
   if f>>ON_BUS&1==1{z.copy_within(BUS..BUS+8,8)}if f>>ZERO&1==1{z[8..16].fill(0)}lane(&mut Bits{w:&mut z[..n],err:Some(&d(l)),phi:&mut phi});}
  self.statement(w,mu)}
 pub fn statement(&self,w:&[u32],mu:&mut[u8]){mu[32..self.mo[1]].fill(0);let d=self.defect(w,mu);for &(l,p,b) in &self.ce{mu[b as usize..b as usize+2].copy_from_slice(&d[l as usize*self.k0+p as usize].to_le_bytes())}}
 /// a random witness, as words [lane][NW + 2], and mu with the statement filled in
 pub fn wit(&self,r:&mut Rng)->(Vec<u32>,Vec<u8>){let n=NW+2;let(mut w,mut mu)=(vec![0u32;self.m*n],vec![0u8;self.mo[5]]);
  for l in 0..self.m{for j in 0..16{w[l*n+j]=r.f()as u32}w[l*n+DIR]=r.f()as u32&self.pb[l][1]>>PATH&1}
  mu[..32].copy_from_slice(&self.ctx);self.fill(&mut w,&mut mu,&|_|vec![0;self.k0]);(w,mu)}
 /// gates, arrivals and constants added up on every lane: all zero exactly for a witness
 pub fn defect(&self,w:&[u32],mu:&[u8])->Vec<u16>{let n=self.nw+2;let q=self.k0+self.p;let mut f=vec![0u16;self.m*q];for l in 0..self.m{lane(&mut Bits{w:&mut w[l*n..l*n+n].to_vec(),err:None,phi:&mut f[l*q..]});}let mut d=vec![0;self.m*self.k0];
  for l in 0..self.m{let z=&mut d[l*self.k0..];z[..self.k0].copy_from_slice(&f[l*q..][..self.k0]);for(i,&o)in self.o.iter().enumerate(){let s=self.src[i][l];if s!=NO{for p in 0..self.p{z[o+p]^=f[s as usize*q+self.k0+p]}}}}
  for &(l,p,b) in &self.ce{d[l as usize*self.k0+p as usize]^=mu[b as usize]as u16|(mu[b as usize+1]as u16)<<8}d}
 /// planar row -> words (wires, then the two public words)
 #[inline] pub fn words(&self,r:*const V,v:usize,o:&mut[V]){unsafe{let f=|p:*const V,h:usize|{let p=p as *const __m256i;_mm512_or_si512(_mm512_cvtepu8_epi16(_mm256_loadu_si256(p.add(h))),_mm512_slli_epi16::<8>(_mm512_cvtepu8_epi16(_mm256_loadu_si256(p.add(2+h)))))};
  for j in 0..self.nw{o[j]=f(r.add(j&!1),j&1)}for h in 0..2{o[self.nw+h]=f(self.pv.as_ptr().add(2*v),h)}}}
 /// 8 hashed views -> 8 leaves; y = 8 x 192 B holding the salts
 #[inline] pub unsafe fn leafs(&self,s:&[V;25],y:*mut u8)->[V;25]{let q=s.as_ptr() as *const i64;let ix=_mm512_set_epi64(56,48,40,32,24,16,8,0);
  for i in 0..8{let z=y.add(192*i);let mut a=_mm512_i64gather_epi64::<8>(ix,q.add(i) as *const _);for b in 0..96{let v=*z.add(b)as usize;a=x3(a,*self.tt.get_unchecked(32*b+(v&15)),*self.tt.get_unchecked(32*b+16+(v>>4)))}_mm512_storeu_si512(z.add(96) as *mut _,a)}sponge8(y,192,160,7u8,12)}
 pub fn digest(&self,mu:&[u8])->[u8;32]{let mut v=[0u8;32];ts(mu,D_D1,&mut v);v}
 /// The validator's side: one answer of G gives the positions of rows, then columns, by rejection sampling.
 pub fn coins(&self,d:&[u8;32])->Option<Vec<u16>>{let mut o=vec![0u8;544];gx(&[&self.ctx[..],&d[..]].concat(),&mut o);if u64::from_le_bytes(o[..8].try_into().unwrap())&((1<<self.g)-1)!=0{return None}
  let mut it=o[8..].chunks(2).map(|c|c[0]as usize|(c[1]as usize)<<8);(0..self.tr+self.tc).map(|j|{let n=if j<self.tr{self.ny}else{self.nx};it.by_ref().map(|v|v&n.next_power_of_two()-1).find(|&v|v<n).map(|v|v as u16)}).collect()}
 /// least valid nonce; the digest uses TurboSHAKE's 12-round permutation, and the challenge hash G the full GR = 24 rounds
 pub fn grind(&self,mu:&[u8])->u64{unsafe{let mut s=[0u64;25];for b in mu[..self.mo[4]].chunks(136){for i in 0..17{s[i]^=u64::from_le_bytes(b[8*i..8*i+8].try_into().unwrap())}kp(&mut s,12)}s[1]^=D_D1 as u64;s[16]^=0x80<<56;let b=|x:u64|_mm512_set1_epi64(x as i64);let best=std::sync::atomic::AtomicU64::new(!0);use std::sync::atomic::Ordering::SeqCst;
  let nx=|a:&[V;25]|{let mut g=[vz();25];for i in 0..4{g[i]=b(u64::from_le_bytes(self.ctx[8*i..8*i+8].try_into().unwrap()))}for i in 0..4{g[4+i]=a[i]}g[8]=b(0x1f);g[16]=b(0x80<<56);g};
  par(|ti,nt|{let mut n=8*ti as u64;while n<best.load(SeqCst){let mut a=s.map(b);a[0]=x2(a[0],_mm512_add_epi64(b(n),_mm512_set_epi64(7,6,5,4,3,2,1,0)));kp8(&mut a,12);a=nx(&a);kp8(&mut a,GR);let m=_mm512_testn_epi64_mask(a[0],b((1<<self.g)-1));if m!=0{best.fetch_min(n+m.trailing_zeros()as u64,SeqCst);}n+=8*nt as u64}});best.into_inner()}}}
/// Words of bits. With err set, the wires that the circuit defines are filled in.
pub struct Bits<'a>{pub w:&'a mut[u32],pub err:Option<&'a[u16]>,pub phi:&'a mut[u16]}
impl Cx for Bits<'_>{type T=u32;fn w(&mut self,i:usize)->u32{self.w[i]}fn k(&mut self,c:u32)->u32{c}fn x(&mut self,a:&u32,b:&u32)->u32{a^b}fn rot(&mut self,a:&u32,n:u32,m:u32)->u32{a.rotate_left(n)&m}
 fn bc(&mut self,a:&u32,b:u32)->u32{(a>>b&1).wrapping_neg()}fn mul(&mut self,a:&u32,b:&u32)->u32{a&b}fn gate(&mut self,h:usize,a:&u32){self.phi[2*h]=*a as u16;self.phi[2*h+1]=(a>>16)as u16}
 fn sum(&mut self,i:usize,s:&u32,j:&u32)->u32{if let Some(d)=self.err{let h=G_SUMS+i-SUMS;let e=d[2*h]as u32|(d[2*h+1]as u32)<<16;
  self.w[i]=if e==0{s.wrapping_add(*j)}else{let(mut c,mut k)=(0,0);for b in 0..32{c^=e>>b&1;k|=c<<b;let(x,y)=(s>>b&1,j>>b&1);c=(x^c)&(y^c)^c}k^s^j}}self.w[i]}
 fn next(&mut self,i:usize,v:&u32)->u32{if self.err.is_some(){self.w[i]=*v}self.w[i]}}
#[inline(always)] pub fn kmul(a:V,mut b:V)->V{unsafe{let p=_mm512_set1_epi16(0x2d);let mut r=vz();for _ in 0..16{r=_mm512_ternarylogic_epi64(_mm512_add_epi16(r,r),_mm512_srai_epi16::<15>(r),p,0x78);r=x2(r,_mm512_maskz_mov_epi16(_mm512_movepi16_mask(b),a));b=_mm512_add_epi16(b,b)}r}}
#[inline(always)] fn iota()->V{unsafe{std::mem::transmute::<[u16;32],V>(std::array::from_fn(|i|i as u16))}}
/// lane i times z^(i%16)
#[inline(always)] pub fn kbe(a:V)->V{unsafe{let u=_mm512_and_si512(iota(),_mm512_set1_epi16(15));let h=_mm512_srlv_epi16(a,_mm512_sub_epi16(_mm512_set1_epi16(16),u));let h=x2(x3(h,_mm512_srli_epi16::<14>(h),_mm512_srli_epi16::<13>(h)),_mm512_srli_epi16::<11>(h));
 x3(x3(_mm512_sllv_epi16(a,u),h,_mm512_slli_epi16::<2>(h)),_mm512_slli_epi16::<3>(h),_mm512_slli_epi16::<5>(h))}}
#[inline(always)] pub fn hx16(a:V)->(u16,u16){unsafe{let a=x2(a,_mm512_shuffle_i64x2::<0xb1>(a,a));let a=x2(a,_mm512_bsrli_epi128::<8>(a));let a=x2(a,_mm512_srli_epi64::<32>(a));let a=x2(a,_mm512_srli_epi32::<16>(a));(_mm_cvtsi128_si32(_mm512_castsi512_si128(a))as u16,_mm_cvtsi128_si32(_mm512_extracti32x4_epi32::<2>(a))as u16)}}
/// words of 32 K-values
pub struct Kv<'a>{pub w:&'a[V],pub phi:&'a mut[u16]}
impl Cx for Kv<'_>{type T=V;#[inline(always)] fn w(&mut self,i:usize)->V{self.w[i]}#[inline(always)] fn k(&mut self,c:u32)->V{unsafe{_mm512_maskz_set1_epi16(c,1)}}#[inline(always)] fn x(&mut self,a:&V,b:&V)->V{x2(*a,*b)}
 #[inline(always)] fn rot(&mut self,a:&V,n:u32,m:u32)->V{unsafe{_mm512_maskz_permutexvar_epi16(m,_mm512_sub_epi16(iota(),_mm512_set1_epi16(n as i16)),*a)}}#[inline(always)] fn bc(&mut self,a:&V,b:u32)->V{unsafe{_mm512_permutexvar_epi16(_mm512_set1_epi16(b as i16),*a)}}
 #[inline(always)] fn mul(&mut self,a:&V,b:&V)->V{kmul(*a,*b)}#[inline(always)] fn gate(&mut self,h:usize,a:&V){(self.phi[2*h],self.phi[2*h+1])=hx16(kbe(*a))}}
#[derive(Clone,PartialEq)] pub struct Body{pub mu:Vec<u8>,pub vw:Vec<Vec<u8>>,pub salt:Vec<[u8;96]>,pub sib:Vec<[[u8;64];DEP]>}
impl Body{/// upload: all but ctx and the statement
 pub fn bytes(&self,sh:&Sh)->usize{self.mu.len()-sh.mo[1]+self.vw.iter().map(|v|v.len()+96+64*DEP).sum::<usize>()}}
pub fn b8(v:&[V])->&[u8]{unsafe{std::slice::from_raw_parts(v.as_ptr() as *const u8,64*v.len())}}
/// committed proof string: novel-basis matrices and both trees
pub struct Pi{pub w:Mat,pub t:Mat,pub c:Mat,pub lv:[Vec<Vec<u8>>;2],pub sr:Rng}
/// hook(stage,mat): 0 wire values on H+, 1 TP values on H u H', 2 column coefficients (cheaters only)
pub fn commit(sh:&Sh,w:&[u32],key:&[u8],hook:&dyn Fn(u32,&mut Mat))->Pi{let(m,n,tc,k0)=(sh.m,sh.nw+2,sh.tc,sh.k0);let mut r=Rng::new(&[key,b"m"].concat());let sr=Rng::new(&[key,b"s"].concat());
 let ku=sh.kw+tc;let mut a=Mat::new(sh.dw,sh.rb/2);let mut c=Mat::new(sh.k,sh.cb/2);let aw=a.w;let mut z=vec![0u64;sh.gw+1];let mut s16=|n:usize|{let mut v=vec![0u8;2*n];r.fill(&mut v);v.chunks(2).map(|c|c[0]as u16|(c[1]as u16)<<8).collect::<Vec<u16>>()};
 for l in 0..sh.rv{let h=unsafe{std::slice::from_raw_parts_mut(z.as_mut_ptr() as *mut u16,4*sh.gw)};if l<m{for j in 0..sh.nw{h[2*j]=w[l*n+j]as u16;h[2*j+1]=(w[l*n+j]>>16)as u16}h[sh.kw..ku].copy_from_slice(&s16(tc))}else{h[..ku].copy_from_slice(&s16(ku))}for p in 0..ku{c.set(p,l,h[p])}
  let(pt,b)=if l<m{(l,0)}else{(m+(l-m)/16,(l-m)%16)};for g in 0..sh.gw{let q=&mut a.d[pt*aw+2*g+b/8];*q=x2(*q,unsafe{_mm512_maskz_set1_epi8(z[g],(1u8<<b%8)as i8)})}}
 let mut tv=Mat::new(sh.dw,64);let mut t=Mat::new(sh.dp,64*sh.gt);for h in 0..sh.dw{for(j,v)in s16(tc).into_iter().enumerate(){tv.set(h,j,v);c.set(k0+j,sh.rv+h,v)}}
 for h in 0..sh.dp{if h<m{for(i,&q)in sh.o.iter().enumerate(){let s=sh.src[i][h];if s!=NO{for j in 0..tc{let v=t.get(h,tc+q+j)^tv.get(s as usize,j);t.set(h,tc+q+j,v)}}}for p in 0..sh.p{c.set(p,sh.rv+h,(w[h*n+NXT+p/2]>>16*(p%2))as u16)}}else{for(j,v)in s16(sh.ntp).into_iter().enumerate(){t.set(h,tc+j,v);c.set(k0+j,sh.rq+h-m,v)}}}
 hook(0,&mut a);hook(1,&mut t);sh.iw.run(&mut a);sh.iw.run(&mut tv);sh.ip.run(&mut t);for h in 0..sh.dw{for q in 0..2{t.d[h*t.w+q]=x2(t.d[h*t.w+q],tv.d[2*h+q])}}let e=sh.y0+sh.ny;let mut tb=vec![vz();e*t.w];nttr(&t,0,e,&mut tb,|_,_|{});
 let sk=[key,b"s"].concat();let tree=|mt:&Mat,id:u64,b0:usize,n:usize,ov:(usize,usize,&[V]),kp:(usize,usize,&mut[V])|{let mut lf=vec![0u8;64*n+1100];let lp=P(lf.as_mut_ptr());
  ntth(mt,b0,b0+n,D_COL,ov,kp,||{let(mut y,mut sr)=(vec![0u8;8*192+64],Rng::new(&sk));move|x:usize,s:&[V;25]|unsafe{let q=x-b0;sr.seek(6*(id<<17|q as u64));for i in 0..8{sr.fill(&mut y[192*i..192*i+96])}let s=sh.leafs(s,y.as_mut_ptr());
   for j in 0..8{_mm512_i64scatter_epi64::<8>(lp.g().add(64*q+8*j) as *mut _,_mm512_set_epi64(56,48,40,32,24,16,8,0),s[j])}}});let mut lv=vec![lf];for h in 0..DEP{let z=level(&lv[h],1,n>>h);lv.push(z)}lv};
 let(k0_,k1)=(m/64*64,sh.dp.div_ceil(64)*64);assert!(k1<=e);let mut kp=vec![vz();(k1-k0_)*aw];let l0=tree(&a,0,sh.y0,sh.ny,(2*sh.gw,t.w,&tb),(k0_,k1,&mut kp));drop(tb);let cq=P(&mut c as *mut Mat);
 par(|i,nt|{let c=unsafe{&mut*cq.g()};let(mut wd,mut ph)=(vec![vz();n],vec![0u16;k0+sh.p]);for v in m+i*sh.dq/nt..m+(i+1)*sh.dq/nt{sh.words(kp[(v-k0_)*aw..].as_ptr(),v,&mut wd);lane(&mut Kv{w:&wd,phi:&mut ph});for p in 0..k0{c.set(p,sh.rq+v-m,ph[p])}if v<sh.dw{for p in 0..sh.p{c.set(p,sh.rv+v,ph[k0+p])}}}});drop(kp);
 hook(2,&mut c);c.conv(true);let l1=tree(&c,1,X0,sh.nx,(0,0,&[]),(0,0,&mut[]));Pi{w:a,t,c,lv:[l0,l1],sr}}
impl Pi{pub fn caps(&self,sh:&Sh,mu:&mut[u8]){mu[sh.mo[1]..sh.mo[2]].copy_from_slice(&self.lv[0][DEP][..sh.ny/16]);mu[sh.mo[2]..sh.mo[3]].copy_from_slice(&self.lv[1][DEP][..sh.nx/16])}
 pub fn open(&mut self,sh:&Sh,mu:Vec<u8>,pos:&[u16])->Body{let ys:Vec<usize>=pos[..sh.tr].iter().map(|&p|sh.y0+p as usize).collect();let(mut r,t,c)=(evaln(&self.w,&ys),evaln(&self.t,&ys),evaln(&self.c,&pos[sh.tr..].iter().map(|&p|X0+p as usize).collect::<Vec<_>>()));
  let mut b=Body{mu,vw:vec![],salt:vec![],sib:vec![]};for(q,t)in r.chunks_mut(self.w.w).zip(t.chunks(self.t.w)){q[2*sh.gw..][..t.len()].copy_from_slice(t);b.vw.push(b8(q).to_vec())}for q in c.chunks(self.c.w){b.vw.push(b8(q).to_vec())}
  for(j,&p)in pos.iter().enumerate(){let id=(j>=sh.tr)as usize;let mut s=[0;96];self.sr.seek(6*((id as u64)<<17|p as u64));self.sr.fill(&mut s);b.salt.push(s);b.sib.push(std::array::from_fn(|h|self.lv[id][h][64*((p as usize>>h)^1)..][..64].try_into().unwrap()))}b}}
/// The randomness rule of Section F: one key from the seed, 64 fresh bytes, ctx, the statement, the witness and the build. The grid never aborts, so there is one attempt. Returns (digest, body).
pub fn prove(sh:&Sh,w:&[u32],mut mu:Vec<u8>,seed:&[u8;32],fresh:&[u8;64],hook:&dyn Fn(u32,&mut Mat))->([u8;32],Body){let mut key=[0;32];gx(&[&seed[..],&fresh[..],&mu[..sh.mo[1]],crate::base::b8(w),b"grid-1"].concat(),&mut key);
 let mut pi=commit(sh,w,&key,hook);pi.caps(sh,&mut mu);let nu=sh.grind(&mu);mu[sh.mo[4]..].copy_from_slice(&nu.to_le_bytes());let d=sh.digest(&mu);let pos=sh.coins(&d).unwrap();let b=pi.open(sh,mu,&pos);(d,b)}
fn leaf(sh:&Sh,v:&[u8],s:&[u8;96])->[u8;64]{let mut c=[0;64];ts(v,D_COL,&mut c);for b in 0..768{if s[b/8]>>b%8&1==1{for x in 0..64{c[x]^=sh.tm[b][x]}}}let m=[&s[..],&c[..]].concat();ts(&m,7,&mut c);c}
/// What the block proof has to prove, for the positions pos that validators derive: 0 accepts; 1 shape, ctx or statement, 2 digest, 4 path, 8 + crossing bits
pub fn check(sh:&Sh,x:&[u8],d:&[u8;32],pos:&[u16],b:&Body)->u8{let t=sh.tr+sh.tc;if b.mu.len()!=sh.mo[5]||b.mu[..32]!=sh.ctx||b.mu[32..sh.mo[1]]!=*x||b.vw.len()!=t||b.salt.len()!=t||b.sib.len()!=t||(0..t).any(|j|b.vw[j].len()!=if j<sh.tr{sh.rb}else{sh.cb}){return 1}
 if sh.digest(&b.mu)!=*d{return 2}for j in 0..t{let mut c=leaf(sh,&b.vw[j],&b.salt[j]);for h in 0..DEP{let m=if pos[j]>>h&1==0{[c,b.sib[j][h]]}else{[b.sib[j][h],c]}.concat();ts(&m,D_NODE,&mut c)}
  if c[..]!=b.mu[sh.mo[1+(j>=sh.tr)as usize]+64*(pos[j]as usize>>DEP)..][..64]{return 4}}let f=cross(sh,&b.mu,pos,&b.vw,sh.tr).iter().fold(0,|a,b|a|b);if f>0{8+f}else{0}}
/// 3: the answer of G is not valid
pub fn verify(sh:&Sh,x:&[u8],d:&[u8;32],b:&Body)->u8{match sh.coins(d){Some(pos)=>check(sh,x,d,&pos,b),None=>3}}
pub fn sym(v:&[u8],r:usize)->u16{v[r/64*128+r%64]as u16|(v[r/64*128+64+r%64]as u16)<<8}
/// the crossing test; for each row and column, bit 1 fails (T1), bit 2 (T2) and bit 4 (T3)
pub fn cross(sh:&Sh,mu:&[u8],pos:&[u16],vw:&[Vec<u8>],nr:usize)->Vec<u8>{let k=kt();let nc=pos.len()-nr;let mut f=vec![0u8;nr*nc];let ku=sh.kw+sh.tc;let(mut wd,mut ph)=(vec![vz();sh.nw+2],vec![0u16;sh.k0+sh.p]);
 let cl:Vec<_>=(0..nc).map(|b|{let x=k.om[X0+pos[nr+b]as usize];let mut xp=vec![1u16;sh.k];for p in 1..sh.k{xp[p]=km(xp[p-1],x)}let c:Vec<u16>=(0..sh.rq+sh.dq).map(|r|sym(&vw[nr+b],r)).collect();let mut ps=vec![0u16;sh.m];
  for(i,&o)in sh.o.iter().enumerate(){for l in 0..sh.m{let s=sh.src[i][l];if s!=NO{ps[l]^=km(xp[o],c[sh.rv+s as usize])}}}for &(l,p,q) in &sh.ce{ps[l as usize]^=km(xp[p as usize],mu[q as usize]as u16|(mu[q as usize+1]as u16)<<8)}ps.extend(&c[sh.rq..]);(xp,c,ps)}).collect();
 for a in 0..nr{let(v,r)=(sh.y0+pos[a]as usize,&vw[a]);sh.words(r.as_ptr() as *const V,v,&mut wd);lane(&mut Kv{w:&wd,phi:&mut ph});let(lw,lp)=(sh.iw.lam(v),sh.ip.lam(v));let lr:Vec<u16>=(0..sh.rv).map(|r|if r<sh.m{lw[r]}else{km(lw[sh.m+(r-sh.m)/16],1<<(r-sh.m)%16)}).collect();
  let mut pl=vec![[0u16;16];ku];for p in 0..ku{for u in 0..16{let z=sym(r,16*p+u);for e in 0..16{pl[p][e]|=(z>>e&1)<<u}}}let t=|j:usize|sym(r,64*sh.gw+j);let dt=|a:&[u16],b:&[u16]|a.iter().zip(b).fold(0,|s,(&x,&y)|s^km(x,y));let(tv,tp):(Vec<u16>,Vec<u16>)=((0..sh.tc).map(t).collect(),(0..sh.ntp).map(|j|t(sh.tc+j)).collect());
  for(b,(xp,c,ps))in cl.iter().enumerate(){let mut s=[0u16;16];for p in 0..ku{for e in 0..16{s[e]^=km(xp[p],pl[p][e])}}for r in 0..sh.rv{for e in 0..16{if lr[r]>>e&1==1{s[e]^=c[r]}}}
   f[a*nc+b]=(s!=[0;16])as u8|((dt(&ph[sh.k0..],xp)^dt(&tv,&xp[sh.k0..])!=dt(&lw,&c[sh.rv..]))as u8)<<1|((dt(&ph[..sh.k0],xp)^dt(&tp,&xp[sh.k0..])!=dt(&lp,ps))as u8)<<2}}f}
/// one tree level over t strata of n nodes
pub fn level(a:&[u8],t:usize,n:usize)->Vec<u8>{let q=n.div_ceil(AR);let st=q.div_ceil(AR)*AR;let mut o=vec![0u8;t*st*ND+1100];for i0 in(0..t*q).step_by(8){unsafe{let s=sponge8(a.as_ptr().add(AR*ND*i0),AR*ND,AR*ND,D_NODE,12);let p=s.as_ptr() as *const u64;for i in i0..(i0+8).min(t*q){let d=o.as_mut_ptr().add((i/q*st+i%q)*ND);for j in 0..ND/8{(d.add(8*j) as *mut u64).write_unaligned(*p.add(8*j+i-i0))}}}}o}
