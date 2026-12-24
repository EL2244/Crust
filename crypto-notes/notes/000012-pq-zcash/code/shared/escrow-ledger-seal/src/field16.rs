// K = GF(2^16), planar kernels, NTT, M4RM
use crate::base::*;use std::arch::x86_64::*;use std::sync::OnceLock;
pub type V=__m512i;
#[inline(always)] pub fn vz()->V{unsafe{_mm512_setzero_si512()}}
#[inline(always)] pub fn x2(a:V,b:V)->V{unsafe{_mm512_xor_si512(a,b)}}
#[inline(always)] pub fn x3(a:V,b:V,c:V)->V{unsafe{_mm512_ternarylogic_epi64(a,b,c,0x96)}}
pub struct Kt{pub ex:Vec<u16>,pub lg:Vec<u16>,pub om:Vec<u16>,pub be:[F;32],pub em:Vec<F>,pub co:Vec<F>,pub tw:Vec<[V;2]>,pub delta:F}
static KT:OnceLock<Kt>=OnceLock::new();
pub fn kt()->&'static Kt{KT.get_or_init(mk)}
fn km0(a:u16,b:u16)->u16{let mut r=0u32;for i in 0..16{if b>>i&1==1{r^=(a as u32)<<i}}for i in(16..31).rev(){if r>>i&1==1{r^=0x1002D<<(i-16)}}r as u16}
/// byte tables of an F2-linear map given on basis vectors
pub fn btab(b:&[F])->Vec<F>{let mut t=vec![0;b.len().div_ceil(8)*256];for(j,c)in b.chunks(8).enumerate(){for i in 1..256usize{let l=i.trailing_zeros() as usize;t[j*256+i]=t[j*256+(i&(i-1))]^if l<c.len(){c[l]}else{0}}}t}
#[inline(always)] pub fn ap(t:&[F],a:F)->F{let b=a.to_le_bytes();let mut r=0;for j in 0..16{r^=unsafe{*t.get_unchecked(j*256+b[j] as usize)}}r}
#[inline(always)] pub fn ap2(t:&[F],a:u16)->F{unsafe{*t.get_unchecked((a&255) as usize)^*t.get_unchecked(256+(a>>8) as usize)}}
pub fn minv(c:&[F])->Option<Vec<F>>{let mut a=c.to_vec();let mut e:Vec<F>=(0..128).map(|i|1u128<<i).collect();
 for i in 0..128{let p=(i..128).find(|&j|a[j]>>i&1==1)?;a.swap(i,p);e.swap(i,p);for j in 0..128{if j!=i&&a[j]>>i&1==1{a[j]^=a[i];e[j]^=e[i]}}}Some(e)}
fn mk()->Kt{let mut ex=vec![0u16;131072];let mut lg=vec![0u16;65536];let mut x=1u16;for i in 0..65535{ex[i]=x;ex[i+65535]=x;lg[x as usize]=i as u16;x=km0(x,2);assert!(x!=1||i==65534)}
 let mut c=[1u16;16];for i in 1..16{c[i]=(2..=65535u16).find(|&y|km0(y,y)^y==c[i-1]).unwrap()}
 let mut om=vec![0u16;65536];for i in 1..65536usize{om[i]=om[i&(i-1)]^c[i.trailing_zeros() as usize]}
 let g=pw(2,u128::MAX/65535);let mut z=g;loop{let z2=mul(z,z);let z3=mul(z2,z);if pw(z,16)^mul(z3,z2)^z3^z2==1{break}z=mul(z,g);assert!(z!=g)}
 let mut be=[1u128;32];for i in 1..32{be[i]=mul(be[i-1],z)}
 let bs:Vec<F>=(0..128).map(|i|mul(be[i%16],1<<(i/16))).collect();let co=btab(&minv(&bs).unwrap());
 let tw=(0..512).map(|i|{let c=if i<256{i as u16}else{((i-256)as u16)<<8};let mut t=[0u8;128];
  if cfg!(target_feature="gfni"){for q in 0..4{for r in 0..8{for b in 0..8{t[8*q+7-r]|=((km0(c,1<<(b+8*(q&1)))>>(r+8*(q/2))&1)as u8)<<b}}}}
  else{for n in 0..4{for v in 0..16{let p=km0(c,(v as u16)<<(4*n));t[16*n+v]=p as u8;t[64+16*n+v]=(p>>8)as u8}}}unsafe{std::mem::transmute(t)}}).collect();
 let tr=|mut a:F|{let mut s=0;for _ in 0..128{s^=a;a=mul(a,a)}s};let delta=(0..128).map(|i|1u128<<i).find(|&d|tr(d)==1).unwrap();
 Kt{ex,lg,om,em:btab(&be[..16]),be,co,tw,delta}}
#[inline(always)] pub fn km(a:u16,b:u16)->u16{if a==0||b==0{0}else{let k=kt();k.ex[k.lg[a as usize]as usize+k.lg[b as usize]as usize]}}
pub fn ki(a:u16)->u16{let k=kt();k.ex[65535-k.lg[a as usize]as usize]}
#[inline(always)] pub fn emb(a:u16)->F{ap2(&kt().em,a)}
/// K-coordinates in basis x^a (packed 8 x u16) and back
pub fn unco(c:F)->F{let mut s=Acc::new();for a in 0..8{s.add(emb((c>>(16*a))as u16),1<<a)}s.red()}
pub struct Cm([V;8]);
impl Cm{#[inline(always)] pub fn raw(k:&Kt,c:u16)->[V;2]{let(a,b)=(&k.tw[(c&255)as usize],&k.tw[256+(c>>8)as usize]);[x2(a[0],b[0]),x2(a[1],b[1])]}
 #[inline(always)] pub fn new(k:&Kt,c:u16)->Cm{Cm::of(&Cm::raw(k,c))}
 #[inline(always)] pub fn of(t:&[V;2])->Cm{unsafe{let mut o=[vz();8];
  if cfg!(target_feature="gfni"){for i in 0..4{o[i]=_mm512_set1_epi64(*(t.as_ptr() as *const i64).add(i))}}else{for i in 0..8{o[i]=_mm512_broadcast_i32x4(*(t.as_ptr() as *const __m128i).add(i))}}Cm(o)}}
 /// (u0,u1) + c*(l,h)
 #[cfg(target_feature="gfni")] #[inline(always)] pub fn ma(&self,u0:V,u1:V,l:V,h:V)->(V,V){unsafe{let t=&self.0;let g=|a,b|_mm512_gf2p8affine_epi64_epi8::<0>(a,b);(x3(u0,g(l,t[0]),g(h,t[1])),x3(u1,g(l,t[2]),g(h,t[3])))}}
 #[cfg(not(target_feature="gfni"))] #[inline(always)] pub fn ma(&self,u0:V,u1:V,l:V,h:V)->(V,V){unsafe{let t=&self.0;let m=_mm512_set1_epi8(15);let n=|a|_mm512_and_si512(a,m);let s=|a,b|_mm512_shuffle_epi8(a,b);
  let(a,b,c,d)=(n(l),n(_mm512_srli_epi16::<4>(l)),n(h),n(_mm512_srli_epi16::<4>(h)));(x3(x3(u0,s(t[0],a),s(t[1],b)),s(t[2],c),s(t[3],d)),x3(x3(u1,s(t[4],a),s(t[5],b)),s(t[6],c),s(t[7],d)))}}}
/// point-major matrix; a point holds w vectors (groups of 64 rows: low bytes, high bytes)
#[derive(Clone)] pub struct Mat{pub d:Vec<V>,pub w:usize,pub n:usize}
impl Mat{pub fn new(n:usize,rows:usize)->Mat{let w=rows.div_ceil(64)*2;Mat{d:vec![vz();n*w],w,n}}
 #[inline(always)] pub fn at(&self,p:usize,r:usize)->*mut u8{unsafe{(self.d.as_ptr() as *mut u8).add(p*self.w*64+(r>>6)*128+(r&63))}}
 #[inline(always)] pub fn get(&self,p:usize,r:usize)->u16{unsafe{let q=self.at(p,r);*q as u16|(*q.add(64) as u16)<<8}}
 #[inline(always)] pub fn set(&mut self,p:usize,r:usize,v:u16){unsafe{let q=self.at(p,r);*q=v as u8;*q.add(64)=(v>>8)as u8}}
 pub fn sub(&self,g0:usize,g1:usize,n:usize)->Mat{let w=2*(g1-g0);let mut d=Vec::with_capacity(n*w);for p in 0..n{d.extend_from_slice(&self.d[p*self.w+2*g0..p*self.w+2*g1])}Mat{d,w,n}}
 /// monomial <-> novel (Cantor) basis, XOR only
 #[inline(never)] pub fn conv(&mut self,fwd:bool){let(n,w)=(self.n,self.w);let lg=n.next_power_of_two().trailing_zeros() as usize;let mut t=vec![[vz();2];n];
  fn go(t:&mut[[V;2]],i:usize,fwd:bool){if i==0{return}let h=1<<i;if t.len()<=h{return go(t,i-1,fwd)}if !fwd{let(a,b)=t.split_at_mut(h);go(a,i-1,fwd);go(b,i-1,fwd)}
   let(mut js,mut nj)=([0;8],0);for j in 0..i{if j&i==j{js[nj]=h-(1<<j);nj+=1}}let p=t.as_mut_ptr();let n=t.len();let q=h+h/2;
   // sources in one quarter never feed the same quarter (offsets >= h/2)
   for r in 0..2{let(lo,hi)=if(r==0)==fwd{(q.min(n),n)}else{(h,q.min(n))};for c in(lo..hi).step_by(64){for &j in &js[..nj]{for d in c..hi.min(c+64){unsafe{let(s,u)=(&*p.add(d),&mut*p.add(d-j));u[0]=x2(u[0],s[0]);u[1]=x2(u[1],s[1])}}}}}
   if fwd{let(a,b)=t.split_at_mut(h);go(a,i-1,fwd);go(b,i-1,fwd)}}
  for c in(0..w).step_by(2){for e in 0..n{t[e]=[self.d[e*w+c],self.d[e*w+c+1]]}go(&mut t,lg-1,fwd);for e in 0..n{self.d[e*w+c]=t[e][0];self.d[e*w+c+1]=t[e][1]}}}
 /// evaluate all rows at many points; rows in vectors < w0 vanish from coefficient k on
 #[inline(never)] pub fn hornern(&self,xs:&[u16],k:usize,w0:usize)->Vec<V>{let w=self.w;let mut o=vec![vz();w*xs.len()];let ts:Vec<_>=xs.iter().map(|&x|Cm::raw(kt(),x)).collect();let mut t=[vz();256];
  for p0 in(0..self.n.div_ceil(64)).rev(){let(lo,hi)=(64*p0,self.n.min(64*p0+64));for g in(0..w).step_by(4){let cw=4.min(w-g);if lo>=k&&g+cw<=w0{continue}for p in lo..hi{unsafe{cp(t.as_mut_ptr().add(4*(p-lo)),self.d.as_ptr().add(p*w+g),cw)}}
   for(j,z)in ts.iter().enumerate(){let c=Cm::of(z);let q=&mut o[j*w+g..];let(mut a,mut b)=(q[0],q[1]);if cw==4{let(mut e,mut f)=(q[2],q[3]);for r in t[..4*(hi-lo)].chunks_exact(4).rev(){(a,b)=c.ma(r[0],r[1],a,b);(e,f)=c.ma(r[2],r[3],e,f)}q[2]=e;q[3]=f}else{for r in t[..4*(hi-lo)].chunks_exact(4).rev(){(a,b)=c.ma(r[0],r[1],a,b)}}q[0]=a;q[1]=b}}}o}
 /// evaluate all rows (monomial form) at x
 pub fn horner(&self,x:u16,o:&mut[V]){let c=Cm::new(kt(),x);let w=self.w;for v in o.iter_mut(){*v=vz()}for p in(0..self.n).rev(){let r=&self.d[p*w..p*w+w];for g in(0..w).step_by(2){let(a,b)=c.ma(r[g],r[g+1],o[g],o[g+1]);o[g]=a;o[g+1]=b}}}}
#[inline(always)] unsafe fn bf(c:&Cm,u:*mut V,v:*mut V,w:usize){for g in(0..w).step_by(2){let(l,h)=(*v.add(g),*v.add(g+1));let(a,b)=c.ma(*u.add(g),*u.add(g+1),l,h);*u.add(g)=a;*u.add(g+1)=b;*v.add(g)=x2(a,l);*v.add(g+1)=x2(b,h)}}
/// nl butterfly levels (at most 6) on one block
#[inline(never)] unsafe fn lv6(tb:&[[V;2];64],nl:usize,cw:usize,t:*mut V){for i in(0..nl).rev(){let nb=1<<(nl-1-i);for b in 0..nb{let c=Cm::of(&tb[nb+b]);let u=t.add((b*cw)<<(i+1));bf(&c,u,u.add(cw<<i),cw<<i)}}}
fn twt(k:&Kt,tb:&mut[[V;2];64],nl:usize,sh:usize,base:usize){for i in 0..nl{let nb=1<<(nl-1-i);for b in 0..nb{tb[nb+b]=Cm::raw(k,k.om[(base>>(sh+i))+2*b])}}}
#[inline(never)] unsafe fn pass1(s:&[V],n:usize,w:usize,l:usize,base:usize,p:*mut V){let k=kt();let(mut tb,mut t)=([[vz();2];64],[vz();256]);let n1=l-6;twt(k,&mut tb,n1,6,base);let(a,b)=(k.om[base>>l],k.om[base>>(l+1)]);let hc=[Cm::raw(k,a),Cm::raw(k,b),Cm::raw(k,km(a,b))];let ne=n.div_ceil(64).max(1<<n1);let bs=64*w+4;let nt=cfg!(target_feature="gfni");
 for g in(0..w).step_by(4){let cw=4.min(w-g);for j in 0..64{let q=&s[g*64*ne+j*ne*cw..][..ne*cw];let c0=cw<<n1;for e in 0..1<<n1{for i in 0..4{_mm_prefetch::<_MM_HINT_T1>(q.as_ptr().wrapping_add(ne*cw+e*cw+i) as *const _)}cp(t.as_mut_ptr().add(e*cw),q.as_ptr().add(e*cw),cw)}
   for(h,r)in q[c0..].chunks(c0).enumerate(){let c=Cm::of(&hc[h]);for(o,z)in t.chunks_exact_mut(2).zip(r.chunks_exact(2)){(o[0],o[1])=c.ma(o[0],o[1],z[0],z[1])}}
   lv6(&tb,n1,cw,t.as_mut_ptr());for e in 0..1<<n1{let d=p.add(e*bs+64*g+j*cw);let q=t.as_ptr().add(e*cw);if nt{_mm512_stream_si512(d,*q);_mm512_stream_si512(d.add(1),*q.add(1));if cw==4{_mm512_stream_si512(d.add(2),*q.add(2));_mm512_stream_si512(d.add(3),*q.add(3))}}else{for i in 0..4{_mm_prefetch::<_MM_HINT_T1>(d.add(4+i) as *const _)}cp(d,q,cw)}}}}_mm_sfence()}
#[inline(never)] unsafe fn pass2(w:usize,base:usize,s:*mut V,p:*mut V){let mut tb=[[vz();2];64];twt(kt(),&mut tb,6,0,base);for g in(0..w).step_by(4){let cw=4.min(w-g);let t=s.add(64*g);lv6(&tb,6,cw,t);for e in 0..64{for i in 0..4{_mm_prefetch::<_MM_HINT_T1>(t.add(512+4*e+i) as *const _)}cp(p.add(e*w+g),t.add(e*cw),cw)}}}
/// points base..end (whole blocks of 64); buf holds all points, or one block
pub fn nttr(src:&Mat,base:usize,end:usize,buf:&mut[V],mut f:impl FnMut(usize,&mut[V])){let(w,n)=(src.w,src.n);let l=(n.next_power_of_two().trailing_zeros()as usize).clamp(6,12);assert!(n<=4<<l);let full=buf.len()>=w*(end-base);let ne=n.div_ceil(64).max(1<<(l-6));
 let mut s=vec![vz();64*ne*w];for x in 0..n{for g in(0..w).step_by(4){let cw=4.min(w-g);unsafe{cp(s.as_mut_ptr().add(g*64*ne+(x%64*ne+x/64)*cw),src.d.as_ptr().add(x*w+g),cw)}}}let bs=64*w+4;let mut m=vec![vz();(bs<<(l-6))+8];
 for c in(base..end).step_by(1<<l){unsafe{pass1(&s,n,w,l,c,m.as_mut_ptr())}for b in(c..end.min(c+(1<<l))).step_by(64){let r=&mut buf[if full{(b-base)*w}else{0}..][..64*w];unsafe{pass2(w,b,m.as_mut_ptr().add((b-c)/64*bs),r.as_mut_ptr())}f(b,r)}}}
pub fn ntt(src:&Mat,lg:usize,base:usize,buf:&mut[V],upto:usize,f:impl FnMut(usize,&mut[V])){nttr(src,base,upto.min(base+(1<<lg)),buf,f)}
pub fn intt(m:&mut Mat){let k=kt();let w=m.w;let lg=m.n.trailing_zeros();for i in 0..lg{for b in(0..m.n).step_by(2<<i){let c=Cm::new(k,k.om[b>>i]);for e in(b*w..(b+(1<<i))*w).step_by(2){let f=e+(w<<i);let(l,h)=(x2(m.d[e],m.d[f]),x2(m.d[e+1],m.d[f+1]));let(a,b)=c.ma(m.d[e],m.d[e+1],l,h);m.d[e]=a;m.d[e+1]=b;m.d[f]=l;m.d[f+1]=h}}}}
/// binary matrix (no x ni) prepared for four-Russians products with 512-bit rows
pub struct M4{pub no:usize,pub np:usize,ix:Vec<[u16;6]>}
impl M4{pub fn new(no:usize,ni:usize,bit:impl Fn(usize,usize)->bool)->M4{let np=ni.div_ceil(24);let n2=(np*24).div_ceil(36);let mut ix=vec![[0u16;6];n2*no];for s in 0..n2{for o in 0..no{for q in 0..36{let i=36*s+q;if i<ni&&bit(o,i){ix[s*no+o][q/6]|=64<<(q%6)}}}}M4{no,np,ix}}
 /// out[o-o0] = xor_i bit(o,i) inp[i]; inp padded to 24*np
 #[inline(never)] pub fn run(&self,inp:&[V],np:usize,o0:usize,out:&mut[V]){let mut t=[vz();384];for s in 0..(np*24).div_ceil(36){let nq=6.min((np*24-36*s)/6);for q in 0..nq{for b in 0..6{let x=inp[36*s+6*q+b];for i in 0..1<<b{t[64*q+(1<<b)+i]=x2(t[64*q+i],x)}}}
  let tp=t.as_ptr() as *const u8;let ix=&self.ix[s*self.no+o0..s*self.no+o0+out.len()];let l=|i:&[u16;6],q:usize|unsafe{*(tp.add(4096*q+i[q]as usize) as *const V)};
  if s==0{for(o,i)in out.iter_mut().zip(ix){*o=x2(x3(l(i,0),l(i,1),l(i,2)),x3(l(i,3),l(i,4),l(i,5)))}}else if nq==2{for(o,i)in out.iter_mut().zip(ix){*o=x3(*o,l(i,0),l(i,1))}}else{for(o,i)in out.iter_mut().zip(ix){*o=x3(*o,x3(l(i,0),l(i,1),l(i,2)),x3(l(i,3),l(i,4),l(i,5)))}}}}}
#[inline(always)] pub fn tr16(r:&mut[V;16]){unsafe{let mut t=[vz();16];for i in(0..16).step_by(2){t[i]=_mm512_unpacklo_epi32(r[i],r[i+1]);t[i+1]=_mm512_unpackhi_epi32(r[i],r[i+1])}
 for i in(0..16).step_by(4){r[i]=_mm512_unpacklo_epi64(t[i],t[i+2]);r[i+1]=_mm512_unpackhi_epi64(t[i],t[i+2]);r[i+2]=_mm512_unpacklo_epi64(t[i+1],t[i+3]);r[i+3]=_mm512_unpackhi_epi64(t[i+1],t[i+3])}
 for i in 0..4{t[i]=_mm512_shuffle_i32x4::<0x88>(r[i],r[i+4]);t[i+4]=_mm512_shuffle_i32x4::<0xdd>(r[i],r[i+4]);t[i+8]=_mm512_shuffle_i32x4::<0x88>(r[i+8],r[i+12]);t[i+12]=_mm512_shuffle_i32x4::<0xdd>(r[i+8],r[i+12])}
 for i in 0..8{r[i]=_mm512_shuffle_i32x4::<0x88>(t[i],t[i+8]);r[i+8]=_mm512_shuffle_i32x4::<0xdd>(t[i],t[i+8])}}}
#[inline(always)] unsafe fn cp(d:*mut V,s:*const V,n:usize){let(a,b)=(*s,*s.add(1));*d=a;*d.add(1)=b;if n==4{let(a,b)=(*s.add(2),*s.add(3));*d.add(2)=a;*d.add(3)=b}}
/// lane extension through the subspace V={0..nv}: points y>=nv, tiles t0..
pub struct Lx{pub nv:usize,pub m:usize,pub t0:usize,pub nt:usize,ti:Vec<[V;2]>,tf:Vec<[V;2]>,sc:Vec<[V;2]>,c:Vec<u16>}
impl Lx{pub fn new(m:usize,cl:&[u16])->Lx{let k=kt();let nv=(m+8).next_power_of_two();let lg=nv.trailing_zeros()as usize;let z=|y:usize,n:usize|(0..n).fold(1u16,|s,j|km(s,(y^j)as u16));let(mut ti,mut tf)=(vec![[vz();2];nv],vec![[vz();2];nv]);
  for i in 0..lg{let nb=nv>>(i+1);let d=ki(z(1<<i,1<<i));for b in 0..nb{ti[nb+b]=Cm::raw(k,km(d,z(b<<(i+1),1<<i)));tf[nb+b]=Cm::raw(k,km(d,z(nv+(b<<(i+1)),1<<i)))}}let ic=(1..nv).fold(1u16,|s,j|km(s,j as u16));
  Lx{nv,m,t0:(nv-m).div_ceil(16),nt:(m+15).div_ceil(16),ti,tf,sc:(nv..2*nv+16).map(|y|Cm::raw(k,if y<2*m+15{km(km(z(y,m+8),ic),ki(z(y,nv)))}else{0})).collect(),c:(0..m+128).map(|i|if i<m{cl[i]}else{km(cl[m+(i-m)/16],1<<((i-m)%16))}).collect()}}
 unsafe fn fw(&self,t:*mut V,nd:usize,h:usize,b:usize,e:usize){if h==0||b>=e{return}if h==32{for i in(0..6).rev(){for q in 0..32>>i{let u=t.add(4*(b+(q<<(i+1))));bf(&Cm::of(self.tf.get_unchecked((nd<<(5-i))+q)),u,u.add(4<<i),4<<i)}}return}bf(&Cm::of(&self.tf[nd]),t.add(4*b),t.add(4*(b+h)),4*h);self.fw(t,2*nd,h/2,b,e);self.fw(t,2*nd+1,h/2,b+h,e)}
 unsafe fn iv(&self,t:*mut V,nd:usize,h:usize,b:usize){#[inline(always)] unsafe fn ib(c:&Cm,u:*mut V,w:usize){let v=u.add(w);for g in(0..w).step_by(2){let(a,b)=(*u.add(g),*u.add(g+1));let(l,h)=(x2(a,*v.add(g)),x2(b,*v.add(g+1)));*v.add(g)=l;*v.add(g+1)=h;(*u.add(g),*u.add(g+1))=c.ma(a,b,l,h)}}
  if b>=self.m+8{return}if h==32{for i in 0..6{for q in 0..32>>i{ib(&Cm::of(self.ti.get_unchecked((nd<<(5-i))+q)),t.add(4*(b+(q<<(i+1)))),4<<i)}}return}self.iv(t,2*nd,h/2,b);self.iv(t,2*nd+1,h/2,b+h);ib(&Cm::of(&self.ti[nd]),t.add(4*b),4*h)}
 /// inp[l] = 4 words of row l; out(tile,word) = xs[(tile-t0)*st+o+word]
 #[inline(never)] pub fn run(&self,inp:&[[u64;2]],t:&mut[V],xs:&mut[[V;16]],st:usize,o:usize){unsafe{let m=self.m;t[4*m..].fill(vz());for(i,r)in inp.iter().enumerate(){let c=self.c[i];let(a,b)=(_mm512_set1_epi8(c as i8),_mm512_set1_epi8((c>>8)as i8));let v=[_mm512_maskz_mov_epi8(r[0],a),_mm512_maskz_mov_epi8(r[0],b),_mm512_maskz_mov_epi8(r[1],a),_mm512_maskz_mov_epi8(r[1],b)];
   if i<m{cp(t.as_mut_ptr().add(4*i),v.as_ptr(),4)}else{for j in 0..4{let q=4*(m+(i-m)/16)+j;t[q]=x2(t[q],v[j])}}}
  self.iv(t.as_mut_ptr(),1,self.nv/2,0);self.fw(t.as_mut_ptr(),1,self.nv/2,0,2*m+15-self.nv);let mut k=[vz();64];let kp=k.as_mut_ptr() as *mut u64;let ev=_mm512_set_epi32(30,28,26,24,22,20,18,16,14,12,10,8,6,4,2,0);let od=_mm512_add_epi32(ev,_mm512_set1_epi32(1));
  for q in self.t0..self.nt{for i in 0..16{let y=m+16*q+i-self.nv;let c=Cm::of(&self.sc[y]);for g in 0..2{let(mut a,mut b)=c.ma(vz(),vz(),t[4*y+2*g],t[4*y+2*g+1]);for u in(0..8).rev(){*kp.add(256*g+16*u+i)=_mm512_movepi8_mask(a);*kp.add(256*g+128+16*u+i)=_mm512_movepi8_mask(b);a=_mm512_add_epi8(a,a);b=_mm512_add_epi8(b,b)}}}
   let x=xs.as_mut_ptr().add((q-self.t0)*st+o) as *mut V;let kv=kp as *const V;for g in 0..2{for u in 0..16{let(a,b)=(*kv.add(32*g+2*u),*kv.add(32*g+2*u+1));*x.add(32*g+u)=_mm512_permutex2var_epi32(a,ev,b);*x.add(32*g+16+u)=_mm512_permutex2var_epi32(a,od,b)}}}}}}
