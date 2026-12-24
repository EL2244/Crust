// leaf: wallet, native verifier, extractor; the shape Sh and its relation are in crate::shape
use crate::{base::*,field16::*,circuit::*};pub use crate::shape::*;use std::arch::x86_64::*;use std::time::Instant;
pub const U:usize=3;pub const DG:usize=ND;pub const SB:usize=(AR-1)*ND;const NS:usize=if SLT>88{12}else{11};
pub fn need_t(n:usize,k0:usize,p:usize,bits:f64)->(usize,f64){for t in 10..200{let(nn,d)=((n/t*t) as f64,(k0+U*t+p-1) as f64);let a=((nn*d).sqrt()*(1.+1./60.)).ceil();if -(t as f64)*((a-1.)/nn).log2()>=bits{return(t,nn*(a-d)/(a*a-nn*d))}}panic!()}
impl Sh{
 /// class id: call again after any change of gl, pubw, nx, cls
 pub fn bind(&mut self){let g:Vec<u64>=self.gl.iter().map(|e|e.0 as u64|(e.1 as u64)<<32|(e.2 as u64)<<48).chain(self.gl2.iter().flat_map(|e|[e.0 as u64|(e.1 as u64)<<32|(e.2 as u64)<<48,e.3 as u64,(e.3>>64)as u64])).chain([self.gl2.len()as u64]).collect();self.pid=g32(G_CLS,&[&self.gid,b8(&[self.cls as usize,self.nx,g.len()]),b8(&g),b8(&self.pubw)])}
 pub fn id(&self,x:&[u16],ctx:&[u8])->[u8;32]{g32(G_ID,&[&self.pid,b8(&[x.len()]),b8(x),ctx])}
 pub fn calls(&self)->usize{let mut c=2+2;let mut n=self.t;while n>1{n=n.div_ceil(AR);c+=n}c-1+self.t*(self.h+if self.mode==2{(SLT+ND)/136+1+(2*self.rows)/136+1}else{self.cl/136+1})+1}
 pub fn vpos(&self,l:usize,j:usize)->usize{let n=l/4*2*self.l.nvw+j;(4*(n/(self.d-1))+l%4)*self.d+n%(self.d-1)}
 /// coefficient matrix of Pi_1 (rows Q,U,R,M,V)
 #[inline(never)] pub fn rowsm(&self,w:&[u32],rg:&mut Rng)->Mat{let(l,m)=(&self.l,self.m);let nt=l.nt;let mut c=Mat::new(self.d,self.rows);const S:usize=2;let lx=&self.lx;let nx=lx.nt.saturating_sub(lx.t0);let mut xs=vec![[vz();16];(S*nt).max(nx*self.pcs.iter().map(|p|p.0.len()).max().unwrap())];let id:Vec<u32>=(0..nt as u32).collect();let mut o=vec![vz();S*256];let ni=self.ext.np*24;let mut inp=vec![vz();ni*nt/16];
  for wt in 0..nt/16{for i in 0..ni{inp[wt*ni+i]=unsafe{_mm512_loadu_si512(w.as_ptr().add(i*nt+16*wt) as *const _)}}}
  for p0 in(0..self.ext.no/256).step_by(S){let s=S.min(self.ext.no/256-p0);for wt in 0..nt/16{self.ext.run(&inp[wt*ni..],self.ext.np,p0*256,&mut o[..s*256]);
    for q in 0..s{for b in 0..16{let mut r:[V;16]=std::array::from_fn(|i|o[q*256+i*16+b]);tr16(&mut r);for i in 0..16{xs[q*nt+wt*16+i][b]=r[i]}}}}
   for q in 0..s{circ(&mut Ex{w:&xs[q*nt..],mp:&id,acc:[vz();16],c:&c,row:16*(p0+q)},l)}}
  if nx>0{let mut t=vec![vz();4*lx.nv+64];let mut r=vec![[0u64;2];m+128];let ip=inp.as_ptr() as *const u32;for(s,(v,mp))in self.pcs.iter().enumerate(){for(o,z)in v.chunks(4).enumerate(){let f=|i:usize,j:usize|unsafe{*ip.add((z[j]/16*ni+i)*16+z[j]%16) as u64};for i in 0..m+128{r[i]=[f(i,0)|f(i,1)<<32,f(i,2)|f(i,3)<<32]}lx.run(&r,&mut t,&mut xs,v.len(),4*o)}
   for q in 0..nx{piece(&mut Ex{w:&xs[q*v.len()..],mp,acc:[vz();16],c:&c,row:16*(lx.t0+q)},l,s)}}}
  for wt in 0..l.nw.div_ceil(16){for i in 0..m+128{let r:[u16;32]=unsafe{std::mem::transmute(inp[wt*ni+i])};for j in 0..32.min(self.k0-32*wt){c.set(32*wt+j,self.mq+i,r[j])}}}
  for p in 0..self.d{for r0 in(if p>=self.k0&&p<self.k{0}else{self.rn}..self.rn+16).step_by(8){let z=rg.f();for r in r0..(r0+8).min(self.rn+16){c.set(p,r,if p==self.p-1{0}else{(z>>(16*(r-r0)))as u16})}}}
  for i in 0..m{for j in 0..2*l.nvw{let q=self.vpos(i,j);c.set(q%self.d,self.rn+16+q/self.d,(w[i*nt+l.pv+j/2]>>(16*(j%2)))as u16)}}for r in 0..self.nv{c.set(self.d-1,self.rn+16+r,rg.f() as u16)}c}
 /// y ^= T1 s + T2 s^2 (two binary Toeplitz keys: pairwise independent), y at byte sl
 #[inline] pub unsafe fn toep(&self,key:&[u64],b:*mut u8,nw:usize){let(y,n,k2)=(b.add(self.sl),self.sl/8,&key[key.len()/2..]);let mut q=[0 as F;13];for j in 0..n{let v=_mm_loadl_epi64(b.add(8*j) as *const _);q[j]=fv(_mm_clmulepi64_si128(v,v,0))}let q=q.as_ptr() as *const u8;self.toep1(key,b,y,nw);self.toep1(&k2[n..],q,y,nw);self.toep1(k2,q.add(self.sl),y,nw)}
 #[cfg(target_feature="vpclmulqdq")] #[inline(never)] unsafe fn toep1(&self,key:&[u64],b:*const u8,y:*mut u8,nw:usize){let s:[V;NS]=std::array::from_fn(|j|if 8*j<self.sl{_mm512_set1_epi64((b as *const i64).add(j).read_unaligned())}else{vz()});let mut pe=vz();let mut po=vz();
  for i in(0..nw+8).step_by(8){let(mut e,mut o)=(vz(),vz());if i<=nw{for n in 0..NS{let a=i+11-n;let k=_mm512_loadu_si512(key.as_ptr().add(a) as *const _);e=x2(e,_mm512_clmulepi64_epi128::<0>(k,s[n]));o=x2(o,_mm512_clmulepi64_epi128::<1>(k,s[n]))}}
   if i>0{let q=y.add(8*i-64) as *mut i64;let r=nw+8-i;let m=if r>=8{255}else{(1u8<<r)-1};_mm512_mask_storeu_epi64(q,m,x3(_mm512_maskz_loadu_epi64(m,q),po,_mm512_alignr_epi64::<1>(e,pe)))}pe=e;po=o}}
 #[cfg(not(target_feature="vpclmulqdq"))] #[inline(never)] unsafe fn toep1(&self,key:&[u64],b:*const u8,y:*mut u8,nw:usize){let p=b as *const i64;let s:[__m128i;6]=std::array::from_fn(|j|_mm_set_epi64x(if 16*j<self.sl{p.add(2*j).read_unaligned()}else{0},if 2*j+1<NS{p.add(2*j+1).read_unaligned()}else{0}));let kp=key.as_ptr();
  let pr=|i:usize|{let k=|j:usize|_mm_loadu_si128(kp.add(i+10-2*j) as *const _);let mut a=_mm_clmulepi64_si128(k(5),s[5],0x11);if NS==12{a=_mm_xor_si128(a,_mm_clmulepi64_si128(k(5),s[5],0))}for j in 0..5{a=_mm_ternarylogic_epi64(a,_mm_clmulepi64_si128(k(j),s[j],0),_mm_clmulepi64_si128(k(j),s[j],0x11),0x96)}a};
  let mut e=pr(0);for i in(0..nw).step_by(2){let(o,n)=(pr(i+1),pr(i+2));let q=y.add(8*i) as *mut i64;let m=if i+1<nw{3}else{1};_mm_mask_storeu_epi64(q,m,_mm_ternarylogic_epi64(_mm_loadu_si128(q as *const _),o,_mm_alignr_epi8::<8>(n,e),0x96));e=n}}
 /// serialise column idx: salt || rows
 #[inline] pub unsafe fn ser(&self,v:*const V,idx:usize,sr:&mut Rng,b:*mut u8){sr.seek(idx as u64*8);for j in 0..self.sl.div_ceil(16){(b.add(16*j) as *mut F).write_unaligned(sr.f())}let g=self.rows/64;let r=self.rows%64;let y=b.add(self.sl);
  std::ptr::copy_nonoverlapping(v as *const u8,y,128*g);if r>0{_mm512_storeu_si512(y.add(128*g) as *mut _,*v.add(2*g));_mm512_storeu_si512(y.add(128*g+r) as *mut _,*v.add(2*g+1))}if self.mode==1{self.toep(&self.key,b,(2*self.rows).div_ceil(8))}}
 pub fn bpos(&self,r:usize)->(usize,usize){let g=r/64;let n=64.min(self.rows-64*g);(self.sl+128*g+r%64,self.sl+128*g+r%64+n)}
 pub fn leafh(&self,y:&[u8])->[u8;DG]{let mut o=[0;DG];if self.mode<2{ts(y,D_COL,&mut o)}else{let mut b=[0u8;192];b[..SLT].copy_from_slice(&y[..SLT]);ts(&y[SLT..],D_COL,&mut b[SLT..SLT+ND]);unsafe{self.toep(&self.key,b.as_mut_ptr(),ND.div_ceil(8))};ts(&b[..SLT+ND],D_LF,&mut o)}o}
 #[inline(never)] pub fn decode(&self,y:&[u8],key:&[u64])->Vec<u16>{let mut b=y.to_vec();b.resize(y.len()+64,0);if self.mode==1{unsafe{self.toep(key,b.as_mut_ptr(),(2*self.rows).div_ceil(8))}}(0..self.rows).map(|r|{let(a,c)=self.bpos(r);b[a]as u16|(b[c]as u16)<<8}).collect()}}
#[inline(always)] unsafe fn outd(a:&[V;25],i:usize,o:*mut u8){let p=a.as_ptr() as *const u64;for j in 0..ND/8{(o.add(8*j) as *mut u64).write_unaligned(*p.add(8*j+i))}if ND==64{return}let z=*p.add(40+i);(o.add(40) as *mut u32).write_unaligned(z as u32);*o.add(44)=(z>>32)as u8}
/// one tree level over t strata of n nodes (stride AR*ceil(n/AR))
pub fn level(a:&[u8],t:usize,n:usize)->Vec<u8>{let q=n.div_ceil(AR);let st=q.div_ceil(AR)*AR;let mut o=vec![0u8;t*st*DG+1100];for i0 in(0..t*q).step_by(8){unsafe{let s=sponge8(a.as_ptr().add(AR*ND*i0),AR*ND,AR*ND,D_NODE,12);for i in i0..(i0+8).min(t*q){outd(&s,i-i0,o.as_mut_ptr().add((i/q*st+i%q)*DG))}}}o}
pub fn top(r:&[u8])->[u8;DG]{let mut n=r.len()/DG;let mut a=r.to_vec();a.resize(a.len()+1200,0);while n>1{a=level(&a,1,n);n=n.div_ceil(AR)}a[..DG].try_into().unwrap()}
#[derive(Clone,Copy,PartialEq)] pub struct Ch{pub r:F,pub t:[F;2],pub g:[F;2]}
fn frob(mut a:F,n:usize)->F{for _ in 0..n{a=sq(a)}a}
impl Ch{pub fn ok(&self)->bool{frob(self.r,64)!=self.r&&self.t.iter().all(|&t|frob(t,16)!=t)&&self.g[1]!=0}
 pub fn derive(b:u32,id:&[u8;32],d1:&[u8;24])->Option<Ch>{let mut o=[0u8;88];gt(G_Q1,&[id,d1],&mut o);let f=|i:usize|F::from_le_bytes(o[8+16*i..24+16*i].try_into().unwrap());let c=Ch{r:f(0),t:[f(1),f(2)],g:[f(3),f(4)]};
  if u64::from_le_bytes(o[..8].try_into().unwrap())&((1<<b)-1)==0&&c.ok(){Some(c)}else{None}}}
pub fn d1of(rt:&[u8;DG],nu:u64)->[u8;24]{let mut o=[0;24];ts(&[&rt[..],&nu.to_le_bytes()].concat(),D_D1,&mut o);o}
pub fn grind(b:u32,rt:&[u8;DG],id:&[u8;32],mut n:u64)->u64{unsafe{let mut p=[0u8;64];p[..ND].copy_from_slice(rt);let w=|s:&[u8],i:usize|_mm512_set1_epi64(i64::from_le_bytes(s[8*i..8*i+8].try_into().unwrap()));let pad=_mm512_set1_epi64((0x80u64<<56)as i64);
 loop{let nu=_mm512_add_epi64(_mm512_set1_epi64(n as i64),_mm512_set_epi64(7,6,5,4,3,2,1,0));let mut a=[vz();25];for i in 0..8{a[i]=w(&p,i)}if ND==64{a[8]=nu;a[9]=_mm512_set1_epi64(D_D1 as i64)}else{a[5]=x2(a[5],_mm512_slli_epi64::<40>(nu));a[6]=x2(_mm512_srli_epi64::<24>(nu),_mm512_set1_epi64((D_D1 as i64)<<40));}a[16]=pad;kp8(&mut a,12);
  let mut g=[vz();25];for i in 0..4{g[i]=w(id,i)}g[4]=a[0];g[5]=a[1];g[6]=a[2];g[7]=_mm512_set1_epi64(gd(G_Q1) as i64);g[16]=pad;kp8(&mut g,GR);let m=_mm512_testn_epi64_mask(g[0],_mm512_set1_epi64((1i64<<b)-1));if m!=0{return n+m.trailing_zeros()as u64}n+=8}}}
/// prod_{h<n}(r+h) by subspace polynomials
pub fn zpre(r:F,n:usize)->F{let k=kt();let mut c:[u16;11]=std::array::from_fn(|i|1<<i);let(mut s,mut z)=(r,1);for j in 0..11{if n>>j&1==1{z=mul(z,s^ap2(&k.em,(j+1..11).fold(0,|a,i|if n>>i&1==1{a^c[i]}else{a})))}s=mul(s,s^emb(c[j]));let q=c[j];for i in j+1..11{c[i]=km(c[i],c[i]^q)}}z}
/// record fields in F after (d1,id): r,th1,th2,g0,g1,y,Z+,Zall,N
pub fn record(sh:&Sh,c:&Ch,x:&[u16])->[F;9]{let n=x.len().min(256);let mut v:Vec<F>=(0..n).map(|i|c.t[1]^emb(i as u16)).chain((0..x.len().div_ceil(256)).map(|i|c.t[0]^emb(i as u16))).collect();binv(&mut v);let mut y=0;for(h,x)in x.chunks(256).enumerate(){let mut s=Acc::new();for(i,&z)in x.iter().enumerate(){s.add(v[i],emb(z))}y^=mul(s.red(),v[n+h])}
 [c.r,c.t[0],c.t[1],c.g[0],c.g[1],y,zpre(c.r,sh.m+8),zpre(c.r,sh.m+sh.mq),mul(c.g[0],c.g[0]^c.g[1])^mul(kt().delta,mul(c.g[1],c.g[1]))]}
pub struct Tab{pub lam:Vec<F>,pub lq:Vec<F>,pub c:[Vec<F>;2],pub a:Vec<F>,pub b:Vec<F>}
impl Tab{pub fn new(sh:&Sh,f:&[F;9])->Tab{let e=|i:usize|emb(i as u16);let(n0,n1,n2)=(sh.m+sh.mq,sh.rn+1,sh.ng.div_ceil(256));let mut v:Vec<F>=(0..n0).map(|i|f[0]^e(i)).chain((0..n1).map(|i|f[8]^mul(e(i),e(i)^f[4]))).chain((0..n2).map(|i|f[1]^e(i))).chain((0..256).map(|i|f[2]^e(i))).collect();binv(&mut v);
 Tab{lam:(0..sh.m+8).map(|i|mul(mul(v[i],f[6]),sh.cl_[i])).collect(),lq:(0..sh.mq).map(|i|mul(mul(v[sh.m+i],f[7]),sh.cq[i])).collect(),c:[(0..n1).map(|i|mul(v[n0+i],f[3]^f[4]^e(i))).collect(),(0..n1).map(|i|mul(v[n0+i],f[4])).collect()],a:v[n0+n1..n0+n1+n2].to_vec(),b:v[n0+n1+n2..].to_vec()}}
 pub fn lrow(&self,sh:&Sh,i:usize)->F{if i<sh.m{self.lam[i]}else{mul(self.lam[sh.m+(i-sh.m)/16],kt().be[(i-sh.m)%16])}}
 /// mu[q*mp+l], q = degree
 #[inline(never)] pub fn mu(&self,sh:&Sh)->Vec<F>{let mp=sh.m.div_ceil(8)*8;let mut u=vec![0;sh.p.div_ceil(24)*24*mp];let(mut lr,mut z)=(u32::MAX,0);for &(r,l,p) in &sh.gl{if r!=lr{lr=r;z=mul(self.a[r as usize>>8],self.b[r as usize&255])}u[(sh.p-1-p as usize)*mp+l as usize]^=z}for(l,p,z)in self.g2(sh){u[(sh.p-1-p)*mp+l]^=z}u}
 pub fn g2(&self,sh:&Sh)->Vec<(usize,usize,F)>{let mut h=std::collections::BTreeMap::new();for &(r,l,p,c) in &sh.gl2{*h.entry((l as usize,p as usize)).or_insert(0)^=mul(c,mul(self.a[r as usize>>8],self.b[r as usize&255]))}h.iter().map(|(k,v)|(k.0,k.1,*v)).collect()}
 pub fn gm(&self,sh:&Sh,a:F,b:F)->[F;2]{let(c,d)=(self.c[0][sh.rn],self.c[1][sh.rn]);let t=mul(d,b);[mul(c,a)^mul(t,kt().delta),mul(c,b)^mul(d,a)^t]}}
#[derive(Clone,PartialEq)] pub struct Msg{pub w:Vec<F>,pub q:Vec<F>,pub g:[Vec<F>;2],pub v:Vec<u16>}
#[inline(never)] pub fn respond(sh:&Sh,c:&Mat,tb:&Tab)->Msg{let k=kt();let mut acc=vec![vz();sh.k*16];let mut t=vec![vz();2048];unsafe{
 for g in 0..sh.rn.div_ceil(64){for j in 0..8{for b in 0..8{let r=64*g+8*j+b;let e:V=std::mem::transmute(if r>=sh.rn{[0;4]}else if r<sh.mq{[0,tb.lq[r],tb.c[0][r],tb.c[1][r]]}else{[tb.lrow(sh,r-sh.mq),0,tb.c[0][r],tb.c[1][r]]});for i in 0..1<<b{t[256*j+(1<<b)+i]=x2(t[256*j+i],e)}}}
  let mut mk=[0u64;16];for p in 0..sh.k{let s=c.d.as_ptr().add(p*c.w+2*g);_mm_prefetch::<_MM_HINT_T0>(s.wrapping_add(6*c.w) as *const _);_mm_prefetch::<_MM_HINT_T0>(s.wrapping_add(6*c.w+1) as *const _);for q in 0..2{let mut v=*s.add(q);for u in(0..8).rev(){mk[8*q+u]=_mm512_movepi8_mask(v);v=_mm512_add_epi8(v,v)}}
   let mb=std::hint::black_box(&mk).as_ptr() as *const u8;for u in 0..16{let a=acc.as_mut_ptr().add(p*16+u);_mm_prefetch::<_MM_HINT_T0>(a.wrapping_add(64) as *const _);let l=|j:usize|*t.get_unchecked(256*j+*mb.add(8*u+j)as usize);*a=x3(x3(*a,l(0),l(1)),x3(l(2),l(3),l(4)),x3(l(5),l(6),l(7)))}}}
 let ac=std::slice::from_raw_parts(acc.as_ptr() as *const[F;4],acc.len());let sy=|p:usize,i:usize|{let mut s=Acc::new();for u in 0..16{s.add(k.be[u],ac[16*p+u][i])}s.red()};
 let mu=tb.mu(sh);let mp=sh.m.div_ceil(8)*8;let mut mm=Mat::new(sh.p,8*mp);let sf=_mm_set_epi8(15,13,11,9,7,5,3,1,14,12,10,8,6,4,2,0);
 for q in 0..sh.p{for l in 0..sh.m{let z=mu[q*mp+l];if z!=0{let z=fv(_mm_shuffle_epi8(tv(ap(&k.co,z)),sf));let p=mm.at(q,8*l) as *mut u64;*p=z as u64;*p.add(8)=(z>>64)as u64}}}mm.conv(true);
 let(g0,g1)=(sh.mq/64,(sh.mq+sh.m).div_ceil(64));let n=(1..4).map(|e|sh.p.next_power_of_two()<<e).min_by_key(|&n|n*(1+sh.k.div_ceil(n-sh.p))).unwrap();let cs=n-sh.p;let nc=sh.k.div_ceil(cs);let uw=2*(g1-g0);
 let mut um=Mat::new(cs,32*uw*nc);for p in 0..sh.k{um.d[p%cs*uw*nc+p/cs*uw..][..uw].copy_from_slice(&c.d[p*c.w+2*g0..][..uw])}um.conv(true);let mut ub=vec![vz();um.w*n];nttr(&um,0,n,&mut ub,|_,_|{});
 let mut mb=vec![vz();mm.w*64];let mut gm=Mat::new(n,8*nc);let mut us=vec![vz();uw+1];let mut sv=vec![vz();mp/2];let mk=_mm512_set1_epi32(0xffff);
 nttr(&mm,0,n,&mut mb,|x0,blk|{for(e,r)in blk.chunks(mm.w).enumerate(){let x=x0+e;
   for g in 0..mp/8{let(e,o)=(_mm512_unpacklo_epi8(r[2*g],r[2*g+1]),_mm512_unpackhi_epi8(r[2*g],r[2*g+1]));sv[4*g..4*g+4].copy_from_slice(&[_mm512_and_si512(e,mk),_mm512_srli_epi32::<16>(e),_mm512_and_si512(o,mk),_mm512_srli_epi32::<16>(o)])}
   for ch in 0..nc{let up=ub.as_ptr().add(x*um.w+ch*uw) as *const __m256i;for h in 0..uw{let o=(h/2)*4+h%2;us[h]=_mm512_or_si512(_mm512_cvtepu8_epi16(*up.add(o)),_mm512_slli_epi16::<8>(_mm512_cvtepu8_epi16(*up.add(o+2))))}let a=pwise(&sv,(us.as_ptr() as *const u16).add(sh.mq-64*g0));
   for i in 0..8{let mut v=(a[2*(i%2)+i/4]>>(32*(i/2%2)))as u32;for _ in 0..2{let t=v>>16;v=v&0xffff^t^t<<2^t<<3^t<<5}gm.set(x,8*ch+i,v as u16)}}}});
 intt(&mut gm);gm.conv(false);let pk=|m:&Mat,p:usize,r:usize|unco((0..8).fold(0,|s,a|s|(m.get(p,r+a)as F)<<(16*a)));let mut g=[vec![],vec![]];
 for p in 0..sh.d{let mut z=tb.gm(sh,pk(c,p,sh.rn),pk(c,p,sh.rn+8));for ch in 0..nc{if p>=ch*cs&&p<ch*cs+n{z[0]^=pk(&gm,p-ch*cs,8*ch)}}for i in 0..2{g[i].push(z[i]^if p>=sh.p{sy(p-sh.p,2+i)}else{0})}}
 Msg{w:ac.iter().map(|a|a[0]).collect(),q:(sh.k0..sh.k).map(|p|sy(p,1)).collect(),g,v:(0..sh.nv*sh.d).map(|q|c.get(q%sh.d,sh.rn+16+q/sh.d)).collect()}}}
pub struct Wal{pub c:Mat,pub lv:Vec<Vec<u8>>,pub rt:[u8;DG],pub sr:Rng,pub used:usize,pub done:bool}
#[derive(Clone)] pub struct Open{pub y:Vec<Vec<u8>>,pub sib:Vec<Vec<u8>>}
#[inline(never)] pub fn commit(sh:&Sh,c:Mat,mut sr:Rng,tm:&mut[f64;3])->Wal{let t0=Instant::now();let mut nv=c.clone();nv.conv(true);tm[0]=t0.elapsed().as_secs_f64();let n=sh.t*sh.ns;let st=sh.ns.div_ceil(AR)*AR;let mut a=vec![0u8;sh.t*st*DG+1100];let mut buf=vec![vz();c.w*64];let sd=sh.cl+136;let mut y=vec![0u8;8*sd];let mut th=0.;
 {nttr(&nv,0,n+1,&mut buf,|x0,blk|unsafe{let t1=Instant::now();for(e,r)in blk.chunks(8*c.w).enumerate(){let x=x0+8*e;let yp=y.as_mut_ptr();for i in 0..8{sh.ser(r.as_ptr().add(i*c.w),x+i,&mut sr,yp.add(i*sd))}
   let s=if sh.mode<2{sponge8(yp,sd,sh.cl,D_COL,12)}else{let s=sponge8(yp.add(SLT),sd,sh.cl-SLT,D_COL,12);for i in 0..8{outd(&s,i,yp.add(i*sd+SLT));sh.toep(&sh.key,yp.add(i*sd),ND.div_ceil(8))}sponge8(yp,sd,SLT+ND,D_LF,12)};
   for i in 0..8{let z=x+i;if z>=1&&z<=n{outd(&s,i,a.as_mut_ptr().add(((z-1)/sh.ns*st+(z-1)%sh.ns)*DG))}}}th+=t1.elapsed().as_secs_f64()})}
 tm[1]=t0.elapsed().as_secs_f64()-th-tm[0];let mut lv=vec![a];let mut q=sh.ns;for _ in 0..sh.h{let z=level(lv.last().unwrap(),sh.t,q);lv.push(z);q=q.div_ceil(AR)}
 let r:Vec<u8>=(0..sh.t).flat_map(|j|lv[sh.h][AR*ND*j..AR*ND*j+DG].to_vec()).collect();tm[2]=t0.elapsed().as_secs_f64()-tm[0]-tm[1];Wal{rt:top(&r),c,lv,sr,used:0,done:false}}
/// all prover coins = G(class id, x, ctx, every lane, seed); fills the mask rows, returns (row coins, salt coins). seed must hold fresh entropy per proof (the session counter is RAM only)
pub fn coins(sh:&Sh,w:&mut[u32],x:&[u16],ctx:&[u8],seed:&[u8])->(Rng,Rng){let nt=sh.l.nt;w[sh.m*nt..].fill(0);let mut h=vec![];for i in(0..sh.m).step_by(8){h.extend(&unsafe{sponge8(w.as_ptr().add(i*nt) as *const u8,4*nt,4*nt,gd(G_LANE),GR)}[..4])}
 let mut o=[0;64];gt(G_COIN,&[&sh.id(x,ctx),b8::<V>(&h),seed],&mut o);let mut r=Rng::key(o[..32].try_into().unwrap());for i in sh.m..sh.m+128{for c in w[i*nt..i*nt+sh.l.nw].chunks_mut(4){let z=r.f();for(j,y)in c.iter_mut().enumerate(){*y=(z>>(32*j))as u32}}}(r,Rng::key(o[32..].try_into().unwrap()))}
pub fn wallet(sh:&Sh,w:&mut[u32],x:&[u16],ctx:&[u8],seed:&[u8])->(Up,Wal){let(mut r,s)=coins(sh,w,x,ctx,seed);let mut wl=commit(sh,sh.rowsm(w,&mut r),s,&mut[0.;3]);(wl.answer(sh,x,ctx).unwrap(),wl)}
impl Wal{/// one challenge per commitment
 pub fn answer(&mut self,sh:&Sh,x:&[u16],ctx:&[u8])->Option<Up>{if self.done{return None}self.done=true;let id=sh.id(x,ctx);let mut nu=0;loop{nu=grind(sh.b,&self.rt,&id,nu);let d1=d1of(&self.rt,nu);if let Some(c)=Ch::derive(sh.b,&id,&d1){return Some(Up{d1,rt:self.rt,nu,m:respond(sh,&self.c,&Tab::new(sh,&record(sh,&c,x)))})}nu+=1}}
 pub fn open(&mut self,sh:&Sh,pos:&[usize])->Option<Open>{if self.used>=U||pos.len()!=sh.t||pos.iter().any(|&e|e>=sh.ns){return None}self.used+=1;let o=self.c.hornern(&pos.iter().enumerate().map(|(j,e)|kt().om[1+j*sh.ns+e]).collect::<Vec<_>>(),sh.k,sh.rn/64*2);let mut r=Open{y:vec![],sib:vec![]};
 for(j,&e)in pos.iter().enumerate(){let x=1+j*sh.ns+e;let mut y=vec![0u8;sh.cl+136];unsafe{sh.ser(o.as_ptr().add(j*self.c.w),x,&mut self.sr,y.as_mut_ptr())};y.truncate(sh.cl);r.y.push(y);
  let(mut e,mut n,mut s)=(e,sh.ns,vec![]);for v in &self.lv[..sh.h]{let b=j*n.div_ceil(AR)*AR+e/AR*AR;for i in 0..AR{if i!=e%AR{s.extend(&v[(b+i)*DG..(b+i+1)*DG])}}e/=AR;n=n.div_ceil(AR)}r.sib.push(s)}Some(r)}}
#[inline(never)] pub fn rootof(sh:&Sh,pos:&[usize],o:&Open)->[u8;DG]{let t8=sh.t.div_ceil(8)*8;let mut r=vec![0u8;t8*DG];let sd=sh.cl+136;let mut y=vec![0u8;8*sd];for j0 in(0..sh.t).step_by(8){let n=8.min(sh.t-j0);for i in 0..n{y[i*sd..i*sd+sh.cl].copy_from_slice(&o.y[j0+i])}unsafe{let yp=y.as_mut_ptr();
  let mut s=if sh.mode<2{sponge8(yp,sd,sh.cl,D_COL,12)}else{let s=sponge8(yp.add(SLT),sd,sh.cl-SLT,D_COL,12);for i in 0..8{outd(&s,i,yp.add(i*sd+SLT));sh.toep(&sh.key,yp.add(i*sd),ND.div_ceil(8))}sponge8(yp,sd,SLT+ND,D_LF,12)};
  for v in 0..sh.h{for i in 0..n{let q=pos[j0+i]/AR.pow(v as u32)%AR*DG;let b=&o.sib[j0+i][SB*v..SB*v+SB];std::ptr::copy_nonoverlapping(b.as_ptr(),yp.add(i*sd),q);std::ptr::copy_nonoverlapping(b.as_ptr().add(q),yp.add(i*sd+q+DG),SB-q);outd(&s,i,yp.add(i*sd+q))}s=sponge8(yp,sd,AR*ND,D_NODE,12)}
  for i in 0..8{outd(&s,i,r.as_mut_ptr().add((j0+i)*DG))}}}top(&r[..sh.t*DG])}
/// session weights: positions, zeta_j, eta
pub struct Ses{pub pos:Vec<usize>,pub xs:Vec<u16>,pub z:Vec<F>,pub eta:Vec<F>,pub wt:Vec<F>,pub w1:Vec<F>,pub xm:M4,pub xp:Vec<F>,pub xq:Vec<F>}
impl Ses{pub fn new(sh:&Sh,pos:&[usize],z:&[F],eb:&[F],m4:bool)->Ses{let k=kt();let xs:Vec<u16>=pos.iter().enumerate().map(|(j,e)|k.om[1+j*sh.ns+e]).collect();let eta=btab(eb);let e2:Vec<F>=(0..31).map(|i|ap2(&eta,k.ex[i])).collect();let pwx=|x:u16,p:usize|k.ex[k.lg[x as usize]as usize*p%65535];
 let(mut wt,mut w1,mut ee)=(vec![],vec![],vec![0usize;sh.t]);for p in 0..sh.d{let mut s=[vz();4];for j in 0..xs.len(){unsafe{let y=_pdep_u32(k.ex[ee[j]]as u32,0x55555555)*3;ee[j]+=k.lg[xs[j]as usize]as usize;if ee[j]>=65535{ee[j]-=65535}let z=_mm512_broadcast_i32x4(tv(z[j]));for e in 0..4{s[e]=_mm512_mask_xor_epi64(s[e],(y>>(8*e))as u8,s[e],z)}}}let s:[F;16]=unsafe{std::mem::transmute(s)};let dot=|e:&[F]|{let mut a=Acc::new();for b in 0..16{a.add(s[b],e[b])}a.red()};wt.push(dot(&k.be));if p<sh.k{for u in 0..16{w1.push(dot(&e2[u..]))}}}
 Ses{xm:M4::new(if m4{16*sh.t}else{0},sh.p,|o,i|pwx(xs[o/16],i)>>(o%16)&1==1),xq:(0..sh.t*sh.p).map(|i|emb(pwx(xs[i/sh.p],sh.p-1-i%sh.p))).collect(),xp:xs.iter().map(|&x|emb(pwx(x,sh.p))).collect(),pos:pos.to_vec(),xs,z:z.to_vec(),eta,wt,w1}}
 /// same values as mux, from runs of the glue (no M4 needed)
 #[inline(never)] pub fn mux2(&self,sh:&Sh,tb:&Tab)->Vec<F>{let mp=sh.m.div_ceil(8)*8;let mut r=vec![0;sh.t*mp];let mut s=vec![0;sh.pat.len()];let g2=tb.g2(sh);for j in 0..sh.t{let x=&self.xq[j*sh.p..];for(o,&(lo,p,n))in s.iter_mut().zip(&sh.pat){*o=dot(&tb.b[lo..lo+n],&x[p..])}
  for(o,v)in r[j*mp..].iter_mut().zip(&sh.run){let mut a=Acc::new();for &(h,i) in v{unsafe{a.add(*tb.a.get_unchecked(h as usize),*s.get_unchecked(i as usize))}}*o=a.red()}for &(l,p,z) in &g2{r[j*mp+l]^=mul(z,x[p])}}r}
 /// mu_l(x_j) at [j*mp+l]
 #[inline(never)] pub fn mux(&self,sh:&Sh,mu:&[F])->Vec<F>{let mp=sh.m.div_ceil(8)*8;let be=&kt().be;let mut r=vec![0;sh.t*mp];let mut o=vec![vz();16*sh.t];let mut inp=vec![vz();self.xm.np*24];for l in(0..sh.m).step_by(4){for(q,v)in inp.iter_mut().enumerate(){*v=unsafe{_mm512_loadu_si512(mu.as_ptr().add(q*mp+l) as *const _)}}
  self.xm.run(&inp,self.xm.np,0,&mut o);let f=unsafe{std::slice::from_raw_parts(o.as_ptr() as *const F,64*sh.t)};for j in 0..sh.t{for i in 0..4{let mut a=Acc::new();for b in 0..16{a.add(be[b],f[64*j+4*b+i])}r[j*mp+l+i]=a.red()}}}r}}
#[inline] pub fn dot(a:&[F],b:&[F])->F{let mut s=Acc::new();for(x,y)in a.iter().zip(b){s.add(*x,*y)}s.red()}
/// wire values at r: committed from msg, public ones folded natively (withv: disclosed words too)
#[inline(never)] pub fn wires(sh:&Sh,tb:&Tab,m:&Msg,withv:bool)->Vec<F>{let l=&sh.l;let mut w=vec![0;32*l.nt];w[..16*sh.k0].copy_from_slice(&m.w[..16*sh.k0]);let np=l.pv-l.nw;
 for i in 0..sh.m{let mut f=|o:usize,mut y:u32|while y!=0{w[o+y.trailing_zeros()as usize]^=tb.lam[i];y&=y-1};for j in 0..np{f(32*(l.nw+j),sh.pubw[i*np+j])}if withv{unsafe{let z=_mm512_broadcast_i32x4(tv(tb.lam[i]));let mut q=sh.vpos(i,0);let mut c=q%sh.d;let p=w.as_mut_ptr().add(32*l.pv) as *mut V;for j in 0..2*l.nvw{let y=_pdep_u32(m.v[q]as u32,0x55555555)*3;for e in 0..4{let a=p.add(4*j+e);let b=_mm512_loadu_si512(a);_mm512_storeu_si512(a,_mm512_mask_xor_epi64(b,(y>>(8*e))as u8,b,z))}q+=1;c+=1;if c==sh.d-1{c=0;q+=3*sh.d+1}}}}}w}
/// C0..C4 on decoded columns
#[inline(never)] pub fn checks(sh:&Sh,f:&[F;9],m:&Msg,se:&Ses,cols:&[Vec<u16>])->[bool;5]{let tb=Tab::new(sh,f);let w=wires(sh,&tb,m,true);let mut fx=Fx{w:&w,acc:[0;32],phi:vec![0;sh.k0],ab:None};circ(&mut fx,&sh.l);fx.phi.extend(&m.q);
 let mx=se.mux2(sh,&tb);let mp=sh.m.div_ceil(8)*8;let lr:Vec<F>=(0..sh.m+128).map(|i|tb.lrow(sh,i)).collect();let mut r=[0;4];let mut rv=vec![0;sh.nv];let xa:Vec<F>=(0..8).map(|a|1<<a).collect();
 for(j,c)in cols.iter().enumerate(){let e:Vec<F>=c.iter().map(|&v|emb(v)).collect();let h:Vec<F>=c[sh.mq..sh.rn].iter().map(|&v|ap2(&se.eta,v)).collect();let g=tb.gm(sh,dot(&e[sh.rn..],&xa),dot(&e[sh.rn+8..],&xa));
  let s=[dot(&h,&lr),dot(&e,&tb.lq),dot(&e[sh.mq..],&mx[j*mp..j*mp+sh.m])^mul(se.xp[j],dot(&e[..sh.rn],&tb.c[0]))^g[0],mul(se.xp[j],dot(&e[..sh.rn],&tb.c[1]))^g[1]];for i in 0..4{r[i]^=mul(se.z[j],s[i])}for i in 0..sh.nv{rv[i]^=mul(se.z[j],e[sh.rn+16+i])}}
 [m.g[0][sh.p-1]==f[5]&&m.g[1][sh.p-1]==0,dot(&se.w1,&m.w)==r[0],dot(&se.wt,&fx.phi)==r[1],dot(&se.wt,&m.g[0])==r[2]&&dot(&se.wt,&m.g[1])==r[3],
  (0..sh.nv).all(|i|{let mut s=Acc::new();for p in 0..sh.d{s.add(se.wt[p],emb(m.v[i*sh.d+p]))}s.red()==rv[i]})]}
#[derive(Clone)] pub struct Up{pub d1:[u8;24],pub rt:[u8;DG],pub nu:u64,pub m:Msg}
/// before D1: lengths, challenge, d1 = TS(rt1,nu)
pub fn admit(sh:&Sh,x:&[u16],ctx:&[u8],u:&Up)->Option<Ch>{let m=&u.m;if m.w.len()!=16*sh.k||m.q.len()!=sh.k-sh.k0||m.g.iter().any(|g|g.len()!=sh.d)||m.v.len()!=sh.nv*sh.d||x.len()!=sh.nx||d1of(&u.rt,u.nu)!=u.d1{return None}Ch::derive(sh.b,&sh.id(x,ctx),&u.d1)}
pub fn pathok(sh:&Sh,pos:&[usize],u:&Up,o:&Open)->bool{o.y.len()==sh.t&&o.sib.len()==sh.t&&o.y.iter().all(|y|y.len()==sh.cl)&&o.sib.iter().all(|y|y.len()==SB*sh.h)&&rootof(sh,pos,o)==u.rt}
pub fn verify(sh:&Sh,x:&[u16],ctx:&[u8],u:&Up,se:&Ses,o:&Open)->bool{let m=&u.m;let Some(c)=admit(sh,x,ctx,u)else{return false};if !pathok(sh,&se.pos,u,o){return false}
 checks(sh,&record(sh,&c,x),m,se,&o.y.iter().map(|y|sh.decode(y,&sh.key)).collect::<Vec<_>>())==[true;5]}
/// soundness extractor: key symbols (n -> lane n%8, column n/8) from two responses of a rewound prover to one commitment
pub fn extract(sh:&Sh,t:[&Tab;2],m:[&Msg;2])->Option<Vec<u16>>{let b=|i:usize|(0..128).map(|j|t[i].lrow(sh,sh.m+j)).collect::<Vec<F>>();let(i0,b1)=(btab(&minv(&b(0))?),btab(&b(1)));let ps=|a:F,c:F|ap(&b1,ap(&i0,a))^c;
 let tb=btab(&(0..8).map(|l|ps(t[0].lam[l],t[1].lam[l])).collect::<Vec<F>>());if tb[1..].contains(&0){return None}let mut o=vec![0u16;16*sh.l.xw];
 for v in 0..32*sh.l.xw{let q=32*sh.l.x+v;let z=ps(m[0].w[q],m[1].w[q]);let w=tb.iter().position(|&y|y==z)?;for l in 0..8{o[v/16*8+l]|=((w>>l&1)as u16)<<(v%16)}}Some(o)}
#[cfg(not(target_feature="vpclmulqdq"))] #[inline(never)] unsafe fn pwise(sv:&[V],uq:*const u16)->[F;4]{let mut a=[_mm_setzero_si128();4];let mut t=[vz();1];for g in 0..sv.len()/4{let s=sv.as_ptr().add(4*g) as *const __m128i;t[0]=_mm512_cvtepu16_epi64(_mm_loadu_si128(uq.add(8*g) as *const _));let tp=std::hint::black_box(&t).as_ptr() as *const __m128i;
 for j in 0..4{let u=*tp.add(j);for q in 0..2{let(y,z)=(*s.add(4*q+j),*s.add(8+4*q+j));a[2*q]=_mm_ternarylogic_epi64(a[2*q],_mm_clmulepi64_si128(y,u,0),_mm_clmulepi64_si128(z,u,0x10),0x96);a[2*q+1]=_mm_ternarylogic_epi64(a[2*q+1],_mm_clmulepi64_si128(y,u,1),_mm_clmulepi64_si128(z,u,0x11),0x96)}}}a.map(fv)}
#[cfg(target_feature="vpclmulqdq")] #[inline(never)] unsafe fn pwise(sv:&[V],uq:*const u16)->[F;4]{let mut a=[vz();4];for(g,s)in sv.chunks_exact(4).enumerate(){let u=_mm512_cvtepu16_epi64(_mm_loadu_si128(uq.add(8*g) as *const _));
 for q in 0..2{let(y,z)=(s[q],s[2+q]);a[2*q]=x3(a[2*q],_mm512_clmulepi64_epi128::<0>(y,u),_mm512_clmulepi64_epi128::<0x10>(z,u));a[2*q+1]=x3(a[2*q+1],_mm512_clmulepi64_epi128::<1>(y,u),_mm512_clmulepi64_epi128::<0x11>(z,u))}}a.map(|v|{let f:[F;4]=std::mem::transmute(v);f[0]^f[1]^f[2]^f[3]})}
