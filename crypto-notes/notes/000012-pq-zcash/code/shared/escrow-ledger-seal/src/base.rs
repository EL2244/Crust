// shared: fields, Keccak, transcript
use std::arch::x86_64::*;
pub type F=u128; // GF(2)[x]/(x^128+x^7+x^2+x+1)
#[inline(always)] pub fn tv(a:F)->__m128i{unsafe{std::mem::transmute(a)}}
#[inline(always)] pub fn fv(a:__m128i)->F{unsafe{std::mem::transmute(a)}}
#[derive(Clone,Copy)] pub struct Acc(__m128i,__m128i,__m128i); // lazy dot product
impl Acc{ #[inline(always)] pub fn new()->Acc{unsafe{let z=_mm_setzero_si128();Acc(z,z,z)}}
 #[inline(always)] pub fn add(&mut self,a:F,b:F){unsafe{let(a,b)=(tv(a),tv(b));
  self.0=_mm_xor_si128(self.0,_mm_clmulepi64_si128(a,b,0));self.2=_mm_xor_si128(self.2,_mm_clmulepi64_si128(a,b,0x11));
  self.1=_mm_ternarylogic_epi64(self.1,_mm_clmulepi64_si128(a,b,1),_mm_clmulepi64_si128(a,b,0x10),0x96);}}
 #[inline(always)] pub fn red(self)->F{unsafe{let p=_mm_set1_epi64x(0x87);let Acc(l,m,h)=self;
  let m=_mm_xor_si128(m,_mm_clmulepi64_si128(h,p,1));let l=_mm_ternarylogic_epi64(l,_mm_clmulepi64_si128(h,p,0),_mm_bslli_si128(m,8),0x96);
  fv(_mm_xor_si128(l,_mm_clmulepi64_si128(m,p,1)))}}}
#[inline(always)] pub fn mul(a:F,b:F)->F{let mut c=Acc::new();c.add(a,b);c.red()}
pub fn pw(mut a:F,mut e:u128)->F{let mut r=1;while e>0{if e&1==1{r=mul(r,a)}a=mul(a,a);e>>=1}r}
#[inline(always)] pub fn sq(a:F)->F{unsafe{let a=tv(a);Acc(_mm_clmulepi64_si128(a,a,0),_mm_setzero_si128(),_mm_clmulepi64_si128(a,a,0x11)).red()}}
pub fn inv(a:F)->F{let mut b=a;let mut n=1;for _ in 0..6{let mut c=b;for _ in 0..n{c=sq(c)}b=mul(sq(mul(c,b)),a);n=2*n+1}sq(b)}
pub fn binv(v:&mut[F]){let mut p=vec![0;v.len()];let mut a=[1;4];for(x,q)in v.chunks(4).zip(p.chunks_mut(4)){for j in 0..x.len(){q[j]=a[j];a[j]=mul(a[j],x[j])}}
 let(s,t)=(mul(a[0],a[1]),mul(a[2],a[3]));let i=inv(mul(s,t));let(s,t)=(mul(i,t),mul(i,s));a=[mul(s,a[1]),mul(s,a[0]),mul(t,a[3]),mul(t,a[2])];for(x,q)in v.chunks_mut(4).zip(p.chunks(4)).rev(){for j in 0..x.len(){let t=mul(a[j],q[j]);a[j]=mul(a[j],x[j]);x[j]=t}}}
/// eq table, index bit b <-> z[b]
pub fn eqt(z:&[F])->Vec<F>{let mut t=vec![1u128];for &x in z{let n=t.len();for i in 0..n{let h=mul(t[i],x);t[i]^=h;t.push(h)}}t}
pub const RC:[u64;24]=[1,0x8082,0x800000000000808a,0x8000000080008000,0x808b,0x80000001,0x8000000080008081,0x8000000000008009,0x8a,0x88,0x80008009,0x8000000a,0x8000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,0x800a,0x800000008000000a,0x8000000080008081,0x8000000000008080,0x80000001,0x8000000080008008];
pub const RO:[u32;25]=[0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14];
macro_rules! un25{($m:ident)=>{$m!(0);$m!(1);$m!(2);$m!(3);$m!(4);$m!(5);$m!(6);$m!(7);$m!(8);$m!(9);$m!(10);$m!(11);$m!(12);$m!(13);$m!(14);$m!(15);$m!(16);$m!(17);$m!(18);$m!(19);$m!(20);$m!(21);$m!(22);$m!(23);$m!(24);}}
pub fn kp(s:&mut[u64;25],nr:usize){let mut a=*s;for r in 24-nr..24{let mut c=[0u64;5];let mut d=[0u64;5];let mut b=[0u64;25];for x in 0..5{c[x]=a[x]^a[x+5]^a[x+10]^a[x+15]^a[x+20]}for x in 0..5{d[x]=c[(x+4)%5]^c[(x+1)%5].rotate_left(1)}
 macro_rules! p{($i:expr)=>{b[$i/5+5*((2*($i%5)+3*($i/5))%5)]=(a[$i]^d[$i%5]).rotate_left(RO[$i]);}} un25!(p);macro_rules! q{($i:expr)=>{a[$i]=b[$i]^(!b[$i-$i%5+($i+1)%5]&b[$i-$i%5+($i+2)%5]);}} un25!(q);a[0]^=RC[r]}*s=a}
/// 8-way Keccak-p[1600,nr]
#[inline(always)] pub fn kp8(a:&mut[__m512i;25],nr:usize){unsafe{for r in 24-nr..24{let z=_mm512_setzero_si512();let mut c=[z;5];let mut d=[z;5];let mut b=[z;25];
 for x in 0..5{c[x]=_mm512_ternarylogic_epi64(_mm512_ternarylogic_epi64(a[x],a[x+5],a[x+10],0x96),a[x+15],a[x+20],0x96);d[x]=_mm512_rol_epi64(c[x],1)}
 macro_rules! p{($i:expr)=>{b[$i/5+5*((2*($i%5)+3*($i/5))%5)]=_mm512_rol_epi64::<{RO[$i] as i32}>(_mm512_ternarylogic_epi64(a[$i],c[($i+4)%5],d[($i+1)%5],0x96));}} un25!(p);
 macro_rules! q{($i:expr)=>{a[$i]=_mm512_ternarylogic_epi64(b[$i],b[$i-$i%5+($i+1)%5],b[$i-$i%5+($i+2)%5],0xD2);}} un25!(q);
 a[0]=_mm512_xor_si512(a[0],_mm512_set1_epi64(RC[r] as i64));}}}
pub fn sponge(m:&[u8],dom:u8,nr:usize,out:&mut[u8]){let mut a=[0u64;25];let nb=m.len()/136;let ab=|a:&mut[u64;25],b:&[u8]|{for i in 0..17{a[i]^=u64::from_le_bytes(b[8*i..8*i+8].try_into().unwrap())}kp(a,nr)};
 for i in 0..nb{ab(&mut a,&m[136*i..])}let mut l=[0u8;136];let r=&m[136*nb..];l[..r.len()].copy_from_slice(r);l[r.len()]^=dom;l[135]^=0x80;ab(&mut a,&l);
 for (i,c) in out.chunks_mut(136).enumerate(){if i>0{kp(&mut a,nr)}for(j,x)in c.iter_mut().enumerate(){*x=(a[j/8]>>(8*(j%8)))as u8}}}
/// h = TurboSHAKE256 (Bertoni et al., ePrint 2023/342), the hash that circuits compute, on twelve Keccak rounds; domain bytes
pub const D_COL:u8=1;pub const D_NODE:u8=2;pub const D_D1:u8=3;pub const D_REC:u8=4;pub const D_RT:u8=5;pub const D_W:u8=6;pub const D_LF:u8=7;pub const D_TD:u8=8;pub const D_A:u8=9;
pub fn ts(m:&[u8],dom:u8,out:&mut[u8]){sponge(m,dom,12,out)}
/// G = SHAKE256 (native only)
pub const GR:usize=24;
pub fn gx(m:&[u8],out:&mut[u8]){sponge(m,0x1f,GR,out)}
/// tagged G: SHAKE256(m || tag)
pub const G_TR:u8=1;pub const G_LEAF:u8=2;pub const G_NODE:u8=3;pub const G_Q1:u8=4;pub const G_ID:u8=5;pub const G_RNG:u8=6;pub const G_SEED:u8=7;pub const G_REG:u8=8;pub const G_RCH:u8=9;pub const G_RD:u8=10;pub const G_KEY:u8=11;pub const G_GEO:u8=12;pub const G_CLS:u8=13;pub const G_U0:u8=14;pub const G_LANE:u8=15;pub const G_COIN:u8=16;pub const G_RH:u8=17;
pub fn gt(tag:u8,m:&[&[u8]],out:&mut[u8]){let mut v=m.concat();v.push(tag);gx(&v,out)}
pub fn g32(tag:u8,m:&[&[u8]])->[u8;32]{let mut o=[0;32];gt(tag,m,&mut o);o}
/// tag and SHAKE padding as one suffix, for messages of 8j bytes
pub const fn gd(tag:u8)->u64{tag as u64|0x1f00}
pub fn b8<T>(v:&[T])->&[u8]{unsafe{std::slice::from_raw_parts(v.as_ptr() as *const u8,std::mem::size_of_val(v))}}
/// 8 equal-length messages at base+i*stride (len bytes; readable up to the next multiple of 8); returns the states
#[inline(always)] pub unsafe fn sponge8(base:*const u8,stride:usize,len:usize,dom:impl Into<u64>,nr:usize)->[__m512i;25]{let dom:u64=dom.into();let s=stride as i64;let ix=_mm512_set_epi64(7*s,6*s,5*s,4*s,3*s,2*s,s,0);
 let mut a=[_mm512_setzero_si512();25];let nb=len/136;for b in 0..nb{for i in 0..17{a[i]=_mm512_xor_si512(a[i],_mm512_i64gather_epi64::<1>(ix,base.add(136*b+8*i) as *const _))}kp8(&mut a,nr)}
 let r=len-136*nb;let p=base.add(136*nb);for i in 0..r/8{a[i]=_mm512_xor_si512(a[i],_mm512_i64gather_epi64::<1>(ix,p.add(8*i) as *const _))}
 let(q,e)=(r/8,r%8);if e>0{a[q]=_mm512_xor_si512(a[q],_mm512_and_si512(_mm512_i64gather_epi64::<1>(ix,p.add(8*q) as *const _),_mm512_set1_epi64((1i64<<(8*e))-1)))}
 a[q]=_mm512_xor_si512(a[q],_mm512_set1_epi64(((dom as u64)<<(8*e)) as i64));a[16]=_mm512_xor_si512(a[16],_mm512_set1_epi64((0x80u64<<56) as i64));kp8(&mut a,nr);a}
/// Fiat-Shamir transcript under G; proof = byte vector
pub struct Tr{pub st:[u8;32],pub pf:Vec<u8>,pub pos:usize,pub pend:Vec<u8>,pub ok:bool}
impl Tr{pub fn new(pf:Vec<u8>)->Tr{Tr{st:[0;32],pf,pos:0,pend:vec![],ok:true}}
 pub fn absorb(&mut self,b:&[u8]){self.pend.extend_from_slice(b)}
 pub fn put(&mut self,b:&[u8]){self.pf.extend_from_slice(b);self.absorb(b)}
 pub fn putf(&mut self,v:&[F]){for x in v{self.put(&x.to_le_bytes())}}
 pub fn raw(&mut self,n:usize)->Vec<u8>{if self.pos+n>self.pf.len(){self.ok=false;return vec![0;n]}self.pos+=n;self.pf[self.pos-n..self.pos].to_vec()}
 pub fn get(&mut self,n:usize)->Vec<u8>{let v=self.raw(n);self.absorb(&v);v}
 pub fn getf(&mut self,n:usize)->Vec<F>{self.get(16*n).chunks(16).map(|c|u128::from_le_bytes(c.try_into().unwrap())).collect()}
 pub fn bytes(&mut self,n:usize)->Vec<u8>{let mut m=self.st.to_vec();m.append(&mut self.pend);m.push(G_TR);let mut o=vec![0;32+n];gx(&m,&mut o);self.st.copy_from_slice(&o[..32]);o[32..].to_vec()}
 pub fn chs(&mut self,n:usize)->Vec<F>{self.bytes(16*n).chunks(16).map(|c|u128::from_le_bytes(c.try_into().unwrap())).collect()}
 pub fn ch(&mut self)->F{self.chs(1)[0]}
 /// prover grind: nonce with G(st,nonce) low b bits zero (8-way)
 pub fn grind(&mut self,b:u32){self.bytes(0);let n=grind8(&self.st,b,G_TR);self.put(&n.to_le_bytes())}
 pub fn vgrind(&mut self,b:u32){self.bytes(0);let s=self.st;let n=self.get(8);let mut o=[0u8;8];gt(G_TR,&[&s,&n],&mut o);if u64::from_le_bytes(o)&((1u64<<b)-1)!=0{self.ok=false}}}
pub fn grind8(st:&[u8;32],b:u32,tag:u8)->u64{unsafe{let mut n=0i64;loop{let mut a=[_mm512_setzero_si512();25];for i in 0..4{a[i]=_mm512_set1_epi64(i64::from_le_bytes(st[8*i..8*i+8].try_into().unwrap()))}
 a[4]=_mm512_add_epi64(_mm512_set1_epi64(n),_mm512_set_epi64(7,6,5,4,3,2,1,0));a[5]=_mm512_set1_epi64(gd(tag) as i64);a[16]=_mm512_set1_epi64((0x80u64<<56) as i64);kp8(&mut a,GR);
 let m=_mm512_testn_epi64_mask(a[0],_mm512_set1_epi64((1i64<<b)-1));if m!=0{return (n+m.trailing_zeros() as i64) as u64}n+=8}}}
/// coin stream: block j = G(key || j)[..128], key = G(seed)
pub struct Rng{k:[u8;32],c:u64,at:u64,b:[[u64;8];25]}
impl Rng{pub fn new(seed:&[u8])->Rng{Rng::key(&g32(G_SEED,&[seed]))}
 pub fn key(o:&[u8;32])->Rng{Rng{k:*o,c:0,at:!0,b:[[0;8];25]}}
 #[inline(never)] fn load(&mut self){unsafe{self.at=self.c>>6;let mut a=[_mm512_setzero_si512();25];for i in 0..4{a[i]=_mm512_set1_epi64(i64::from_le_bytes(self.k[8*i..8*i+8].try_into().unwrap()))}a[4]=_mm512_add_epi64(_mm512_set1_epi64(8*self.at as i64),_mm512_set_epi64(7,6,5,4,3,2,1,0));a[5]=_mm512_set1_epi64(gd(G_RNG) as i64);a[16]=_mm512_set1_epi64((0x80u64<<56) as i64);kp8(&mut a,GR);self.b=std::mem::transmute(a)}}
 #[inline] pub fn f(&mut self)->F{if self.c>>6!=self.at{self.load()}let(j,q)=((self.c>>3&7)as usize,(self.c&7)as usize);self.c+=1;self.b[2*q][j]as F|(self.b[2*q+1][j]as F)<<64}
 pub fn fill(&mut self,o:&mut[u8]){for c in o.chunks_mut(16){let x=self.f().to_le_bytes();let n=c.len();c.copy_from_slice(&x[..n])}}}
impl Rng{#[inline] pub fn seek(&mut self,c:u64){self.c=c}}
pub const ND:usize=if cfg!(feature="w512"){64}else{45}; pub const AR:usize=if cfg!(feature="w512"){2}else{3}; pub const SLT:usize=if cfg!(feature="w512"){96}else{80};
