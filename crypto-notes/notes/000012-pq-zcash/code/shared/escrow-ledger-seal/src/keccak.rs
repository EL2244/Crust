// batch Keccak-p[12] proof, 128 leaves per word
use crate::{base::*,pcs::*,convert::*};use std::arch::x86_64::*;use std::time::Instant;type V=__m512i;
// LOG collects timings. TAMPER = (kind, position) makes the prover cheat, for the tests that the verifier rejects; kind 0 is honest.
pub static mut LOG:Vec<(&'static str,f64)>=Vec::new();pub static mut TAMPER:(u32,usize)=(0,0);
fn lap(t:&mut Instant,s:&'static str){unsafe{LOG.push((s,t.elapsed().as_secs_f64()*1e3))}*t=Instant::now()}
/// committed segments per call
pub const NS:usize=2;const DP:usize=12/NS;const LW:usize=25*(NS+1);const LO:usize=25*NS;pub const CW:usize=64*LW;
pub static mut FIXD1:[u8;24]=[0;24];
#[derive(Clone)] pub enum Src{K(Vec<u8>),O(usize),T(usize,usize)}
const E0:usize=if SLT+ND<136{ND}else{136-SLT}; // masked-digest bytes in the first leaf block
// Src: a constant, the first bytes of out(call), or a part of its masked digest
#[derive(Clone)] pub struct Seg{pub b:usize,pub off:usize,pub len:usize,pub src:Src}
#[derive(Default,Clone)] pub struct Graph{pub nc:usize,pub prev:Vec<Option<usize>>,pub segs:Vec<Seg>,pub col:Vec<Vec<usize>>,pub path:Vec<Vec<usize>>,pub dirs:Vec<Vec<u8>>,pub d1:usize,pub rec:Vec<usize>,pub rt:usize,pub tm:Vec<[u8;ND]>,pub lf:Vec<usize>,pub gn:usize}
impl Graph{fn sp(&mut self,len:usize,dom:u8)->Vec<usize>{let nb=len/136+1;(0..nb).map(|i|{let b=self.nc;self.nc+=1;self.prev.push(if i>0{Some(b-1)}else{None});
  let off=if i+1<nb{136}else{len-136*i};let mut k=vec![0u8;200-off];if i+1==nb{k[0]^=dom;k[135-off]^=0x80}self.segs.push(Seg{b,off,len:200-off,src:Src::K(k)});b}).collect()}
 fn cp(&mut self,b:usize,off:usize,len:usize,a:usize){self.segs.push(Seg{b,off,len,src:Src::O(a)})}}
pub fn graph(t:usize,collen:usize,dirs:&[Vec<u8>],reclen:usize)->Graph{graph2(t,collen,dirs,reclen,vec![])}
/// collen = |f|; cols[j] = s(SLT)||f when tm is not empty
pub fn graph2(t:usize,collen:usize,dirs:&[Vec<u8>],reclen:usize,tm:Vec<[u8;ND]>)->Graph{let mut g=Graph::default();g.tm=tm;g.gn=1;g.dirs=dirs.to_vec();let mut l=vec![];
 for j in 0..t{let c=g.sp(collen,D_COL);let mut cur=*c.last().unwrap();g.col.push(c);if !g.tm.is_empty(){let c=g.sp(SLT+ND,D_LF);let b=c[0];g.segs.push(Seg{b,off:SLT,len:E0,src:Src::T(cur,0)});if E0<ND{g.segs.push(Seg{b:b+1,off:0,len:ND-E0,src:Src::T(cur,1)})}g.lf.push(b);cur=*c.last().unwrap()}let mut p=vec![];for &e in &dirs[j]{let b=g.sp(AR*ND,D_NODE)[0];g.cp(b,ND*e as usize,ND,cur);cur=b;p.push(b)}g.path.push(p);l.push(cur)}
 while l.len()>1{l=l.chunks(AR).map(|c|{let b=g.sp(AR*ND,D_NODE)[0];for e in 0..AR{if e<c.len(){g.cp(b,ND*e,ND,c[e])}else{g.segs.push(Seg{b,off:ND*e,len:ND,src:Src::K(vec![0;ND])})}}b}).collect()}
 g.d1=g.sp(ND+8,D_D1)[0];g.cp(g.d1,0,ND,l[0]);g.rec=g.sp(reclen,D_REC);g.cp(g.rec[0],0,24,g.d1);g.rt=g.sp(128,D_RT)[0];g}
#[derive(Clone)] pub struct LeafIn{pub cols:Vec<Vec<u8>>,pub sibs:Vec<Vec<[u8;(AR-1)*ND]>>,pub nu:[u8;8],pub rec:Vec<u8>}
pub fn rec_tree(d:&[[u8;32]])->Vec<[u8;32]>{let mut a=d.to_vec();for u in 0..43{let mut m=[0u8;128];for e in 0..4{if 4*u+e<170{m[32*e..32*e+32].copy_from_slice(&a[4*u+e])}}let mut o=[0;32];ts(&m,D_RT,&mut o);a.push(o)}a}
pub fn rec_root(d:&[[u8;32]])->[u8;32]{rec_tree(d)[170]}
pub struct Trace(pub Vec<V>); // [tile of 8 calls][leaf][lane]
fn vz(n:usize)->Vec<V>{vec![unsafe{_mm512_setzero_si512()};n]}
pub fn trace(g:&Graph,ls:&[LeafIn])->(Trace,Vec<bool>,Vec<[u8;32]>){assert!(ls.len()==128*g.gn);let mut t0=Instant::now();let mut tv_=vz((g.nc*g.gn+7)/8*3200);let p=tv_.as_mut_ptr() as *mut u64;let mut ok=vec![true;ls.len()];
 let dg:Vec<[u8;32]>=ls.iter().map(|l|{let mut o=[0;32];ts(&l.rec,D_REC,&mut o);o}).collect();let trees:Vec<_>=dg.chunks(128).map(rec_tree).collect();
 let mut tt=vec![[0u8;ND];g.tm.len()*4];for n in 0..g.tm.len()/4{for v in 1..16usize{for x in 0..ND{tt[16*n+v][x]=tt[16*n+(v&v-1)][x]^g.tm[4*n+v.trailing_zeros() as usize][x]}}}let mut sg=g.segs.clone();sg.sort_by_key(|s|s.b);let mut st=vec![[[0u8;200];8];g.nc];
 for i8 in(0..ls.len()).step_by(8){let tree=&trees[i8/128];let hit=i8==ls.len()-120;for q in 0..8{let(i,l)=(i8%128+q,&ls[i8+q]);let mut put=|cs:&[usize],d:&[u8]|for(b,c)in d.chunks(136).enumerate(){st[cs[b]][q][..c.len()].copy_from_slice(c)};
   for j in 0..g.col.len(){if g.tm.is_empty(){put(&g.col[j],&l.cols[j])}else{put(&g.col[j],&l.cols[j][SLT..]);put(&[g.lf[j]],&l.cols[j][..SLT])}for(h,&e)in g.dirs[j].iter().enumerate(){let e=ND*e as usize;let s=&l.sibs[j][h];let mut m=[0u8;AR*ND];m[..e].copy_from_slice(&s[..e]);m[e+ND..].copy_from_slice(&s[e..]);put(&[g.path[j][h]],&m)}}
   put(&g.rec,&l.rec);st[g.d1][q][ND..ND+8].copy_from_slice(&l.nu);for e in 0..4{st[g.rt][q][32*e..32*e+32].copy_from_slice(if 4*i+e<170{&tree[4*i+e]}else{&[0;32]})}}
  let mut k=0;for b in 0..g.nc{while k<sg.len()&&sg[k].b==b{let s=&sg[k];k+=1;for q in 0..8{match &s.src{Src::K(c)=>st[b][q][s.off..s.off+s.len].copy_from_slice(c),
     Src::T(_,1)=>{}Src::T(a,_)=>{let mut o:[u8;ND]=st[*a][q][..ND].try_into().unwrap();for y in 0..SLT{let v=st[b][q][y] as usize;let(c,d)=(&tt[32*y+(v&15)],&tt[32*y+16+(v>>4)]);for x in 0..ND{o[x]^=c[x]^d[x]}}st[b][q][SLT..SLT+E0].copy_from_slice(&o[..E0]);if E0<ND{st[b+1][q][..ND-E0].copy_from_slice(&o[E0..])}}
     Src::O(a)=>{let o=st[*a][q];if b==g.rec[0]{if hit&&q==1{unsafe{FIXD1.copy_from_slice(&o[..24])}}ok[i8+q]&=o[..24]==st[b][q][..24]}else{st[b][q][s.off..s.off+s.len].copy_from_slice(&o[..s.len])}}}}}
   unsafe{if TAMPER.0==1&&TAMPER.1/200==b&&hit{st[b][1][TAMPER.1%200]^=4}
    let ix=_mm512_set_epi64(175,150,125,100,75,50,25,0);let ox=_mm512_slli_epi64(ix,3);let mut a=[_mm512_setzero_si512();25];let sp=st[b].as_mut_ptr() as *mut i64;
    for x in 0..25{a[x]=_mm512_i64gather_epi64::<8>(ix,sp.add(x) as *const _);if let Some(c)=g.prev[b]{a[x]=_mm512_xor_si512(a[x],_mm512_i64gather_epi64::<8>(ix,(st[c].as_ptr() as *const i64).add(x) as *const _))}
     _mm512_i64scatter_epi64::<8>(p.add(((i8/128*g.nc+b)/8*3200+i8%128*25+x)*8+(i8/128*g.nc+b)%8) as *mut _,ox,a[x])}
    kp8(&mut a,12);for x in 0..25{_mm512_i64scatter_epi64::<8>(sp.add(x) as *mut _,ix,a[x])}}}}
 lap(&mut t0,"native trace");(Trace(tv_),ok,trees.iter().map(|t|t[170]).collect())}
macro_rules! un25{($m:ident)=>{$m!(0);$m!(1);$m!(2);$m!(3);$m!(4);$m!(5);$m!(6);$m!(7);$m!(8);$m!(9);$m!(10);$m!(11);$m!(12);$m!(13);$m!(14);$m!(15);$m!(16);$m!(17);$m!(18);$m!(19);$m!(20);$m!(21);$m!(22);$m!(23);$m!(24);}}
/// theta,rho,pi with strides
#[inline(always)] unsafe fn lin<const S:usize,const O:usize>(a:*const V,b:*mut V){let z=_mm512_setzero_si512();let mut c=[z;5];let mut d=[z;5];
 for x in 0..5{c[x]=_mm512_ternarylogic_epi64(_mm512_ternarylogic_epi64(*a.add(S*x),*a.add(S*(x+5)),*a.add(S*(x+10)),0x96),*a.add(S*(x+15)),*a.add(S*(x+20)),0x96);d[x]=_mm512_rol_epi64(c[x],1)}
 macro_rules! p{($i:expr)=>{*b.add(O*($i/5+5*((2*($i%5)+3*($i/5))%5)))=_mm512_rol_epi64::<{RO[$i] as i32}>(_mm512_ternarylogic_epi64(*a.add(S*$i),c[($i+4)%5],d[($i+1)%5],0x96));}} un25!(p);}
const LS:usize=129; // stride: [state*25+lane][leaf]
#[inline(always)] unsafe fn rnd(a:&mut[V;25],s:usize,hit:bool){let mut b=*a;lin::<1,1>(a.as_ptr(),b.as_mut_ptr());
 macro_rules! q{($i:expr)=>{a[$i]=_mm512_ternarylogic_epi64(b[$i],b[$i-$i%5+($i+1)%5],b[$i-$i%5+($i+2)%5],0xD2);}} un25!(q);a[0]=_mm512_xor_si512(a[0],_mm512_set1_epi64(RC[12+s] as i64));
 if hit&&TAMPER==(2,s){a[7]=_mm512_xor_si512(a[7],_mm512_set_epi64(0,0,0,0,0,1<<40,0,0))}}
#[inline(always)] unsafe fn view(a:&[V;25],s:usize,hit:bool)->[V;25]{let mut a=*a;if hit&&TAMPER==(9,s){a[22]=_mm512_xor_si512(a[22],_mm512_set_epi64(0,0,0,0,0,0,0,8))}a}
/// es = segment start states [tile][seg][leaf][lane]. M=0: states s,s+1 -> o[50][LS]; M=1: B=lin(state s) -> o[25][LS]
#[inline(never)] unsafe fn states<const M:u32>(es:&[V],tile:usize,sg:usize,ly:usize,o:*mut V){for i in 0..128{let p=es.as_ptr().add(((tile*NS+sg)*128+i)*25);let mut a=*(p as *const [V;25]);for x in 0..25{_mm_prefetch(p.add(50+x) as *const i8,_MM_HINT_T0)}let hit=tile==3&&i==77;let s=sg*DP+ly;
 for r in sg*DP..s{rnd(&mut a,r,hit)}let v=view(&a,s,hit);if M==1{lin::<1,LS>(v.as_ptr(),o.add(i))}else{for x in 0..25{*o.add(x*LS+i)=v[x]}rnd(&mut a,s,hit);let v=view(&a,s+1,hit);for x in 0..25{*o.add((25+x)*LS+i)=v[x]}}}}
#[inline(always)] unsafe fn build(p:*const V,t:*mut V){let z=_mm512_setzero_si512();for g in 0..16{let(a,b,c,d)=(*p.add(4*g),*p.add(4*g+1),*p.add(4*g+2),*p.add(4*g+3));let u=[z,a,b,x2(a,b)];let v=[z,c,d,x2(c,d)];for i in 1..16{*t.add(16*g+i)=x2(u[i&3],v[i>>2])}}}
/// 128 rows x (8 calls x 64 z) bits -> 8 x 64 words, call stride cs (in F)
#[inline(never)] unsafe fn twords(q:*mut V,o:*mut F,cs:usize){tr64(q);tr64(q.add(64));
 for z in(0..64).step_by(4){for h in 0..2{let u:[V;4]=std::array::from_fn(|i|if h==0{_mm512_unpacklo_epi64(*q.add(z+i),*q.add(z+i+64))}else{_mm512_unpackhi_epi64(*q.add(z+i),*q.add(z+i+64))});
  let(a,b,c,e)=(_mm512_shuffle_i64x2(u[0],u[1],0x88),_mm512_shuffle_i64x2(u[0],u[1],0xdd),_mm512_shuffle_i64x2(u[2],u[3],0x88),_mm512_shuffle_i64x2(u[2],u[3],0xdd));
  let s=|k:usize,v:V|_mm512_storeu_si512(o.add((2*k+h)*cs+z) as *mut _,v);s(0,_mm512_shuffle_i64x2(a,c,0x88));s(1,_mm512_shuffle_i64x2(b,e,0x88));s(2,_mm512_shuffle_i64x2(a,c,0xdd));s(3,_mm512_shuffle_i64x2(b,e,0xdd));}}}
/// o[unit][lane][z] = sum_i lam_i B_i, bit-sliced; off[half][plane][16]
#[inline(never)] unsafe fn foldb(e:*const V,off:*const u64,t:*mut V,q:*mut V,o:*mut F){for x in 0..25{for h in 0..2{build(e.add(x*LS+64*h),t);let t=t as *const u8;
  for b in 0..128{let mut a=if h==0{_mm512_setzero_si512()}else{*q.add(b)};let mut c=_mm512_setzero_si512();for k in 0..4{let w=*off.add(h*512+4*b+k);let g=|j:usize|*(t.add(4096*k+1024*j+(w>>16*j&0xffff) as usize) as *const V);a=_mm512_ternarylogic_epi64(a,g(0),g(1),0x96);c=_mm512_ternarylogic_epi64(c,g(2),g(3),0x96)}*q.add(b)=x2(a,c)}}
 twords(q,o.add(64*x),1600*NS)}}
#[inline(always)] unsafe fn sw<const J:u32>(p:*mut V,q:*mut V,m:u64){let t=_mm512_ternarylogic_epi64(_mm512_srli_epi64::<J>(*p),*q,_mm512_set1_epi64(m as i64),0x28);*q=_mm512_xor_si512(*q,t);*p=_mm512_xor_si512(*p,_mm512_slli_epi64::<J>(t))}
#[inline(never)] unsafe fn tr64(p:*mut V){for g in 0..8{let mut a:[V;8]=std::array::from_fn(|i|*p.add(g+8*i));let r=a.as_mut_ptr();for i in 0..4{sw::<32>(r.add(i),r.add(i+4),0xffffffff)}for i in[0,1,4,5]{sw::<16>(r.add(i),r.add(i+2),0xffff0000ffff)}for i in[0,2,4,6]{sw::<8>(r.add(i),r.add(i+1),0xff00ff00ff00ff)}for i in 0..8{*p.add(g+8*i)=a[i]}}
 for g in 0..8{let mut a:[V;8]=std::array::from_fn(|i|*p.add(8*g+i));let r=a.as_mut_ptr();for i in 0..4{sw::<4>(r.add(i),r.add(i+4),0x0f0f0f0f0f0f0f0f)}for i in[0,1,4,5]{sw::<2>(r.add(i),r.add(i+2),0x3333333333333333)}for i in[0,2,4,6]{sw::<1>(r.add(i),r.add(i+1),0x5555555555555555)}for i in 0..8{*p.add(8*g+i)=a[i]}}}
pub struct Ctx{pub tw:Tw,emb:Vec<F>,off:Vec<u16>,zp:F}
impl Ctx{pub fn new()->Ctx{let om=(2..99u128).flat_map(|a|{let g=pw(a,u128::MAX/255);(1..255).map(move|e|pw(g,e))}).find(|&w|pw(w,8)^pw(w,4)^pw(w,3)^w^1==0).expect("basis");
 let emb:Vec<F>=(0..256).map(|v|(0..8).fold(0,|a,b|if v>>b&1==1{a^pw(om,b)}else{a})).collect();let zp=inv((1..128).fold(1,|a,h|mul(a,emb[h])));let c=mul(zp,(0..128).fold(1,|a,h|mul(a,emb[128^h])));
 let mut k:Vec<usize>=(0..128).map(|g|{let v=mul(c,inv(emb[128^g]));emb.iter().position(|&e|e==v).unwrap()}).collect();for b in 2..7{for i in 0..128{if i>>b&1==0{k[i]^=k[i|1<<b]}}}
 let mut off=vec![];for low in 0..4{for b in 0..8{for d in 0..32{off.push(64*(0..4).map(|l|(k[4*d+(low^l)]>>b&1)<<l).sum::<usize>() as u16)}}}Ctx{tw:Tw::new(),emb,off,zp}}
 fn lam(&self,r:F)->Vec<F>{let mut v:Vec<F>=(0..128).map(|i|r^self.emb[i]).collect();let z=mul(self.zp,v.iter().fold(1,|a,&x|mul(a,x)));binv(&mut v);v.iter().map(|&x|mul(x,z)).collect()}}
#[inline(always)] unsafe fn x2(a:V,b:V)->V{_mm512_xor_si512(a,b)}
const VP:bool=cfg!(target_feature="vpclmulqdq");
#[inline(always)] unsafe fn hx(v:V)->__m128i{let a=_mm256_xor_si256(_mm512_castsi512_si256(v),_mm512_extracti64x4_epi64::<1>(v));_mm_xor_si128(_mm256_castsi256_si128(a),_mm256_extracti128_si256::<1>(a))}
#[cfg(target_feature="vpclmulqdq")] #[inline(always)] unsafe fn weigh<const S:usize>(d:*const V,w:*const __m128i,acc:&mut[__m128i;2]){let(mut l,mut h)=(_mm512_setzero_si512(),_mm512_setzero_si512());for x in 0..25{let(v,w0,w1)=(*d.add(S*x),_mm512_loadu_si512(w.add(8*x) as *const _),_mm512_loadu_si512(w.add(8*x+4) as *const _));
 l=_mm512_ternarylogic_epi64(l,_mm512_clmulepi64_epi128(v,w0,0),_mm512_clmulepi64_epi128(v,w1,1),0x96);h=_mm512_ternarylogic_epi64(h,_mm512_clmulepi64_epi128(v,w0,0x10),_mm512_clmulepi64_epi128(v,w1,0x11),0x96)}acc[0]=_mm_xor_si128(acc[0],hx(l));acc[1]=_mm_xor_si128(acc[1],hx(h))}
#[cfg(target_feature="vpclmulqdq")] #[inline(always)] pub fn dot(a:&[F],b:&[F])->F{unsafe{let n=a.len().min(b.len());let z=_mm512_setzero_si512();let(mut l,mut m,mut h)=(z,z,z);let mut i=0;while i<n{let k:u8=if n-i>=4{0xff}else{(1<<2*(n-i))-1};let(x,y)=(_mm512_maskz_loadu_epi64(k,a.as_ptr().add(i) as *const _),_mm512_maskz_loadu_epi64(k,b.as_ptr().add(i) as *const _));
 l=x2(l,_mm512_clmulepi64_epi128(x,y,0));h=x2(h,_mm512_clmulepi64_epi128(x,y,0x11));m=_mm512_ternarylogic_epi64(m,_mm512_clmulepi64_epi128(x,y,1),_mm512_clmulepi64_epi128(x,y,0x10),0x96);i+=4}
 let p=_mm512_set1_epi64(0x87);m=x2(m,_mm512_clmulepi64_epi128(h,p,1));fv(hx(x2(_mm512_ternarylogic_epi64(l,_mm512_clmulepi64_epi128(h,p,0),_mm512_bslli_epi128::<8>(m),0x96),_mm512_clmulepi64_epi128(m,p,1))))}}
#[cfg(not(target_feature="vpclmulqdq"))] #[inline(never)] unsafe fn weigh<const S:usize>(d:*const V,w:*const __m128i,acc:&mut[__m128i;2]){let[mut l,mut h]=*acc;for x in 0..25{let d=d.add(S*x) as *const __m128i;for j in 0..4{let(v,w0,w1)=(*d.add(j),*w.add(8*x+2*j),*w.add(8*x+2*j+1));
 l=_mm_ternarylogic_epi64(l,_mm_clmulepi64_si128(v,w0,0),_mm_clmulepi64_si128(v,w1,1),0x96);h=_mm_ternarylogic_epi64(h,_mm_clmulepi64_si128(v,w0,0x10),_mm_clmulepi64_si128(v,w1,0x11),0x96)}}*acc=[l,h]}
/// P(Y)=sum w[u,lane] rho^z round(state)(Y) on all 256 points of GF(2^8), layer ly
#[inline(never)] fn skip(cx:&Ctx,es:&[V],nc:usize,ly:usize,ew:&[F],rho:F)->Vec<F>{unsafe{let mut pw_=vec![1;128];for i in 1..128{pw_[i]=mul(pw_[i-1],rho)}let ev=Lt::new(&pw_);
 let mut m:Vec<(F,F)>=(0..128).map(|i|(pw_[i],1<<i)).collect();for b in 0..128{let i=(b..128).find(|&i|m[i].0>>b&1==1).expect("rho in a subfield");m.swap(b,i);let p=m[b];for j in 0..128{if j!=b&&m[j].0>>b&1==1{m[j].0^=p.0;m[j].1^=p.1}}}
 let cv=Lt::new(&m.iter().map(|x|x.1).collect::<Vec<_>>());
 let(mut e,mut cur,mut tab,mut bb,mut pe)=(vz(50*LS),vz(6400),vz(384),vz(200),vz(200));let mut acc=vec![[_mm_setzero_si128();2];1152];let z=_mm512_setzero_si512();let mut w=vec![0u128;200];
 for tile in 0..(nc+7)/8{for sg in 0..NS{let s=sg*DP+ly;for q in 0..8{for x in 0..25{w[x*8+if VP{q%2*4+q/2}else{q}]=if tile*8+q<nc{cv.ap(&ew[((tile*8+q)*NS+sg)*32+x])}else{0}}}let wp=w.as_ptr() as *const __m128i;
  let src=e.as_mut_ptr();states::<0>(es,tile,sg,ly,src);for i in 0..128{weigh::<LS>(src.add(25*LS+i),wp,&mut acc[1024+i])}
  for f in 0..25{for l in 0..8{let k=f*LS+(l&3)+(l>>2^1)*64;let(p,o)=(src.add(k),src.add(k));let mut a:[V;16]=std::array::from_fn(|i|*p.add(4*i));zeta(&mut a);for i in 0..16{*o.add(4*i)=if l>=4{x2(a[i],*o.add(4*i+64))}else{a[i]}}}}
  for low in 0..4{
   for x in 0..25{let p=src.add(x*LS);let tm=tab.as_mut_ptr();let t=tm as *const u8;let d=cur.as_mut_ptr().add(x*8);let of=cx.off.as_ptr().add(low*256);let y=tm.add(256) as *mut [V;16];
    build(p.add(64),tm);for b in 0..8{let mut a=[z;16];conv(&mut a,t,of.add(b*32));*y.add(b)=a}build(p,tm);
    for b in 0..8{let o=of.add(b*32);let d=d.add(b);let mut a=*y.add(b);conv(&mut a,t,o.add(16));zeta(&mut a);for i in 0..16{*d.add(200*(i+16))=a[i]}
     let mut c=[z;16];conv(&mut c,t,o);zeta(&mut c);for i in 0..16{*d.add(200*i)=x2(c[i],*d.add(200*(i+16)))}}}
   for pt in 0..32{let c=cur.as_ptr().add(200*pt);let pe=pe.as_mut_ptr();let b=bb.as_mut_ptr();for i in 0..8{lin::<8,8>(c.add(i),b.add(i))}
    for x in 0..25{let y=x-x%5;let mut u:[V;8]=std::array::from_fn(|i|*b.add(8*(y+(x+1)%5)+i));u[0]=_mm512_ternarylogic_epi64(u[0],u[0],u[0],0x0f);let mut a=[z;16];for i in 0..8{a[i]=*b.add(8*x+i)}
     if x==0{a[0]=x2(a[0],_mm512_set1_epi64(RC[12+s] as i64))}prod(&mut a,&u,b.add(8*(y+(x+2)%5)));
     macro_rules! r{($i:expr)=>{a[$i-4]=x2(a[$i-4],a[$i]);a[$i-5]=x2(a[$i-5],a[$i]);a[$i-7]=x2(a[$i-7],a[$i]);a[$i-8]=x2(a[$i-8],a[$i]);}}r!(14);r!(13);r!(12);r!(11);r!(10);r!(9);r!(8);
     for i in 0..8{*pe.add(8*x+i)=a[i]}}
    for i in 0..8{weigh::<8>(pe.add(i),wp,&mut acc[(pt*4+low)*8+i])}}}}}
 let v:Vec<F>=acc.iter().map(|&[l,h]|ev.ap(&fv(l))^mul(ev.ap(&fv(h)),pw_[64])).collect();
 v[1024..].iter().cloned().chain((0..128).map(|p|(0..8).fold(0,|a,i|a^mul(cx.emb[1<<i],v[8*p+i])))).collect()}}
pub struct C1{pub d1:Vec<F>,pub d1b:Vec<F>,cm:Cm,pin:Pin} pub struct C2{pub d2:Vec<F>,es:Vec<V>,cm:Cm,pin:Pin}
/// pin: the multilinear extension of ALL words under a root at a fresh point, sent right after the root. (point, column values)
type Pin=(Vec<F>,Vec<F>);
pub fn pinv(z:&[F],lr:usize,c:&[&[F]])->(Vec<F>,F){let er=eqt(&z[..lr]);let cv:Vec<F>=c.iter().map(|c|dot(c,&er)).collect();let y=dot(&cv,&eqt(&z[lr..]));(cv,y)}
fn pin(tr:&mut Tr,p:&Par,c:&[&[F]],tm:u32)->Pin{let z=tr.chs(p.logr+p.lv[0].k+1);let(cv,y)=pinv(&z,p.logr,c);tr.putf(&[y^(unsafe{TAMPER.0}==tm)as F]);(z,cv)}
/// column weights: pin 1 on D1, pin 1 on D1b, pin 2 on D2
fn pinw(z1:&[F],z2:&[F],c:&[F],n1:usize,nb:usize,n2:usize)->[Vec<F>;3]{let f=|z:&[F],c:F|eqt(z).iter().map(|&x|mul(x,c)).collect::<Vec<F>>();let(a,b)=(f(z1,c[0]),f(z2,c[1]));[a[..n1].to_vec(),[&vec![0;n2][..],&a[n1..n1+nb]].concat(),b[..n2].to_vec()]}
pub fn commit_d1(cx:&Ctx,tr:&mut Tr,p:&Par,d1:Vec<F>,d1b:Vec<F>)->C1{let mut t=Instant::now();let c:Vec<&[F]>=d1.chunks(1<<p.logr).chain(d1b.chunks(1<<p.logr)).collect();let cm=commit(&cx.tw,&c,p.logr,p.lv[0].lr,p.lv[0].quad);tr.put(cm.root());lap(&mut t,"D1 commit");
 let pin=pin(tr,p,&c,11);lap(&mut t,"D1 pin");C1{d1,d1b,cm,pin}}
/// (root, pin point, pin value)
pub type Vc=(Vec<u8>,Vec<F>,F);
pub fn vcommit(tr:&mut Tr,p:&Par)->Vc{let r=tr.get(32);let z=tr.chs(p.logr+p.lv[0].k+1);(r,z,tr.getf(1)[0])} pub fn vcommit_d2(tr:&mut Tr,p:&Par,root:&[[u8;32]])->Vc{tr.absorb(&root.concat());vcommit(tr,p)}
pub fn commit_d2(cx:&Ctx,tr:&mut Tr,p:&Par,g:&Graph,tc:Trace,root:&[[u8;32]])->C2{let mut t=Instant::now();let nt=(g.nc*g.gn+7)/8;let mut d:Vec<F>=zeroed(nt*8*CW);let mut es:Vec<V>=zeroed(nt*NS*3200+64);let mut e=vz(LW*LS);
 unsafe{for tile in 0..nt{for i in 0..128{let mut a:[V;25]=tc.0[tile*3200+i*25..][..25].try_into().unwrap();let hit=tile==3&&i==77;for sg in 0..=NS{let v=view(&a,sg*DP,hit);for x in 0..25{e[(sg*25+x)*LS+i]=v[x]}if sg<NS{es[((tile*NS+sg)*128+i)*25..][..25].copy_from_slice(&a);for r in sg*DP..sg*DP+DP{rnd(&mut a,r,hit)}}}}
  for f in 0..LW{twords(e.as_mut_ptr().add(f*LS),d.as_mut_ptr().add(tile*8*CW+f*64),CW)}}if TAMPER.0==3{d[TAMPER.1]^=1<<99}}d.truncate(g.nc*g.gn*CW);drop(tc);lap(&mut t,"D2 expand+transpose");let c:Vec<&[F]>=d.chunks(1<<p.logr).collect();let cm=commit(&cx.tw,&c,p.logr,p.lv[0].lr,p.lv[0].quad);tr.absorb(&root.concat());tr.put(cm.root());lap(&mut t,"D2 commit");let pin=pin(tr,p,&c,12);lap(&mut t,"D2 pin");C2{d2:d,es,cm,pin}}

#[derive(Clone)] pub struct Term2{pub alpha:[F;128],pub gs:Vec<F>,pub tabs:Vec<Vec<F>>,pub parts:Vec<(usize,F,usize)>}
#[derive(Default,Clone)] pub struct Ext{pub value:F,pub t1:Vec<([F;128],Vec<F>,usize,Vec<F>)>,pub t2:Vec<Term2>,pub t3:Vec<([F;128],Vec<F>,Vec<F>,[F;64])>}
pub struct Lt(Vec<F>); // F_2-linear map by byte tables, or the transposed accumulator
impl Lt{pub fn new(c:&[F])->Lt{let mut t=vec![0;4096];for j in 0..16{for v in 1..256usize{t[256*j+v]=t[256*j+(v&v-1)]^c[8*j+v.trailing_zeros() as usize]}}Lt(t)}
 #[inline(always)] pub fn ap(&self,x:&F)->F{unsafe{let b=x as *const F as *const u8;let p=self.0.as_ptr() as *const __m128i;let g=|j:usize|*p.add(256*j+*b.add(j) as usize);let(mut a,mut c)=(_mm_xor_si128(g(0),g(1)),_mm_xor_si128(g(2),g(3)));
  for j in 1..4{a=_mm_ternarylogic_epi64(a,g(4*j),g(4*j+1),0x96);c=_mm_ternarylogic_epi64(c,g(4*j+2),g(4*j+3),0x96)}fv(_mm_xor_si128(a,c))}}
 #[inline(always)] pub fn acc(&mut self,x:&F,e:F){unsafe{let b=x as *const F as *const u8;let p=self.0.as_mut_ptr() as *mut __m128i;for j in 0..16{let q=p.add(256*j+*b.add(j) as usize);*q=_mm_xor_si128(*q,tv(e))}}}
 pub fn zero()->Lt{Lt(vec![0;4096])} pub fn out(&self)->Vec<F>{(0..128).map(|i|(0..256).fold(0,|a,v|if v>>(i&7)&1==1{a^self.0[256*(i/8)+v]}else{a})).collect()}}
#[cfg(not(target_feature="vpclmulqdq"))] #[inline(always)] pub fn dot(a:&[F],b:&[F])->F{let mut c=Acc::new();for i in 0..a.len().min(b.len()){c.add(a[i],b[i])}c.red()}
fn t128(a:&[F])->Vec<F>{let mut rows=a.to_vec();for h in [64usize,32,16,8,4,2,1]{let clear=u128::MAX/((1u128<<h)+1);for p in 0..64{let lo=p+(p&!(h-1));let d=((rows[lo]>>h)^rows[lo+h])&clear;rows[lo]^=d<<h;rows[lo+h]^=d}}rows}
#[derive(Default)] struct Lin{tabs:Vec<Vec<F>>,parts:Vec<Vec<(usize,F)>>,val:F}
impl Lin{fn tab(&mut self,t:Vec<F>)->usize{self.tabs.push(t);self.parts.push(vec![]);self.tabs.len()-1}}
fn fp(rho:&[F],b:&[u8])->F{(0..8*b.len()).fold(0,|a,k|if b[k/8]>>(k&7)&1==1{a^rho[k]}else{a})}
/// weights on the input state for a + ka b + ka^2 c, and the claimed value
fn back(tr:&mut Tr,nu:usize,zz:&[F],zr:&[F],abc:&[F])->(Vec<F>,Vec<F>,F){let ka=tr.ch();let k2=mul(ka,ka);let(ez,el,mut ec)=(eqt(zz),eqt(&zr[..5]),eqt(&zr[5..]));ec.truncate(nu);let sum=|v:&[F]|v.iter().fold(0,|a,b|a^b);
 let mut wb=[0;25];for i in 0..25{let y=i-i%5;wb[y+(i+1)%5]^=el[i];wb[y+(i+2)%5]^=mul(ka,el[i]);wb[i]^=mul(k2,el[i])}
 let mut li=vec![0;1600];let mut c=vec![0;320];for i in 0..25{let(x,y)=(i%5,i/5);for z in 0..64{let w=mul(wb[y+5*((2*x+3*y)%5)],ez[(z+RO[i] as usize)%64]);li[64*i+z]=w;c[(x+4)%5*64+z]^=w;c[(x+1)%5*64+(z+63)%64]^=w}}
 for i in 0..1600{li[i]^=c[i%320]}let v=abc[0]^mul(ka,abc[1])^mul(k2,abc[2])^mul(sum(&ec),sum(&el[..25]));(li,ec,v)}
fn pws(r:F,n:usize)->Vec<F>{let mut v=vec![1;n];for i in 1..n{v[i]=mul(v[i-1],r)}v}
/// the single linear claim on the lam-folded committed bits; bot = bottom layer claim, top = (tau, P on H) of the top layer
fn linc(tr:&mut Tr,g:&Graph,ext:&Ext,lam:&[F],rho:&[F],og:&[F],xs:&[Vec<F>],bot:(Vec<F>,Vec<F>,F),tau:&[F],ph:&[F],fb:usize,hb:usize)->Lin{let sg=tr.ch();let mut s=1;let mut nx=||{s=mul(s,sg);s};let mut l=Lin::default();
 l.val=bot.2;l.tab(bot.0);l.parts[0]=(0..g.gn*g.nc*NS).map(|u|(LW*(u/NS)+25*(u%NS),bot.1[u])).collect();let w=nx();l.val^=mul(w,dot(lam,ph));let(pz,el,ec)=(pws(tau[0],64),eqt(&tau[1..6]),eqt(&tau[6..]));
 l.tab((0..1600).map(|i|mul(w,mul(el[i/64],pz[i%64]))).collect());l.parts[1]=(0..g.gn*g.nc*NS).map(|u|(LW*(u/NS)+25*(u%NS+1),ec[u])).collect();let so=og.iter().fold(0,|a,b|a^b);let rp=|ps:&mut[Vec<(usize,F)>],gs:&[F],st:usize|for p in ps{*p=gs.iter().enumerate().flat_map(|(i,&x)|p.iter().map(move|&(f,s)|(f+i*st,mul(s,x)))).collect()};let tt=l.tab(g.tm.iter().map(|c|fp(rho,&c[..E0])).collect());if E0<ND{l.tab(g.tm.iter().map(|c|fp(rho,&c[E0..])).collect());}let mut map=std::collections::BTreeMap::new();
 let mut seg=|l:&mut Lin,f:usize,off:usize,len:usize,w:F|{let id=*map.entry((off%8,len)).or_insert_with(||{let mut t=vec![0;(off%8+len+7)/8*64];t[8*(off%8)..8*(off%8+len)].copy_from_slice(&rho[..8*len]);l.tab(t)});l.parts[id].push((f+off/8,w))};
 for s in &g.segs{let w=nx();seg(&mut l,LW*s.b,s.off,s.len,w);if let Some(p)=g.prev[s.b]{seg(&mut l,LW*p+LO,s.off,s.len,w)}match &s.src{Src::K(k)=>l.val^=mul(mul(w,so),fp(rho,k)),Src::O(a)=>seg(&mut l,LW*a+LO,0,s.len,w),Src::T(a,k)=>{seg(&mut l,LW*a+LO,k*E0,s.len,w);l.parts[tt+k].push((LW*(s.b-k),w))}}}
 for(c,x)in[(*g.rec.last().unwrap(),&xs[0]),(g.rt,&xs[1])]{let w=nx();seg(&mut l,LW*c+LO,0,32,w);l.val^=mul(w,dot(lam,x))}
 for e in 0..4{let w=nx();seg(&mut l,LW*g.rt,32*e,32,w);let x:Vec<F>=(0..43).map(|i|{let u=4*i+e;if u<128{xs[0][u]}else if u<170{xs[1][u-128]}else{0}}).collect();l.val^=mul(w,dot(lam,&x))}
 rp(&mut l.parts[2..],og,LW*g.nc);let mut k=2;for t in &ext.t2{let w=nx();l.val^=mul(w,dot(lam,&xs[k]));k+=1;let b=l.tabs.len();for x in &t.tabs{l.tab(x.clone());}for &(c,s,i)in &t.parts{let s=mul(s,w);l.parts[b+i].push((LW*c,s));if let Some(p)=g.prev[c]{l.parts[b+i].push((LW*p+LO,s))}}rp(&mut l.parts[b..],&t.gs,LW*g.nc)}
 for t in &ext.t3{let w=nx();l.val^=mul(w,dot(lam,&xs[k]));k+=1;let b=l.tab(t.3.iter().map(|&x|mul(x,w)).collect());l.parts[b]=t.2.iter().enumerate().filter(|x|*x.1!=0).map(|(h,&s)|(fb+h,s)).collect();rp(&mut l.parts[b..],&t.1,hb)}l}
fn zmaj(v:&[Vec<F>])->Vec<F>{let a=v.concat();let n=a.len()/64;let mut o=vec![0;a.len()];for l in 0..n{for z in 0..64{o[z*n+l]=a[64*l+z]}}o}
/// 3x3 grid on the two top z bits of rows of length 4Q; pz = (rho^z, rho^z x^64)
#[inline(always)] fn grid<const Q:usize>(b:&[F],w:&[F],pz:&[(F,F)],q:&mut[Acc;9],u:&mut[[[F;Q];9];5],v:&mut[[[F;Q];9];5]){unsafe{for y in 0..5{let mut su=[[0u128;9];5];
 for x in 0..5{let(b,u,v)=(&b[4*Q*(5*y+x)..][..4*Q],&mut u[x],&mut v[x]);for k in 0..4{let j=k/2*3+k%2;let mut s=tv(b[k*Q]);u[j][0]=b[k*Q];for z in 1..Q{let t=mc(tv(b[k*Q+z]),tv(pz[z].0),tv(pz[z].1));u[j][z]=fv(t);s=_mm_xor_si128(s,t)}su[x][j]=fv(s);v[j].copy_from_slice(&b[k*Q..k*Q+Q])}
  for m in[u,v]{if Q==1{m[2][0]=m[0][0]^m[1][0];m[5][0]=m[3][0]^m[4][0];for k in 0..3{m[6+k][0]=m[k][0]^m[3+k][0]}}else{let p=m.as_mut_ptr() as *mut V;let n=Q/4;let l=|i:usize|_mm512_loadu_si512(p.add(i) as *const _);let s=|i:usize,v:V|_mm512_storeu_si512(p.add(i) as *mut _,v);
   for z in 0..n{let(a,b,c,d)=(l(z),l(n+z),l(3*n+z),l(4*n+z));let(e,f)=(x2(a,b),x2(c,d));s(2*n+z,e);s(5*n+z,f);s(6*n+z,x2(a,c));s(7*n+z,x2(b,d));s(8*n+z,x2(e,f))}}}}
 for x in 0..5{let(u,v)=(&u[(x+1)%5],&v[(x+2)%5]);for k in 0..9{q[k].add(dot(&u[k],&v[k])^su[x][k]^su[(x+2)%5][k],w[5*y+x])}}}}}
#[inline(always)] fn fold4<const Q:usize>(a:&[F],e:&[(F,F);3],o:&mut[F]){unsafe{let e:[(__m128i,__m128i);3]=std::mem::transmute(*e);let p=_mm_set1_epi64x(0x87);for i in 0..25{for z in 0..Q{let g=|k:usize|tv(*a.get_unchecked(4*Q*i+k*Q+z));let x=g(0);let(mut l,mut u)=(x,_mm_setzero_si128());
  for k in 0..3{let d=_mm_xor_si128(x,g(k+1));l=_mm_ternarylogic_epi64(l,_mm_clmulepi64_si128(d,e[k].0,0),_mm_clmulepi64_si128(d,e[k].1,1),0x96);u=_mm_ternarylogic_epi64(u,_mm_clmulepi64_si128(d,e[k].0,0x10),_mm_clmulepi64_si128(d,e[k].1,0x11),0x96)}
  *o.get_unchecked_mut(Q*i+z)=fv(_mm_ternarylogic_epi64(l,_mm_clmulepi64_si128(u,p,1),_mm_bslli_si128(u,8),0x96))}}}}
/// inverse of pi.rho.theta on F-vectors (theta^191 on the parity plane)
fn unlin(b:&[F])->Vec<F>{let mut a=vec![0;1600];let mut p=vec![0;320];for i in 0..25{let(x,y)=(i%5,i/5);for z in 0..64{a[64*i+z]=b[64*(y+5*((2*x+3*y)%5))+(z+RO[i] as usize)%64];p[64*x+z]^=a[64*i+z]}}
 let p0=p.clone();for _ in 0..191{let o=p.clone();for x in 0..5{for z in 0..64{p[64*x+z]^=o[(x+4)%5*64+z]^o[(x+1)%5*64+(z+63)%64]}}}for i in 0..1600{a[i]^=p[i%320]^p0[i%320]}a}
fn lg(n:usize)->usize{n.next_power_of_two().trailing_zeros() as usize}
fn dc(n:usize,l:usize)->usize{(n+(1<<l)-1)>>l}
fn t1at(ext:&Ext,z:&[F],vn:usize)->F{let(e0,h)=(eqt(&z[..7]),(z.len()+7)/2);let(a,b)=(eqt(&z[7..h]),eqt(&z[h..]));let n=a.len();ext.t1.iter().fold(0,|s,(al,gs,off,w)|{let mut t=Acc::new();for(g,&x)in gs.iter().enumerate(){if x==0{continue}let off=off+g*vn;let mut v=off;while v<off+w.len(){let e=((v/n+1)*n).min(off+w.len());t.add(mul(x,b[v/n]),dot(&w[v-off..e-off],&a[v%n..]));v=e}}s^mul(t.red(),dot(al,&e0))})}
pub fn finish(cx:&Ctx,tr:&mut Tr,p:&Par,g:&Graph,c1:&C1,c2:&C2,ext:&Ext){let mut t=Instant::now();let(vn,hb)=(c1.d1.len()/128/g.gn,c1.d1b.len()/64/g.gn);let(nc,lr,k,d)=(g.nc*g.gn,p.logr,p.lv[0].k,&c2.d2);let r_=1usize<<lr;let(n1,nb,n2)=(dc(c1.d1.len(),lr),dc(c1.d1b.len(),lr),dc(d.len(),lr));assert!(n1<=1<<k&&n2+nb<=1<<k);
 let rho=eqt(&tr.chs(11));let og=tr.chs(g.gn);let mut xs=vec![];for c in[*g.rec.last().unwrap(),g.rt]{let mut a=Lt::zero();for j in 0..g.gn{for i in 0..256{a.acc(&d[CW*(j*g.nc+c)+64*LO+i],mul(og[j],rho[i]))}}xs.push(a.out())}
 for x in &ext.t2{let mut a=Lt::zero();for(j,&gs)in x.gs.iter().enumerate(){let d=&d[CW*g.nc*j..];for &(c,s,i)in &x.parts{let s=mul(s,gs);for b in 0..1088{let w=x.tabs[i][b];if w!=0{a.acc(&(d[CW*c+b]^g.prev[c].map_or(0,|q|d[CW*q+64*LO+b])),mul(s,w))}}}}xs.push(a.out())}
 for x in &ext.t3{let mut a=Lt::zero();for(j,&gs)in x.1.iter().enumerate(){for(h,&s)in x.2.iter().enumerate(){let s=mul(s,gs);if s!=0{for z in 0..64{a.acc(&c1.d1b[64*(j*hb+h)+z],mul(s,x.3[z]))}}}}xs.push(a.out())}
 for x in &xs{tr.putf(x)}lap(&mut t,"ext vectors X");
 let nu=nc*NS;let tau=tr.chs(6+lg(nu));let(mut ro,mut el,mut ec)=(tau[0],eqt(&tau[1..6]),eqt(&tau[6..]));let mut a:Vec<F>=zeroed(1600*(nu+8*NS));let(mut be,mut bt,mut bq)=(vz(25*LS),vz(256),vz(128));let(mut b1,mut b2)=(zeros(400*nu),zeros(100*nu));let mut b=vec![0;1600];let mut ph=vec![];let mut tt=[0.;5];let mut fin=None;
 for ly in(0..DP).rev(){let mut tk=|i:usize|{tt[i]+=t.elapsed().as_secs_f64()*1e3;t=Instant::now()};let mut w=vec![0;32*nu];for u in 0..nu{for x in 0..32{w[32*u+x]=mul(ec[u],el[x])}}
  let pv=skip(cx,&c2.es,nc,ly,&w,ro);tr.putf(&pv);if ly==DP-1{ph=pv}tk(0);let lam=cx.lam(tr.ch());let lt=Lt::new(&lam);let mut q=[Acc::new();9];let mut zz=[0;6];let pz:Vec<(F,F)>=pws(ro,16).iter().map(|&x|(x,mul(x,1<<64))).collect();
  let rd=|tr:&mut Tr,q:&mut[Acc;9],z:&mut[F]|{tr.putf(&q.map(|x|x.red()));*q=[Acc::new();9];z.copy_from_slice(&tr.chs(2));let e=eqt(z);[1,2,3].map(|i|(e[i],mul(e[i],1<<64)))};
  let(mut gu,mut gv)=([[[0;16];9];5],[[[0;16];9];5]);
  let off:Vec<u64>=(0..1024).map(|i|(0..16).fold(0,|a,j|a|((lam[i/512*64+i%4*16+j]>>(i/4%128)&1) as u64)<<(6+j%4+j/4*16))).collect();
  for tile in 0..(nc+7)/8{for sg in 0..NS{unsafe{states::<1>(&c2.es,tile,sg,ly,be.as_mut_ptr());foldb(be.as_ptr(),off.as_ptr(),bt.as_mut_ptr(),bq.as_mut_ptr(),a.as_mut_ptr().add(1600*(tile*8*NS+sg)))}tk(1);
   for c in tile*8..nc.min(tile*8+8){let u=c*NS+sg;grid::<16>(&a[1600*u..],&w[32*u..],&pz,&mut q,&mut gu,&mut gv)}tk(2)}}
  tk(2);let e=rd(tr,&mut q,&mut zz[4..6]);let(mut gu,mut gv)=([[[0;4];9];5],[[[0;4];9];5]);for u in 0..nu{fold4::<16>(&a[1600*u..],&e,&mut b1[400*u..]);grid::<4>(&b1[400*u..],&w[32*u..],&pz,&mut q,&mut gu,&mut gv)}
  let e=rd(tr,&mut q,&mut zz[2..4]);let(mut gu,mut gv)=([[[0;1];9];5],[[[0;1];9];5]);for u in 0..nu{fold4::<4>(&b1[400*u..],&e,&mut b2[100*u..]);grid::<1>(&b2[100*u..],&w[32*u..],&pz,&mut q,&mut gu,&mut gv)}
  let e=rd(tr,&mut q,&mut zz[0..2]);let mut v=[vec![0;32*nu],vec![0;32*nu],vec![0;32*nu],w];
  for n in 0..nu{let o=32*n;fold4::<1>(&b2[100*n..],&e,&mut b);for i in 0..25{v[0][o+i]=b[i-i%5+(i+1)%5]^1;v[1][o+i]=b[i-i%5+(i+2)%5];v[2][o+i]=b[i]}}
  let mut zr=vec![];for _ in 0..5+lg(nu){if v[0].len()&1==1{for x in &mut v{x.push(0)}}let h=v[0].len()/2;let mut s=[Acc::new();3];
   for i in 0..h{let[a0,b0,c0,w0]=[v[0][2*i],v[1][2*i],v[2][2*i],v[3][2*i]];let[a1,b1,c1,w1]=[v[0][2*i+1],v[1][2*i+1],v[2][2*i+1],v[3][2*i+1]];
    let(p0,p1,pi)=(mul(a0,b0)^c0,mul(a1,b1)^c1,mul(a0^a1,b0^b1));s[0].add(w0,p0);s[1].add(w1,pi);s[1].add(w0^w1,p0^p1);s[2].add(w0^w1,pi)}
   tr.putf(&s.map(|x|x.red()));let x=tr.ch();zr.push(x);for u in &mut v{for i in 0..h{u[i]=u[2*i]^mul(x,u[2*i]^u[2*i+1])}u.truncate(h)}}
  let abc=[v[0][0],v[1][0],v[2][0]];tr.putf(&abc);let mut bk=back(tr,nu,&zz,&zr,&abc);tk(3);if ly==0{fin=Some((bk,lam,lt));break}
  let mut y=vec![0;1600];for(j,c)in bk.1.chunks(12).enumerate(){for x in 0..1600{let mut s=Acc::new();for(i,&w)in c.iter().enumerate(){s.add(w,unsafe{*a.get_unchecked(1600*(12*j+i)+x)})}y[x]^=s.red()}}
  let mut y=unlin(&y);y.resize(2048,0);bk.0.resize(2048,0);let mut zl=[0;5];for s in(0..5).rev(){zl[s]=round2(tr,&mut y,&mut bk.0,0)}tr.putf(&y);ro=tr.ch();el=eqt(&zl);ec=bk.1;tk(4)}
 unsafe{for(i,s)in["skip rounds","fold+lin","grid 1","zc rest","collapse"].iter().enumerate(){LOG.push((s,tt[i]))}}
 let(bk,lam,lt)=fin.unwrap();drop(a);let mut a=zeros(n2*r_+c1.d1b.len());for i in 0..d.len(){a[i]=lt.ap(&d[i])}for i in 0..c1.d1b.len(){a[n2*r_+i]=lt.ap(&c1.d1b[i])}
 let l=linc(tr,g,ext,&lam,&rho,&og,&xs,bk,&tau,&ph,n2*r_/64,hb);let vs:Vec<Vec<F>>=l.tabs.iter().zip(&l.parts).map(|(t,ps)|{let mut v=vec![0;t.len()];for c in ps.chunks(12){for x in 0..t.len(){let mut s=Acc::new();for &(f,w)in c{s.add(w,unsafe{*a.get_unchecked(64*f+x)})}v[x]^=s.red()}}v}).collect();
 let(mut y,mut w)=(zmaj(&vs),zmaj(&l.tabs));let mut z=vec![0;lr+k];for s in(0..6).rev(){z[s]=round2(tr,&mut y,&mut w,0)}
 let ez=eqt(&z[..6]);let mut y=zeros(1<<(lr+k-6));for(f,c)in a.chunks(64).enumerate(){y[f]=dot(c,&ez)}drop(a);let mut wf=zeros(y.len());let mut o=0;
 for(t,ps)in l.tabs.iter().zip(&l.parts){let n=t.len()/64;for &(f,s)in ps{for x in 0..n{wf[f+x]^=mul(s,w[o+x])}}o+=n}
 for s in(6..lr+k).rev(){z[s]=round2(tr,&mut y,&mut wf,0)}lap(&mut t,"lincheck");
 let(er,ecol)=(eqt(&z[..lr]),eqt(&z[lr..]));let bc_:Vec<&[F]>=d.chunks(r_).chain(c1.d1b.chunks(r_)).collect();let sc:Vec<Vec<F>>=bc_.iter().map(|c|{let mut a=Lt::zero();for i in 0..c.len(){a.acc(&c[i],er[i])}a.out()}).collect();
 let s:Vec<F>=(0..128).map(|i|sc.iter().zip(&ecol).fold(0,|a,(s,&e)|a^mul(s[i],e))).collect();tr.putf(&s);let etab=eqt(&tr.chs(7));let eta=Lt::new(&etab);let xc=tr.chs(3);let xi=xc[0];let mut kk=1usize<<k;let mut m=vec![vec![0;kk];kk];
 let lc:Vec<Vec<F>>=ecol.iter().map(|&e|(0..128).map(|b|eta.ap(&mul(e,1<<b))).collect()).collect();for(j,s)in sc.iter().enumerate(){let st=t128(s);for i in 0..kk{m[i][j]=dot(&lc[i],&st)}}lap(&mut t,"ring switch");
 let pa=pinw(&c1.pin.0[lr..],&c2.pin.0[lr..],&xc[1..],n1,nb,n2);let pb=[c1.pin.1[..n1].to_vec(),[&pinv(&c1.pin.0,lr,&bc_[..n2]).0[..],&c1.pin.1[n1..]].concat(),[&c2.pin.1[..],&pinv(&c2.pin.0,lr,&bc_[n2..]).0[..]].concat()];for(a,b)in pa.iter().zip(&pb){for i in 0..a.len(){for j in 0..b.len(){m[i][j]^=mul(a[i],b[j])}}}
 let rv=r_/128;let mut gr:Vec<(&[F;128],Vec<F>,Vec<bool>)>=vec![];for(al,gs,off,w)in &ext.t1{let i=gr.iter().position(|x|x.0==al).unwrap_or_else(||{gr.push((al,vec![0;n1*rv],vec![false;rv]));gr.len()-1});for(j,&y)in gs.iter().enumerate(){if y==0{continue}let(off,y)=(off+j*vn,mul(y,xi));for(v,&x)in w.iter().enumerate(){gr[i].1[off+v]^=mul(x,y);gr[i].2[(off+v)%rv]=true}}}
 for(al,w,u)in &gr{let mut da=vec![0;n1*rv];for(v,c)in c1.d1.chunks(128).enumerate(){if u[v%rv]{da[v]=dot(c,&al[..])}}for i in 0..n1{let wi=&w[i*rv..][..rv];if wi.iter().any(|&x|x!=0){for j in 0..n1{m[i][j]^=dot(wi,&da[j*rv..])}}}}
 lap(&mut t,"D1 alpha passes");let mut zc=vec![0;k];for s in(0..k).rev(){kk/=2;let(mut h0,mut hi)=(0,0);for i in 0..kk{h0^=m[i][i];hi^=m[i][i]^m[i][i+kk]^m[i+kk][i]^m[i+kk][i+kk]}tr.putf(&[h0,hi]);if p.gf>0{tr.grind(p.gf)}let x=tr.ch();zc[s]=x;
  for r in &mut m{foldh(r,x)}for i in 0..kk{for j in 0..kk{let u=mul(x,m[i][j]^m[i+kk][j]);m[i][j]^=u}}m.truncate(kk)}
 let e2=eqt(&zc);let(mut y,mut w)=(zeros(2*r_),zeros(2*r_));let cf=|cs:&[&[F]],o:&mut[F]|{for(j,g)in cs.chunks(8).enumerate(){for i in 0..r_{let mut a=Acc::new();for(c,x)in g.iter().enumerate(){if i<x.len(){a.add(x[i],e2[8*j+c])}}o[i]^=a.red()}}};
 cf(&bc_,&mut y[..r_]);lap(&mut t,"D2 column fold");cf(&c1.d1.chunks(r_).collect::<Vec<_>>(),&mut y[r_..]);
 for(al,wt,u)in &gr{for v in 0..rv{if u[v]{let x=(0..n1).fold(0,|a,c|a^mul(e2[c],wt[c*rv+v]));for i in 0..128{w[r_+128*v+i]^=mul(x,al[i])}}}}lap(&mut t,"D1 column fold");
 let ps=Lt::new(&(0..128).map(|b|lc.iter().zip(&e2).fold(0,|a,(l,&e)|a^mul(l[b],e))).collect::<Vec<_>>());let(p1,p2,pc)=(eqt(&c1.pin.0[..lr]),eqt(&c2.pin.0[..lr]),pa.map(|a|dot(&a,&e2)));for i in 0..r_{w[i]=ps.ap(&er[i])^mul(pc[1],p1[i])^mul(pc[2],p2[i]);w[r_+i]^=mul(pc[0],p1[i])}
 round2(tr,&mut y,&mut w,p.gf);tail(tr,&cx.tw,p,&[&c1.cm,&c2.cm],y,w);lap(&mut t,"PCS tail")}
pub fn vfinish(cx:&Ctx,tr:&mut Tr,p:&Par,g:&Graph,len:(usize,usize),r1:&Vc,r2:&Vc,root:&[[u8;32]],ext:&Ext)->bool{let hb=len.1/64/g.gn;let(nc,lr,k)=(g.nc*g.gn,p.logr,p.lv[0].k);let(n1,nb,n2)=(dc(len.0,lr),dc(len.1,lr),dc(nc*CW,lr));
 if n1>1<<k||n2+nb>1<<k{return false}let(rt1,rt2)=(&r1.0,&r2.0);let rho=eqt(&tr.chs(11));let og=tr.chs(g.gn);let xs:Vec<Vec<F>>=(0..2+ext.t2.len()+ext.t3.len()).map(|_|tr.getf(128)).collect();let mut ok=root.len()==g.gn&&xs[1][42]==root.iter().zip(&og).fold(0,|a,(r,&o)|a^mul(o,fp(&rho,r)));
 let v1=ext.t2.iter().map(|t|&t.alpha).chain(ext.t3.iter().map(|t|&t.0)).zip(&xs[2..]).fold(ext.value,|a,(al,x)|a^dot(al,x));
 let nu=nc*NS;let tau=tr.chs(6+lg(nu));let(mut ro,mut zl,mut ec)=(tau[0],tau[1..6].to_vec(),eqt(&tau[6..]));ec.truncate(nu);let(mut cl,mut lam,mut ph,mut fin)=(0,vec![],vec![],None);
 for ly in(0..DP).rev(){let pv=tr.getf(256);ok&=cl==dot(&lam,&pv);let r=tr.ch();lam=cx.lam(r);let mut iv:Vec<F>=cx.emb.iter().map(|e|r^e).collect();binv(&mut iv);let z256=pw(r,256)^r;ok&=z256!=0;cl=mul(z256,dot(&pv,&iv));if ly==DP-1{ph=pv}
  let pz=pws(ro,64);let e0=zl.iter().fold(1,|a,&x|mul(a,1^x));for s in 0..NS{cl^=mul(mul(e0,ec[s..].iter().step_by(NS).fold(0,|a,b|a^b)),fp(&pz,&RC[12+s*DP+ly].to_le_bytes()))}let mut zz=[0;6];
  for b in[4,2,0]{let q=tr.getf(9);let(xl,xh)=(pz[1<<b],pz[2<<b]);ok&=cl==q[0]^mul(xl,q[1])^mul(xh,q[3]^mul(xl,q[4]));let z=tr.chs(2);zz[b..b+2].copy_from_slice(&z);let u:Vec<F>=q.chunks(3).map(|c|ev2(c[0]^c[1],c[0],c[2],z[0])).collect();cl=ev2(u[0]^u[1],u[0],u[2],z[1])}
  let mut zr=vec![];for _ in 0..5+lg(nu){let m=tr.getf(3);let x=tr.ch();zr.push(x);cl=m[0]^mul(x,cl^m[1]^m[2]^mul(x,m[1]^mul(x,m[2])))}
  let abc=tr.getf(3);let mut bk=back(tr,nu,&zz,&zr,&abc);let mut w=dot(&ec,&bk.1);for i in 0..5{w=mul(w,1^zl[i]^zr[i])}ok&=cl==mul(w,mul(abc[0],abc[1])^abc[2]);if ly==0{fin=Some(bk);break}
  cl=bk.2;bk.0.resize(2048,0);for s in(0..5).rev(){zl[s]=vround2(tr,&mut cl,0);foldh(&mut bk.0,zl[s])}let y=tr.getf(64);ok&=cl==dot(&y,&bk.0);ro=tr.ch();cl=dot(&y,&pws(ro,64));ec=bk.1}
 let l=linc(tr,g,ext,&lam,&rho,&og,&xs,fin.unwrap(),&tau,&ph,(n2<<lr)/64,hb);cl=l.val;let mut z=vec![0;lr+k];for s in(0..6).rev(){z[s]=vround2(tr,&mut cl,0)}for s in(6..lr+k).rev(){z[s]=vround2(tr,&mut cl,0)}
 let(ez,ea,eb)=(eqt(&z[..6]),eqt(&z[6..18]),eqt(&z[18..]));let mut wa=Acc::new();for(t,ps)in l.tabs.iter().zip(&l.parts){let tz:Vec<F>=t.chunks(64).map(|c|dot(c,&ez)).collect();
  for &(f,s)in ps{let(h,o)=(f>>12,f&4095);let mut x=mul(eb[h],dot(&tz,&ea[o..]));if o+tz.len()>4096{x^=mul(eb[h+1],dot(&tz[4096-o..],&ea))}wa.add(s,x)}}
 let s=tr.getf(128);ok&=cl==mul(wa.red(),dot(&lam,&s));let etab=eqt(&tr.chs(7));let xc=tr.chs(3);let xi=xc[0];cl=dot(&etab,&t128(&s))^dot(&xc,&[v1,r1.2,r2.2]);
 let mut zc=vec![0;k];for s in(0..k).rev(){zc[s]=vround2(tr,&mut cl,p.gf)}let zs=vround2(tr,&mut cl,p.gf);let e2=eqt(&zc);let sc=|v:&[F],x:F|v.iter().map(|&y|mul(x,y)).collect::<Vec<_>>();
 let pc=pinw(&r1.1[lr..],&r2.1[lr..],&xc[1..],n1,nb,n2).map(|a|dot(&a,&e2));let w0=|zrow:&[F]|{let eq=|z:&[F]|z.iter().zip(zrow).fold(1,|a,(&x,&y)|mul(a,1^x^y));let(p1,p2)=(eq(&r1.1),eq(&r2.1));let zp=[zrow,&zc].concat();let mut t=vec![0;128];t[0]=1;for i in 0..lr+k{let u=t128(&sc(&t128(&t),z[i]));for b in 0..128{t[b]=mul(t[b],1^zp[i])^u[b]}}mul(1^zs,dot(&etab,&t)^mul(pc[1],p1)^mul(pc[2],p2))^mul(zs,mul(pc[0],p1))^mul(mul(zs,xi),t1at(ext,&zp,len.0/128/g.gn))};
 ok&&vtail(tr,&cx.tw,p,vec![(rt1.to_vec(),[sc(&e2[..n1],zs),sc(&e2[n2..n2+nb],1^zs)].concat()),(rt2.to_vec(),sc(&e2[..n2],1^zs))],cl,&w0)}
