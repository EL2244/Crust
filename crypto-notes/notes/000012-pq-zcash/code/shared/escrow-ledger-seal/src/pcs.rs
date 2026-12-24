// Ligerito-style PCS over F128
use crate::base::*;use crate::keccak::Lt;type V=__m512i;use std::arch::x86_64::*;
pub static mut HR:usize=GR; // rounds of the Merkle hash: 24 (G = SHAKE256), unless a benchmark sets 12, as in TurboSHAKE
pub const DG:usize=28; // bytes per G-node; stored zero-padded to 32
pub fn zeros(n:usize)->Vec<F>{unsafe{let l=std::alloc::Layout::from_size_align(n*16+64,16).unwrap();let p=std::alloc::alloc_zeroed(l);if p.is_null(){std::alloc::handle_alloc_error(l)}
 extern "C"{fn madvise(a:*mut u8,l:usize,f:i32)->i32;} if n>1<<18{let a=(p as usize+4095)&!4095;madvise(a as *mut u8,n*16-4096,14);} Vec::from_raw_parts(p as *mut F,n,n+4)}}
#[derive(Clone,Debug)] pub struct Lv{pub k:usize,pub lr:usize,pub t:usize,pub g:u32,pub quad:usize} // fold vars, log inv rate, queries, grind, 4-ary bottom levels
#[derive(Clone,Debug)] pub struct Par{pub logr:usize,pub lv:Vec<Lv>,pub gf:u32,pub mu:f64} // lv[0].k = log of column slots per side
/// # Safety
/// The all-zero bit pattern must be a value of the type.
pub unsafe trait Zeroable:Copy{} unsafe impl Zeroable for u64{} unsafe impl Zeroable for u128{} unsafe impl Zeroable for V{}
/// n zeros, with 16 spare slots of capacity, on huge pages when large
pub fn zeroed<T:Zeroable>(n:usize)->Vec<T>{unsafe{extern "C"{fn madvise(a:*mut u8,l:usize,f:i32)->i32;}let mut v:Vec<T>=Vec::with_capacity(n+16);let b=n*std::mem::size_of::<T>();if b>1<<22{madvise(((v.as_ptr() as usize+4095)&!4095) as *mut u8,b-4096,14);}v.as_mut_ptr().write_bytes(0,n+16);v.set_len(n);v}}
/// inverse of the F_2-linear map e_i -> c[i]
pub fn minv(c:&[F])->Vec<F>{let mut m:Vec<(F,F)>=(0..128).map(|i|(c[i],1<<i)).collect();for b in 0..128{let i=(b..128).find(|&i|m[i].0>>b&1==1).expect("singular");m.swap(b,i);let p=m[b];for j in 0..128{if j!=b&&m[j].0>>b&1==1{m[j].0^=p.0;m[j].1^=p.1}}}m.iter().map(|x|x.1).collect()}
pub struct Tw{pub w:Vec<[F;32]>,pub w2:Vec<[F;32]>,to:Lt,from:Lt,bt:Vec<[V;8]>,px:Vec<[V;8]>}
impl Tw{pub fn new()->Tw{let t0=(1..128).find(|&j|{let mut x=1u128<<j;let mut t=0;for _ in 0..128{t^=x;x=mul(x,x)}t==1}).unwrap();
 let sq=Lt::new(&minv(&(0..128).map(|j|if j==0{1u128<<t0}else{mul(1<<j,1<<j)^1<<j}).collect::<Vec<_>>()));let mut s=[1u128;32];for j in 1..32{s[j]=sq.ap(&s[j-1]);assert!(mul(s[j],s[j])^s[j]==s[j-1])}
 let g=[1,s[8],s[16],mul(s[8],s[16])];let bs:Vec<F>=(0..128).map(|i|mul(mul(s[i%8],g[i/32]),1<<(i/8%4))).collect();let(to,from)=(Lt::new(&minv(&bs)),Lt::new(&bs));
 let tb=|c:F|->[V;8]{let mut t=[0u8;512];if cfg!(target_feature="gfni"){for p in 0..4{for b in 0..8{let y=to.ap(&mul(c,from.ap(&(1<<(32*p+b)))));for o in 0..4{for i in 0..8{t[8*(4*o+p)+7-i]|=((y>>(32*o+i)&1) as u8)<<b}}}}return unsafe{std::mem::transmute(t)}}for n in 0..8{for v in 0..16{let y=to.ap(&mul(c,from.ap(&((v as F)<<(32*(n/2)+4*(n%2))))));for o in 0..4{t[128*o+16*n+v]=(y>>32*o) as u8}}}unsafe{std::mem::transmute(t)}};
 let bt=(0..32).map(|j|tb(s[j])).collect();let px=(0..31).map(|j|tb((1..j+2).fold(0,|a,i|a^s[i]))).collect();let(mut w,mut w2)=(vec![],vec![]);
 for i in 0..31{let iv=inv(s[i]);let n=s.map(|x|mul(x,iv));w2.push(n.map(|x|mul(x,1<<64)));w.push(n);let b=s[i];s=s.map(|x|mul(x,x^b))}Tw{w,w2,to,from,bt,px}}
 #[inline] pub fn at(&self,i:usize,pos:usize)->(F,F){let(mut a,mut b,mut p)=(0,0,pos>>i<<i);while p!=0{let j=p.trailing_zeros() as usize;a^=self.w[i][j];b^=self.w2[i][j];p&=p-1}(a,b)}}
#[inline(always)] pub unsafe fn mc(a:__m128i,c:__m128i,d:__m128i)->__m128i{let u=_mm_xor_si128(_mm_clmulepi64_si128(a,c,0x10),_mm_clmulepi64_si128(a,d,0x11));
 _mm_xor_si128(_mm_ternarylogic_epi64(_mm_clmulepi64_si128(a,c,0),_mm_clmulepi64_si128(a,d,1),_mm_clmulepi64_si128(u,_mm_set1_epi64x(0x87),1),0x96),_mm_bslli_si128(u,8))}
/// butterflies on P byte planes at once (twiddle in GF(2^(8P))); n u32 per plane, plane stride ps
#[cfg(target_feature="gfni")] #[inline(always)] unsafe fn bf<const P:usize>(u:*mut i32,n:usize,ps:usize,t:*const __m128i){let z=_mm512_setzero_si512();let mut r=[[z;P];P];for o in 0..P{for k in 0..P{r[o][k]=_mm512_set1_epi64(*(t as *const i64).add(4*o+k))}}
 for g in 0..4/P{let u=u.add(g*P*ps);let v=u.add(n);let mut i=0;while i<n{let k:u16=if n-i>=16{0xffff}else{(1<<n-i)-1};let mut y=[z;P];for p in 0..P{y[p]=_mm512_maskz_loadu_epi32(k,v.add(p*ps+i))}
  for o in 0..P{let mut x=_mm512_maskz_loadu_epi32(k,u.add(o*ps+i));for p in 0..P{x=_mm512_xor_si512(x,_mm512_gf2p8affine_epi64_epi8::<0>(y[p],r[o][p]))}
   _mm512_mask_storeu_epi32(u.add(o*ps+i),k,x);_mm512_mask_storeu_epi32(v.add(o*ps+i),k,_mm512_xor_si512(x,y[o]))}i+=16}}}
const TN:usize=if cfg!(target_feature="gfni"){2}else{8};
#[cfg(not(target_feature="gfni"))] #[inline(always)] unsafe fn bf<const P:usize>(u:*mut i32,n:usize,ps:usize,t:*const __m128i){let m=_mm512_set1_epi8(15);let z=_mm512_setzero_si512();let mut r=[z;8];if P<4{for o in 0..P{for k in 0..2*P{r[4*o+k]=_mm512_broadcast_i32x4(*t.add(8*o+k))}}}
 for g in 0..4/P{let u=u.add(g*P*ps);let v=u.add(n);let mut i=0;while i<n{let k:u16=if n-i>=16{0xffff}else{(1<<n-i)-1};let mut y=[z;P];let mut nb=[[z;2];P];
  for p in 0..P{y[p]=_mm512_maskz_loadu_epi32(k,v.add(p*ps+i));nb[p]=[_mm512_and_si512(y[p],m),_mm512_and_si512(_mm512_srli_epi16(y[p],4),m)]}
  for o in 0..P{let mut x=_mm512_maskz_loadu_epi32(k,u.add(o*ps+i));for p in 0..P{let(a,b)=if P<4{(r[4*o+2*p],r[4*o+2*p+1])}else{(_mm512_broadcast_i32x4(*t.add(8*o+2*p)),_mm512_broadcast_i32x4(*t.add(8*o+2*p+1)))};
    x=_mm512_ternarylogic_epi64(x,_mm512_shuffle_epi8(a,nb[p][0]),_mm512_shuffle_epi8(b,nb[p][1]),0x96)}
   _mm512_mask_storeu_epi32(u.add(o*ps+i),k,x);_mm512_mask_storeu_epi32(v.add(o*ps+i),k,_mm512_xor_si512(x,y[o]))}i+=16}}}
/// layers l0+nl-1..l0 on 2^nl rows of w u32 in 4 planes; row r has position base+(r<<l0); Cantor basis, so twiddle = pos>>layer
#[inline(never)] unsafe fn ntt(tw:&Tw,p:*mut i32,ps:usize,w:usize,nl:usize,l0:usize,base:usize){
 for s in(0..nl).rev(){let h=w<<s;let c0=base>>(l0+s);let mut t=[_mm512_setzero_si512();8];for j in 0..32{if c0>>j&1==1{for i in 0..8{t[i]=_mm512_xor_si512(t[i],tw.bt[j][i])}}}
  for b in 0..1usize<<(nl-1-s){let(c,u,q)=(c0+2*b,p.add(2*h*b),t.as_ptr() as *const __m128i);if c<256{bf::<1>(u,h,ps,q)}else if c<65536{bf::<2>(u,h,ps,q)}else{bf::<4>(u,h,ps,q)}
   let x=tw.px.get_unchecked((b+1).trailing_zeros() as usize);for i in 0..TN{t[i]=_mm512_xor_si512(t[i],x[i])}}}}
#[inline(always)] unsafe fn cp(s:*const i32,ss:usize,d:*mut i32,ds:usize,w:usize){let mut i=0;while i<w{let k:u16=if w-i>=16{0xffff}else{(1<<w-i)-1};for p in 0..4{_mm512_mask_storeu_epi32(d.add(p*ds+i),k,_mm512_maskz_loadu_epi32(k,s.add(p*ss+i)))}i+=16}}
pub struct Cm{pub code:Vec<V>,pub lo:usize,pub w:usize,pub tree:Vec<Vec<u64>>,pub quad:usize}
fn hash8(src:*const u8,len:usize,n:usize,tag:u8,out:&mut[u64]){hash9(src,len,n,tag,out);unsafe{if let Some(l)=GLOG.as_mut(){for i in 0..n{l.insert(out[4*i..4*i+4].try_into().unwrap(),(tag,std::slice::from_raw_parts(src.add(i*len),len).to_vec()));}}}}
fn hash9(src:*const u8,len:usize,n:usize,tag:u8,out:&mut[u64]){unsafe{let dom=gd(tag);let ix=_mm512_set_epi64(28,24,20,16,12,8,4,0);
 if n<8{for i in 0..n{let mut o=[0u8;32];sponge(&[std::slice::from_raw_parts(src.add(i*len),len),&[tag]].concat(),0x1f,HR,&mut o[..DG]);for j in 0..4{out[4*i+j]=u64::from_le_bytes(o[8*j..8*j+8].try_into().unwrap())}}return}
 let mut i=0;while i<n{let b=i.min(n-8);let mut a=if HR==24{sponge8(src.add(b*len),len,len,dom,24)}else{sponge8(src.add(b*len),len,len,dom,12)};a[3]=_mm512_and_si512(a[3],_mm512_set1_epi64((u64::MAX>>8*(32-DG)) as i64));for j in 0..4{_mm512_i64scatter_epi64::<8>(out.as_mut_ptr().add(4*b+j) as *mut _,ix,a[j])}i+=8}}}
/// columns: slices of length <= 2^logr (zero padded)
pub fn commit(tw:&Tw,cols:&[&[F]],logr:usize,lr:usize,quad:usize)->Cm{let w=cols.len();let n=1usize<<(logr+lr);let mut lf:Vec<u64>=zeroed(4*n);let mut lo=logr;while w<<lo>45000{lo-=1}let hi=logr-lo;let mut jb=1;while jb<16&&(2*jb*w)<<hi<=24000{jb*=2}
 let(bs,ps,jw)=((w<<lo)+80,((jb*w)<<hi)+80&!15,jb*w);let mut code:Vec<V>=zeroed((n>>lo)*bs/4);let(mut t0,mut t,mut rw):(Vec<V>,Vec<V>,Vec<V>)=(zeroed(ps/4),zeroed(ps/4),zeroed(8*w));
 // tower basis, byte-planar blocks [block][plane 0..4][row][column] u32. The last coset's space holds the converted message first.
 unsafe{let cd=code.as_mut_ptr() as *mut i32;let m=cd.add(4*bs*((n>>lo)-(1<<hi)));let(p0,p)=(t0.as_mut_ptr() as *mut i32,t.as_mut_ptr() as *mut i32);let cb=256.min(1usize<<lo);
  for j in(0..1usize<<logr).step_by(cb){let o=m.add(4*bs*(j>>lo)+(j&(1<<lo)-1)*w);for(c,col)in cols.iter().enumerate(){let nx=cols[(c+1)%w].as_ptr().wrapping_add(if c+1==w{j+cb}else{j});
   for x in 0..cb{if x&3==0{_mm_prefetch(nx.wrapping_add(x) as *const i8,_MM_HINT_T1);_mm_prefetch(o.wrapping_add((x>>2&3)*bs+(w+c)*cb+(x&!15)) as *const i8,_MM_HINT_T1)}
    let y:[i32;4]=if j+x<col.len(){std::mem::transmute(tw.to.ap(col.get_unchecked(j+x)))}else{[0;4]};for k in 0..4{*o.add(k*bs+x*w+c)=y[k]}}}}
  let pf=|s:*const i32|for k in 0..4{for x in(0..jw+15).step_by(16){_mm_prefetch(s.wrapping_add((8+k)*bs+x) as *const i8,_MM_HINT_T0)}};
  for j in(0..1usize<<lo).step_by(jb){for b in 0..1usize<<hi{let s=m.add(4*bs*b+j*w);pf(s);cp(s,bs,p0.add(b*jw),ps,jw)}
   for cs in 0..1usize<<lr{let q=if cs+1<1<<lr{cp(p0,ps,p,ps,jw<<hi);p}else{p0};ntt(tw,q,ps,jw,hi,lo,cs<<logr);for b in 0..1usize<<hi{let d=cd.add(4*bs*((cs<<hi)+b)+j*w);pf(d);cp(q.add(b*jw),ps,d,bs,jw)}}}
  for b in 0..n>>lo{let d=cd.add(4*bs*b);ntt(tw,d,bs,w,lo,0,b<<lo);if crate::keccak::TAMPER.0==14{crate::keccak::TAMPER.0=0;for x in 0..9{*d.add(w*x+w-1)^=1}}let r=rw.as_mut_ptr() as *mut i32;for y in(0..1usize<<lo).step_by(32){for x in 0..32{cp(d.add(w*(x+y)),bs,r.add(4*w*x),w,w)}hash8(r as *const u8,16*w,32,G_LEAF,&mut lf[4*((b<<lo)+y)..])}}}
 let mut tree=vec![lf];loop{let l=tree.last().unwrap();if l.len()==4{break}let a=if tree.len()<=quad{4}else{2};let m=l.len()/4/a;let mut o=vec![0u64;4*m];hash8(l.as_ptr() as *const u8,32*a,m,G_NODE,&mut o);tree.push(o)}
 Cm{code,lo,w,tree,quad}}
impl Cm{pub fn root(&self)->&[u8]{b8(self.tree.last().unwrap())}
 pub fn open(&self,tr:&mut Tr,q:&[usize]){for &j in q{for p in 0..4{tr.pf.extend_from_slice(&b8(&self.code)[4*((4*(j>>self.lo)+p)*((self.w<<self.lo)+80)+(j&(1<<self.lo)-1)*self.w)..][..4*self.w])}}
  let mut s=q.to_vec();for l in 0..self.tree.len()-1{let a=if l<self.quad{4}else{2};let mut p:Vec<usize>=s.iter().map(|x|x/a).collect();p.dedup();
   for &x in &p{for c in a*x..a*x+a{if s.binary_search(&c).is_err(){tr.pf.extend_from_slice(&b8(&self.tree[l][4*c..4*c+4])[..DG])}}}s=p}}}
pub fn vopen(tr:&mut Tr,tw:&Tw,root:&[u8],w:usize,ln:usize,quad:usize,q:&[usize])->Vec<F>{let mut rows=tr.raw(16*w*q.len());rows.reserve(8);let mut d=vec![0u64;4*q.len()];hash8(rows.as_ptr(),16*w,q.len(),G_LEAF,&mut d);
 let mut s=q.to_vec();let(mut l,mut b)=(0,0);while b<ln{let a=if l<quad{4}else{2};let mut p:Vec<usize>=s.iter().map(|x|x/a).collect();p.dedup();let mut m=vec![];
  for &x in &p{for c in a*x..a*x+a{match s.binary_search(&c){Ok(i)=>m.extend_from_slice(b8(&d[4*i..4*i+4])),_=>{m.extend(tr.raw(DG));m.resize(m.len()+31&!31,0)}}}}
  d=vec![0;4*p.len()];hash8(m.as_ptr(),32*a,p.len(),G_NODE,&mut d);s=p;l+=1;b+=a/2}
 if b8(&d)!=root{tr.ok=false}(0..w*q.len()).map(|i|tw.from.ap(&(0..4).fold(0,|a,p|a|(u32::from_le_bytes(rows[16*w*(i/w)+4*(p*w+i%w)..][..4].try_into().unwrap()) as F)<<32*p))).collect()}
/// stratified positions: query j in [j n/t,(j+1) n/t) rounded; sorted, distinct
fn queries(tr:&mut Tr,t:usize,ln:usize)->Vec<usize>{let n=1usize<<ln;tr.bytes(8*t).chunks(8).enumerate().map(|(j,c)|{let(a,b)=(j*n/t,(j+1)*n/t);a+((u64::from_le_bytes(c.try_into().unwrap()) as u128*(b-a) as u128)>>64) as usize}).collect()}
pub fn ev2(cl:F,h0:F,hi:F,x:F)->F{h0^mul(x,cl^hi^mul(x,hi))}
pub fn foldh(v:&mut Vec<F>,x:F){let h=v.len()/2;let(c,e)=(tv(x),tv(mul(x,1<<64)));let(a,b)=v.split_at_mut(h);for i in 0..h{a[i]^=fv(unsafe{mc(tv(a[i]^b[i]),c,e)})}v.truncate(h)}
/// one degree-2 round, high bit first
pub fn round2(tr:&mut Tr,y:&mut Vec<F>,w:&mut Vec<F>,g:u32)->F{let h=y.len()/2;let(mut a,mut b)=(Acc::new(),Acc::new());for i in 0..h{a.add(y[i],w[i]);b.add(y[i]^y[i+h],w[i]^w[i+h])}
 tr.putf(&[a.red(),b.red()]);if g>0{tr.grind(g)}let x=tr.ch();foldh(y,x);foldh(w,x);x}
pub fn vround2(tr:&mut Tr,cl:&mut F,g:u32)->F{let m=tr.getf(2);if g>0{tr.vgrind(g)}let x=tr.ch();*cl=ev2(*cl,m[0],m[1],x);x}
fn tsum(tw:&Tw,q:&[(usize,F)],i:usize,o:&mut[F]){if q.is_empty(){o.fill(0);return}
 if q.len()==1{o[0]=q[0].1;for s in 0..i{let(c,e)=tw.at(s,q[0].0);let(a,b)=o.split_at_mut(1<<s);for x in 0..1<<s{b[x]=fv(unsafe{mc(tv(a[x]),tv(c),tv(e))})}}return}
 let s=i-1;let m=q.partition_point(|x|x.0>>s&1==0);let(a,b)=o.split_at_mut(1<<s);tsum(tw,&q[..m],s,a);tsum(tw,&q[m..],s,b);let(c,e)=tw.at(s,q[0].0>>i<<i);
 for x in 0..1<<s{a[x]^=b[x];b[x]^=fv(unsafe{mc(tv(a[x]),tv(c),tv(e))})}}
/// after the level-0 fold: y,w of size 2^logr
pub fn tail(tr:&mut Tr,tw:&Tw,p:&Par,l0:&[&Cm],mut y:Vec<F>,mut w:Vec<F>){let mut m=p.logr;let mut cur:Option<Cm>=None;
 for l in 0..p.lv.len(){let v=&p.lv[l];let nx=p.lv.get(l+1).map(|n|{let c:Vec<&[F]>=y.chunks(1<<(m-n.k)).collect();let c=commit(tw,&c,m-n.k,n.lr,n.quad);tr.put(c.root());c});
  let pz=if nx.is_some(){let e=eqt(&tr.chs(m));tr.putf(&[crate::keccak::dot(&e,&y)^(unsafe{crate::keccak::TAMPER}==(13,l))as F]);e}else{vec![]};if nx.is_none(){tr.putf(&y)}tr.grind(v.g);let q=queries(tr,v.t,m+v.lr);match &cur{None=>for c in l0{c.open(tr,&q)},Some(c)=>c.open(tr,&q)}
  if nx.is_none(){for _ in 0..m{round2(tr,&mut y,&mut w,0);}return}
  let be=tr.chs(v.t);{let c=tr.ch();for i in 0..pz.len(){w[i]^=mul(c,pz[i])}}let q:Vec<(usize,F)>=q.into_iter().zip(be).collect();let mut o=zeros(1<<m);
  for c in q.chunk_by(|a,b|a.0>>m==b.0>>m){tsum(tw,c,m,&mut o);for i in 0..1<<m{w[i]^=o[i]}}
  for _ in 0..p.lv[l+1].k{round2(tr,&mut y,&mut w,p.gf);m-=1}cur=nx}}
/// l0: (root, column weights). w0(z) = level-0 folded weight at row point z
pub fn vtail(tr:&mut Tr,tw:&Tw,p:&Par,l0:Vec<(Vec<u8>,Vec<F>)>,mut cl:F,w0:&dyn Fn(&[F])->F)->bool{let mut m=p.logr;let mut cur=l0;let mut z=vec![0;m];let mut qs=vec![];let mut pn:Vec<(F,Vec<F>)>=vec![];
 for l in 0..p.lv.len(){let v=&p.lv[l];let last=l+1==p.lv.len();let(rt,mut y)=if last{(vec![],tr.getf(1<<m))}else{(tr.get(32),vec![])};
  let pz=if !last{let z=tr.chs(m);(z,tr.getf(1)[0])}else{(vec![],0)};tr.vgrind(v.g);let q=queries(tr,v.t,m+v.lr);let mut e=vec![0;v.t];for(r,cw)in &cur{let rows=vopen(tr,tw,r,cw.len(),m+v.lr,v.quad,&q);for j in 0..v.t{let mut a=Acc::new();for c in 0..cw.len(){a.add(cw[c],rows[j*cw.len()+c])}e[j]^=a.red()}}
  if last{let mut o=vec![0;1<<m];for j in 0..v.t{tsum(tw,&[(q[j],1)],m,&mut o);let mut a=Acc::new();for i in 0..1<<m{a.add(o[i],y[i])}if a.red()!=e[j]{return false}}
   for s in(0..m).rev(){z[s]=vround2(tr,&mut cl,0);foldh(&mut y,z[s])}
   let mut w=w0(&z);for(c,p)in &pn{w^=p.iter().zip(&z).fold(*c,|a,(&x,&y)|mul(a,1^x^y))}for(j,b,mm)in qs{let mut x=b;for s in 0..mm{x=mul(x,1^z[s]^mul(z[s],tw.at(s,j).0))}w^=x}
   return tr.ok&&tr.pos==tr.pf.len()&&mul(w,y[0])==cl}
  let be=tr.chs(v.t);{let c=tr.ch();cl^=mul(c,pz.1);pn.push((c,pz.0))}for j in 0..v.t{cl^=mul(be[j],e[j]);qs.push((q[j],be[j],m))}
  let k=p.lv[l+1].k;for _ in 0..k{m-=1;z[m]=vround2(tr,&mut cl,p.gf)}cur=vec![(rt,eqt(&z[m..m+k]))]}false}
impl Par{/// spec rows (k,lr,g,quad); t chosen for lam bits; mu=0: unique decoding
 pub fn new(logr:usize,s:&[(usize,usize,u32,usize)],mu:f64,lam:f64)->Par{let mut p=Par{logr,lv:vec![],gf:0,mu};let mut m=logr;
  for(l,&(k,lr,g,quad))in s.iter().enumerate(){if l>0{m-=k}let(bq,_,e)=p.jo(m,lr);p.gf=p.gf.max((lam+e-128.).ceil().max(0.) as u32);p.lv.push(Lv{k,lr,g,quad,t:((lam-g as f64)/bq).ceil() as usize})}p}
 /// bits per query, list size, log2(MCA count + 2L); the count of bad challenges for mutual correlated agreement (the term in 8/3) is part 2 of the theorem in notes/short-proofs/johnson-correlated-agreement.md
 pub fn jo(&self,m:usize,lr:usize)->(f64,f64,f64){let n=2f64.powi((m+lr) as i32);let d=2f64.powi(m as i32)-1.;let rho=d/n;let sl=(1.+512./n).log2();
  if self.mu==0.{return(-((1.+rho)/2.).log2()-sl,1.,(n+2.).log2())}let a=(rho.sqrt()*(1.+0.5/self.mu)*n).ceil();let l=(n*(a-d)/(a*a-n*d)).floor();(-((a-1.)/n).log2()-sl,l,(8./3.*n*(self.mu+0.5).powi(3)/rho+2.*l).log2())}}

/// log of the G-queries of the trees (extractor tests only)
pub static mut GLOG:Option<std::collections::HashMap<[u64;4],(u8,Vec<u8>)>>=None;
/// Vis, step 1: walk the logged tree under root; message columns interpolated from coset cs (None if a leaf of it is not logged)
pub fn vis(tw:&Tw,root:&[u8],w:usize,logr:usize,lr:usize,quad:usize,cs:usize)->Option<Vec<Vec<F>>>{let lg=unsafe{GLOG.as_ref()}?;let k=|b:&[u8]|->[u64;4]{std::array::from_fn(|i|u64::from_le_bytes(b[8*i..8*i+8].try_into().unwrap()))};let mut l=vec![Some(k(root))];
 for h in(0..logr+lr-quad).rev(){let a=if h<quad{4}else{2};l=l.iter().flat_map(|d|{let e=d.and_then(|d|lg.get(&d)).filter(|e|e.0==G_NODE&&e.1.len()==32*a);(0..a).map(move|i|e.map(|e|k(&e.1[32*i..])))}).collect()}
 let mut c=vec![vec![0;1<<logr];w];for j in 0..1<<logr{let r=&lg.get(&l[(cs<<logr)+j]?).filter(|e|e.0==G_LEAF&&e.1.len()==16*w)?.1;for i in 0..w{c[i][j]=tw.from.ap(&(0..4).fold(0,|a,p|a|(u32::from_le_bytes(r[4*(p*w+i)..][..4].try_into().unwrap()) as F)<<32*p))}}
 for s in 0..logr{for b in(0..1usize<<logr).step_by(2<<s){let t=tw.at(s,(cs<<logr)+b).0;for y in &mut c{for x in b..b+(1<<s){y[x+(1<<s)]^=y[x];y[x]^=mul(t,y[x+(1<<s)])}}}}Some(c)}
