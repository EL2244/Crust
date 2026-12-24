// native reference of the ledger relation: 2 inputs, 2 outputs, two hash-based signatures (lane encoding)
use std::collections::BTreeMap;use std::sync::OnceLock;
pub type M=BTreeMap<String,Vec<u32>>;type D=[u32;8];
pub const DMAX:usize=21;pub const FDEPTH:usize=30;pub const CDEPTH:usize=14;pub const SK:[usize;9]=[5,4,4,3,3,3,3,3,3];
fn by(w:&[u32])->Vec<u8>{w.iter().flat_map(|x|x.to_le_bytes()).collect()}
fn wd(b:&[u8])->D{std::array::from_fn(|i|u32::from_le_bytes(b[4*i..4*i+4].try_into().unwrap()))}
pub fn kd(dom:&str)->D{wd(&blake3::derive_key(&format!("pq shielded main{dom}"),b""))}
pub fn kh(k:&[u32],x:&[u32])->D{wd(blake3::keyed_hash(&by(k).try_into().unwrap(),&by(x)).as_bytes())}
fn hh(dom:&str,p:&[&[u32]])->D{kh(&kd(dom),&p.concat())}
fn prf(k:&[u32],x:&[u32])->D{assert!(x.len()==4);kh(k,x)}
fn prf2(k:&[u32],x:&[u32])->D{prf(k,&[x[0],x[1],0,0])}
/// h_t(r[0..8]; r[8..24])
pub fn ht(t:u64,r:&[u32])->D{let mut v=[0u32;16];v[..8].copy_from_slice(&r[..8]);v[8..].copy_from_slice(&[0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,t as u32,(t>>32)as u32,64,27]);let mut m:[u32;16]=r[8..24].try_into().unwrap();
 #[inline(always)] fn half([a,b,c,d]:[u32;4],w:u32,r:u32,u:u32)->[u32;4]{let a=a.wrapping_add(w).wrapping_add(b);let d=(a^d).rotate_right(r);let c=c.wrapping_add(d);[a,(c^b).rotate_right(u),c,d]}
 #[inline(always)] fn mix<const J:usize>(v:&mut[u32;16],m:&[u32;16]){let p:[usize;4]=std::array::from_fn(|row|4*row+(J+J/4*row)%4);let o=half(half(p.map(|i|v[i]),m[2*J],16,12),m[2*J+1],8,7);for k in 0..4{v[p[k]]=o[k]}} // columns, then diagonals
 for _ in 0..7{mix::<0>(&mut v,&m);mix::<1>(&mut v,&m);mix::<2>(&mut v,&m);mix::<3>(&mut v,&m);mix::<4>(&mut v,&m);mix::<5>(&mut v,&m);mix::<6>(&mut v,&m);mix::<7>(&mut v,&m);
  m=[m[2],m[6],m[3],m[10],m[7],m[0],m[4],m[13],m[1],m[11],m[12],m[5],m[9],m[14],m[15],m[8]]}std::array::from_fn(|i|v[i]^v[i+8])}
fn led(sub:u64,lv:usize)->u64{3<<54|sub<<50|lv as u64}
fn q(x:u64)->[u32;2]{[x as u32,(x>>32)as u32]}fn u(w:&[u32])->u64{w[0]as u64|(w[1]as u64)<<32}
fn lt(a:&[u32],b:&[u32])->bool{a.iter().rev().lt(b.iter().rev())}
fn path(sub:u64,mut c:D,p:&[u32],d:&[u32],n:usize)->Option<D>{for i in 0..n{let e=(d[i]&3)as usize%3;let r=&p[24*i..24*i+24];if r[8*e..8*e+8]!=c{return None}c=ht(led(sub,i+1),r)}Some(c)}
fn pubk(k:&[u32],x:&M)->Vec<u32>{let s=&x["sch"];let mut e=prf2(k,s).to_vec();for i in 0..4{e.push(prf2(k,&s[4+2*i..])[0])}e.extend(if x["br"][0]&1==1{prf2(k,&s[2..])}else{[0;8]});e}
fn cover(w:&M,l:usize)->D{(0..7).fold(hh("empty",&[]),|c,n|ht(led(3,n),&[&c[..],&w[&format!("s{l}.r{n}")]].concat()))}
fn note(w:&M,l:usize)->(D,D){let g=|n:&str|&w[&format!("s{l}.{n}")][..];let pk=hh("pk",&[g("nk"),g("pol")]);let cm=hh("cm",&[&[1,0],g("a"),g("v"),g("rcm"),&pk,g("sp8")]);
 let lam=hh("leaf",&[&cm,&[g("md")[0]&1,0],g("amt"),g("s0"),g("lr")]);(lam,hh("mk",&[g("nk"),g("rcm"),&lam]))}
fn w0of(w:&M,k:usize,pins:&[D;2])->D{let mut m=vec![0,0,2,0,2,0,(k^if HO.get()<9{HO.get()^(HO.get()+1)}else{0})as u32,0,w["lo"][0],0,w["hi"][0],0,w["s0.sp"][0]&1|(w["s1.sp"][0]&1)<<1,0];for s in[&w["th"][..],&w["pol"],&pins[0],&pins[1]]{m.extend(s)}
 if let Some(y)=w.get("y0"){m.extend(y);m.extend(&w["L"])}let n=m.len().div_ceil(16);m.resize(16*n,0);let mut s=kd("E");for i in 0..n{s=ht(4<<54|((i==n-1)as u64)<<16|i as u64,&[&s[..],&m[16*i..16*i+16]].concat())}
 for j in(0..k).rev(){if j==HO.get(){continue}s=hh("lad",&[&[j as u32,0],&s])}s}
fn polof(w:&M)->D{let mut c=hh("pl",&[&[1,0,w["fr"][0],0,w["un"][0],0],&w["aka"],&w["akb"]]);for j in 0..3{let s=&w["ps"][8*j..8*j+8];let d=format!("pn{j}");c=if w[&format!("pd{j}")][0]&1==1{hh(&d,&[s,&c])}else{hh(&d,&[&c,s])}}c}
fn ocm(w:&M,j:usize)->D{let g=|n:&str|&w[&format!("o{j}.{n}")][..];hh("cm",&[&[1,0],g("a"),g("v"),g("rcm"),g("pk"),if g("sp")[0]&1==1{&w["pol"]}else{&[0;8]}])}
// ---- signature
fn im(n:usize)->u64{((1u64<<(2*n))-1)&!(1<<11)&!(1<<19)}fn lv0(k:usize)->usize{SK[..k].iter().sum()}
fn bits(s:&[u32],o:usize,n:usize)->u32{(0..n).fold(0,|a,i|a|(s[(o+i)/32]>>((o+i)%32)&1)<<i)}
fn tup(k:usize,node:usize,ix:u64)->u64{1<<54|(k as u64)<<49|(node as u64)<<40|ix>>32}
fn tbo(d:&D,j:usize)->u64{let s=&d[2..];let w=match j{0=>0,1=>bits(s,12,2)<<4,_=>bits(s,4+2*j,8)};1<<54|1<<53|(w as u64)<<40|(j as u64)<<32|(u(d)&im(31))>>32}
fn dec(y:&D)->Option<(Vec<usize>,Vec<usize>)>{if y[0]&if KN.get()==2&&y[7]&7==0{!(1<<(y[6]&7))&255}else{255}!=0{return None}let d:Vec<usize>=(0..60).map(|i|bits(y,8+2*i,2)as usize).collect();let mut p=vec![0];for i in 0..60{p.push(p[i]+d[i]+1)}if 109+p[60]>if KN.get()==3{256}else{255}{None}else{Some((d,p))}}
fn vf(w:&M,r:usize,ak:&[u32],ty:u32,m:&[u32])->Result<(),String>{let g=|n:String|&w[&format!("g{r}.{n}")][..];let e=|s:&str|Err(format!("sig{r} {s}"));if ak[6]>>24!=ty{return e("type")}if ak[7]!=663{return e("set")}
 let d=ht(2<<54,&[g("rc".into()),ak,m].concat());if d[2]&0xffc!=0{return e("zeros")}
 let row=|z:&[u32],t:u64,ix:u64,c:Option<(usize,D)>|->Result<D,String>{if z[4]!=ix as u32||z[5]!=ak[4]||z[6]!=ak[5]||(z[7]^ak[6])&0xffffff!=0{return Err(format!("sig{r} addr"))}if let Some((s,y))=c{if z[8+4*s..12+4*s]!=y[..4]{return Err(format!("sig{r} link"))}}Ok(ht(t,z))};
 let hb=g("hb".into());let mut y=[0;8];for j in(0..75).rev(){y=row(&hb[24*j..24*j+24],tbo(&d,j),u(&d)&im(31),if j==74{None}else{Some((bits(&d[2..],12+2*j,2)as usize,y))})?}
 for k in(0..9).rev(){let Some((dg,p))=dec(&y)else{return e("dec")};let(hl,hs)=(g(format!("hl{k}")),g(format!("hs{k}")));let ix=u(&d)&im(lv0(k)+SK[k]);
  for j in(0..61).rev(){y=row(&hl[24*j..24*j+24],tup(k,109+p[j],ix),ix,if j==60{None}else{Some((dg[j],y))})?}
  for s in(0..SK[k]).rev(){let n=lv0(k)+s;let i=u(&d)&im(n);y=row(&hs[24*s..24*s+24],tup(k,256+s,i),i,Some(((ix>>(2*n)&3)as usize,y)))?}}
 if y[..4]!=ak[..4]{return e("root")}Ok(())}
pub fn rel(x:&M,w:&M)->Result<(),String>{macro_rules! ck{($c:expr,$($s:tt)*)=>{if !($c){return Err(format!($($s)*))}}}
 let fx=|n:&str|x[n][0]&1==1;let fw=|n:&str|w[n][0]&1==1;let(i,ee,e,f)=(x["i"][0],x["eexp"][0],x["e"][0],x["f"][0]);let th=hh("th",&[&w["th"],&x["w0"]]);let ast=u(&w["as"]);
 let(mut pins,mut mks,mut si,mut so)=([[0;8];2],[[0;8];2],[0u128;2],[0u128;2]);const B:u64=1<<51;
 for l in 0..2{let g=|n:&str|&w[&format!("s{l}.{n}")][..];let fl=|n:&str|g(n)[0]&1==1;let(sp,cp)=(fl("sp"),fl("ck"));ck!(!(sp&&cp),"s{l} mode");let en=&x[&format!("en{l}")];
  if !sp{ck!(*en==pubk(&prf2(&th,&[4|(l as u32)<<8,0]),x),"s{l} dummy entry")}if !sp&&!cp{continue}
  let(lam,mk)=note(w,l);mks[l]=mk;let(a,v,am)=(u(g("a")),u(g("v")),u(g("amt")));ck!(v<B&&am<B,"s{l} range");let ef=if fl("md"){ck!(a==0&&v==0,"s{l} mint");am}else{ck!(am<=v,"s{l} amt");v-am};
  let cw=g("cw");let c=cw[2];
  if fl("o"){if l==0{ck!(fx("fpi")&&cw[0]&255==3&&prf(&mk,cw)==x["pi"][..],"s0 port")}else{ck!(fw("s0.ck")&&mks[0]==mk&&c==w["s0.cw2"][2],"s1 prev")}}
  else{let lf=if fl("t"){ck!(cw[0]&255==3,"s{l} ck tag");hh("leaf",&[&prf(&mk,cw),&[0;4],g("kr")])}else{ck!(u(g("s0"))==c as u64,"s{l} c=s0");lam};ck!(path(0,lf,g("fp"),g("fd"),FDEPTH).is_some_and(|r|r==x["fr"][..]),"s{l} forest")}
  let(mut z,mut any)=(c as u64,false);for n in 0..7{let h=|s:&str|g(&format!("{s}{n}"));if h("u")[0]&1==0{continue}any=true;let r=h("r");ck!(u(&r[10..])<=z,"s{l} r{n} start");let o=prf2(&mk,&r[8..]);let era=u(&r[14..])==0;ck!(era==(h("er")[0]&1==1),"s{l} r{n} era flag");
   let key=if era{o}else{let id=g(if h("is")[0]&1==1{"id1"}else{"id0"});ck!(id[0]&255==1&&*id==r[14..16],"s{l} r{n} id");let mut k=prf2(&mk,id);k[7]=o[0];k};
   let(t,s)=(h("tl"),(h("as")[0]&1)as usize);ck!(lt(&t[8*s..8*s+8],&key)&&lt(&key,&t[8*s+8..8*s+16]),"s{l} r{n} order");ck!(path(2,ht(led(1,0),t),h("tp"),h("td"),DMAX).is_some_and(|q|q==r[..8]),"s{l} r{n} path");z=u(&r[12..])}
  if any{ck!(path(4,cover(w,l),g("cp"),g("cd"),CDEPTH).is_some_and(|r|r==x["cr"][..]),"s{l} cover")}
  if sp{ck!(z>=f as u64,"s{l} z<f");ck!(*en==pubk(&mk,x),"s{l} entry");ck!(g("pol")==w["pol"],"s{l} pol");pins[l]=lam;ck!(a==if fl("b"){ast}else{0},"s{l} asset");si[fl("b")as usize]+=ef as u128}else{ck!(g("cw2")[2]as u64<=z,"s{l} c'")}}
 let k=(0..8).filter(|j|fw(&format!("g{j}"))).count();ck!((0..8).all(|j|fw(&format!("g{j}"))==(j<k)),"k monotone");let c2=&w["s1.cw2"];let okc=fw("s1.ck")&&c2[0]&255==3;
 for j in 0..2{let g=|n:&str|&w[&format!("o{j}.{n}")][..];let xj=&x[&format!("x{j}")][..];if j==1&&fw("o1.ck"){ck!(okc&&prf(&mks[1],c2)==xj,"o1 ck");continue}
  let(a,v,b)=(u(g("a")),u(g("v")),g("b")[0]&1==1);ck!(v<B,"o{j} range");ck!(ocm(w,j)==xj,"o{j} cm");ck!(a==if b{ast}else{0},"o{j} asset");if j==0{ck!(a==0&&!b&&u(&x["ft"][2*k..])<=v,"o0 fee")}so[b as usize]+=v as u128}
 if fx("fpo"){ck!(okc&&prf(&mks[1],c2)==x["po"][..],"port out")}
 ck!(w0of(w,k,&pins)==x["w0"][..],"w0");let(lo,hi)=(w["lo"][0],w["hi"][0]);ck!(lo<=i&&i<=hi&&hi<1024,"range lo hi");
 ck!(polof(w)==w["pol"][..],"policy");ck!(w["fr"][0]<=e&&ee<w["un"][0],"dates");let msg=hh("msg",&[&x["sh"],&[lo,0,hi,0]]);
 if fw("ch"){ck!(w["aka"]==w["akb"]&&ee<w["un2"][0],"chain");vf(w,0,&w["aka"],2,&hh("cert",&[&w["sub"],&w["pol"],&[w["un2"][0],0]]))?;vf(w,1,&w["sub"],1,&msg)?}else{vf(w,0,&w["aka"],1,&msg)?;vf(w,1,&w["akb"],1,&msg)?}
 for(fl,lk,s,un)in[("fli","lki","si","ui"),("flo","lko","so","uo")]{let z=&w[un];if fx(fl){ck!(z[1]>>31==0&&z[3]>>31==0,"{un} range");ck!(hh("lk",&[&w[s],&w["as"],z])==x[lk][..],"{lk}")}else{ck!(u(z)==1<<62&&u(&z[2..])==1<<62,"{un} off")}}
 si[0]+=u(&x["pn"])as u128;so[0]+=u(&x["pp"])as u128;for c in 0..2{ck!(si[c]+u(&w["ui"][2*c..])as u128==so[c]+u(&w["uo"][2*c..])as u128,"balance {c}")}Ok(())}
// ---- generator
struct R(u64);impl R{fn n(&mut self)->u64{self.0=self.0.wrapping_add(0x9e3779b97f4a7c15);let mut z=self.0;z=(z^z>>30).wrapping_mul(0xbf58476d1ce4e5b9);z=(z^z>>27).wrapping_mul(0x94d049bb133111eb);z^z>>31}
 fn v(&mut self,n:usize)->Vec<u32>{(0..n).map(|_|self.n()as u32).collect()}fn b(&mut self,n:u64)->u64{self.n()%n}fn f(&mut self)->bool{self.n()&1==1}}
fn mkrow(g:&mut R,ak:&[u32],ix:u64)->Vec<u32>{let mut z=g.v(24);z[4]=ix as u32;z[5]=ak[4];z[6]=ak[5];z[7]=z[7]&0xff000000|ak[6]&0xffffff;z}
fn ladder(ak:&[u32],ix:u64)->Vec<Vec<u32>>{let mut g=R(u(&ak[4..])^ix<<20);let mut y=vec![[0x5a5a5a5au32;8];151];let mut o=vec![vec![];147];for p in(0..147).rev(){let mut z=mkrow(&mut g,ak,ix);for s in 0..4{z[8+4*s..12+4*s].copy_from_slice(&y[p+1+s][..4])}y[p]=ht(tup(0,109+p,ix),&z);o[p]=z}o}
struct Key{ak:D,sel:Vec<Vec<Vec<u32>>>}
fn keys()->&'static Vec<Key>{static K:OnceLock<Vec<Key>>=OnceLock::new();K.get_or_init(||(0..6).map(|n|{let mut g=R(777+n);let mut ak:D=g.v(8).try_into().unwrap();ak[6]=ak[6]&0xffffff|if n==3{2<<24}else if n==5{5<<24}else{1<<24};ak[7]=663+(n==4)as u32;
 let mut y:Vec<D>=(0..1024).map(|i|ht(tup(0,109,i),&ladder(&ak,i)[0])).collect();let mut sel=vec![vec![];5];for s in(0..5).rev(){let n=1usize<<(2*s);sel[s]=(0..n).map(|i|{let mut z=mkrow(&mut g,&ak,i as u64);z[..4].fill(0);z[7]&=0xffffff;for d in 0..4{z[8+4*d..12+4*d].copy_from_slice(&y[i+d*n][..4])}z}).collect();
  y=sel[s].iter().enumerate().map(|(i,z)|ht(tup(0,256+s,i as u64),z)).collect()}ak[..4].copy_from_slice(&y[0][..4]);Key{ak,sel}}).collect())}
fn sign(g:&mut R,w:&mut M,r:usize,key:&Key,m:&[u32]){let ak=&key.ak;let mut z=[&g.v(8)[..],ak,m].concat();let d=loop{z[7]=z[7].wrapping_add(1);let d=ht(2<<54,&z);if d[2]&0xffc==if KN.get()==1&&z[0]&1==1{4<<(z[1]%10)}else{0}{break d}};w.insert(format!("g{r}.rc"),z[..8].to_vec());
 let mut chain=|n:usize,mut y:Option<D>,f:&dyn Fn(usize)->(u64,u64,usize),gr:bool|{let mut o=vec![0;24*n];for j in(0..n).rev(){let(t,ix,s)=f(j);let mut z=mkrow(g,ak,ix);if let Some(y)=y{z[8+4*s..12+4*s].copy_from_slice(&y[..4])}
   let mut h=ht(t,&z);while gr&&j==0&&dec(&h).is_none(){z[0]=z[0].wrapping_add(1);h=ht(t,&z)}y=Some(h);o[24*j..24*j+24].copy_from_slice(&z)}(o,y.unwrap())};
 let(o,mut y)=chain(75,None,&|j|(tbo(&d,j),u(&d)&im(31),bits(&d[2..],12+2*j,2)as usize),true);w.insert(format!("g{r}.hb"),o);
 for k in(0..9).rev(){let(dg,p)=dec(&y).unwrap();let ix=u(&d)&im(lv0(k)+SK[k]);let(a,b);if k==0{let l=ladder(ak,ix);a=p.iter().flat_map(|&p|l[p].clone()).collect();b=(0..5).flat_map(|s|key.sel[s][(ix&im(s))as usize].clone()).collect()}
  else{let t=chain(61,None,&|j|(tup(k,109+p[j]&255,ix),ix,dg[j.min(59)]),false);a=t.0;let t=chain(SK[k],Some(t.1),&|s|{let n=lv0(k)+s;(tup(k,256+s,ix&im(n)),ix&im(n),(ix>>(2*n)&3)as usize)},true);b=t.0;y=t.1}
  w.insert(format!("g{r}.hl{k}"),a);w.insert(format!("g{r}.hs{k}"),b);}}
/// paths for up to two leaves under one root
fn paths(g:&mut R,sub:u64,n:usize,mut c:Vec<D>)->(Vec<(Vec<u32>,Vec<u32>)>,D){let mg=g.b(n as u64)as usize;let mut o=vec![(vec![],vec![]);c.len()];for i in 0..n{let mut r=g.v(24);let mut d=[g.b(3)as usize;2];if i==mg{d[1]=(d[0]+1+g.b(2)as usize)%3;for s in 0..c.len(){r[8*d[s]..8*d[s]+8].copy_from_slice(&c[s])}}
  for s in 0..c.len(){if i<mg{r=g.v(24);d[s]=g.b(3)as usize}r[8*d[s]..8*d[s]+8].copy_from_slice(&c[s]);c[s]=ht(led(sub,i+1),&r);o[s].0.extend(&r);o[s].1.push(d[s]as u32)}}(o,c[0])}
// Switches for the fuzzer in bin/decode.rs, all off by default. MU = (field, word, mask) flips bits of a sampled value. KN picks a deliberate fault of the signer or sampler; fault 40 skips step HO of the hash ladder, with the flags and the hashed count adjusted to match (HO = 9 is off).
thread_local!{pub static HO:std::cell::Cell<usize>=9.into();pub static MU:std::cell::RefCell<(String,usize,u32)>=Default::default();pub static KN:std::cell::Cell<u32>=Default::default();}
pub fn sample(seed:u64,ppk:Option<(Vec<u32>,Vec<u32>)>)->(M,M){let mut g=R(seed.wrapping_mul(0x2545f4914f6cdd1d)^0xabcdef);let g=&mut g;let(mut x,mut w)=(M::new(),M::new());macro_rules! s{($m:ident,$n:expr,$v:expr)=>{{let mut v=$v.to_vec();let n=format!($n);MU.with_borrow(|m|if m.0==n{let i=m.1%v.len();v[i]^=m.2});$m.insert(n,v);}}}
 let e=1000+g.b(1<<20)as u32;let ee=e+g.b(2)as u32;let lo=g.b(1024);let hi=lo+g.b(1024-lo);s!(x,"i",[(lo+g.b(hi-lo+1))as u32]);s!(x,"e",[e]);s!(x,"eexp",[ee]);s!(w,"lo",[lo as u32]);s!(w,"hi",[hi as u32]);
 let f0=500*g.b(65536);let ft=[2,3,4,6,8,12,16,24,32].map(|t|f0*t);s!(x,"ft",ft.map(q).concat());let j=e/126;let mut sc=vec![1|j<<8,0,1|(j+1)<<8,0];for _ in 0..4{sc.extend(q(g.n()&!255|2))}s!(x,"sch",sc);s!(x,"br",[(g.b(3)==0)as u32]);s!(x,"sh",g.v(8));
 let ks=keys();let ch=g.b(3)==0;let(k1,k2,ku)=(if ch{3}else{g.b(3)as usize},if ch{3}else{g.b(3)as usize},g.b(3)as usize);let kn=KN.get();let[k1,k2,ku]=if kn>=10&&kn<40{let mut z=[k1,k2,ku];z[kn as usize/10-1]=kn as usize%10;z}else{[k1,k2,ku]};s!(w,"ch",[ch as u32]);s!(w,"aka",ks[k1].ak);s!(w,"akb",ks[k2].ak);s!(w,"sub",if ch{ks[ku].ak}else{[0;8]});
 s!(w,"fr",[[0,e,e/2][g.b(3)as usize]]);s!(w,"un",[[!0,ee+1,ee+99][g.b(3)as usize]]);s!(w,"un2",[if ch{ee+1+g.b(3)as u32}else{0}]);s!(w,"ps",g.v(24));for j in 0..3{s!(w,"pd{j}",[g.f()as u32])}let pol=polof(&w);s!(w,"pol",pol);let pol:D=w["pol"].clone().try_into().unwrap();s!(w,"th",g.v(8));
 let ast=if g.b(3)==0{0}else{g.n()};s!(w,"as",q(ast));let(mut md,mut lam,mut mk,mut lf,mut f,mut si)=([0;2],[[0;8];2],[[0;8];2],vec![],e,[0u64;2]);s!(x,"fpi",[0]);s!(x,"pi",[0;8]);
 for l in 0..2{md[l]=[0,0,1,1,2][g.b(5)as usize];let(sp,du)=(md[l]==0,md[l]==2);let o=!du&&if l==0{g.b(4)==0}else{md[0]==1&&w["s0.pol"]==pol&&[0,ast].contains(&u(&w["s0.a"]))&&g.b(3)>0};let t=g.b(3)==0;
  s!(w,"s{l}.sp",[sp as u32]);s!(w,"s{l}.ck",[(md[l]==1)as u32]);s!(w,"s{l}.o",[o as u32]);s!(w,"s{l}.t",[t as u32]);
  if l==1&&o{for n in["nk","pol","rcm","sp8","a","v","amt","s0","md","lr","b"]{s!(w,"s1.{n}",w[&format!("s0.{n}")].clone())}}else{let mint=g.b(4)==0;let b=g.f()&&(!mint||ast==0);let v=if mint||du{0}else{g.b(1<<49)};
   s!(w,"s{l}.nk",g.v(8));s!(w,"s{l}.pol",if sp||g.b(4)>0{pol.to_vec()}else{g.v(8)});s!(w,"s{l}.rcm",g.v(8));s!(w,"s{l}.sp8",if g.b(4)==0{g.v(8)}else{vec![0;8]});s!(w,"s{l}.a",q(if mint{0}else if !sp&&g.b(4)==0{g.n()}else if b{ast}else{0}));
   s!(w,"s{l}.v",q(v));s!(w,"s{l}.amt",q(if mint{g.b(1<<49)}else{[0,v,g.b(v+1)][g.b(3)as usize]}));s!(w,"s{l}.s0",[g.b(e as u64)as u32,0]);s!(w,"s{l}.md",[mint as u32]);s!(w,"s{l}.lr",g.v(16));s!(w,"s{l}.b",[b as u32]);}
  (lam[l],mk[l])=note(&w,l);let mut cw=g.v(4);cw[0]=cw[0]&!255|3;cw[2]=if o&&l==1{w["s0.cw2"][2]}else if o||t{g.b(e as u64)as u32}else{w[&format!("s{l}.s0")][0]};let kr=g.v(18);s!(w,"s{l}.cw",cw);let cw=w[&format!("s{l}.cw")].clone();
  if l==0&&(o||g.b(5)==0){s!(x,"fpi",[1]);s!(x,"pi",if o{prf(&mk[0],&cw).to_vec()}else{g.v(8)})}lf.push(if t{hh("leaf",&[&prf(&mk[l],&cw),&[0;4],&kr])}else{lam[l]});let mut z=cw[2];s!(w,"s{l}.kr",kr);
  let id=[q(1|g.b(1<<20)<<8),q(1|g.b(1<<20)<<8)];s!(w,"s{l}.id0",id[0]);s!(w,"s{l}.id1",id[1]);let id=[0,1].map(|i|{let v=&w[&format!("s{l}.id{i}")];[v[0],v[1]]});let pu=if du{0}else{g.b(4)};
  for n in 0..7{let us=g.b(3)<pu;let(er,is,a)=(g.b(3)==0,g.f()as usize,g.f()as usize);let mut r=vec![0;8];r.extend(q(if er{1|g.b(1<<20)<<8}else{g.n()&!255|2}));let en=z+g.b(50)as u32;r.extend([if g.f(){z}else{g.b(z as u64+1)as u32},0,en,0]);r.extend(if er{[0,0]}else{id[is]});
   let ot=prf2(&mk[l],&r[8..]);let key=if er{ot}else{let mut k=prf2(&mk[l],&id[is]);k[7]=ot[0];k};let mut tl=g.v(24);
   for(s,up)in[(a,false),(a+1,true)]{let y=match g.b(4){0=>[if up{!0}else{0};8],_=>loop{let mut y=key;let p=g.b(8)as usize;for i in 0..=p{y[i]=g.n()as u32}if g.f(){y=key;y[p]^=1<<g.b(32)}if y!=key&&lt(&key,&y)==up{break y}}};tl[8*s..8*s+8].copy_from_slice(&y)}
   if !us{tl=g.v(24)}if KN.get()==6+(n as u32&1)&&g.b(3)==0{tl[8*a+8*(n&1)..][..8].copy_from_slice(&key)}s!(w,"s{l}.tl{n}",tl);let tl=w[&format!("s{l}.tl{n}")].clone();let(p,rt)=paths(g,2,DMAX,vec![ht(led(1,0),&tl)]);r[..8].copy_from_slice(&rt);if us{z=en}else if g.f(){r=[&hh("empty",&[])[..],&[0,0,0,1<<31,0,0,0,0]].concat()}else{r[..8].copy_from_slice(&g.v(8))}
   s!(w,"s{l}.r{n}",r);s!(w,"s{l}.u{n}",[us as u32]);s!(w,"s{l}.er{n}",[er as u32]);s!(w,"s{l}.is{n}",[is as u32]);s!(w,"s{l}.as{n}",[a as u32]);s!(w,"s{l}.tp{n}",&p[0].0);s!(w,"s{l}.td{n}",&p[0].1)}
  let mut c2=g.v(4);c2[0]=c2[0]&!255|3;c2[2]=if g.f(){z}else{g.b(z as u64+1)as u32};s!(w,"s{l}.cw2",c2);
  if sp{f=f.min(z);let h=|n:&str|u(&w[&format!("s{l}.{n}")]);si[w[&format!("s{l}.b")][0]as usize]+=if w[&format!("s{l}.md")][0]==1{h("amt")}else{h("v").wrapping_sub(h("amt"))}}
  if du||o{lf[l]=g.v(8).try_into().unwrap()}}
 s!(x,"f",[if g.f(){f}else{g.b(f as u64+1)as u32}]);
 for(sub,n,c,a,b,r)in[(0,FDEPTH,lf,"fp","fd","fr"),(4,CDEPTH,vec![cover(&w,0),cover(&w,1)],"cp","cd","cr")]{let(p,rt)=paths(g,sub,n,c);s!(x,"{r}",rt);for l in 0..2{s!(w,"s{l}.{a}",p[l].0);s!(w,"s{l}.{b}",p[l].1)}}
 if(0..14).all(|n|w[&format!("s{}.u{}",n/7,n%7)][0]==0){s!(x,"cr",g.v(8))}
 let k=g.b(9)as usize;for j in 0..8{s!(w,"g{j}",[(j<k)as u32])}if let Some(e)=ppk{s!(w,"y0",e.0);s!(w,"L",e.1)}
 let kn=KN.get()==40&&k>1;let ho=if kn{g.b(k as u64-1)as usize}else{9};if kn{s!(w,"g{ho}",[0])}HO.set(ho);let w0=w0of(&w,k,&[0,1].map(|l|if md[l]==0{lam[l]}else{[0;8]}));HO.set(9);s!(x,"w0",w0);let w0=x["w0"].clone();let th=hh("th",&[&w["th"],&w0]);for l in 0..2{s!(x,"en{l}",pubk(&if md[l]==0{mk[l]}else{prf2(&th,&[4|(l as u32)<<8,0])},&x))}
 let pc=if md[1]==1{g.b(3)}else{0};let c1=prf(&mk[1],&w["s1.cw2"]);s!(x,"fpo",[(pc==2)as u32]);s!(x,"po",if pc==2{c1}else{[0;8]});s!(w,"o1.ck",[(pc==1)as u32]);
 const O:u64=1<<62;let(fli,mut flo,b1)=(g.b(3)==0,g.b(3)==0,pc!=1&&(g.f()||si[1]>0&&g.f()));let mut ui=if fli{[O-(1<<48)+g.b(1<<49),O-si[1]+g.b(1<<49)]}else{[O,O]};
 if !b1&&!flo{if fli{ui[1]=O-si[1]}else if si[1]>0{flo=true}}let t1=si[1]+ui[1]-O;let v=[ft[k]+if g.b(3)==0{0}else{g.b(1<<49)},if pc==1{0}else if !b1{g.b(1<<49)}else if flo{g.b(1<<49)}else{t1}];
 let uo=[if flo{O-(1<<48)+g.b(1<<49)}else{O},O+t1-if b1{v[1]}else{0}];let mut v=v;if KN.get()==8{v[0]=(1<<51)+g.b(1<<40)}if KN.get()==9&&!b1&&pc!=1{v[1]=(1<<51)+g.b(1<<40)}let(a,b)=(si[0].wrapping_add(ui[0]),v[0]+if b1{0}else{v[1]}+uo[0]);s!(x,"pp",q(a.saturating_sub(b)));s!(x,"pn",q(b.saturating_sub(a)));
 for j in 0..2{let b=j==1&&b1;s!(w,"o{j}.a",q(if b{ast}else{0}));s!(w,"o{j}.v",q(v[j]));s!(w,"o{j}.rcm",g.v(8));s!(w,"o{j}.pk",g.v(8));s!(w,"o{j}.sp",[(g.b(4)==0)as u32]);s!(w,"o{j}.b",[b as u32]);s!(x,"x{j}",if j==1&&pc==1{c1}else{ocm(&w,j)})}
 for(fl,n,lk,sa,un,z)in[(fli,"fli","lki","si","ui",ui),(flo,"flo","lko","so","uo",uo)]{let(y,mut z)=(g.v(8),z.map(q).concat());if KN.get()==4{z[1]^=1<<31}if KN.get()==5{z[3]^=1<<31}s!(x,"{n}",[fl as u32]);s!(x,"{lk}",if fl{hh("lk",&[&y,&q(ast),&z])}else{[0;8]});s!(w,"{sa}",y);s!(w,"{un}",z)}
 let msg=hh("msg",&[&x["sh"],&[w["lo"][0],0,w["hi"][0],0]]);let m0=if ch{hh("cert",&[&ks[ku].ak,&pol,&[w["un2"][0],0]])}else{msg};sign(g,&mut w,0,&ks[k1],&m0);sign(g,&mut w,1,&ks[if ch{ku}else{k2}],&msg);(x,w)}
