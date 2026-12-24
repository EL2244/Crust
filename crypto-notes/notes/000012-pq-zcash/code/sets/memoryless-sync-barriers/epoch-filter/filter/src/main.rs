// usage: filter test | build N | client N M
// 96-bit keys, 7 gaps a leaf, kind, type and word bound in the record, fixed Rice parameter. Builder, one-pass client, relation checker, tests. False positives are counted for c < 24 only.
use std::cell::Cell; use std::fs::File; use std::io::*;
type H=[u32;8];
const IV:[u32;8]=[0x6A09E667,0xBB67AE85,0x3C6EF372,0xA54FF53A,0x510E527F,0x9B05688C,0x1F83D9AB,0x5BE0CD19];
const D:usize=16; const MAX:u128=(1u128<<96)-1;
const TY:u32=0; // record type: names the key function, leaf width and depth
thread_local!{static CALLS:Cell<u64>=Cell::new(0);}
// BLAKE3: the state is a 4 x 4 matrix. Mix j < 4 takes column j, mix 4+j the diagonal from the top of column j; each mix is two half steps.
#[inline(always)] fn half([a,b,c,d]:[u32;4],w:u32,r:u32,u:u32)->[u32;4]{let a=a.wrapping_add(w).wrapping_add(b);let d=(a^d).rotate_right(r);let c=c.wrapping_add(d);[a,(c^b).rotate_right(u),c,d]}
#[inline(always)] fn mix<const J:usize>(s:&mut[u32;16],m:&[u32;16]){let p:[usize;4]=std::array::from_fn(|row|4*row+(J+J/4*row)%4);let o=half(half(p.map(|i|s[i]),m[2*J],16,12),m[2*J+1],8,7);for k in 0..4{s[p[k]]=o[k];}}
#[inline(always)] fn comp(cv:&H,m0:&[u32;16],t:u64,len:u32,fl:u32)->H{
 let mut s=[cv[0],cv[1],cv[2],cv[3],cv[4],cv[5],cv[6],cv[7],IV[0],IV[1],IV[2],IV[3],t as u32,(t>>32) as u32,len,fl];
 let mut m=*m0;
 macro_rules! r{()=>{mix::<0>(&mut s,&m);mix::<1>(&mut s,&m);mix::<2>(&mut s,&m);mix::<3>(&mut s,&m);
  mix::<4>(&mut s,&m);mix::<5>(&mut s,&m);mix::<6>(&mut s,&m);mix::<7>(&mut s,&m);}}
 macro_rules! p{()=>{m=[m[2],m[6],m[3],m[10],m[7],m[0],m[4],m[13],m[1],m[11],m[12],m[5],m[9],m[14],m[15],m[8]];}}
 r!();p!();r!();p!();r!();p!();r!();p!();r!();p!();r!();p!();r!();
 let mut o=[0;8];for i in 0..8{o[i]=s[i]^s[i+8];}o}
fn h(fam:u64,lev:u64,y:u32,k:&H,m:&[u32;16])->H{comp(k,m,fam<<54|lev<<32|y as u64,64,27)}
fn hc(fam:u64,lev:u64,y:u32,k:&H,m:&[u32;16])->H{CALLS.with(|c|c.set(c.get()+1));h(fam,lev,y,k,m)}
type Hf=fn(u64,u64,u32,&H,&[u32;16])->H;
fn two(a:&H,b:&H)->[u32;16]{let mut m=[0;16];m[..8].copy_from_slice(a);m[8..].copy_from_slice(b);m}
fn tau(f:Hf,mk:&H,wd:&H)->H{f(8,0,0,&IV,&two(mk,wd))}
fn kappa(f:Hf,salt:&H,t:&H)->u128{let o=f(1,0,0,salt,&two(t,&[0;8]));o[0] as u128|(o[1] as u128)<<32|(o[2] as u128)<<64}
fn key(k:u128,l:u32)->u128{(k>>(96-l))+1}
fn leaf(f:Hf,kd:u64,y:u32,k:&[u128;8])->H{let mut w=[0u32;24];for i in 0..8{for j in 0..3{w[3*i+j]=(k[i]>>(32*j)) as u32;}}f(2+kd,0,y,w[..8].try_into().unwrap(),w[8..].try_into().unwrap())}
fn node(f:Hf,kd:u64,lev:usize,c:&[H;3])->H{f(4+kd,lev as u64+1,0,&c[0],&two(&c[1],&c[2]))}
#[derive(Clone,PartialEq)] struct Rec{root:H,salt:H,wd:H,k:u64,y:u32,l:u32,n:u64}
fn recd(f:Hf,r:&Rec)->H{let a=f(6,0,0,&r.root,&two(&r.salt,&r.wd));let mut m=[0;16];m[0]=r.k as u32;m[1]=TY;m[2]=r.y;m[3]=r.l;m[4]=r.n as u32;m[5]=(r.n>>32) as u32;f(7,0,0,&a,&m)}
fn sm(x:u64)->u64{let mut z=x.wrapping_mul(0x9E3779B97F4A7C15).wrapping_add(0x1234567);z=(z^(z>>30)).wrapping_mul(0xBF58476D1CE4E5B9);z=(z^(z>>27)).wrapping_mul(0x94D049BB133111EB);z^(z>>31)}
fn tag(ns:u64,i:u64)->H{let mut t=[0;8];for j in 0..4{let v=sm((ns<<44)^(i*4+j as u64));t[2*j]=v as u32;t[2*j+1]=(v>>32) as u32;}t}
fn lof(n:u64,c:u32)->u32{(if n<=1{0}else{64-(n-1).leading_zeros()})+c}
#[derive(Clone)] struct Wit{ks:[u128;8],pos:usize,idx:u64,sib:Vec<[H;2]>}
struct St<'a>{k:u64,y:u32,buf:[u128;8],nb:usize,li:u64,st:[[H;3];D],cnt:[usize;D],root:Option<H>,own:&'a[u128],oi:usize,out:Vec<Option<usize>>,w:Vec<Wit>,p:[usize;D],over:bool}
impl<'a> St<'a>{
 fn new(k:u64,y:u32,own:&'a[u128])->Self{St{k,y,buf:[0;8],nb:1,li:0,st:[[[0;8];3];D],cnt:[0;D],root:None,own,oi:0,out:vec![],w:vec![],p:[0;D],over:false}}
 fn up(&mut self,mut x:H,mut l:usize){loop{ if l==D{if self.root.is_some(){self.over=true;}self.root=Some(x);return;}
  self.st[l][self.cnt[l]]=x;self.cnt[l]+=1; if self.cnt[l]<3{return;}
  let c=self.st[l]; if self.p[l]<self.w.len(){let pw=3u64.pow(l as u32);for w in &mut self.w[self.p[l]..]{let d=(w.idx/pw%3) as usize;w.sib.push(match d{0=>[c[1],c[2]],1=>[c[0],c[2]],_=>[c[0],c[1]]});}self.p[l]=self.w.len();}
  x=node(h,self.k,l,&c);self.cnt[l]=0;l+=1;}}
 #[inline] fn push(&mut self,k:u128){self.buf[self.nb]=k;self.nb+=1;if self.nb==8{
  while self.oi<self.own.len()&&self.own[self.oi]<=k{let o=self.own[self.oi];self.oi+=1;
   match (0..7).find(|&j|self.buf[j]<o&&o<self.buf[j+1]){Some(j)=>{self.out.push(Some(self.w.len()));self.w.push(Wit{ks:self.buf,pos:j,idx:self.li,sib:vec![]});}None=>self.out.push(None)}}
  let x=leaf(h,self.k,self.y,&self.buf);self.li+=1;self.buf[0]=k;self.nb=1;self.up(x,0);}}
 fn fin(&mut self)->Option<H>{let li=self.li;while self.li==li{self.push(MAX);}
  let mut z=leaf(h,self.k,self.y,&[MAX;8]);for l in 0..D{while self.cnt[l]!=0{self.up(z,l);}z=node(h,self.k,l,&[z,z,z]);}
  if self.over{None}else{self.root}}
}
struct BW<W:Write>{w:W,a:u128,n:u32,bytes:u64}
impl<W:Write> BW<W>{fn put(&mut self,v:u64,b:u32){self.a|=(v as u128)<<self.n;self.n+=b;if self.n>=64{self.w.write_all(&(self.a as u64).to_le_bytes()).unwrap();self.a>>=64;self.n-=64;self.bytes+=8;}}
 fn rice(&mut self,g:u128,r:u32){let mut q=(g>>r) as u64;while q>=32{self.put(0,32);q-=32;}self.put(1<<q,q as u32+1);if r>0{self.put((g&((1<<r)-1)) as u64,r);}}
 fn end(&mut self){let b=((self.n+7)/8) as usize;self.w.write_all(&self.a.to_le_bytes()[..b]).unwrap();self.bytes+=b as u64;self.w.flush().unwrap();}}
struct BR<R:BufRead>{r:R,a:u128,n:u32}
impl<R:BufRead> BR<R>{#[inline] fn fill(&mut self){if self.n>64{return;}let b=self.r.fill_buf().unwrap();if b.len()>=8{self.a|=(u64::from_le_bytes(b[..8].try_into().unwrap()) as u128)<<self.n;self.n+=64;self.r.consume(8);}else{while self.n<=112{let b=self.r.fill_buf().unwrap();if b.is_empty(){break;}self.a|=(b[0] as u128)<<self.n;self.n+=8;self.r.consume(1);}}}
 #[inline] fn rice(&mut self,r:u32)->Option<u128>{let mut q=0u64;loop{self.fill();if self.n==0{return None;}let z=self.a.trailing_zeros();if z<self.n{q+=z as u64;self.a=if z==127{0}else{self.a>>(z+1)};self.n-=z+1;break;}q+=self.n as u64;self.n=0;}
  self.fill();if self.n<r||q>=1u64<<47{return None;}let v=(self.a as u64)&((1u64<<r)-1);self.a>>=r;self.n-=r;Some((q as u128)<<r|v as u128)}
 fn done(&mut self)->bool{self.fill();self.n<8&&self.a==0}}
fn enc<W:Write>(w:W,ks:impl Iterator<Item=u128>,r:u32)->u64{let mut b=BW{w,a:0,n:0,bytes:0};let mut p=1;for k in ks{b.rice(k-p,r);p=k;}b.end();b.bytes}
fn tree(k:u64,y:u32,ks:impl Iterator<Item=u128>)->H{let mut s=St::new(k,y,&[]);for x in ks{s.push(x);}s.fin().unwrap()}
fn client<R:BufRead>(r:R,rec:&Rec,com:&H,c:u32,mks:&[H])->Option<Vec<Option<Wit>>>{
 if recd(h,rec)!=*com||rec.l!=lof(rec.n,c)||rec.l>95||rec.k>1||rec.n>=7*3u64.pow(D as u32){return None;}
 let mut o:Vec<(u128,usize)>=mks.iter().enumerate().map(|(i,t)|(key(kappa(h,&rec.salt,&tau(h,t,&rec.wd)),rec.l),i)).collect();o.sort();
 let ok:Vec<u128>=o.iter().map(|x|x.0).collect();let mut s=St::new(rec.k,rec.y,&ok);let mut b=BR{r,a:0,n:0};let mut p=1u128;
 for _ in 0..rec.n{p+=b.rice(c)?;if p>1u128<<rec.l{return None;}s.push(p);}
 if !b.done()||s.fin()?!=rec.root{return None;}
 let mut res=vec![None;mks.len()];let mut ws:Vec<Option<Wit>>=s.w.into_iter().map(Some).collect();for (j,x) in s.out.iter().enumerate(){res[o[j].1]=x.and_then(|i|ws[i].take());}Some(res)}
// the read rule; free = a mutant that takes the word from outside the record
fn read(com:&H,rec:&Rec,mk:&H,w:&Wit,z:u32,free:Option<&H>)->Option<u32>{ if rec.l==0||rec.l>95||rec.k>1||w.pos>6||w.ks.iter().any(|&x|x>MAX)||w.sib.len()!=D||w.idx>=3u64.pow(D as u32)||rec.y as u64>z as u64+rec.k{return None;}
 let k=key(kappa(hc,&rec.salt,&tau(hc,mk,free.unwrap_or(&rec.wd))),rec.l);let gap=w.ks[w.pos]<k&&k<w.ks[w.pos+1];
 let mut x=leaf(hc,rec.k,rec.y,&w.ks);let mut i=w.idx;for l in 0..D{let s=w.sib[l];x=node(hc,rec.k,l,&match i%3{0=>[x,s[0],s[1]],1=>[s[0],x,s[1]],_=>[s[0],s[1],x]});i/=3;}
 if gap&&x==rec.root&&recd(hc,rec)==*com{Some(z.max(rec.y+1))}else{None}}
fn build(mks:&[H],salt:H,wd:H,kd:u64,y:u32,c:u32)->(Rec,H,Vec<u8>,Vec<u128>){let n=mks.len() as u64;let l=lof(n,c);let mut ks:Vec<u128>=mks.iter().map(|t|key(kappa(h,&salt,&tau(h,t,&wd)),l)).collect();ks.sort();
 let mut f=vec![];enc(&mut f,ks.iter().cloned(),c);let rec=Rec{root:tree(kd,y,ks.iter().cloned()),salt,wd,k:kd,y,l,n};let com=recd(h,&rec);(rec,com,f,ks)}

fn tests(){let mut pass=0;let mut tot=0;let mut t=|n:&str,b:bool|{tot+=1;if b{pass+=1}else{println!("FAIL {}",n)}};
 let e=comp(&IV,&[0;16],0,0,11);t("vector",e[0]==0xb94913af&&e[1]==0xa6a1f9f5);let (salt,wd,wd2)=(tag(9,1),tag(9,2),tag(9,3));let c=48;
 for kd in 0..2{for n in [0u64,1,6,7,8,14,21,63,5000]{let tg:Vec<H>=(0..n).map(|i|tag(1,i)).collect();let (rec,com,f,ks)=build(&tg,salt,wd,kd,8,c);
  let own:Vec<H>=(0..50).map(|i|tag(2,i)).collect();let r=client(&f[..],&rec,&com,c,&own).unwrap();
  t("complete",r.iter().zip(&own).all(|(w,o)|read(&com,&rec,o,w.as_ref().unwrap(),8,None)==Some(9)));
  t("range start",r.iter().zip(&own).all(|(w,o)|{let w=w.as_ref().unwrap();read(&com,&rec,o,w,6,None).is_none()&&read(&com,&rec,o,w,7,None).is_some()==(kd==1)&&read(&com,&rec,o,w,20,None)==Some(20)}));
  t("present=hit",client(&f[..],&rec,&com,c,&tg).unwrap().iter().all(|w|w.is_none()));
  t("present no gap",tg.iter().take(40).all(|p|r.iter().all(|w|(0..8).all(|j|{let mut w=w.clone().unwrap();w.pos=j;read(&com,&rec,p,&w,8,None).is_none()}))));
  t("length cap",f.len() as u64*8<=n*(c as u64+3)+8);
  if n>0{let mut g=f.clone();g.pop();t("truncated",client(&g[..],&rec,&com,c,&own).is_none());for r in [c-1,c-8]{let mut g=vec![];enc(&mut g,ks.iter().cloned(),r);t("other rice",client(&g[..],&rec,&com,c,&own).is_none());}}
  let mut g=f.clone();g.push(0);t("extended",client(&g[..],&rec,&com,c,&own).is_none());}}
 let mut tg:Vec<H>=(0..3000).map(|i|tag(1,i)).collect();for _ in 0..30{tg.push(tg[5]);}
 let (rec,com,f,ks)=build(&tg,salt,wd,0,8,c);let own:Vec<H>=(0..4000).map(|i|tag(2,i)).collect();let r=client(&f[..],&rec,&com,c,&own).unwrap();
 t("dups no gap",r.iter().flatten().all(|w|(0..7).all(|j|{let mut w=w.clone();w.pos=j;read(&com,&rec,&tg[5],&w,8,None).is_none()})));
 for om in [0usize,100,ks.len()-1]{let mut k=ks.clone();k.remove(om);let l=*k.last().unwrap();k.push(l);let mut g=vec![];enc(&mut g,k.iter().cloned(),c);t("omit+refill",client(&g[..],&rec,&com,c,&own[..3]).is_none());}
 t("bit flips",(0..f.len()*8).step_by(197).all(|b|{let mut g=f.clone();g[b/8]^=1<<(b%8);client(&g[..],&rec,&com,c,&own[..1]).is_none()}));
 let forge=|r2:&Rec,p:&H|{let k=[key(kappa(h,&r2.salt,&tau(h,p,&r2.wd)),r2.l)];let mut s=St::new(rec.k,rec.y,&k);for &x in &ks{s.push(x);}s.fin();s.w.get(0).cloned()};
 let (mut fr,mut bd)=(0,0);for i in 0..300{let p=tg[i];let mut a=rec.clone();a.wd=wd2;let w=forge(&a,&p).unwrap();fr+=read(&com,&rec,&p,&w,8,Some(&wd2)).is_some() as u32;bd+=(read(&com,&a,&p,&w,8,None).is_some()||read(&com,&rec,&p,&w,8,None).is_some()) as u32;}
 println!("spent note passes with a foreign word: free {}/300, bound {}/300",fr,bd);t("word",fr==300&&bd==0);
 let p=tg[77];let mut a=rec.clone();a.salt[0]^=1;let w=forge(&a,&p).unwrap();t("salt",read(&com,&a,&p,&w,8,None).is_none()&&read(&recd(h,&a),&a,&p,&w,8,None).is_some());
 for d in [-1i32,1]{let mut a=rec.clone();a.l=(a.l as i32+d) as u32;let w=forge(&a,&p).unwrap();t("mask",read(&com,&a,&p,&w,8,None).is_none()&&read(&recd(h,&a),&a,&p,&w,8,None).is_some());}
 let w0=r[0].clone().unwrap();let mut a=rec.clone();a.k=1;t("kind swap",read(&com,&a,&own[0],&w0,7,None).is_none()&&read(&recd(h,&a),&a,&own[0],&w0,7,None).is_none());
 let mut a=rec.clone();a.y=9;t("epoch swap",read(&com,&a,&own[0],&w0,9,None).is_none()&&read(&recd(h,&a),&a,&own[0],&w0,9,None).is_none());
 let mut w=w0.clone();w.idx^=1;t("index",read(&com,&rec,&own[0],&w,8,None).is_none());
 t("pad leaf",(0..7).all(|j|read(&com,&rec,&p,&Wit{ks:[MAX;8],pos:j,idx:w0.idx,sib:w0.sib.clone()},8,None).is_none()));
 let nb=[key(kappa(h,&salt,&tau(h,&p,&wd)),rec.l)-1];let mut s=St::new(rec.k,rec.y,&nb);for &x in &ks{s.push(x);}s.fin();let mut w=s.w[0].clone();w.ks[w.pos+1]+=1<<96;
 t("key above 96 bits",read(&com,&rec,&p,&w,8,None).is_none());
 CALLS.with(|c|c.set(0));read(&com,&rec,&own[0],&w0,8,None);
 println!("tests {}/{}; read calls {} (tag, fp, leaf, {} nodes, 2 record); witness {} B",pass,tot,CALLS.with(|c|c.get()),D,96+D*64+4);assert_eq!(pass,tot);
 // U and P independent: toy c=4, n=1024 / 2048
 let (mut hu,mut hp,mut hb,mut m)=(0,0,0,0);for s in 0..200u64{let a:Vec<H>=(0..2048).map(|i|tag(3,s*4096+i)).collect();let o:Vec<H>=(0..500).map(|i|tag(4,s*4096+i)).collect();
  let (ru,cu,fu,_)=build(&a[..1024],tag(8,2*s),wd,0,8,4);let (rp,cp,fp,_)=build(&a,tag(8,2*s+1),wd,1,8,4);let (x,y)=(client(&fu[..],&ru,&cu,4,&o).unwrap(),client(&fp[..],&rp,&cp,4,&o).unwrap());
  for i in 0..500{m+=1;hu+=x[i].is_none() as u32;hp+=y[i].is_none() as u32;hb+=(x[i].is_none()&&y[i].is_none()) as u32;}}
 println!("toy c=4: {} notes, hits U {} P {} (bound {}), both {} (bound {})",m,hu,hp,m/16,hb,m/256);}
fn main(){let a:Vec<String>=std::env::args().collect();let (salt,wd,y)=(tag(9,9),tag(9,8),6);
 if !matches!((a.get(1).map(|s|s.as_str()),a.len()),(Some("test"),2)|(Some("build"),3)|(Some("client"),4)){eprintln!("usage: filter test | build N | client N M");std::process::exit(2);}
 if a[1]=="test"{return tests();}
 let n:u64=a[2].parse().unwrap();let pres=tag(1,1<<40);
 if a[1]=="build"{let mut k:Vec<u128>=(0..n).map(|i|kappa(h,&salt,&if i==0{tau(h,&pres,&wd)}else{tag(1,i)})).collect();
  k.sort_unstable();println!("n={}",n);std::fs::create_dir_all("data").unwrap();
  for c in [12u32,40,48]{let l=lof(n,c);let root=tree(0,y,k.iter().map(|&x|key(x,l)));
   let by=if c==48{enc(BufWriter::with_capacity(1<<16,File::create("data/f").unwrap()),k.iter().map(|&x|key(x,l)),c)}else{enc(sink(),k.iter().map(|&x|key(x,l)),c)};
   std::fs::write("data/r",root.iter().map(|x|x.to_string()).collect::<Vec<_>>().join(" ")).unwrap();
   let m=2_000_000u64;let mut fp=0;if c<24{for i in 0..m{let q=kappa(h,&salt,&tag(2,i))>>(96-l);let j=k.partition_point(|&x|x>>(96-l)<q);if j<k.len()&&k[j]>>(96-l)==q{fp+=1;}}}
   let e=n as f64/2f64.powi(l as i32);println!("c={} l={} file {} B {:.3} bits/key (log 1/eps {:.2}) fp {} expected {:.1}",c,l,by,by as f64*8.0/n as f64,-e.log2(),if c<24{fp.to_string()}else{"not measured,".to_string()},e*m as f64);}
  return;}
 let m:u64=a[3].parse().unwrap();let v:Vec<u32>=std::fs::read_to_string("data/r").unwrap().split(' ').map(|x|x.parse().unwrap()).collect();
 let rec=Rec{root:v.try_into().unwrap(),salt,wd,k:0,y,l:lof(n,48),n};let com=recd(h,&rec);let mut own:Vec<H>=(0..m).map(|i|tag(2,i)).collect();own.push(pres);
 let r=client(BufReader::with_capacity(1<<16,File::open("data/f").unwrap()),&rec,&com,48,&own).expect("reject");
 let ok=r.iter().zip(&own).filter(|(w,o)|w.as_ref().map_or(false,|w|read(&com,&rec,o,w,y,None).is_some())).count();
 println!("client m={}+1 spent: verified {}, hits {}, spent hit {}",m,ok,r.iter().filter(|w|w.is_none()).count(),r[m as usize].is_none());assert!(r[m as usize].is_none());}
