// Tests (no argument) and timings ("time") for the grid. The wallet's seed and the "fresh" bytes are fixed test values.
use split_grid::{base::*,field16::*,grid::*};use std::{cell::RefCell,time::Instant};
fn hash(m:&[u32],block:u32)->Vec<u32>{let b:Vec<u8>=m.iter().flat_map(|v|v.to_le_bytes()).collect();let mut x=blake3::Hasher::new().update(&b).finalize_xof();x.set_position(64*block as u64);let mut o=[0;32];x.fill(&mut o);o.chunks(4).map(|c|u32::from_le_bytes(c.try_into().unwrap())).collect()}
fn minv(a:Vec<Vec<u16>>)->Vec<Vec<u16>>{let n=a.len();let mut m:Vec<Vec<u16>>=a.into_iter().enumerate().map(|(i,mut r)|{r.extend((0..n).map(|j|(i==j)as u16));r}).collect();for c in 0..n{let p=(c..n).find(|&r|m[r][c]!=0).expect("singular");m.swap(c,p);let i=ki(m[c][c]);for x in &mut m[c]{*x=km(*x,i)}let q=m[c].clone();for r in 0..n{let f=m[r][c];if r!=c&&f!=0{for j in 0..2*n{m[r][j]^=km(f,q[j])}}}}m.into_iter().map(|r|r[n..].to_vec()).collect()}
fn mv(a:&[Vec<u16>],v:&[u16])->Vec<u16>{a.iter().map(|r|dt(r,v)).collect()}fn dt(a:&[u16],b:&[u16])->u16{a.iter().zip(b).fold(0,|s,(&x,&y)|s^km(x,y))}
/// shape: spends, rows and columns opened, nY/1024, nX/1024, zero bits
fn s(a:&str,net:&[u8])->Sh{let n:Vec<usize>=a.split(' ').map(|x|x.parse().unwrap()).collect();Sh::new(n[0],n[1],n[2],1024*n[3],1024*n[4],n[5]as u32,net)}
const SHAPES:[&str;3]=["2 17 29 63 32 12","2 23 28 16 16 12","20 27 24 63 32 12"];
fn main(){let k=kt();let no=|_:u32,_:&mut Mat|{};let mut r=Rng::new(b"pq");let(seed,fresh)=([2;32],[3;64]);
 if std::env::args().len()>1{for a in SHAPES{let sh=s(a,b"net-0");let mut t=[vec![],vec![],vec![]];
   for _ in 0..11{let(w,mu)=sh.wit(&mut r);let t0=Instant::now();let(d,b)=prove(&sh,&w,mu.clone(),&seed,&fresh,&no);let t1=Instant::now();let pos=sh.coins(&d).unwrap();let t2=Instant::now();
    assert!(check(&sh,&mu[32..sh.mo[1]],&d,&pos,&b)==0);t[2].push(t2.elapsed());t[0].push(t1-t0);t[1].push(t2-t1)}
   for v in &mut t{v.sort()}println!("{} calls, {} rows of {}, {} columns of {}: wallet {:.0} ms; challenge {:.4} ms; check {:.1} ms",sh.m,sh.tr,sh.ny,sh.tc,sh.nx,t[0][5].as_secs_f64()*1e3,t[1][5].as_secs_f64()*1e3,t[2][5].as_secs_f64()*1e3)}return}
 for a in SHAPES{let sh=s(a,b"net-0");let n=NW+2;let(w,mu)=sh.wit(&mut r);let mut ph=vec![0;sh.k0+sh.p];
  println!("== {} calls, k {}, dP {}, {} rows of {}, {} columns of {}, table {:.2} GB",sh.m,sh.k,sh.dp,sh.tr,sh.ny,sh.tc,sh.nx,(sh.ny*sh.rb+sh.nx*sh.cb)as f64/1e9);
  println!("calls equal to the blake3 crate {}/{}",(0..sh.m).filter(|&l|hash(&w[l*n..l*n+16],sh.pb[l][0])==lane(&mut Bits{w:&mut w[l*n..l*n+n].to_vec(),err:None,phi:&mut ph})).count(),sh.m);
  let pv=|w:&[u32],mu:&[u8],h:&dyn Fn(u32,&mut Mat)|{let(d,b)=prove(&sh,w,mu.to_vec(),&seed,&fresh,h);let e=verify(&sh,&mu[32..sh.mo[1]],&d,&b);(d,b,e)};let(d,b,e)=pv(&w,&mu,&no);let x=&mu[32..sh.mo[1]];
  println!("honest {e}; upload {} bytes; permutations to check {}; same inputs give the same proof {}; other fresh bytes give another digest {}",b.bytes(&sh),sh.mo[5]/136+1+b.vw.iter().map(|v|v.len()/136+3+DEP).sum::<usize>(),pv(&w,&mu,&no).1==b,prove(&sh,&w,mu.clone(),&seed,&[4;64],&no).0!=d);
  let mut acc=0;let mut tot=0;let mut t=|q:&Body|{tot+=1;acc+=(verify(&sh,x,&d,q)==0)as u32};for i in 0..b.mu.len()/41{let mut q=b.clone();q.mu[41*i]^=1<<i%8;t(&q)}for i in 1..9{let mut q=b.clone();q.mu[sh.mo[5]-i]^=1;t(&q)}
  for j in 0..b.vw.len(){for i in 0..4{let mut q=b.clone();let l=q.vw[j].len();q.vw[j][if i==0{l-1}else{r.f()as usize%l}]^=2;t(&q)}let mut q=b.clone();q.salt[j][j]^=1;t(&q);let mut q=b.clone();q.sib[j][j%DEP][j]^=1;t(&q)}let mut q=b.clone();q.vw.swap(0,1);q.salt.swap(0,1);q.sib.swap(0,1);t(&q);println!("changed bodies accepted {acc}/{tot}");
  // the crossing test alone, with hashes ignored, on every kind of symbol
  let pos=sh.coins(&d).unwrap();let g=64*sh.gw;let rg=[("wire",0,5000),("mask wire",0,16*sh.kw+3),("tau",0,g+1),("theta first",0,g+sh.tc),("theta last",0,g+sh.tc+sh.ntp-1),("padding",0,g+64*sh.gt-1),("U lane",1,7),("U mask",1,sh.rv-1),("V lane",1,sh.rv+7),("V mask",1,sh.rq-1),("Psi",1,sh.rq+sh.dq-1)];
  print!("failing tests after one symbol changes:");for(nm,c,q)in rg{let mut v=vec![b.vw[0].clone(),b.vw[sh.tr].clone()];v[c][q/64*128+q%64]^=1;print!(" {nm} {}",cross(&sh,&b.mu,&[pos[0],pos[sh.tr]],&v,1)[0])}println!();
  let mut d2=d;d2[31]^=1;let mut x2=x.to_vec();x2[3]^=1;let s2=s(a,b"net-1");let rp=|z:&Sh|{let mut q=b.clone();q.mu[..32].copy_from_slice(&z.ctx);[verify(z,x,&d,&b),verify(z,x,&d,&q),verify(z,x,&z.digest(&q.mu),&q)]};let mut q=b.clone();q.mu[35]^=1;
  println!("other digest {}; other statement {},{},{}; other network {:?}",verify(&sh,x,&d2,&b),verify(&sh,&x2,&d,&b),verify(&sh,&x2,&d,&q),verify(&sh,&x2,&sh.digest(&q.mu),&q),rp(&s2));
  let cut=|f:&dyn Fn(&mut Body)|{let mut q=b.clone();f(&mut q);check(&sh,x,&sh.digest(&q.mu),&pos,&q)};
  println!("at the same positions: other ctx {}; short row {}, short column {}, missing column {}, long message {}",cut(&|q|q.mu[0]^=1),cut(&|q|{q.vw[0].pop();}),cut(&|q|{q.vw[sh.tr].pop();}),cut(&|q|{q.vw.pop();}),cut(&|q|q.mu.push(0)));
  let nu=u64::from_le_bytes(b.mu[sh.mo[4]..].try_into().unwrap());let mut m2=b.mu.clone();println!("nonce {nu}, smaller valid nonces {}",(0..nu).filter(|i|{m2[sh.mo[4]..].copy_from_slice(&i.to_le_bytes());sh.coins(&sh.digest(&m2)).is_some()}).count());
  let mut out=vec![];let l=35;
  for(name,e)in[("false gate",8),("carry into bit 0",1)]{let(mut w,mut mu)=(w.clone(),mu.clone());sh.fill(&mut w,&mut mu,&|q|{let mut v=vec![0;sh.k0];if q==20{v[400]=e}v});out.push((name,pv(&w,&mu,&no).2))}
  // witnesses for a layout that lacks one switching bit
  for(name,q,bit)in[("other key",0,NF),("nonzero half",1,ZERO),("other rho in the commitment",2,ON_BUS)]{let mut z=s(a,b"net-0");z.pb[q][1]&=!(1<<bit);let(mut w,mut mu)=(w.clone(),mu.clone());if q>0{w[q*n+9]^=1}z.fill(&mut w,&mut mu,&|_|vec![0;sh.k0]);out.push((name,pv(&w,&mu,&no).2))}
  {let(mut w,mut mu)=(w.clone(),mu.clone());let e=l*n+8*w[l*n+DIR]as usize;w[e]^=1;lane(&mut Bits{w:&mut w[l*n..l*n+n],err:Some(&vec![0;sh.k0]),phi:&mut vec![0;sh.k0+sh.p]});sh.statement(&w,&mut mu);
   out.push(("broken chain behind a false output",pv(&w,&mu,&|s,m|if s==2{m.set(0,sh.rv+l-1,m.get(0,sh.rv+l-1)^1)}).2))}
  // each change below is followed by recomputing lane q alone, and the statement
  let mut local=|name,q:usize,word:usize|{let(mut w,mut mu)=(w.clone(),mu.clone());w[q*n+word]^=1;lane(&mut Bits{w:&mut w[q*n..q*n+n],err:Some(&vec![0;sh.k0]),phi:&mut vec![0;sh.k0+sh.p]});sh.statement(&w,&mut mu);out.push((name,pv(&w,&mu,&no).2))};
  local("broken chain",l,8*w[l*n+DIR]as usize);local("direction",l,DIR);local("bus",l,BUS);local("other rho",0,9);
  {let mut w=w.clone();w[l*n+NW-1]^=1<<31;out.push(("last sum, top bit",pv(&w,&mu,&no).2))}
  {let mut mu=mu.clone();mu[32]^=1;out.push(("output",pv(&w,&mu,&no).2))}
  out.push(("output ports changed",pv(&w,&mu,&|s,m|if s==2{m.set(0,sh.rv+7,m.get(0,sh.rv+7)^1)}).2));
  out.push(("wires that are not bits, same symbol",pv(&w,&mu,&|s,m|if s==0{let v=32*DIR+4;m.set(l,v,m.get(l,v)^2);m.set(l,v+1,m.get(l,v+1)^1)}).2));println!("false witnesses (8 + failing tests): {:?}",out);}
 // cheaters that make chosen rows, or chosen rows and columns, pass everywhere
 for(a,nt)in[("2 1 1 1 2 0",1500),("2 2 2 1 2 0",2000),("2 3 3 1 2 0",2000),("2 23 28 16 16 0",12)]{let sh=s(a,b"net-0");let(w0,mu0)=sh.wit(&mut r);for md in 0..4{
  let nl=[sh.dq,sh.dp-1,sh.dq,sh.dp-1][md];let l0=sh.m-1;let ly:Vec<u16>=(0..nl).map(|i|k.om[sh.y0+(i*5+3)%sh.ny]).chain((0..if md%2==0{l0}else{0}).map(|i|k.om[i])).collect();let e:Vec<u16>=(0..sh.dp).map(|h|ly.iter().fold(1,|s,&y|km(s,y^k.om[h]))).collect();
  let mut ep=vec![0u16;sh.k];ep[80]=1;let nc=if md<2{0}else{sh.k-81};for i in 0..nc{let x=k.om[X0+(i*3+1)%sh.nx];for p in(80..sh.k).rev(){ep[p]=ep[p-1]^km(ep[p],x)}}
  let(mut w,mut mu)=(w0.clone(),mu0.clone());sh.fill(&mut w,&mut mu,&|l|ep.iter().map(|&c|km(c,e[l])).collect());let df=sh.defect(&w,&mu).iter().filter(|&&x|x!=0).count();
  let mut pi=commit(&sh,&w,b"c",&|s,m|{if s==1{for l in 0..sh.m{for j in 0..sh.ntp{m.set(l,sh.tc+j,m.get(l,sh.tc+j)^km(e[l],ep[sh.k0+j]))}}}if s==2{for h in sh.m..sh.dp{for p in 0..sh.k{m.set(p,sh.rq+h-sh.m,m.get(p,sh.rq+h-sh.m)^km(e[h],ep[p]))}}}});pi.caps(&sh,&mut mu);
  let(mut ac,mut fr,mut fc)=(0,0,0);for i in 0..nt as u64{mu[sh.mo[4]..].copy_from_slice(&i.to_le_bytes());let d=sh.digest(&mu);let pos=sh.coins(&d).unwrap();let b=pi.open(&sh,mu.clone(),&pos);if nt>99{ac+=(verify(&sh,&mu[32..sh.mo[1]],&d,&b)==0)as u32}else{let f=cross(&sh,&mu,&pos,&b.vw,sh.tr);ac+=f.iter().all(|&x|x==0)as u32;fr+=f.chunks(sh.tc).filter(|c|c.iter().all(|&x|x==0)).count();fc+=(0..sh.tc).filter(|b|(0..sh.tr).all(|a|f[a*sh.tc+b]==0)).count()}}
  let(p,q)=(nl as f64/sh.ny as f64,nc as f64/sh.nx as f64);let(u,v)=(p.powi(sh.tr as i32),q.powi(sh.tc as i32));println!("{a}: rows {nl} cols {nc} defects {df}: accepted {ac}/{nt} expected {:.2} (2^{:.1})",(u+v-u*v)*nt as f64,(u+v-u*v).log2());if nt<=99{println!("  full rows {fr} (expected {:.1}), full columns {fc} (expected {:.1})",p*(nt*sh.tr)as f64,q*(nt*sh.tc)as f64)}}}
 // same view from another witness
 for a in["2 20 25 32 32 0"]{let sh=s(a,b"net-0");let(n,m,tr,tc,k0,kw)=(sh.nw+2,sh.m,sh.tr,sh.tc,sh.k0,sh.kw);let(mut w,mut mu)=sh.wit(&mut r);
  for l in 0..m{if sh.pb[l][1]>>PATH&1==1{sh.fill(&mut w,&mut mu,&|_|vec![0;k0]);let e=8*w[l*n+DIR]as usize;w.copy_within(l*n+e..l*n+e+8,l*n+8-e)}}sh.fill(&mut w,&mut mu,&|_|vec![0;k0]);
  let mut w2=w.clone();let mut df=0;for l in 0..m{if sh.pb[l][1]>>PATH&1==1{w2[l*n+DIR]^=1;df+=1}}
  assert!(sh.defect(&w,&mu).iter().chain(&sh.defect(&w2,&mu)).all(|&x|x==0));let mut pi=commit(&sh,&w,b"A",&no);let mut pos:Vec<u16>=(0..tr+tc).map(|j|(j*597+if j==0{3}else{1500})as u16).collect();let b=pi.open(&sh,mu.clone(),&pos);
  let lw:Vec<_>=(0..tr).map(|a|sh.iw.lam(sh.y0+pos[a]as usize)).collect();let lp:Vec<_>=(0..tr).map(|a|sh.ip.lam(sh.y0+pos[a]as usize)).collect();let pw=|q:u16|{let x=k.om[X0+q as usize];let mut v=vec![1u16;sh.k];for p in 1..sh.k{v[p]=km(v[p-1],x)}v};let xp:Vec<_>=pos[tr..].iter().map(|&q|pw(q)).collect();
  let mi=minv(lw.iter().map(|l|l[m..].to_vec()).collect());let lin=|w:&[u32],l:&[u16],v:usize|(0..m).fold(0,|s,q|if w[q*n+v/32]>>v%32&1==1{s^l[q]}else{s});let mk=|w:&[u32],v:usize|mv(&mi,&(0..tr).map(|a|sym(&b.vw[a],v)^lin(w,&lw[a],v)).collect::<Vec<_>>());
  let ms:Vec<_>=(0..16*kw).map(|v|mk(&w2,v)).collect();let vu=minv(xp.iter().map(|x|x[kw..kw+tc].to_vec()).collect());let v0=minv(xp.iter().map(|x|x[k0..k0+tc].to_vec()).collect());
  let ur=|w:&[u32],q:usize|{let mut u:Vec<u16>=(0..kw).map(|p|if q<m{(w[q*n+p/2]>>16*(p%2))as u16}else{(0..16).fold(0,|s,e|s|(ms[16*p+e][(q-m)/16]>>(q-m)%16&1)<<e)}).collect();let t=mv(&vu,&(0..tc).map(|j|sym(&b.vw[tr+j],q)^dt(&u,&xp[j])).collect::<Vec<_>>());u.extend(t);u};let us:Vec<_>=(0..sh.rv).map(|q|ur(&w2,q)).collect();
  let h0=|t:&mut Mat|for v in 0..16*(kw+tc){for h in 0..sh.dw{t.set(h,v,if h<m{us[h][v/16]>>v%16&1}else{(0..16).fold(0,|s,e|s|(us[m+16*(h-m)+e][v/16]>>v%16&1)<<e)})}};let cc=RefCell::new(None);commit(&sh,&w2,b"B",&|s,t|{if s==0{h0(t)}if s==2{*cc.borrow_mut()=Some(t.clone())}});let c0=cc.into_inner().unwrap();let mut c=c0.clone();
  let sv=|c:&mut Mat,q:usize|{for j in 0..tc{c.set(k0+j,q,0)}let u:Vec<u16>=(0..sh.k).map(|p|c.get(p,q)).collect();let t=mv(&v0,&(0..tc).map(|j|sym(&b.vw[tr+j],q)^dt(&u,&xp[j])).collect::<Vec<_>>());for j in 0..tc{c.set(k0+j,q,t[j])}};
  for q in 0..sh.rv{for p in 0..kw+tc{c.set(p,q,us[q][p])}}for h in 0..sh.dw{sv(&mut c,sh.rv+h)}let mut tp=vec![vec![0u16;sh.dp];sh.ntp];for h in 0..m{for(i,&q)in sh.o.iter().enumerate(){let s=sh.src[i][h];if s!=NO{for j in 0..tc{tp[q+j][h]^=c.get(k0+j,sh.rv+s as usize)}}}}
  // free H' values used to fit the rows: a set on which lp is invertible
  let mut fs:Vec<usize>=(0..tr).map(|a|sh.y0+pos[a]as usize).filter(|&v|v<sh.dp).collect();let mut h=m;while fs.len()<tr{if !fs.contains(&h){fs.push(h)}h+=1}let pi_=minv(lp.iter().map(|l|fs.iter().map(|&h|l[h]).collect()).collect());
  for j in tc..sh.ntp{for h in m..sh.dp{tp[j][h]=if fs.contains(&h){0}else{c.get(k0+j,sh.rq+h-m)}}let t=mv(&pi_,&(0..tr).map(|a|sym(&b.vw[a],64*sh.gw+tc+j)^dt(&lp[a],&tp[j])).collect::<Vec<_>>());for(i,&h)in fs.iter().enumerate(){tp[j][h]=t[i];c.set(k0+j,sh.rq+h-m,t[i])}}
  for h in m..sh.dp{sv(&mut c,sh.rq+h-m);for j in 0..tc{tp[j][h]=c.get(k0+j,sh.rq+h-m)}}
  let mut p2=commit(&sh,&w2,b"B",&|s,t|{if s==0{h0(t)}if s==2{*t=c.clone()}if s==1{let dv:Vec<Vec<u16>>=(0..tc).map(|j|(0..sh.dw).map(|h|c.get(k0+j,sh.rv+h)^c0.get(k0+j,sh.rv+h)).collect()).collect();for h in 0..sh.dp{let l=sh.iw.lam(h);for j in 0..tc{t.set(h,j,dt(&l,&dv[j]))}for j in 0..sh.ntp{t.set(h,tc+j,tp[j][h])}}}});
  let same=p2.open(&sh,mu.clone(),&pos).vw==b.vw;for p in &mut pos{*p+=1}let(e1,e2)=(pi.open(&sh,mu.clone(),&pos),p2.open(&sh,mu.clone(),&pos));let l=sh.iw.lam(sh.y0+pos[0]as usize);let pr=|w:&[u32]|lin(w,&l,32*DIR)^dt(&l[m..],&mk(w,32*DIR))==sym(&e1.vw[0],32*DIR);let x=pw(pos[tr]);let pc=|w:&[u32]|(0..m).filter(|&q|dt(&ur(w,q),&x)==sym(&e1.vw[tr],q)).count();
  println!("{a}: witnesses differ on {df} lanes; same view {same}; the solved table passes elsewhere {}; one more row fits w {} w' {}; one more column fits w {}/{m} w' {}/{m}",cross(&sh,&mu,&pos,&e2.vw,tr).iter().all(|&x|x==0),pr(&w),pr(&w2),pc(&w),pc(&w2))}}
