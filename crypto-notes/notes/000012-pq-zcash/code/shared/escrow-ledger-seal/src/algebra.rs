// algebraic part of the seal: C0..C4, tables, record ties -> linear claims on D1, D1b, D2
use crate::{base::*,field16::*,circuit::*,leaf::*,keccak::{Ext,Term2}};use std::arch::x86_64::*;
pub struct Ab<'a>{w:&'a[F],a:&'a mut Vec<F>,b:&'a mut Vec<F>}
impl Cx for Ab<'_>{type T=[F;32];#[inline(always)] fn w(&mut self,i:usize)->[F;32]{self.w[32*i..32*i+32].try_into().unwrap()}fn k(&mut self,c:u32)->[F;32]{std::array::from_fn(|i|(c>>i&1)as F)}
 #[inline(always)] fn x(&mut self,a:&[F;32],b:&[F;32])->[F;32]{unsafe{let(a,b):(&[F;32],&[F;32])=(a,b);let mut r=[vz();8];for i in 0..8{r[i]=x2(_mm512_loadu_si512(a.as_ptr().add(4*i) as *const _),_mm512_loadu_si512(b.as_ptr().add(4*i) as *const _))}std::mem::transmute(r)}}
 #[inline(always)] fn rot(&mut self,a:&[F;32],n:u32,m:u32)->[F;32]{let d=[*a,*a];let mut r:[F;32]=d.as_flattened()[32-n as usize..64-n as usize].try_into().unwrap();let mut z=!m;while z!=0{r[z.trailing_zeros()as usize]=0;z&=z-1}r}fn bc(&mut self,a:&[F;32],b:u32)->[F;32]{[a[b as usize];32]}
 #[inline(always)] fn prod(&mut self,_:usize,a:&[F;32],b:&[F;32]){self.a.extend_from_slice(a);self.b.extend_from_slice(b)}#[inline(always)] fn lin(&mut self,_:usize,_:&[F;32]){}#[inline(always)] fn fin(&mut self,_:usize){}fn gv(&mut self,_:usize,_:&[F;32],_:usize){}}
pub const RL:usize=208;const RW:usize=13+(DG+8).div_ceil(16);
/// o: offsets in D1 (w,q,g0,g1,lam,lq,c0,c1,A,B,lamb,rec,rt,end); e: regions of the product vector (mu,gates,tables,Vw,H1,H2,H3,M,end)
pub struct Al{pub tp:Tape,pub o:[usize;14],pub e:[usize;9],pub ml:usize,pub vh:Vec<usize>,sg:Vec<(u16,u16,u16)>,en:Vec<Vec<(u16,u16)>>}
pub struct Xp(Vec<Vec<F>>);
pub struct Calls{pub col:Vec<Vec<usize>>,pub d1:usize,pub rec:Vec<usize>}
pub struct Co{se:Ses,r:Vec<F>,om:Vec<F>,sv:Vec<F>,wb:Vec<F>,lw:Vec<F>,lk:F,lp:Vec<Vec<F>>}
/// session weights with eta(beta^b)=ka^b
fn ses(sh:&Sh,pos:&[usize],z:&[F],ka:F)->Ses{let k=kt();let xs:Vec<u16>=pos.iter().enumerate().map(|(j,e)|k.om[1+j*sh.ns+e]).collect();let mut eb=vec![1;17];for i in 1..17{eb[i]=mul(eb[i-1],ka)}let c=eb[16]^eb[5]^eb[3]^eb[2]^1;
 let lg:Vec<usize>=xs.iter().map(|&x|k.lg[x as usize]as usize).collect();let mut e=vec![0;sh.t];let zt=btab(z);let(mut wt,mut w1,mut xp)=(vec![],vec![0;16*sh.k],vec![]);let mut y=[0u16;128];
 for p in 0..sh.d{for j in 0..sh.t{y[j]=k.ex[e[j]];e[j]+=lg[j];if e[j]>=65535{e[j]-=65535}}if p==sh.p{xp=y[..sh.t].iter().map(|&v|emb(v)).collect()}let mut s=[0;32];
  for g in 0..sh.t.div_ceil(32){unsafe{let mut v=_mm512_loadu_si512(y.as_ptr().add(32*g) as *const _);for b in(0..16).rev(){let m=_mm512_movepi16_mask(v);v=_mm512_add_epi16(v,v);for q in 0..4.min(sh.t.div_ceil(8)-4*g){s[16+b]^=zt[(4*g+q)*256+(m>>(8*q)&255)as usize]}}}}
  wt.push(dot(&s[16..],&k.be));if p<sh.k{let mut w=dot(&s[16..],&eb);for u in 0..16{w1[16*p+u]=w;let t=s[31-u];for d in[0,2,3,5]{s[15-u+d]^=t}let mut a=Acc::new();a.add(w,ka);a.add(t,c);w=a.red()}}}
 Ses{pos:pos.to_vec(),xs,z:z.to_vec(),eta:btab(&eb[..16]),wt,w1,xm:M4::new(0,0,|_,_|false),xp,xq:Default::default()}}
pub struct Pre{pub x:Vec<F>,pub y:Vec<F>,cols:Vec<Vec<u16>>}
pub fn recb(lab:u8,id:&[u8;32],d1:&[u8;24],f:&[F;9])->Vec<u8>{let mut r=d1.to_vec();r.extend((lab as u64).to_le_bytes());r.extend(id);for x in f{r.extend(x.to_le_bytes())}r}
impl Al{pub fn new(sh:&Sh)->Al{let mut tp=Tape::default();circ(&mut tp,&sh.l);let cs=|v:&[usize]|{let mut s=0;let mut o=vec![0];for x in v{s+=x;o.push(s)}o};let ml=sh.m.next_power_of_two();
 let o:[usize;14]=cs(&[16*sh.k,sh.k-sh.k0,sh.d,sh.d,sh.m+8,sh.mq,sh.rn+1,sh.rn+1,sh.ng.div_ceil(256),256,sh.m,13,RW-13]).try_into().unwrap();
 let mut r:Vec<Vec<(u16,u16)>>=vec![vec![];sh.ng];for &(i,l,p) in &sh.gl{r[i as usize].push((l,p))}let(mut sg,mut en):(Vec<(u16,u16,u16)>,_)=(vec![],vec![vec![];sh.m]);
 for i in 0..sh.ng{if i%256>0&&r[i].len()==r[i-1].len()&&r[i].iter().zip(&r[i-1]).all(|(a,b)|a.0==b.0&&a.1==b.1+1){sg.last_mut().unwrap().2+=1}else{let lo=(i%256)as u16;for e in &r[i]{en[e.0 as usize].push((sg.len()as u16,255+sh.p as u16-1-e.1+lo))}sg.push(((i/256)as u16,lo,lo+1))}}
 Al{sg,en,e:cs(&[sh.t*ml,32*tp.pr.len(),(o[11]-o[4]).div_ceil(4)*4,sh.m,sh.m+128,sh.mq,sh.rn,2]).try_into().unwrap(),tp,o,ml,vh:(0..2*sh.l.nvw).map(|j|2*sh.l.vhost(j/2)+j%2).collect()}}
 /// D1 words of one leaf (before positions)
 pub fn d1(&self,sh:&Sh,u:&Up,rec:&[u8],tb:&Tab)->Vec<F>{let m=&u.m;let b=m.w[32*sh.l.sel+16];let mut d=Vec::with_capacity(self.o[13]);for s in[&m.w,&m.q,&m.g[0],&m.g[1],&tb.lam,&tb.lq,&tb.c[0],&tb.c[1],&tb.a,&tb.b]{d.extend_from_slice(s)}
  d.extend(tb.lam[..sh.m].iter().map(|&l|mul(l,b)));let mut r=rec.to_vec();r.extend(u.rt);r.extend(u.nu.to_le_bytes());r.resize(RW*16,0);d.extend(r.chunks(16).map(|c|F::from_le_bytes(c.try_into().unwrap())));d}
 pub fn pack(&self,sh:&Sh,d:&[Vec<F>],v:&[&[u16]])->(Vec<F>,Vec<F>){let n=self.o[13];let nb=sh.nv*sh.d*16;let(mut aa,mut bb)=(vec![0;n*d.len()],vec![0;nb*d.len()/128]);for g in 0..d.len()/128{let(a,b,d,v)=(&mut aa[g*n*128..],&mut bb[g*nb..],&d[128*g..],&v[128*g..]);for v0 in(0..n).step_by(32){for i in 0..128{for v in v0..n.min(v0+32){a[v*128+i]=d[i][v]}}}
  let mut t=[[0u8;128];8];for h in 0..sh.nv/4*sh.d{let q=h/sh.d*4*sh.d+h%sh.d;for i in 0..128{for l in 0..4{let s=v[i][q+l*sh.d];t[2*l][i]=s as u8;t[2*l+1][i]=(s>>8)as u8}}
   for j in 0..8{unsafe{let(mut x,mut y)=(_mm512_loadu_si512(t[j].as_ptr() as *const _),_mm512_loadu_si512(t[j].as_ptr().add(64) as *const _));for u in(0..8).rev(){b[h*64+8*j+u]=_mm512_movepi8_mask(x)as F|(_mm512_movepi8_mask(y)as F)<<64;x=_mm512_add_epi8(x,x);y=_mm512_add_epi8(y,y)}}}}}(aa,bb)}
 /// table constraint e: D1[x]*(sum L1)=(sum L2); terms (index,coef), index MAX = constant
 fn tc(&self,sh:&Sh,e:usize)->(usize,[(usize,F);3],[(usize,F);3]){let(o,f,c,z)=(&self.o,self.o[11]+4,usize::MAX,(usize::MAX,0));let v=o[4]+e;let s=(4..11).rev().find(|&s|o[s]<=v).unwrap();let i=v-o[s];let a=emb(i as u16);
  match s{4=>(v,[(f,1),(c,a),z],[(f+6,sh.cl_[i]),z,z]),5=>(v,[(f,1),(c,emb((sh.m+i)as u16)),z],[(f+7,sh.cq[i]),z,z]),6|7=>(v,[(f+8,1),(f+4,a),(c,emb(km(i as u16,i as u16)))],if s==6{[(f+3,1),(f+4,1),(c,a)]}else{[(f+4,1),z,z]}),
   8|9=>(v,[(f+s-7,1),(c,a),z],[(c,1),z,z]),_=>(o[4]+i,[(32*sh.l.sel+16,1),z,z],[(v,1),z,z])}}
 fn back(&self,sh:&Sh,adj:&mut[[F;32]],w:&mut[F])->(F,Vec<F>){let l=&sh.l;let(b,k)=self.tp.back(adj,l.nt);for i in 0..16*sh.k0{w[i]^=b[i]}(k,btab(&b[32*l.nw..32*l.pv]))}
 /// weights on lam from the public wires of one class
 fn pw(sh:&Sh,t:&[F])->Vec<F>{sh.pubw.chunks(sh.l.pv-sh.l.nw).map(|r|b8(r).iter().enumerate().fold(0,|s,(j,&y)|s^t[256*j+y as usize])).collect()}
 pub fn ls(&self)->usize{(self.o[11]-self.o[4]).next_power_of_two().trailing_zeros()as usize}
 pub fn ncoins(&self,sh:&Sh)->usize{sh.t+1+6+self.ls()+5+sh.nv/4+4}
 /// weights from coins; lw = D1 weights of the linear part
 pub fn coins(&self,cs:&[Sh],pos:&[usize],c:&[F],full:bool)->Co{let sh=&cs[0];let(o,e,be)=(&self.o,&self.e,&kt().be);let se=ses(sh,pos,&c[1..1+sh.t],c[0]);let c=&c[1+sh.t..];let r=c[..6].to_vec();let nt=o[11]-o[4];let ls=6+self.ls();let sg=eqt(&c[6..ls]);let mut sv=eqt(&c[ls..ls+5]);sv.extend(&c[ls+5..]);
  let wb:Vec<F>=(0..sh.k0).flat_map(|p|{let w=mul(r[1],se.wt[p]);(0..16).map(move|u|mul(w,be[u]))}).collect();let mut om=Vec::with_capacity(e[3]);for j in 0..sh.t{om.resize((j+1)*self.ml,mul(r[2],se.z[j]))}for p in &self.tp.pr{om.extend(&wb[32*p.0..32*p.0+32])}om.extend(&sg[..nt]);om.resize(e[3],0);
  let mut c=Co{se,r,om,sv,wb,lw:vec![],lk:0,lp:vec![]};if full{let t;(c.lw,c.lk,t)=self.linw(sh,&c,1,&mut vec![[0;32];self.tp.op.len()]);c.lp=cs.iter().map(|s|Al::pw(s,&t)).collect()}c}
 fn linw(&self,sh:&Sh,c:&Co,kl:F,adj:&mut[[F;32]])->(Vec<F>,F,Vec<F>){let(o,se)=(&self.o,&c.se);let r:Vec<F>=c.r.iter().map(|&x|mul(x,kl)).collect();
  let mut lw:Vec<F>=Vec::with_capacity(o[13]);lw.extend(se.w1.iter().map(|&w|mul(w,r[0])));lw.extend(se.wt[sh.k0..sh.k].iter().map(|&w|mul(w,r[1])));lw.extend(se.wt.iter().map(|&w|mul(w,r[2])));for p in 0..sh.d{lw.push(mul(lw[o[2]+p],c.r[3]))}lw.resize(o[11],0);lw.extend(c.sv[..RW].iter().map(|&x|mul(x,kl)));
  lw[o[2]+sh.p-1]^=r[4];lw[o[11]+9]^=r[4];lw[o[3]+sh.p-1]^=r[5];for &(h,n) in &self.tp.li{for i in 0..32{adj[n as usize][i]^=mul(kl,c.wb[32*h+i])}}let(mut lk,t)=self.back(sh,adj,&mut lw);
  for q in 0..o[11]-o[4]{let g=mul(kl,c.om[self.e[2]+q]);for(i,z)in self.tc(sh,q).2{if z!=0{if i==usize::MAX{lk^=mul(z,g)}else{lw[i]^=mul(z,g)}}}}(lw,lk,t)}
 /// x_j^(e-255)
 pub fn xp(&self,sh:&Sh,pos:&[usize])->Xp{let k=kt();Xp(pos.iter().enumerate().map(|(j,e)|{let g=k.lg[k.om[1+j*sh.ns+e]as usize]as usize;(0..sh.p+512).map(|i|emb(k.ex[g*(i+65535-255)%65535])).collect()}).collect())}
 pub fn nseg(&self)->(usize,usize){(self.sg.len(),self.en.iter().map(|v|v.len()).sum())}
 /// coin-independent work for one leaf (after positions)
 pub fn pre(&self,sh:&Sh,sm:&Xp,m:&Msg,tb:&Tab,d:&[F],op:&Open)->Pre{let e=&self.e;let cols:Vec<_>=op.y.iter().map(|y|sh.decode(y,&sh.key)).collect();let mut u=vec![0;self.sg.len()];let mut pf=[0;257];let g2=tb.g2(sh);let(mut x,mut y)=(Vec::with_capacity(e[8]+1),Vec::with_capacity(e[8]+1));
  for j in 0..sh.t{x.extend(cols[j][sh.mq..sh.mq+sh.m].iter().map(|&v|emb(v)));let xp=&sm.0[j];for i in 0..256{pf[i+1]=pf[i]^mul(tb.b[i],xp[255-i])}for(u,s)in u.iter_mut().zip(&self.sg){*u=mul(tb.a[s.0 as usize],pf[s.1 as usize]^pf[s.2 as usize])}y.extend(self.en.iter().map(|v|{let mut a=Acc::new();for e in v{a.add(u[e.0 as usize],xp[e.1 as usize])}a.red()}));for &(l,p,z) in &g2{y[j*self.ml+l]^=mul(z,xp[255+sh.p-1-p])}x.resize((j+1)*self.ml,0);y.resize((j+1)*self.ml,0)}
  circ(&mut Ab{w:&wires(sh,tb,m,false),a:&mut x,b:&mut y},&sh.l);for q in 0..self.o[11]-self.o[4]{let t=self.tc(sh,q);x.push(d[t.0]);y.push(t.1.iter().fold(0,|s,&(i,z)|s^if i==usize::MAX{z}else{mul(z,d[i])}))}x.resize(e[3],0);y.resize(e[3],0);Pre{x,y,cols}}
 /// coin-dependent regions; returns H2 of the V rows
 fn tail(&self,sh:&Sh,c:&Co,p:&mut Pre,d:&[F],v:&[u16])->Vec<F>{let(o,r,be)=(&self.o,&c.r,&kt().be);p.x.truncate(self.e[3]);p.y.truncate(self.e[3]);let wv:Vec<F>=self.vh.iter().map(|&h|c.se.wt[h]).collect();
  for l in 0..sh.m{let mut s=Acc::new();let mut q=sh.vpos(l,0);for w in &wv{s.add(*w,emb(v[q]));q+=1;if q%sh.d==sh.d-1{q+=3*sh.d+1}}p.x.push(mul(s.red(),r[1]))}p.y.extend(&d[o[10]..o[11]]);
  let mut h=vec![[Acc::new();2];sh.rows];for(j,cl)in p.cols.iter().enumerate(){let(z,zx)=(c.se.z[j],mul(c.se.z[j],c.se.xp[j]));for(i,&s)in cl.iter().enumerate(){let e=emb(s);h[i][0].add(z,if i>=sh.mq&&i<sh.rn{ap2(&c.se.eta,s)}else{e});h[i][1].add(zx,e)}}
  for i in 0..sh.m+128{p.x.push(mul(r[0],h[sh.mq+i][0].red()));p.y.push(if i<sh.m{d[o[4]+i]}else{mul(d[o[4]+sh.m+(i-sh.m)/16],be[(i-sh.m)%16])})}for i in 0..sh.mq{p.x.push(mul(r[1],h[i][0].red()));p.y.push(d[o[5]+i])}
  for i in 0..sh.rn{p.x.push(mul(r[2],h[i][1].red()));p.y.push(d[o[6]+i]^mul(r[3],d[o[7]+i]))}let(a,b)=(d[o[7]-1],d[o[8]-1]);for q in 0..2{p.x.push(mul(r[2],(0..8).fold(0,|s,a|s^mul(1<<a,h[sh.rn+8*q+a][0].red()))))}p.y.push(a^mul(r[3],b));p.y.push(mul(kt().delta,b)^mul(r[3],a^b));h[sh.rn+16..].iter().map(|a|a[0].red()).collect()}
 /// aggregator's private check of C0..C4
 pub fn precheck(&self,sh:&Sh,c:&Co,p:&mut Pre,d:&[F],v:&[u16],lab:u8)->bool{let hv=self.tail(sh,c,p,d,v);let n=self.e[3];let mut s=Acc::new();for i in 0..self.e[2]{s.add(mul(c.om[i],p.x[i]),p.y[i])}for i in self.e[2]..n{s.add(mul(c.om[i],p.x[i]),p.y[i])}
  let ok=(0..sh.nv).all(|i|{let mut s=Acc::new();for q in 0..sh.d{s.add(c.se.wt[q],emb(v[i*sh.d+q]))}s.red()==hv[i]});ok&&s.red()^dot(&p.x[n..],&p.y[n..])^dot(&c.lw,d)^dot(&c.lp[lab as usize],&d[self.o[4]..])^c.lk==dot(&c.sv[..RW],&d[self.o[11]..])}
 fn gstar(&self,cs:&[Sh],lab:&[u8],c:&Co,z:&[F])->Vec<Vec<F>>{let sh=&cs[0];let k=kt();let lb=self.ml.trailing_zeros()as usize;let(lo,hi)=(eqt(&z[..lb]),eqt(&z[lb..]));let xw:Vec<F>=(0..sh.p).map(|p|{let mut s=Acc::new();for j in 0..sh.t{s.add(hi[j],emb(k.ex[k.lg[c.se.xs[j]as usize]as usize*(sh.p-1-p)%65535]))}s.red()}).collect();
  cs.iter().enumerate().map(|(i,sh)|{if !lab.contains(&(i as u8)){return vec![]}let mut g=vec![0;sh.ng.div_ceil(256)*256];for &(r,l,p) in &sh.gl{g[r as usize]^=mul(lo[l as usize],xw[p as usize])}for &(r,l,p,c) in &sh.gl2{g[r as usize]^=mul(c,mul(lo[l as usize],xw[p as usize]))}g}).collect()}
 fn ext(&self,cs:&[Sh],lab:&[u8],cl:&Calls,c:&Co,z:&[F],zi:&[F],g:&[Vec<F>],z2:&[F],zi2:&[F],ka:&[F],val:&[F])->Ext{let sh=&cs[0];let(o,e,r,be)=(&self.o,&self.e,&c.r,&kt().be);let q=eqt(z);let al:[F;128]=eqt(&zi[..7]).try_into().unwrap();let gs=eqt(&zi[7..]);let(kx,ky,kl)=(ka[0],ka[1],ka[2]);
  let mut adj=vec![[0;32];self.tp.op.len()];for(n,p)in self.tp.pr.iter().enumerate(){for i in 0..32{let j=e[1]+32*n+i;adj[p.1 as usize][i]^=mul(q[j],c.om[j]);adj[p.2 as usize][i]^=mul(q[j],ky)}}let(mut w,mut k,pt)=self.linw(sh,c,kl,&mut adj);
  for n in 0..o[11]-o[4]{let t=self.tc(sh,n);let j=e[2]+n;w[t.0]^=mul(mul(q[j],kx),c.om[j]);let y=mul(q[j],ky);for(i,z)in t.1{if i==usize::MAX{k^=mul(y,z)}else{w[i]^=mul(y,z)}}}
  let y=|j:usize|mul(q[j],ky);for i in 0..sh.m{w[o[10]+i]^=y(e[3]+i);w[o[4]+i]^=y(e[4]+i)}for i in 0..128{w[o[4]+sh.m+i/16]^=mul(y(e[4]+sh.m+i),be[i%16])}for i in 0..sh.mq{w[o[5]+i]^=y(e[5]+i)}
  for i in 0..=sh.rn{let t=y(e[6]+i);w[o[6]+i]^=t;w[o[7]+i]^=mul(t,r[3])}let t=y(e[7]+1);w[o[7]-1]^=mul(t,r[3]);w[o[8]-1]^=mul(t,r[3]^kt().delta);
  let q2=eqt(z2);let na=o[9]-o[8];let mut w2:Vec<F>=q2[..na].iter().map(|&x|mul(x,ka[3])).collect();let cw=|c:usize|[Al::pw(&cs[c],&pt),(0..256).map(|lo|{let mut s=Acc::new();for h in 0..na{s.add(q2[h],g[c][256*h+lo])}mul(s.red(),ka[4])}).collect()];
  // class of slot 0 on all slots; other classes as differences on their slots, one term per class and group
  let c0=cw(lab[0]as usize);for i in 0..sh.m{w[o[4]+i]^=c0[0][i]}w2.extend(&c0[1]);let mut t1:Vec<([F;128],_,_,_)>=vec![(al,gs.clone(),0,w),(eqt(&zi2[..7]).try_into().unwrap(),eqt(&zi2[7..]),o[8],w2)];
  for c in 0..cs.len(){if c==lab[0]as usize||g[c].is_empty(){continue}let d=cw(c);for(j,lb)in lab.chunks(128).enumerate().take(gs.len()){if lb.contains(&(c as u8)){for s in 0..2{let mut h=vec![0;gs.len()];h[j]=t1[s].1[j];t1.push((std::array::from_fn(|i|if lb[i]as usize==c{t1[s].0[i]}else{0}),h,o[4+5*s],d[s].iter().zip(&c0[s]).map(|(a,b)|a^b).collect()))}}}}
  let nb=cl.col[0].len();let mut tabs=vec![vec![0;1088];3*nb+3];let lb=self.ml.trailing_zeros()as usize;let(lo,hi)=(eqt(&z[..lb]),eqt(&z[lb..]));let et:Vec<F>=(0..16).map(|u|ap2(&c.se.eta,1<<u)).collect();let x=|j:usize,s:usize|mul(mul(q[j],kx),r[s]);let sv=&c.sv[32..];
  for i in 0..sh.rows{let(b0,b1)=sh.bpos(i);let(b0,b1)=if sh.mode==2{(b0-sh.sl,b1-sh.sl)}else{(b0,b1)};let ur=i>=sh.mq&&i<sh.rn;let f=[if i<sh.mq{x(e[5]+i,1)}else if ur{x(e[4]+i-sh.mq,0)}else if i<sh.rn+16{mul(x(e[7]+(i-sh.rn)/8,2),1<<((i-sh.rn)%8))}else{let j=i-sh.rn-16;mul(kl,mul(sv[j%4],sv[4+j/4]))},if i<sh.rn{x(e[6]+i,2)}else{0},if ur&&i<sh.mq+sh.m{mul(lo[i-sh.mq],kx)}else{0}];
   for s in 0..3{for u in 0..16{let b=if u<8{8*b0+u}else{8*b1+u-8};tabs[s*nb+b/1088][b%1088]=mul(f[s],if s==0&&ur{et[u]}else{be[u]})}}}
  for b in 0..8*RL{tabs[3*nb+b/1088][b%1088]=mul(mul(kl,c.sv[b/128]),1<<(b%128))}for b in 0..8*(DG+8){tabs[3*nb+2][b]=mul(mul(kl,c.sv[13+b/128]),1<<(b%128))}
  let mut parts=vec![(cl.rec[0],1,3*nb),(cl.rec[1],1,3*nb+1),(cl.d1,1,3*nb+2)];for j in 0..sh.t{let s=[c.se.z[j],mul(c.se.z[j],c.se.xp[j]),mul(hi[j],c.om[j*self.ml])];for b in 0..nb{for i in 0..3{parts.push((cl.col[j][b],s[i],i*nb+b))}}}
  let h1:Vec<F>=(0..sh.nv/4*sh.d).map(|h|mul(mul(kl,sv[4+h/sh.d]),c.se.wt[h%sh.d])).collect();let mut h2=vec![0;h1.len()];assert!(sh.m%4==0);for l in(0..sh.m).step_by(4){let j=e[3]+l;let t=mul(mul(q[j]^q[j+1]^q[j+2]^q[j+3],kx),r[1]);for(j,&h)in self.vh.iter().enumerate(){let p=sh.vpos(l,j);h2[p/(4*sh.d)*sh.d+p%sh.d]=mul(t,c.se.wt[h])}}let e2=eqt(&z[..2]);
  Ext{value:dot(ka,val)^k,t1,t2:vec![Term2{alpha:al,gs:gs.clone(),tabs,parts}],t3:vec![(al,gs.clone(),h1,std::array::from_fn(|z|mul(sv[z/16],be[z%16]))),(al,gs,h2,std::array::from_fn(|z|mul(e2[z/16],be[z%16])))]}}
 pub fn prove(&self,cs:&[Sh],lab:&[u8],cl:&Calls,tr:&mut Tr,pos:&[usize],live:&[bool],mut ps:Vec<Pre>,d:&[Vec<F>],v:&[&[u16]])->Ext{let sh=&cs[0];let c=self.coins(cs,pos,&tr.chs(self.ncoins(sh)),live.contains(&false));let n=live.len();let mut ta=eqt(&tr.chs(n.trailing_zeros()as usize));for i in 0..n{if !live[i]{ta[i]=0}}
  let mut li=vec![];for(i,p)in ps.iter_mut().enumerate(){let hv=self.tail(sh,&c,p,&d[i],v[i]);for(x,w)in p.x.iter_mut().zip(&c.om){*x=mul(*x,*w)}
   li.push(if live[i]{dot(&p.x,&p.y)}else{let sv=&c.sv[32..];let o=self.o[11];(0..sh.nv).fold(dot(&c.lw,&d[i])^dot(&c.lp[lab[i]as usize],&d[i][self.o[4]..])^c.lk^dot(&c.sv[..RW],&d[live.iter().position(|&x|x).unwrap()][o..]),|s,j|s^mul(mul(sv[j%4],sv[4+j/4]),(0..sh.d).fold(hv[j],|a,q|a^mul(c.se.wt[q],emb(v[i][j*sh.d+q])))))})}
  tr.putf(&[dot(&ta,&li)]);let(mut x,mut y):(Vec<_>,Vec<_>)=ps.into_iter().map(|p|(p.x,p.y)).unzip();let(z,zi,v1)=scp(tr,ta,&mut x,&mut y,li);
  let g=self.gstar(cs,lab,&c,&z);let o=&self.o;let al=eqt(&zi);let mut x:Vec<_>=d.iter().map(|d|d[o[8]..o[9]].to_vec()).collect();let mut y:Vec<Vec<F>>=d.iter().zip(lab).map(|(d,&c)|g[c as usize].chunks(256).map(|r|dot(r,&d[o[9]..o[10]])).collect()).collect();
  let ym=(0..al.len()).fold(0,|s,i|s^mul(al[i],dot(&x[i],&y[i])));tr.putf(&[ym]);let(z2,zi2,v2)=scp(tr,al,&mut x,&mut y,vec![0;n]);let mut ka=tr.chs(5);ka[0]=1;self.ext(cs,lab,cl,&c,&z,&zi,&g,&z2,&zi2,&ka,&[v1[0],v1[1]^ym,v1[2],v2[0],v2[1]])}
 pub fn verify(&self,cs:&[Sh],lab:&[u8],cl:&Calls,tr:&mut Tr,pos:&[usize],live:&[bool])->Ext{assert!(live.len().is_power_of_two());let sh=&cs[0];let c=self.coins(cs,pos,&tr.chs(self.ncoins(sh)),false);let n=live.len();let mut ta=eqt(&tr.chs(n.trailing_zeros()as usize));for i in 0..n{if !live[i]{ta[i]=0}}
  let l=tr.getf(1)[0];let(z,zi,v1)=scv(tr,&ta,self.e[8],l,l);let g=self.gstar(cs,lab,&c,&z);let ym=tr.getf(1)[0];let(z2,zi2,v2)=scv(tr,&eqt(&zi),self.o[9]-self.o[8],ym,0);if v2[2]!=0{tr.ok=false}let mut ka=tr.chs(5);ka[0]=1;self.ext(cs,lab,cl,&c,&z,&zi,&g,&z2,&zi2,&ka,&[v1[0],v1[1]^ym,v1[2],v2[0],v2[1]])}}
#[inline] fn rp(x:&[F],y:&[F])->[F;2]{let(mut a,mut b)=(Acc::new(),Acc::new());for(x,y)in x.chunks_exact(2).zip(y.chunks_exact(2)){a.add(x[0],y[0]);b.add(x[0]^x[1],y[0]^y[1])}[a.red(),b.red()]}
#[inline] fn fold(x:&mut Vec<F>,r:F){let n=x.len()/2;for i in 0..n{x[i]=x[2*i]^mul(r,x[2*i]^x[2*i+1])}x.truncate(n);if n>1&&n%2==1{x.push(0)}}
/// sum_i a_i <x_i,y_i> (inner rounds), then sum_i a_i (x_i y_i + k l_i) (outer rounds)
fn scp(tr:&mut Tr,mut a:Vec<F>,x:&mut[Vec<F>],y:&mut[Vec<F>],mut l:Vec<F>)->(Vec<F>,Vec<F>,[F;3]){let mut z:Vec<F>=vec![];for i in 0..a.len(){if x[i].len()%2==1{x[i].push(0);y[i].push(0)}}
 loop{let mut s=[0;2];for i in 0..a.len(){if let Some(&r)=z.last(){fold(&mut x[i],r);fold(&mut y[i],r)}let t=rp(&x[i],&y[i]);s[0]^=mul(a[i],t[0]);s[1]^=mul(a[i],t[1])}if x[0].len()==1{break}tr.putf(&s);z.push(tr.ch())}
 let k=tr.ch();let(mut x,mut y):(Vec<F>,Vec<F>)=(x.iter().map(|v|v[0]).collect(),y.iter().map(|v|v[0]).collect());let mut zi=vec![];
 while a.len()>1{let mut s=[0;3];for i in(0..a.len()).step_by(2){let d=|v:&[F]|v[i]^v[i+1];let p2=mul(d(&x),d(&y));let p1=mul(x[i],d(&y))^mul(d(&x),y[i])^mul(k,d(&l));s[0]^=mul(a[i],mul(x[i],y[i])^mul(k,l[i]));s[1]^=mul(a[i],p2)^mul(d(&a),p1);s[2]^=mul(d(&a),p2)}
  tr.putf(&s);let r=tr.ch();zi.push(r);for v in[&mut a,&mut x,&mut y,&mut l]{fold(v,r)}}let v=[x[0],y[0],l[0]];tr.putf(&v);(z,zi,v)}
fn scv(tr:&mut Tr,a:&[F],n:usize,mut c:F,l:F)->(Vec<F>,Vec<F>,Vec<F>){let mut z=vec![];for _ in 0..n.next_power_of_two().trailing_zeros(){let s=tr.getf(2);let r=tr.ch();c=s[0]^mul(r,c^s[1]^mul(r,s[1]));z.push(r)}let k=tr.ch();c^=mul(k,l);let mut zi=vec![];
 for _ in 0..a.len().trailing_zeros(){let s=tr.getf(3);let r=tr.ch();c=s[0]^mul(r,c^s[1]^s[2]^mul(r,s[1]^mul(r,s[2])));zi.push(r)}let v=tr.getf(3);if c!=mul(dot(a,&eqt(&zi)),mul(v[0],v[1])^mul(k,v[2])){tr.ok=false}(z,zi,v)}
