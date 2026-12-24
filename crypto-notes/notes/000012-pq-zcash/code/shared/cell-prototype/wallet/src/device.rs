//! Device: a pure function of (seed, request). Hints are host data read only by mutants.
use crate::branch::*; use crate::envelope::*; use crate::enrol::*; use crate::ledger::*; use crate::prim::*;
pub fn sk(seed: &D, z: &Zd) -> D { h("spend", &[seed, &z.path()]) } pub fn hedge(seed: &D, z: &Zd) -> D { h("hedge", &[opt("kc.hk", seed), &h("acc", &[&z.ser()])]) }
/// key digest
pub fn akey(seed: &D, z: &Zd) -> D { keygen(&sk(seed, z)) }
pub fn member(seed: &D, z: &Zd) -> Mem { let l: Vec<u8> = if z.shared { roster(z) } else { vec![] }; Mem { ak: akey(seed, z), uw: h("uw", &[seed, &z.path()]), c: h("c", &[seed, &z.path(), &l]) } }
pub fn single(seed: &D, net: u8, idx: u32) -> Zd { let mut z = Zd { net, shared: false, idx, t: 1, mem: vec![] }; z.mem = vec![member(seed, &z)]; z }
pub fn shared(seeds: &[D], t: u8, idx: u32) -> Zd { let mut z = Zd { net: NET, shared: true, idx, t, mem: vec![] }; let mut s: Vec<(Mem, D)> = seeds.iter().map(|s| (member(s, &z), *s)).collect(); s.sort_by_key(|x| x.0.ak);
  z.mem = s.iter().map(|x| x.0.clone()).collect(); z.mem = s.iter().map(|x| member(&x.1, &z)).collect(); z }
pub fn xsk(seed: &D, i: u32) -> D { xskn(seed, NET, i) } pub fn xskn(seed: &D, net: u8, i: u32) -> D { h("xkey", &[seed, opt("key.x.coin", &[net]), &le(i as u64)]) }
#[derive(Clone, Debug)] pub struct InC { pub r: usize, pub op: Op, pub skip: bool, pub other: Option<(D, D)> }
#[derive(Clone, Debug)] pub enum OutC { Own(usize, u64), Pay { r: usize, a: Addr, v: u64, text: Vec<u8>, fs: D }, Skip }
#[derive(Clone, Debug, Default)] pub struct Hint { pub sh: Option<D>, pub sc: Option<Sc>, pub mu: Option<D>, pub xo: Option<Vec<XOut>>, pub xuse: bool, pub v: Option<u64> }
#[derive(Clone, Debug)] pub struct Req { pub refs: Vec<Zd>, pub e: Eff, pub sc: Sc, pub ins: Vec<InC>, pub outs: Vec<OutC>, pub xp: Vec<Option<u32>>, pub hint: Hint }
#[derive(Clone, Debug)] pub struct Named { pub fp: D, pub adr: Vec<u8>, pub v: u64, pub text: Vec<u8>, pub norec: bool, pub r: D }
#[derive(Clone, Debug)] pub struct Screen { pub ban: Vec<D>, pub per: Option<Vec<(D, i128, i128)>>, pub inn: i128, pub xin: i128, pub kept: i128, pub nkept: usize, pub named: Vec<Named>, pub xo: Vec<XOut>, pub cap: u64, pub rest: i128, pub d: u32, pub id: D }
pub struct Rel { pub msg: D, pub sc: Sc, pub sh: D, pub sigs: Vec<(D, Sig)>, pub xs: Vec<(usize, Sig)> }
pub fn approve(seed: &D, q: &Req, press: &mut dyn FnMut(&Screen) -> bool) -> Result<Rel, E> {
  if q.refs.is_empty() { return Err("refs"); } need("dev.refs", q.refs.len() == 1 || q.refs.len() <= 4 && q.refs.iter().all(|z| !z.shared))?; need("dev.in.allrefs", (0..q.refs.len()).all(|r| (q.sc.lo..=q.sc.hi).any(|a| q.ins.get(a as usize).map_or(false, |i| i.r == r))))?;
  let mut ac = vec![]; for z in &q.refs { need("dev.read.net", z.net == q.refs[0].net)?;
    ac.push(refck(seed, z)?.0); }
  need("dev.refs.distinct", (0..ac.len()).all(|i| (0..i).all(|j| ac[i].acc != ac[j].acc)))?;
  let (e, mut sc) = (&q.e, q.sc); if let Some(x) = q.hint.sc { if !on("dev.sign.range") { sc.lo = x.lo; sc.hi = x.hi; } if !on("dev.show.D") { sc.d = x.d; } if !on("dev.show.cap") { sc.cap = x.cap; } }
  need("dev.read.branch", listed(e.br))?; need("dev.read.range", sc.lo <= sc.hi && (sc.hi as usize) < 2 * e.m())?; need("dev.read.m", e.m() <= 2048)?; need("dev.read.cells", sc.lo % 2 == 0 && sc.hi % 2 == 1)?; need("dev.read.cap0", sc.cap == 0 || sc.lo == 0)?; need("dev.read.width", sc.cap < V51)?;
  let sh = if on("dev.read.sh") { e.sh() } else { q.hint.sh.unwrap_or(e.sh()) }; let sh = if q.refs[0].net != NET && on("dev.read.tags") { h("net", &[&sh]) } else { sh };
  let mut per: Vec<(D, i128, i128)> = ac.iter().map(|a| (a.acc, 0, 0)).collect(); let mut named = vec![]; let mut nkept = 0;
  for a in sc.lo as usize..(sc.hi as usize + 1).min(2 * e.m()) { let (c, j) = (&e.cells[a / 2], a % 2); let (i, o) = (q.ins.get(a).ok_or("fmt")?, q.outs.get(a).ok_or("fmt")?); let z = ac.get(i.r).ok_or("fmt")?;
    if on("dev.in.every") || !i.skip { let other = if on("dev.in.ref") { None } else { i.other }; let (nk, ow) = other.unwrap_or((z.pak.nk, z.ow)); let p = &i.op;
      need("dev.in.nf", p.nf(&nk, &ow) == c.nf[j])?; need("dev.in.rng", p.v < V51 && p.w[1] < V51 && p.w[0] < 2 && if p.w[0] == 0 { p.w[1] <= p.v } else { p.v == 0 })?;
      need("dev.in.dummy", p.val() > 0 || other.is_some() || *p == dummy(z, &c.n, j))?;
      if other.is_none() { per[i.r].1 += if p.w[0] == 1 { if on("dev.in.mintval") { p.w[1] as i128 } else { 0 } } else { p.v as i128 - if on("dev.in.amt") { p.w[1] as i128 } else { 0 } }; } }
    let ad = label(&c.nf[j], &c.n, j); if a == 0 { need("dev.out.out0own", matches!(o, OutC::Own(..)))?; }
    match o { OutC::Skip => need("dev.out.noskip", false)?,
      OutC::Own(r, v) => { need("dev.out.own.ref", *r == i.r)?; let (k, _, pk) = own_k(ac.get(*r).ok_or("fmt")?, &ad); let (_, cm, hdr) = note(&k, &pk, *v, &c.nf[j]); need("dev.out.v51", *v < V51)?; need("dev.out.own.cm", cm == c.cm[j])?; need("dev.out.own.hdr", (hdr ^ c.hdr[j]) >> if on("dev.out.own.hdr.low") { 0 } else { 14 } == 0)?;
        let mut x = *v as i128; if a == 0 { need("dev.out.out0cap", *v >= sc.cap)?; if on("dev.out.minuscap") { x -= sc.cap as i128; } } if x >= floor(if on("dev.tab.floor") { dev_row(e.br) } else { BR }) as i128 || !on("dev.out.floor") { per[*r].2 += x; nkept += on("dev.show.nkept") as usize; } }
      OutC::Pay { r, a: ad0, v, text, fs } => { need("dev.out.pay.ref", *r == i.r)?; let z = ac.get(*r).ok_or("fmt")?; let p = ad0.clone(); need("dev.out.pay.au", p.au_ok())?; need("dev.out.pay.net", p.net == q.refs[0].net)?; need("dev.out.pay.dkid", p.dkid == dk_of(dev_row(e.br)) || !on("dev.tab.dk") && p.dkid > 0)?; set_dk(p.dkid);
        need("dev.out.pay.j1", j == 1)?; need("dev.out.v51", *v < V51)?; need("dev.out.pay.textlen", text.len() < 512)?; let mu = seed_of(z, &ad, &p, fs, q); let x = pay_mu(&z.ovk, &p, *v, text, fs, &ad, &c.nf[j], mu);
        need("dev.out.pay.c", x.c == c.c)?; need("dev.out.pay.cm", x.cm == c.cm[j])?; need("dev.out.pay.hdr", (x.hdr ^ c.hdr[j]) >> if on("dev.out.pay.hdr.low") { 0 } else { 14 } == 0)?; need("dev.out.pay.out", x.out == c.out)?; need("dev.out.pay.mem", x.mem == c.mem || !on("dev.out.pay.mem.tail") && x.mem[..20] == c.mem[..20])?;
        named.push(Named { fp: if on("dev.show.fp") { p.fp() } else { p.fp }, adr: [&p.pk[..], &p.fp()[..16]].concat(), v: if on("dev.show.value") { *v } else { q.hint.v.unwrap_or(*v) }, text: text.clone(), norec: *fs != Z && on("dev.show.norec"), r: z.acc }); } } }
  let (mut xin, mut xo, mut xk) = (0i128, vec![], vec![]);
  if if on("dev.pub.lo0") { sc.lo == 0 } else { q.hint.xuse } { xo = if !on("dev.pub.xnamed") { vec![] } else if on("dev.pub.xout") { e.xo.clone() } else { q.hint.xo.clone().unwrap_or(e.xo.clone()) };
    need("dev.pub.xsingle", e.xi.is_empty() || !q.refs[0].shared)?;
    for (i, x) in e.xi.iter().enumerate() { match q.xp.get(i).cloned().flatten() { Some(p) => { need("dev.pub.xpath", xkeygen(&xskn(seed, q.refs[0].net, p)) == x.kh)?; let r0 = q.ins[sc.lo as usize].r; need("dev.pub.xidx", p >> 8 == q.refs[r0].idx)?; if on("dev.pub.xcount") { xin += x.amt as i128; per[r0].1 += x.amt as i128; } xk.push((i, p)); } None => need("dev.pub.xall", false)? } } }
  need("dev.out.keptle", per.len() == 1 || per.iter().all(|p| p.2 <= p.1))?;
  let (inn, kept) = (per.iter().map(|p| p.1).sum::<i128>(), per.iter().map(|p| p.2).sum::<i128>()); let nm = named.iter().map(|n| n.v as i128).sum::<i128>() + xo.iter().map(|x| x.amt as i128).sum::<i128>();
  let msg = q.sc.msg(&sh); let mut ban: Vec<D> = ac.iter().map(|a| a.acc).collect(); if !on("dev.show.banners") { ban.truncate(1); }
  let s = Screen { ban, per: if on("dev.show.perref") { Some(per) } else { None }, inn: inn * on("dev.show.in") as i128, xin: xin * on("dev.show.xin") as i128, kept, nkept, named, xo, cap: sc.cap, rest: if on("dev.show.rest") { inn - kept - nm - sc.cap as i128 } else { 0 }, d: sc.d, id: msg };
  let p = press(&s); need("dev.sign.press", p)?;
  Ok(Rel { msg, sc: q.sc, sh, sigs: q.refs.iter().map(|z| (akey(seed, z), sign(&sk(seed, z), &msg))).collect(), xs: xk.iter().map(|(i, p)| (*i, sign(&xskn(seed, q.refs[0].net, *p), &xmsg(&sh, *i)))).collect() }) }
fn seed_of(z: &Acct, ad: &D, p: &Addr, fs: &D, q: &Req) -> D { match q.hint.mu { Some(m) if !on("dev.out.pay.mu") => m, _ => seed(&z.ovk, ad, &p.adr(), fs) } }
