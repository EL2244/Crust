//! Wallet: Scan with cache, Build, Prove, Joint. Pure functions of (keys, chain, request, advice, coins).
use crate::branch::*; use crate::device::*; use crate::envelope::*; use crate::ledger::*; use crate::prim::*; use std::collections::HashMap; use std::rc::Rc;
pub use crate::cache::{scan, Rec};
/// cache and advice (pending nf or outpoint, until height)
#[derive(Clone, Default, Debug)] pub struct Disk { pub recs: Vec<Rec>, pub pend: Vec<(D, u32)> }
/// a server may omit the last transaction or mint; the read is checked against cs
pub fn fetch(c: &Chain, t: usize, evil: bool) -> Rc<Blk> { let b = c.b[t].clone(); if evil && b.txs.len() + b.mints.len() > 0 { let mut x = (*b).clone(); if x.mints.pop().is_none() { x.txs.pop(); } if need("scan.cs", cs(&x.txs, &x.mints) == b.cs).is_ok() { return Rc::new(x); } } b }
pub fn scan_blk(a: &Acct, full: bool, c: &Chain, b: &Blk) -> Vec<Got> { let mut pos = if b.t == 0 { 0 } else { c.b[b.t as usize - 1].nleaf }; let mut o = vec![];
  for v in &b.txs { let phi = v.e.phi(c.b[v.h as usize].b); for (i, x) in v.e.cells.iter().enumerate() { o.extend(scan_cell(a, full, x, if i == 0 { phi } else { 0 }, pos, b.t).into_iter().flatten()); pos += 2; } }
  for (i, m) in b.mints.iter().enumerate() { o.extend(scan_mint(a, m, b.t, &b.prev, i, pos + i)); } o }
#[derive(Clone, Debug)] pub struct Pay { pub a: Addr, pub v: u64, pub text: Vec<u8>, pub norec: bool }
/// rest = value left to (or taken from) other parties; off, other = first cell and the co-payers' cells
#[derive(Clone, Debug, Default)] pub struct Rq { pub zs: Vec<A>, pub pays: Vec<Pay>, pub xi: Vec<XIn>, pub xp: Vec<u32>, pub xo: Vec<XOut>, pub rest: i64, pub off: usize, pub other: usize, pub sid: D, pub dext: u32, pub force: Vec<D>, pub capmin: bool, /** agreed nets of the parties before this one */ pub before: i64, pub ids: Vec<D>, /** earlier approvals of this request: real nf, X inputs, D */ pub prior: Vec<(Vec<D>, Vec<(XIn, u32)>, u32)> }
/// retry rule of the random worlds (retry.rs models the rule on a log): adds the unspent inputs of earlier approvals, pending or not, or else a note descended from them
pub fn retry(q: &mut Rq, c: &Chain, notes: &[Vec<Got>]) -> Result<(), E> { let hh = anchor(c); need("w.retry.mined", !c.b.iter().any(|b| b.txs.iter().any(|v| q.ids.contains(&v.e.id()))))?; for (nf, xi, d) in q.prior.clone() { let free = !pending(d, c) || killed(&prior_ins(&nf, &xi), c); if !on("w.retry") || free && !on("w.retry.keep") { continue; } let mut n = 0;
  for x in nf.iter().rev().filter(|x| notes.iter().flatten().any(|g| g.nf == **x && g.op.pos < c.b[hh as usize].nleaf)) { if n == 0 || on("w.retry.all") { n += 1; if !q.force.contains(x) { q.force.push(*x); } } }
  for (x, p) in xi.iter().filter(|x| c.utxo.contains_key(&x.0.op)) { n += 1; if !q.xi.contains(x) && on("w.retry.x") { q.xi.push(x.clone()); q.xp.push(*p); } } need("w.retry.share", n > 0 || free)?;
  if n == 0 && on("w.retry.desc") { let (i, mut k) = (prior_ins(&nf, &xi), vec![]); for v in c.b.iter().flat_map(|b| &b.txs) { let y = v.e.nfs(); if y.iter().chain(v.e.xi.iter().map(|x| &x.op)).any(|x| i.contains(x)) || !k.is_empty() && c.wits(v).iter().any(|w| w.a.iter().any(|a| k.contains(&a.op.rho))) { k.extend(y); } }
    if let Some(g) = notes.iter().flatten().filter(|g| k.contains(&g.op.rho) && g.op.pos < c.b[hh as usize].nleaf).min_by_key(|g| g.op.pos) { if !q.force.contains(&g.nf) { q.force.push(g.nf); } } } } Ok(()) }
pub fn prior_ins(nf: &[D], xi: &[(XIn, u32)]) -> Vec<D> { nf.iter().cloned().chain(xi.iter().map(|x| x.0.op)).collect() }
/// Prove: Build again if its block left C (p.rebuild off: only the refusals run again)
pub fn rerun(q: &Rq, e: &Eff, left: bool, c: &Chain) -> Result<(), E> { if !left || !on("p.rerun") { return Ok(()); } need("p.rebuild", false)?; let (id, n) = (e.id(), e.nfs()); need("p.rerun.mined", !c.b.iter().any(|b| b.txs.iter().any(|v| { let i = v.e.id(); i != id && q.ids.contains(&i) })))?;
  for (nf, xi, d) in &q.prior { let i = prior_ins(nf, xi); need("p.rerun.share", !pending(*d, c) || killed(&i, c) || i.iter().any(|x| n.contains(x) || e.xi.iter().any(|y| y.op == *x)))?; } Ok(()) }
pub fn pending(d: u32, c: &Chain) -> bool { !on("w.adv.expire") || d > if on("w.adv.anchor") { anchor(c) } else { c.tip() } }
/// the new anchor lies above a mined spend of one of these inputs
pub fn killed(ins: &[D], c: &Chain) -> bool { on("w.adv.spend") && c.b[..if on("w.adv.spend.anchor") { anchor(c) } else { c.next() } as usize].iter().any(|b| b.txs.iter().any(|v| v.e.cells.iter().any(|x| ins.contains(&x.nf[0]) || ins.contains(&x.nf[1])) || v.e.xi.iter().any(|x| ins.contains(&x.op)))) }
#[derive(Clone, Debug)] pub enum OutS { Own(A, u64, Vec<u8>), Pay(A, Addr, u64, Vec<u8>, D) }
#[derive(Clone, Debug)] pub struct Part { pub off: usize, pub cells: Vec<Cell>, pub ins: Vec<(A, Op)>, pub outs: Vec<OutS>, pub ow: Vec<OutW>, pub sc: Sc, pub sec: Vec<(E, usize, Vec<u8>)>, pub h: u32, pub before: i64 }
pub fn assemble(off: usize, ins: Vec<(A, Op)>, outs: Vec<OutS>, ns: &[Nn], r: &D, sc: Sc, hh: u32) -> Part { let (mut cells, mut ow, mut sec) = (vec![], vec![], vec![]);
  for (i, n) in ns.iter().enumerate() { let r = &if on("w.filler.r") { *r } else { h("pubr", &[n]) }; let f = |t: E, l| if on("w.filler") { xof(t, &[r, opt("w.filler.a", &le(i as u64))], l) } else { vec![0; l] }; let mut c = Cell { nf: [Z; 2], cm: [Z; 2], n: *n, hdr: [0; 2], c: if let OutS::Own(..) = outs[2 * i + 1] { fill(&f("fc", 32).try_into().unwrap()) } else { vec![] }, out: f("fo", 48), mem: f("fm", ML) };
    if !on("w.fill.mark") && c.c.len() > 0 { c.c[100] &= 127; } if !on("w.out.mark") { c.out[47] &= 127; }
    for j in [1, 0] { let a = 2 * i + j; let (z, op) = &ins[a]; c.nf[j] = op.nf(&z.pak.nk, &z.ow); let ad = label(&c.nf[j], n, j);
      let (o, k) = match &outs[a] { OutS::Own(z, v, t) => { let (k, _, pk) = own_k(z, &ad); let (o, cm, hd) = note(&k, &pk, *v, &c.nf[j]); c.cm[j] = cm; c.hdr[j] = hd; if j == 1 { c.mem = siv(&k, &ad, &cm, t); } (o, k) }
        OutS::Pay(z, p, v, t, fs) => { let e = pay(&z.ovk, p, *v, t, fs, &ad, &c.nf[j]); sec.push(("mu", a, e.mu.to_vec())); sec.push(("omask", a, omask(&z.ovk, &ad, &e.cm, fs))); if *fs != Z { sec.push(("fs", a, fs.to_vec())); } c.cm[j] = e.cm; c.hdr[j] = e.hdr; c.c = e.c; c.out = e.out; c.mem = e.mem; (e.o, e.k) } };
      sec.push(("k", a, k.to_vec())); sec.push(("rcm", a, o.rcm.to_vec())); sec.push(("pad", a, [&le(c.hdr[j] ^ o.v)[..], b"p"].concat())); ow.insert(2 * i, o); } cells.push(c); }
  Part { off, cells, ins, outs, ow, sc, sec, h: hh, before: 0 } }
pub fn anchor(c: &Chain) -> u32 { let t = c.tip() - if on("w.h.depth") { 10 } else { 2 }; if on("w.h.grid") { t / 8 * 8 } else { t } }
fn select(c: &[(usize, Got)], tg: i128) -> Option<Vec<usize>> { if tg <= 0 { return Some(vec![]); } let top = |from: usize, k: usize| { let mut v: Vec<u64> = c[from..].iter().map(|x| x.1.op.val()).collect(); v.sort(); v.iter().rev().take(k).map(|x| *x as i128).sum::<i128>() };
  let k = if on("w.in.fewest") { (1..=c.len()).find(|k| top(0, *k) >= tg)? } else { c.len() }; let (mut o, mut s) = (vec![], 0i128);
  for i in 0..c.len() { if s >= tg { break; } let v = c[i].1.op.val() as i128; if s + v + top(i + 1, k - o.len() - 1) >= tg { o.push(i); s += v; } } (s >= tg).then_some(o) }
pub fn build(q: &Rq, hk: &D, c: &Chain, notes: &[Vec<Got>], pend: &[(D, u32)], z: &D) -> Result<Part, E> { let hh = anchor(c); let ctx = &c.b[hh as usize]; let zs = &q.zs; need("w.pause", hh >= start(c.next()))?;
  for p in &q.pays { need("w.textlen", p.text.len() < 512)?; need("w.payable.au", p.a.au_ok())?; need("w.payable.net", p.a.net == NET)?; need("w.payable.dk", p.a.dkid == dk_of(br_at(hh)))?; }
  let d = hh + if !on("w.D112") { 64 } else { 112 + q.dext }; need("w.Dmax", d <= hh + 1216)?; let bm = ctx.b * if !(q.capmin && on("w.cap.request")) && on("w.cap.double") { 2 } else { 1 };
  let mut all: Vec<(usize, Got)> = notes.iter().enumerate().flat_map(|(i, n)| n.iter().map(move |g| (i, g.clone()))).filter(|x| need("w.in.anchored", x.1.op.pos < ctx.nleaf).is_ok()).collect(); all.sort_by_key(|x| x.1.op.pos);
  let (forced, cand): (Vec<_>, Vec<_>) = all.into_iter().partition(|x| q.force.contains(&x.1.nf));
  let cand: Vec<_> = cand.into_iter().filter(|x| need("w.in.dust", x.1.op.val() > ctx.b).is_ok() && need("w.in.pending", !pend.iter().any(|p| p.0 == x.1.nf && pending(p.1, c))).is_ok()).collect();
  let e0 = Eff { br: br_at(hh), cells: vec![], xi: q.xi.clone(), xo: q.xo.clone() }; let first = q.off == 0; let base = q.pays.iter().map(|p| p.v as i128).sum::<i128>() + q.rest as i128 + if first { e0.pb() as i128 } else { 0 };
  for m0 in 1..=24usize { let m = m0 + (!on("w.m.least")) as usize; let cap = if first { e0.phi(bm) + 2 * (m + q.other) as u64 * bm } else { 0 }; let fs: i128 = forced.iter().map(|x| x.1.op.val() as i128).sum();
    let sel = select(&cand, base + if on("w.change.cap") { cap as i128 } else { 0 } - fs).ok_or("funds")?; let ins: Vec<&(usize, Got)> = forced.iter().chain(sel.iter().map(|i| &cand[*i])).collect();
    let mut runs: Vec<(usize, Vec<Option<Op>>)> = vec![]; if !q.xi.is_empty() && first && on("w.x.act0") || ins.is_empty() { runs.push((0, vec![])); }
    for x in &ins { if !runs.iter().any(|r| r.0 == x.0) { runs.push((x.0, vec![])); } runs.iter_mut().find(|r| r.0 == x.0).unwrap().1.push(Some(x.1.op)); }
    for r in &mut runs { let t = if on("w.m.rows") { zs[r.0].z.t as usize } else { 1 }; while r.1.len() < t { r.1.push(None); } }
    let n: usize = runs.iter().map(|r| r.1.len()).sum(); if n > 2 * m0 || q.pays.len() > m0 { continue; }
    let chg = (ins.iter().map(|x| x.1.op.val() as i128).sum::<i128>() - base) as u64; let sum = |r: &Vec<Option<Op>>| r.iter().flatten().map(|o| o.val()).sum::<u64>();
    let pin = !q.xi.is_empty() && first && on("w.x.act0"); let room: Vec<u64> = runs.iter().map(|r| sum(&r.1) + if first && r.0 == 0 { q.xi.iter().map(|x| x.amt).sum() } else { 0 }).collect(); if runs.len() > 1 && chg > cap + room.iter().sum::<u64>() { return Err("kept"); }
    let Some(fb) = crate::layout::fit(&runs.iter().map(|r| r.1.len()).collect::<Vec<_>>(), &room, pin, m, q.pays.len(), chg, cap) else { continue }; need("w.own.hasinput", !ins.is_empty() || !q.xi.is_empty() && first)?;
    let sc = Sc { lo: 2 * q.off as u32, hi: 2 * (q.off + m) as u32 - 1, d, cap }; let cat = |f: &dyn Fn(&Pay) -> Vec<u8>| q.pays.iter().flat_map(|p| h("e", &[&f(p)])).collect::<Vec<u8>>();
    let v = h("V", &[opt("V.branch", &le(br_at(hh) as u64)), opt("V.block", &ctx.hash), opt("V.Z", &zs.iter().flat_map(|a| h("Z", &[&a.z.ser()])).collect::<Vec<u8>>()), opt("V.inputs", &ins.iter().flat_map(|x| x.1.op.nf(&zs[x.0].pak.nk, &zs[x.0].ow)).collect::<Vec<u8>>()), opt("V.scope", &[le(sc.w()[0]), le(cap)].concat()),
      opt("V.addr", &cat(&|p| [p.a.adr(), p.a.body()].concat())), opt("V.value", &cat(&|p| le(p.v).to_vec())), opt("V.change", &le(chg)), opt("V.text", &cat(&|p| p.text.clone())), opt("V.keep", &cat(&|p| vec![p.norec as u8])), opt("V.X", &xser(&q.xi, &q.xo)), opt("V.sid", &q.sid), opt("V.m", &le((m + q.other) as u64))]);
    let r = h("hedge", &[opt("r.z", z), opt("r.hk", hk), opt("r.V", &v)]); let mut g = Rng(h("order", &[&r]), 0);
    let ns: Vec<Nn> = (0..m).map(|i| c24(&h("N", &[opt("w.N.r", &r), opt("w.N.a", &le(i as u64))]))).collect(); let mut ns = ns; if !on("w.N.tag") { ns[0][..2].copy_from_slice(&zs[0].acc[..2]); } if !on("w.order.r") { g = Rng(h("order", &[&ns[0]]), 0); } let mut iv = vec![];
    let (pl, slot, cv) = crate::layout::place(&mut runs, &room, pin, m, q.pays.len(), chg, cap, fb, &mut g); for (z, o) in pl { let a = iv.len(); iv.push((zs[z].clone(), o.unwrap_or_else(|| dummy(&zs[z], &ns[a / 2], a % 2)))); }
    let outs = (0..2 * m).map(|a| { let y = iv[a].0.clone(); match q.pays.get(slot[a / 2]) { Some(p) if a % 2 == 1 => OutS::Pay(y, p.a.clone(), p.v, p.text.clone(), if p.norec { h("fs", &[opt("w.fs.r", &r), opt("w.fs.a", &le(a as u64))]) } else { Z }), _ => OutS::Own(y, cv[a], vec![]) } }).collect();
    return Ok(Part { before: q.before, ..assemble(q.off, iv, outs, &ns, &r, sc, hh) }); } Err("size") }
/// the honest request to the device for a range inside one part
pub fn request(p: &Part, e: &Eff, sc: Sc, xp: &[u32]) -> Req { let mut refs: Vec<A> = vec![]; let (mut ins, mut outs) = (vec![InC { r: 0, op: Op::default(), skip: false, other: None }; 2 * e.m()], vec![OutC::Skip; 2 * e.m()]);
  let mut ix = |a: &A| refs.iter().position(|x| x.acc == a.acc).unwrap_or_else(|| { refs.push(a.clone()); refs.len() - 1 });
  for a in sc.lo as usize..=(sc.hi as usize).min(2 * p.off + p.ins.len() - 1) { let l = a - 2 * p.off; ins[a].r = ix(&p.ins[l].0); ins[a].op = p.ins[l].1;
    outs[a] = match &p.outs[l] { OutS::Own(z, v, _) => OutC::Own(ix(z), *v), OutS::Pay(z, ad, v, t, fs) => OutC::Pay { r: ix(z), a: ad.clone(), v: *v, text: t.clone(), fs: *fs } }; }
  Req { refs: refs.iter().map(|a| a.z.clone()).collect(), e: e.clone(), sc, ins, outs, xp: xp.iter().map(|x| Some(*x)).collect(), hint: Hint { xuse: sc.lo == 0, ..Hint::default() } } }
pub type Pool = HashMap<(D, D), Sig>;
/// row schedule; cheat: 1 = go on short of signatures, 2 = repeat a key, 3 = no switch at a policy change
pub fn acts(p: &Part, sh: &D, tl: &[Sc], pool: &Pool, c: &Chain, hh: u32, cheat: u8) -> Result<Vec<Act>, E> { let mut o: Vec<Act> = vec![]; let (mut av, mut nd): (Vec<(u8, D, Sig)>, u8) = (vec![], 0); let lv = &c.leaves[..c.b[hh as usize].nleaf];
  for (l, (z, op)) in p.ins.iter().enumerate() { let sc = tl[l]; let new = l == 0 || tl[l - 1] != sc; let sw = new || p.ins[l - 1].0.pol != z.pol && cheat != 3;
    if sw { let m = sc.msg(sh); av = z.z.mem.iter().enumerate().filter_map(|(i, k)| pool.get(&(k.ak, m)).map(|s| (i as u8, k.ak, s.clone()))).rev().collect(); nd = z.z.t; if cheat == 2 && !av.is_empty() { while av.len() < nd as usize { av.push(av[0].clone()); } } if av.len() < nd as usize && cheat != 1 { return Err("sigs"); } }
    let row = if nd > 0 { nd -= 1; av.pop() } else { None }; let mut op = *op; let mut path = Path::default(); if op.val() > 0 { let lam = op.lam(&z.ow); op.pos = lv.iter().position(|x| *x == lam).unwrap_or(0); path = tree(lv, &c.ends(hh + 1), op.pos).1; }
    o.push(Act { pak: z.pak.clone(), op, path, o: p.ow[l], sc, sw, row }); } Ok(o) }
#[derive(Clone, Debug)] pub struct Carry { pub u: u64, pub salt: D, pub h: u32, pub s: [u8; 16], pub root: D }
pub struct Proved { pub h: u32, pub s: [u8; 16], pub lk: Vec<D>, pub salts: Vec<D>, pub out: Carry, pub view: D }
pub fn prove(p: &Part, e: &Eff, tl: &[Sc], pool: &Pool, hk: &D, c: &Chain, z: &D, cin: Option<&Carry>, at: Option<u32>, cheat: u8) -> Result<Proved, E> { let hh = at.or(cin.map(|x| x.h)).unwrap_or_else(|| if on("p.h.newest") { anchor(c) } else { p.h });
  if hh > c.tip() { return Err("h"); } need("p.branch", at.is_some() || e.br == br_at(c.next()) && hh >= start(c.next()))?; if at.is_none() { need("j.draft", e.cells[p.off..p.off + p.cells.len()] == p.cells[..])?; } if let (Some(x), None) = (cin, at) { need("j.h", hh == anchor(c) || hh + 8 == anchor(c))?; need("j.hbuild", hh >= p.h)?; need("j.u", x.u as i128 == U0 - e.pb() as i128 + p.before as i128)?; }
  let (sh, ctx) = (e.sh(), &c.b[hh as usize]); let root = match cin { Some(x) if !on("j.root") => x.root, _ => ctx.root }; let ac = acts(p, &sh, tl, pool, c, hh, cheat)?; let phi = e.phi(ctx.b);
  let xs = |i: usize, s, li| X { i, m: e.m(), h: hh, phi, pb: e.pb(), root, sh, nf: e.cells[i].nf, cm: e.cells[i].cm, li, lo: Z, s }; let s0 = St { u: cin.map_or((U0 - e.pb() as i128) as u64, |x| x.u), ..St::default() };
  let (mut st, mut sb) = (s0, vec![]); let mut _s = s0; for (l, a) in ac.iter().enumerate() { if l % 2 == 0 { _s = st; } let x = xs(p.off + l / 2, [0; 16], Z); let r = step(&x, l % 2, a, &mut st); #[cfg(feature = "crates")] if let Err(y) = r { crate::crates::refuse(&x, &ac[l / 2 * 2..], _s, y); } r?; sb.extend(st.lk(&Z)); }
  let (sg, cb): (Vec<u8>, Vec<u8>) = (ac.iter().flat_map(|a| a.row.as_ref().map_or(Z, |r| sigid(&r.2))).collect(), cin.map_or(vec![], |x| [&le(x.u)[..], &x.salt, &x.s].concat()));
  let all: Vec<u8> = p.ins.iter().zip(tl).flat_map(|(x, s)| { let m = s.msg(&sh); x.0.z.mem.iter().flat_map(move |k| pool.get(&(k.ak, m)).map_or(Z, sigid)) }).collect(); let sg = if on("e.sigs.all") { all.clone() } else { sg };
  let view = h("pview", &[&all, z, hk, &sh, &le(hh as u64), &root, &le(phi), &sb, &cb]);
  let ee = h("prove", &[opt("e.z", z), opt("e.hk", hk), opt("e.sh", &sh), opt("e.N", &p.cells.iter().flat_map(|c| c.n).collect::<Vec<u8>>()), opt("e.h", &le(hh as u64)), opt("e.root", &root), opt("e.phi", &le(phi)), opt("e.states", &sb), opt("e.sigs", &sg), opt("e.carry", &cb)]);
  let s = cin.map_or(c16(&h("s", &[opt("p.s.e", &ee)])), |x| x.s); let mut s = s; if !on("p.s.value") && cin.is_none() { s[..3].copy_from_slice(&le(p.ow[0].v)[..3]); } let mut sin = (s0, cin.map_or(Z, |x| x.salt)); let (mut lk, mut salts) = (vec![], vec![]);
  for l in 0..p.cells.len() { let i = p.off + l; let (x, so, sa) = prove_cell(xs(i, s, if i == 0 { Z } else { sin.0.lk(&sin.1) }), [ac[2 * l].clone(), ac[2 * l + 1].clone()], sin, &|_| h("lk", &[opt("p.salt.e", &ee), opt("p.salt.i", &le(i as u64))]))?; if i + 1 < e.m() { lk.push(x.lo); salts.push(sa); } sin = (so, sa); }
  Ok(Proved { h: hh, s, lk, salts, out: Carry { u: sin.0.u, salt: sin.1, h: hh, s, root }, view }) }
