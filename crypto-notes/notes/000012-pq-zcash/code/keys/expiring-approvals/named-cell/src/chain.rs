//! Block tags, the device's message, witnesses and the validator, on the ledger of the prototype.
use crate::relation::{self, Named, Wit};
use base::*;
use cell::{kit::*, ledger::*, objects::*, proofs::Verifier, relation::{Act, Row}, signature::*, tx::*};
use prover::circuit::{Circuit, Shape};
use std::collections::{HashMap, HashSet};
use std::sync::Mutex;

/// The slow period P. The life L is the prototype's LIFE = 64.
pub const P: u64 = 1024;
pub const W0: u64 = LIFE + 8;
pub const W1: u64 = 2 * P - 8 + LIFE;

/// tg(c, x, beta). The two named checks let a test drop the class or the hash from the tag.
pub fn tag(c: u64, x: u64, beta: &Dg) -> Dg {
    b2("pq.BlockTag", &bytes(&[[LIFE, P, if on("tag.class") { c } else { 0 }, x], if on("tag.hash") { *beta } else { Z }].concat()))
}
pub fn shk(sigma: &Dg, g: &Dg) -> Dg { b2("pq.SigBlock", &bytes(&[*sigma, *g].concat())) }
/// The heights on offer at anchor h.
pub fn heights(h: u64) -> [u64; 4] { let e = h / P * P; [h, h - 8, e, e - P] }
/// d_0, ..., d_3, computed from the validator's own chain.
pub fn digests(c: &Chain, sigma: &Dg, h: u64) -> [Dg; 4] { let x = heights(h); std::array::from_fn(|k| shk(sigma, &tag(k as u64 / 2, x[k], &c.hash(x[k])))) }

/// A scope without a deadline.
pub fn scope(lo: u16, hi: u16, cap: u64) -> [u64; 2] { Scope { lo, hi, d: 0, cap }.words() }
/// A signature on H_msg(B(shk; sigma, tg(c, x, beta)), sc).
#[derive(Clone)]
pub struct Approval { pub ak: Dg, pub c: u64, pub x: u64, pub msg: Dg, pub sig: Sig }
pub fn approve(sg: &Sigs, k: &Key, sigma: &Dg, sc: &[u64; 2], c: u64, x: u64, beta: &Dg) -> Approval {
    let m = msg(&shk(sigma, &tag(c, x, beta)), sc); Approval { ak: k.ak, c, x, msg: m, sig: sg.sign(k, &m, &[c, x, 0, 0]) }
}

/// Witnesses for the draft at anchor h. rows[a] = (scope, sw, approval). The prover picks the (c, j) under which the approval's message is on offer,
/// and otherwise the approval's class with j = 0. edit may change a witness before its outgoing state is computed.
pub fn witnesses(w: &mut World, d: &mut Draft, h: u64, rows: &[([u64; 2], u64, Option<Approval>)], edit: &dyn Fn(usize, &mut Wit)) -> Vec<Wit> {
    let (ctx, ds, (fa, fs)) = (w.c.ctx(h).unwrap(), digests(&w.c, &d.sh, h), w.ps.sigs().filler());
    let mut picks = vec![];
    let mut acts: Vec<Act> = d.plans.iter().zip(rows).map(|(p, (sc, sw, ap))| {
        let row = match ap {
            Some(x) => { let i = p.policy.index(&x.ak).unwrap_or(0); let k = (0..4).find(|k| msg(&ds[*k], sc) == x.msg).unwrap_or(2 * x.c as usize) as u64; picks.push((k / 2, k % 2));
                Row { act: 1, idx: i as u64, path: p.policy.path(i), ak: x.ak, uw: p.policy.keys[i].1, msg: x.msg, sig: x.sig.clone(), raw: None } }
            None => { picks.push((0, 0)); Row { ak: fa, sig: fs.clone(), ..Default::default() } }
        };
        Act { inp: p.inp.clone(), out: p.out, sc: *sc, sw: *sw, row, hook: Z }
    }).collect();
    w.paths(&ctx, &mut acts);
    d.tx.set_anchor(h); let s = w.r.dg(); d.tx.s = [s[0], s[1]]; let m = d.tx.m(); d.tx.links.resize(m - 1, Z);
    let (mut lin, mut out) = (Link::first(d.public), vec![]);
    for i in 0..m {
        let mut x = Wit { x: Named { x: d.tx.stmt(w.c.p.alg, &ctx, &d.sh, d.public, i), d: ds }, lin, a: [acts[2 * i].clone(), acts[2 * i + 1].clone()], pick: [picks[2 * i], picks[2 * i + 1]], ..Default::default() };
        edit(i, &mut x); lin = relation::state_out(&w.c.p, &x);
        if i + 1 < m { lin.salt = w.r.dg(); (x.salt_out, d.tx.links[i]) = (lin.salt, lin.hash()); x.x.x.lk[1] = d.tx.links[i]; }
        out.push(x);
    }
    out
}

/// Ideal: the relation is checked natively and the digest logged. Real: one proof for each cell.
pub enum Proofs { Ideal(Mutex<HashSet<Dg>>), Real(Circuit) }
impl Proofs {
    pub fn ideal() -> Proofs { Proofs::Ideal(Default::default()) }
    pub fn real(p: &Params, sg: &Sigs, shape: &str) -> Proofs { Proofs::Real(relation::setup(p, sg, &Shape::parse(shape)).0) }
    pub fn prove(&self, p: &Params, sg: &Sigs, w: &Wit) -> Result<Vec<u64>, Vec<E>> { match self {
        Proofs::Ideal(s) => { let d = relation::check(p, sg, w)?; s.lock().unwrap().insert(d); Ok(d.to_vec()) }
        Proofs::Real(ci) => relation::prove(p, sg, ci, w, &w.x.digest()).map(|x| x.1).ok_or(vec!["prover"]) } }
    pub fn verify(&self, d: &Dg, q: &[u64]) -> bool { match self {
        Proofs::Ideal(s) => q == d && s.lock().unwrap().contains(d),
        Proofs::Real(ci) => prover::verify::verify(ci, &[1, d[0], d[1], d[2], d[3], 1, 0, 0], q).0 } }
}

/// The ledger refers to a cell by the digest of its statement under the deadline rule. The validator replaces it by the digest of the named statement.
struct Validator<'a> { ps: &'a Proofs, named: HashMap<Dg, Dg> }
impl Verifier for Validator<'_> {
    fn verify(&self, b: &[u8], a: &[Dg]) -> bool { if a.is_empty() || b.len() <= 8 || b.len() % 8 != 0 { return false; } let w = words(&b[8..]); let n = w.len() / a.len(); w.len() == n * a.len() && a.iter().zip(w.chunks(n)).all(|(d, q)| self.named.get(d).is_some_and(|d| self.ps.verify(d, q))) }
    fn map(&self, b: &[u8], _: &[Dg]) -> Option<usize> { (b.len() > 8).then_some(8) }
}
/// Mines the next block with this version. The ledger checks its form, the anchor's window, the conflict values and the fee.
pub fn mine(w: &mut World, ps: &Proofs, tx: &Tx, proofs: &[Vec<u64>]) -> Result<(), E> {
    let k = w.c.check_tx(tx, false)?; if k.h < 2 * P { return Err("anchor.period"); }
    let (ctx, sigma) = (w.c.ctx(k.h).unwrap(), tx.sighash(w.c.branch(), &w.c.prevs(&tx.x).unwrap())); let d = digests(&w.c, &sigma, k.h);
    let named = (0..tx.m()).map(|i| (k.ds[i], Named { x: tx.stmt(w.c.p.alg, &ctx, &sigma, k.public as i64, i), d }.digest())).collect();
    let (v, n) = (Validator { ps, named }, w.r.dg()[0]); let mut b = w.c.assemble(w.ps, vec![], [5; 4], &[tx.clone()], &[], n)?;
    if proofs.len() != tx.m() || proofs.iter().any(|q| q.len() != proofs[0].len()) { return Err("proofs.form"); }
    b.stamps = vec![((0..tx.m() as u32).collect(), [vec![0; 8], bytes(&proofs.concat())].concat())];
    w.c.finish(&v, &mut b); w.c.apply(&v, &b)
}
