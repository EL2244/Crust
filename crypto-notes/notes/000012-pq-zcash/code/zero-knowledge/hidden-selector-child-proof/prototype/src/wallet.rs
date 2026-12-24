//! Accounts, transactions and certificates for tests and measurements. Keys, notes, salts and signing coins come from fixed seeds.
use crate::{approval::*, cell::*, sig, sig::*, system::*};
use base::*;
use prover::circuit::Cx;

pub struct Account {
    pub scheme: usize,
    pub keys: Vec<Key>,
    pub levels: Vec<Vec<Dg>>,
    pub policy: Policy,
    pub nk: Dg,
}
fn upgrade(ak: &Dg) -> Dg {
    h2("uw", &bytes(ak))
}
impl Account {
    pub fn new(seed: u64, scheme: usize, opt: bool, t: u64, n: u64) -> Account {
        let keys: Vec<Key> = (0..n).map(|i| gen(scheme, &[seed, i, 1, 0])).collect();
        let leaf = |i: usize| keys.get(i).map_or(hk("plf", &[seed, i as u64, 7, 7]), |k| key_leaf(&k.ak, &upgrade(&k.ak)));
        let levels = key_levels(&(0..16).map(leaf).collect::<Vec<_>>());
        Account { scheme, policy: Policy { alg: ALG[scheme], opt: opt as u64, t, root: levels[4][0] }, levels, keys, nk: [seed, 9, 9, 9] }
    }
    /// An active check for key i with the given signature.
    pub fn row(&self, i: usize, msg: &Dg, sig: Sig) -> Row {
        let ak = self.keys[i].ak;
        Row { act: 1, idx: i as u64, path: std::array::from_fn(|l| self.levels[l][i >> l ^ 1]), ak, uw: upgrade(&ak), msg: *msg, scheme: self.scheme, sig, raw: None }
    }
    pub fn approve(&self, who: impl IntoIterator<Item = usize>, msg: &Dg) -> Vec<Row> {
        who.into_iter().map(|i| self.row(i, msg, sign(&self.keys[i], msg, &[i as u64; 4]))).collect()
    }
    /// The canonical choice: valid signatures under the account's own keys, without repeats, at the t least indices.
    pub fn choose(&self, msg: &Dg, mut offered: Vec<Row>) -> Vec<Row> {
        if on("cert.filter") {
            offered.retain(|r| self.keys.get(r.idx as usize).is_some_and(|k| sig::verify(self.scheme, &k.ak, msg, &r.sig)));
        }
        offered.sort_by_key(|r| r.idx);
        offered.dedup_by_key(|r| r.idx);
        offered.truncate(self.policy.t as usize);
        offered
    }
}

/// One action: the spending account, the values in and out, and the range of actions that its approvals cover.
pub struct Plan<'a> {
    pub from: &'a Account,
    pub vin: u64,
    pub vout: u64,
    pub range: (u64, u64),
}
pub const HEIGHT: u64 = 800;
pub const FEE: u64 = 10;

/// Witnesses of a transaction's cells, without approvals and links.
pub fn transaction(seed: u64, plans: &[Plan]) -> Vec<Wit> {
    let mut r = Rng::new(seed);
    let mut a: Vec<Action> = vec![];
    for (k, p) in plans.iter().enumerate() {
        let inp = Spend { policy: p.from.policy, nk: p.from.nk, bl: r.dg(), v: p.vin, rho: r.dg(), rcm: r.dg(), ..Default::default() };
        let out = Note { v: p.vout, rho: inp.nf(), rcm: r.dg(), pk: r.dg() };
        let scope = [p.range.0 | p.range.1 << 12 | (HEIGHT + 64) << 24, if p.range.0 == 0 { FEE } else { 0 }];
        let sw = p.range.0 == k as u64 || plans[k - 1].from.policy != p.from.policy;
        a.push(Action { inp, out, scope, sw: sw as u64, ..Default::default() });
    }
    let (m, sh) = (a.len() as u64 / 2, r.dg());
    let cell = |(i, q): (usize, &[Action])| Wit { x: Statement { i: i as u64, m, h: HEIGHT, fee: FEE, sh, ..Default::default() }, a: [q[0].clone(), q[1].clone()], ..Default::default() };
    let mut ws: Vec<Wit> = a.chunks(2).enumerate().map(cell).collect();
    plant(&mut ws);
    ws
}
/// Puts the spent notes at the first positions of a ternary note tree, and writes paths, root, nullifiers and commitments.
pub fn plant(ws: &mut [Wit]) {
    let mut level: Vec<Dg> = ws.iter().flat_map(|w| &w.a).map(|q| q.inp.leaf()).collect();
    ws.iter_mut().flat_map(|w| &mut w.a).for_each(|q| (q.inp.path, q.out.rho) = (vec![], q.inp.nf()));
    for l in 0..DEPTH {
        level.resize(level.len().div_ceil(3) * 3, Z);
        for (k, q) in ws.iter_mut().flat_map(|w| &mut w.a).enumerate() {
            let i = k / 3usize.pow(l.min(9) as u32);
            let s: Vec<Dg> = (0..3).filter(|j| *j != i % 3).map(|j| level[i / 3 * 3 + j]).collect();
            q.inp.path.push(((i % 3) as u8, [s[0], s[1]]));
        }
        level = level.chunks(3).map(|c| note_node(l, c)).collect();
    }
    for w in ws {
        (w.x.root, w.x.nf, w.x.cm) = (level[0], [0, 1].map(|j| w.a[j].inp.nf()), [0, 1].map(|j| w.a[j].out.cm()));
    }
}
pub fn message_of(w: &Wit, j: usize) -> Dg {
    message(&w.x.sh, &w.a[j].scope)
}
/// Gives action j the approvals, followed by idle checks up to n.
pub fn fill(w: &mut Wit, j: usize, scheme: usize, rows: &[Row], n: usize) {
    w.a[j].rows = rows.iter().cloned().chain(std::iter::repeat(Row::idle(scheme))).take(n).collect();
}
/// Carries the state through the cells and writes the links.
pub fn link(ws: &mut [Wit]) {
    let mut l = Link { u: OFFSET.wrapping_sub(ws[0].x.public as u64), ..Default::default() };
    let m = ws.len();
    for (i, w) in ws.iter_mut().enumerate() {
        (w.lin, w.salt_out) = (l, [i as u64 + 1; 4]);
        w.x.lk[0] = if i > 0 { l.hash() } else { Z };
        l = common(&mut Cx::native(), w, &Z).1;
        failed();
        w.x.lk[1] = if i + 1 < m { l.hash() } else { Z };
    }
}
/// The witness of the approval circuit for the actions of w that have e = 1.
pub fn approvals(w: &Wit, rows: [Vec<Row>; 2]) -> Approvals {
    let side = [0, 1].map(|j| Side { e: w.a[j].e, msg: message_of(w, j), policy: w.a[j].inp.policy });
    let all = (0..2).flat_map(|j| rows[j].iter().map(move |r| (j as u64, r.clone())));
    Approvals { side, rows: all.chain(std::iter::repeat((0, Row::idle(0)))).take(CHECKS).collect() }
}
/// Proves the approvals, wraps the proof and checks the result.
pub fn certificate(s: &Small, a: &Approvals) -> Option<Certificate> {
    s.check(&a.statement(), s.reg.merge(WRAP, &[&s.prove(a)?])?)
}
/// A payment from one account in one cell, with both actions in one run.
pub fn one_cell(seed: u64, a: &Account) -> Wit {
    transaction(seed, &[Plan { from: a, vin: 500, vout: 300, range: (0, 1) }, Plan { from: a, vin: 200, vout: 400, range: (0, 1) }]).pop().unwrap()
}
/// That payment with t approvals inline, n to an action.
pub fn inline_cell(seed: u64, a: &Account, n: usize) -> Wit {
    let mut w = one_cell(seed, a);
    let rows = a.approve(0..a.policy.t as usize, &message_of(&w, 0));
    let k = rows.len().min(n);
    fill(&mut w, 0, a.scheme, &rows[..k], n);
    fill(&mut w, 1, a.scheme, &rows[k..], n);
    link(std::slice::from_mut(&mut w));
    w
}
/// That payment with its approvals in a certificate.
pub fn child_cell(seed: u64, a: &Account, s: &Small) -> Option<Wit> {
    let mut w = one_cell(seed, a);
    w.a[0].e = 1;
    let m = message_of(&w, 0);
    w.cert = certificate(s, &approvals(&w, [a.choose(&m, a.approve(0..a.keys.len(), &m)), vec![]]))?;
    link(std::slice::from_mut(&mut w));
    Some(w)
}
