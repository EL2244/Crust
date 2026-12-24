//! The host: builds a transaction, asks devices for approvals, and assembles each cell's witness.
use crate::{keys::*, relation::*, tx::*, values::*};
use base::*;
/// A note in the tree: block and position.
#[derive(Clone, Copy, Debug)] pub struct Held { pub bl: Ex, pub note: Note, pub meta: Meta, pub at: (u64, usize) }
/// An action as planned: the paying account, its note (none for a dummy), and the output.
#[derive(Clone)] pub struct Plan<'a> { pub from: &'a Account, pub note: Option<Held>, pub to: Dg, pub v: u64, /** the account, if the output is an own one; to is then unused */ pub mine: Option<&'a Account> }
#[derive(Clone)] pub struct Draft { pub tx: Tx, pub wits: Vec<Wit>, pub gates: [(u64, Dg); 2], pub inputs: Vec<Input>, pub accts: Vec<Account>, pub mine: Vec<Option<Account>> }
pub fn mint(r: &mut Rng, a: &Account, d: u64) -> Note { Note { v: 0, rho: r.dg(), rcm: ex("cm", &r.dg()), pk: a.address(d) } }
/// spans: the number of cells in each, in order. cap: how many fee gates are open to a token (0 to 2).
pub fn draft(r: &mut Rng, ch: &Chain, fd: &Dg, h: u64, mut tx: Tx, plan: &[Plan], spans: &[usize], cap: usize, env: usize) -> Draft { let c = plan.len() / 2; assert!(spans.iter().sum::<usize>() == c);
    (tx.branch, tx.expiry, tx.cells) = (BRANCH, h + 64, vec![Cell::default(); c]);
    let gt = [0, 1].map(|j| (if j < cap { ((2 << j) - 1) * tx.fee() } else { 0 }, r.dg())); let (mut wits, mut inputs, mut lo) = (vec![Wit::default(); c], vec![], 0);
    for &n in spans { for i in lo..lo + n { let w = &mut wits[i]; (w.span, w.a, w.b) = (((1 << n) - 1) << lo, (i > lo) as u64, (i + 1 < lo + n) as u64); } lo += n; }
    let (mut u, mut mask) = (OFF.wrapping_sub(tx.out() as u64), [0; 12]);
    for i in 0..c { let w = &mut wits[i]; w.fd = *fd;
        if i == 0 { (w.e, w.em) = (gt.map(|g| g.0), gt.map(|g| ex("gate", &g.1).s)); tx.cells[0].lk = gates(&link(w.e[0], 0, &w.em[0]), &link(w.e[1], 0, &w.em[1])); }
        else { (w.e, w.em) = ([u, 0], [mask, [0; 12]]); tx.cells[i].lk = link(u, w.a * w.span, &mask); }
        for j in 0..2 { let p = &plan[2 * i + j]; let a = p.from;
            let (held, path) = match p.note { Some(x) => (x, ch.path(h, x.at.0, x.at.1)), None => (Held { bl: a.blind(0), note: mint(r, a, 0), meta: [0; 4], at: (0, 0) }, vec![]) };
            let inp = Input { acct: 0, bl: held.bl, note: held.note, meta: held.meta }; let nf = inp.nf(a); let out = Note { v: p.v, rho: nf, rcm: ex("cm", &r.dg()), pk: p.to };
            w.act[j] = Action { pol: a.pol, nk: a.nk, bl: held.bl, note: held.note, meta: held.meta, path, out, pick: vec![] };
            (tx.cells[i].nf[j], tx.cells[i].cm[j]) = (nf, out.cm()); inputs.push(inp); u = u.wrapping_add(worth(held.note.v, &held.meta)).wrapping_sub(p.v); }
        mask = ex("lk", &r.dg()).s; w.next = mask; w.tie = ex("rk", &r.dg()).s; tx.cells[i].rk = r.dg(); tx.cells[i].env = (0..env.div_ceil(32)).flat_map(|_| bytes(&r.dg())).take(env).collect(); }
    let mut d = Draft { tx, wits, gates: gt, inputs, accts: plan.iter().map(|p| p.from.clone()).collect(), mine: plan.iter().map(|p| p.mine.cloned()).collect() }; d.own(); d.refresh(ch); d }
/// The signatures of one account's members on one message.
#[derive(Clone)] pub struct Signed { pub acct: Account, pub sigs: Vec<(Dg, Vec<u64>)> }
impl Draft {
    /// Derives the own outputs from their labels, and writes their masked values.
    pub fn own(&mut self) { for (a, m) in self.mine.iter().enumerate() { let Some(m) = m else { continue }; let (c, o, j) = (&mut self.tx.cells[a / 2], &mut self.wits[a / 2].act[a % 2].out, a % 2);
        let (n, _, hdr) = m.own(c, j, o.v); (*o, c.cm[j]) = (n, n.cm()); c.env[8 * j..][..8].copy_from_slice(&hdr.to_le_bytes()); } }
    pub fn refresh(&mut self, ch: &Chain) { if let Ok(f) = ch.facts(&self.tx) { for (w, f) in self.wits.iter_mut().zip(f) { w.fact = f; } } }
    /// For split cells: rk is the commitment that ties the two proofs.
    pub fn split(&mut self, ch: &Chain) { for (c, w) in self.tx.cells.iter_mut().zip(&self.wits) { c.rk = w.tie(); } self.own(); self.refresh(ch); }
    pub fn token(&self, j: usize) -> Token { let g = self.gates[2 - j]; Token { j, seed: self.gates[j - 1].1, sib: link(g.0, 0, &ex("gate", &g.1).s) } }
    /// The request for the span that holds cell i.
    pub fn request(&self, ch: &Chain, i: usize, class: u8) -> Request { let span = self.wits[i].span; let acts: Vec<usize> = (0..self.inputs.len()).filter(|a| span >> (a / 2) & 1 == 1).collect();
        let mut accts: Vec<Account> = vec![]; for &a in &acts { if accts.iter().all(|x| x.pol != self.accts[a].pol) { accts.push(self.accts[a].clone()); } } let at = |p: &Dg| accts.iter().position(|x| x.pol == *p);
        let acts = acts.iter().map(|&a| (Input { acct: at(&self.accts[a].pol).unwrap(), ..self.inputs[a] }, Output { note: self.wits[a / 2].act[a % 2].out, mine: self.mine[a].as_ref().and_then(|m| at(&m.pol)) })).collect();
        Request { tx: self.tx.clone(), span, class, pinned: ch.pin(self.tx.height(), class), accts, acts, gates: self.gates } }
    /// Lemma E(5): list each policy's signatures in order, pick the last check of each, and fill up with copies of the final one.
    pub fn fill(&mut self, r: usize, i: usize, class: u8, signed: &[Signed]) -> bool { let w = &mut self.wits[i]; w.class = [(class == 1) as u64, (class == 2) as u64]; w.chk.clear();
        for j in 0..2 { let pol = w.act[j].pol; if j == 1 && pol == w.act[0].pol { w.act[1].pick = w.act[0].pick.clone(); continue; }
            let Some(s) = signed.iter().find(|s| s.acct.pol == pol) else { return false }; let a = &s.acct; let mut k: Vec<_> = s.sigs.iter().filter_map(|x| Some((a.seat(&x.0)?, &x.1))).collect(); k.sort_by_key(|x| x.0); k.truncate(a.t as usize);
            for (n, (seat, sig)) in k.iter().enumerate() { w.chk.push(Check { t: a.t, mask: a.mask, kd: a.members[*seat].kd, salt: a.members[*seat].salt, path: a.tree.path(*seat), cont: (n > 0) as u64, sig: sig.to_vec() }); }
            w.act[j].pick = (0..r).map(|n| (n + 1 == w.chk.len()) as u64).collect(); }
        if w.chk.is_empty() || w.chk.len() > r.min(15) { return false; }
        while w.chk.len() < r { w.chk.push(Check { cont: 0, ..w.chk.last().unwrap().clone() }); } true }
    /// Asks the devices to approve the span of cell i, and fills the span's checks.
    pub fn approve(&mut self, ch: &Chain, r: usize, i: usize, class: u8, devs: &[&Device], draw: &Dg) -> Result<Screen, &'static str> { let q = self.request(ch, i, class);
        let (mut signed, mut screen): (Vec<Signed>, _) = (q.accts.iter().map(|a| Signed { acct: a.clone(), sigs: vec![] }).collect(), Screen::default());
        for d in devs { let (s, g) = d.approve(&q, draw)?; screen = s; for (x, g) in signed.iter_mut().zip(g) { x.sigs.push((d.member(&x.acct.path).kd, g)); } }
        for k in 0..self.wits.len() { if q.span >> k & 1 == 1 && !self.fill(r, k, class, &signed) { return Err("too many signers"); } } Ok(screen) }
}
/// Output a of a mined transaction, if the account finds it as its own: block y, with the transaction's first entry at position first.
pub fn found(acct: &Account, tx: &Tx, a: usize, y: u64, first: usize) -> Option<Held> { let (note, bl) = acct.find(&tx.cells[a / 2], a % 2)?; Some(Held { bl, note, meta: [0, if a == 0 { tx.rung() } else { 0 }, 0, 0], at: (y, first + a) }) }
