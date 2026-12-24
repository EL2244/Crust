//! Each attack must fail, and pass once the checks that it lists are deleted.
//! The attacker holds every viewing key and opening, its own keys a, seat 1 of the 2-of-3 account q, and seats 0 and 1 of the 3-of-4 account u. It never holds v's key.
mod common; use common::*; use prover::field::{kinv, kmul};
struct Fx { r: Rng, ch: Chain, n: Vec<Held>, v: Party, q: Party, u: Party, a: Party, odd: Vec<Held>, h: Vec<Hints>, checks: usize, /** judge the relation alone, on the facts in the witnesses */ alone: bool }
const V0: usize = 0; const V1: usize = 1; const Q: usize = 2; const U: usize = 3; const A0: usize = 4; const A1: usize = 5;
fn cm_ver(n: &Note, ver: u64) -> Dg { comh("cm", &[&[ver, n.v][..], &n.rho, &n.rcm.v, &n.pk].concat(), &n.rcm.s) }
fn under(a: &Account, pol: Dg) -> Account { let mut b = a.clone(); (b.pol, b.ow) = (pol, owner(&a.nk, &pol)); b }
impl Fx {
    fn new() -> Fx { let (v, q, u, a) = (Party::new(1, 1, 1), Party::new(2, 2, 3), Party::new(3, 3, 4), Party::new(4, 1, 1)); let mut r = Rng::new(5);
        // odd mints: a version word, a value, another algorithm, the zero policy
        let x = &a.acct; let mut o: Vec<Note> = [x.clone(), x.clone(), under(x, policy(2, 1, &x.tree.root(), &x.mask)), under(x, Z)].iter().map(|y| mint(&mut r, y, 0)).collect(); o[1].v = 5;
        let (ch, n) = start(&mut r, &[&v.acct, &v.acct, &q.acct, &u.acct, x, x], &[cm_ver(&o[0], 1), o[1].cm(), o[2].cm(), o[3].cm()]);
        let odd = o.iter().enumerate().map(|(i, n)| Held { bl: x.blind(0), note: *n, meta: [1, K, FIRST, 6 + i as u64], at: (FIRST, 6 + i) }).collect(); Fx { r, ch, n, v, q, u, a, odd, h: vec![vec![]; 2], checks: 4, alone: false } }
    fn plan(&mut self, p: &[Plan], spans: &[usize], cap: usize) -> Draft { draft(&mut self.r, &self.ch, &FD, H, Tx::default(), p, spans, cap, 64) }
    /// one cell that pays the attacker v0 and v1 from a note of the account from and a dummy of the attacker's
    fn take(&mut self, from: &Account, n: Option<Held>, v: [u64; 2]) -> Draft { let a = self.a.acct.clone(); self.plan(&[act(from, n, &a, v[0]), act(&a, None, &a, v[1])], &[1], 0) }
    fn own(&mut self, v: [u64; 2]) -> Draft { let (a, n) = (self.a.acct.clone(), self.n[A0]); self.take(&a, Some(n), v) }
    fn two(&mut self, spans: &[usize], v: u64) -> Draft { let (a, n) = (self.a.acct.clone(), [self.n[A0], self.n[A1]]); self.plan(&[act(&a, Some(n[0]), &a, K), act(&a, None, &a, 0), act(&a, Some(n[1]), &a, v), act(&a, None, &a, 0)], spans, 0) }
    /// recompute the facts, and put the attacker's check in every place, picked by both actions
    fn sign(&self, d: &mut Draft) { if !self.alone { d.refresh(&self.ch); } for w in &mut d.wits { w.chk = vec![self.a.check(0, &msg(w), 0); self.checks]; for q in &mut w.act { q.pick = vec![1, 0, 0, 0]; } } }
    fn set_nf(&self, d: &mut Draft, a: usize, nf: Dg) { let q = &mut d.wits[a / 2].act[a % 2]; q.out.rho = nf; let cm = q.out.cm(); (d.tx.cells[a / 2].nf[a % 2], d.tx.cells[a / 2].cm[a % 2]) = (nf, cm); let f = &mut d.wits[a / 2].fact; (f.nf[a % 2], f.cm[a % 2]) = (nf, cm); }
    fn renew(&self, d: &mut Draft, a: usize, cm: Dg) { let q = &d.wits[a / 2].act[a % 2]; let nf = nullifier(&entry(&cm, &q.meta), &q.nk.v, &q.note.rcm.v, &q.bl.v); self.set_nf(d, a, nf); }
    fn hint(&mut self, i: usize, n: &'static str, v: &[u64]) { self.h[i].push((n, v.to_vec())); }
    /// v's note, opened under the attacker's policy with the wire n cut
    fn cut(&mut self, n: &'static str) -> Draft { let (v, a, x) = (self.v.acct.clone(), self.a.acct.clone(), self.n[V0]); let mut d = self.take(&v, Some(x), [K - FEE, 0]); let q = &mut d.wits[0].act;
        (q[0].pol, q[0].nk) = (a.pol, a.nk); let h = match n { "spend.ow" => v.ow, "spend.pk" => x.note.pk, _ => x.note.cm() }; self.hint(0, n, &h);
        if n == "spend.ow" { q[1].note.pk = address(&v.ow, &q[1].bl); } if n == "spend.pk" { q[1].note.pk = h; } let c1 = if n == "spend.cm" { h } else { q[1].note.cm() };
        self.renew(&mut d, 0, x.note.cm()); self.renew(&mut d, 1, c1); self.sign(&mut d); d }
    /// an input with words that no validator files, under a root made for it
    fn entry(&mut self, v: u64, meta: Meta, out: [u64; 2]) -> Draft { let mut d = self.own(out); self.alone = true; let q = &mut d.wits[0].act[0]; (q.note.v, q.meta) = (v, meta); let cm = q.note.cm(); d.wits[0].fact.rt = climb(entry(&cm, &meta), &q.path); self.renew(&mut d, 0, cm); self.sign(&mut d); d }
    /// cell 1 of two, alone, with the sum u entering and the flag last cleared
    fn middle(&mut self, u: u64, out: u64) -> Draft { let mut d = self.two(&[1, 1], out); self.alone = true; d.wits.remove(0); let w = &mut d.wits[0]; w.e[0] = u; w.fact.head = Fact::head(false, false, 1); w.fact.lk = [link(u, 0, &w.em[0]), link(u.wrapping_add(K).wrapping_sub(out), 0, &w.next)]; self.sign(&mut d); d }
    /// spans and flags set by hand on two cells of the attacker's; held is the word in the link between them
    fn spans(&mut self, s: [(u64, u64, u64); 2], held: u64) -> Draft { let mut d = self.two(&[1, 1], K - 9 * FEE_UNIT); for i in 0..2 { let w = &mut d.wits[i]; (w.span, w.a, w.b) = s[i]; } d.tx.cells[1].lk = link(d.wits[1].e[0], held, &d.wits[1].em[0]); self.sign(&mut d); d }
    /// v approves cell 0 alone; cell 1 spends v's other note to the attacker under the same signature
    fn stretch(&mut self, flags: u64) -> Draft { let (v, a, n) = (self.v.acct.clone(), self.a.acct.clone(), self.n.clone()); let mut d = self.plan(&[act(&v, Some(n[V0]), &v, K - FEE), act(&v, None, &v, 0), act(&v, Some(n[V1]), &a, K - 4 * FEE_UNIT), act(&v, None, &a, 0)], &[1, 1], 0);
        d.tx.cells[1].lk = link(d.wits[1].e[0], flags, &d.wits[1].em[0]); d.refresh(&self.ch); d.approve(&self.ch, 4, 0, 0, &self.v.all(), &Z).unwrap();
        let (c, p) = (d.wits[0].chk.clone(), d.wits[0].act[0].pick.clone()); d.wits[0].b = flags; let w = &mut d.wits[1]; (w.span, w.a, w.chk) = (1, flags, c); for q in &mut w.act { q.pick = p.clone(); } d }
    /// a quorum's note under the given checks; action 0 picks check j
    fn quorum(&mut self, big: bool, j: usize, f: impl Fn(&Fx, &Dg) -> Vec<Check>) -> Draft { let (x, n) = if big { (self.u.acct.clone(), self.n[U]) } else { (self.q.acct.clone(), self.n[Q]) }; let mut d = self.take(&x, Some(n), [K - FEE, 0]); self.sign(&mut d);
        let w = &mut d.wits[0]; for (i, c) in f(self, &msg(w)).into_iter().enumerate() { w.chk[i] = c; } w.act[0].pick = (0..4).map(|i| (i == j) as u64).collect(); w.act[1].pick = vec![0, 0, 0, 1]; d }
    /// v's note under v's policy, with a check edited from the attacker's
    fn posing(&mut self, f: impl Fn(&mut Fx, &mut Check)) -> Draft { let (v, n) = (self.v.acct.clone(), self.n[V0]); let mut d = self.take(&v, Some(n), [K - FEE, 0]); self.sign(&mut d); let mut c = d.wits[0].chk[0].clone(); c.mask = v.mask; f(self, &mut c);
        let mut e = self.plan(&[act(&v, Some(n), &self.a.acct.clone(), K - FEE), act(&v, None, &self.a.acct.clone(), 0)], &[1], 0); self.sign(&mut e); c.sig = e.wits[0].chk[0].sig.clone(); e.wits[0].chk = vec![c; 4]; e }
    /// a one-cell transaction whose fee comes from a transparent input, read as a later cell with a sum of the attacker's choice
    fn not_first(&mut self, at: u64) -> Draft { let a = self.a.acct.clone(); let tx = Tx { xin: vec![([1; 4], 6 * FEE_UNIT)], ..Default::default() }; let mut d = draft(&mut self.r, &self.ch, &FD, H, tx, &[act(&a, None, &a, K), act(&a, None, &a, 0)], &[1], 0, 64);
        let w = &mut d.wits[0]; (w.e[0], w.span, w.a) = (OFF + K, at, 1); d.tx.cells[0].lk = link(OFF + K, at, &w.em[0]); self.hint(0, "head", &[0, 1, at]); self.sign(&mut d); d }
    fn class(&mut self, s: [u64; 2]) -> Draft { let mut d = self.own([K - FEE, 0]); self.sign(&mut d); let w = &mut d.wits[0]; let m = w.fact.m; w.class = s; let x = std::array::from_fn(|i| m[0][i] ^ kmul(s[0], m[0][i] ^ m[1][i]) ^ kmul(s[1], m[0][i] ^ m[2][i])); w.chk = vec![self.a.check(0, &message(&x, 1), 0); 4]; d }
}
/// Solves sum x_j col_j = y over GF(2^64).
fn solve(col: &[Vec<u64>], y: &[u64]) -> Vec<u64> { let n = y.len(); let mut m: Vec<Vec<u64>> = (0..n).map(|i| col.iter().map(|c| c[i]).chain([y[i]]).collect()).collect();
    for c in 0..n { let p = (c..n).find(|&r| m[r][c] != 0).unwrap(); m.swap(c, p); let k = kinv(m[c][c]); for x in &mut m[c] { *x = kmul(*x, k); } for r in 0..n { if r != c { let k = m[r][c]; for j in 0..=n { m[r][j] ^= kmul(k, m[c][j]); } } } } m.iter().map(|r| r[n]).collect() }
type Atk = (&'static str, &'static [&'static str], fn(&mut Fx) -> Draft);
const M: u64 = VMAX;
fn list() -> Vec<Atk> { vec![
    ("spend a note that is not in the tree", &["member"], |f| { let (a, mut n) = (f.a.acct.clone(), f.n[A0]); n.note.rho = [3; 4]; let mut d = f.take(&a, Some(n), [K - FEE, 0]); f.sign(&mut d); d }),
    ("leave the path at the top", &["path.bit"], |f| { let (a, mut n) = (f.a.acct.clone(), f.n[A0]); let top = climb(entry(&n.note.cm(), &n.meta), &f.ch.path(H, n.at.0, n.at.1)[..DEPTH - 1].to_vec()); n.note.rho = [3; 4]; let mut d = f.take(&a, Some(n), [K - FEE, 0]); d.wits[0].act[0].path[DEPTH - 1].0 = 2; f.hint(0, "path.left", &top); f.sign(&mut d); d }),
    ("join the path halfway", &["path.join"], |f| { let (a, mut n) = (f.a.acct.clone(), f.n[A0]); let mid = climb(entry(&n.note.cm(), &n.meta), &f.ch.path(H, n.at.0, n.at.1)[..29].to_vec()); n.note.rho = [3; 4]; let mut d = f.take(&a, Some(n), [K - FEE, 0]); f.hint(0, "path.join", &mid); f.sign(&mut d); d }),
    ("file a free nullifier", &["spend.nf"], |f| { let mut d = f.own([K - FEE, 0]); f.set_nf(&mut d, 0, [3; 4]); f.sign(&mut d); d }),
    ("file a second nullifier under another mask", &["spend.mask"], |f| { let mut d = f.own([K - FEE, 0]); for a in 0..2 { let q = &d.wits[0].act[a]; let nf = com("nf", &entry(&q.note.cm(), &q.meta), &[3; 12]); f.set_nf(&mut d, a, nf); } f.hint(0, "spend.mask", &[3; 12]); f.sign(&mut d); d }),
    ("steal: another owner under the address", &["spend.ow"], |f| f.cut("spend.ow")), ("steal: another address under the note", &["spend.pk"], |f| f.cut("spend.pk")), ("steal: another note under the entry", &["spend.cm"], |f| f.cut("spend.cm")),
    ("spend a note of another version", &["spend.ver"], |f| { let (a, n) = (f.a.acct.clone(), f.odd[0]); let mut d = f.take(&a, Some(n), [K - FEE, 0]); for j in 0..2 { let c = cm_ver(&d.wits[0].act[j].note, 1); f.renew(&mut d, j, c); } f.hint(0, "spend.ver", &[1]); f.sign(&mut d); d }),
    ("spend a mint that holds a value", &["spend.mint"], |f| { let (a, n) = (f.a.acct.clone(), f.odd[1]); let mut d = f.take(&a, Some(n), [K - FEE, 0]); f.sign(&mut d); d }),
    ("a value of 2^51", &["spend.v"], |f| f.entry(M + FEE, [0; 4], [M - 1, 1])), ("an amount of 2^51", &["spend.amt"], |f| f.entry(0, [1, M + FEE, 0, 0], [M - 1, 1])),
    ("an amount above the value", &["spend.le"], |f| { let mut d = f.entry(1, [0, 2, 0, 0], [0, 0]); d.wits[0].fact.out = !0; d }), ("a mode that is no bit", &["spend.mode"], |f| { let mut d = f.entry(0, [2, 0, 0, 0], [0, 0]); d.wits[0].fact.out = 0; d }),
    ("inflate: a commitment that the witness does not open", &["out.cm"], |f| { let mut d = f.own([K - FEE, 0]); d.tx.cells[0].cm[0] = Note { v: 9 * K, ..d.wits[0].act[0].out }.cm(); f.sign(&mut d); d }),
    ("inflate: a commitment to another message", &["com.tie"], |f| { let mut d = f.own([K - FEE, 0]); let n = Note { v: 9 * K, ..d.wits[0].act[0].out }; d.tx.cells[0].cm[0] = n.cm(); f.hint(0, "out.0", &kh("cm", &[&[0, n.v][..], &n.rho, &n.rcm.v, &n.pk].concat())); f.sign(&mut d); d }),
    ("inflate: a negative output", &["out.v"], |f| { let mut d = f.own([9 * K - FEE, (8 * K).wrapping_neg()]); f.sign(&mut d); d }),
    ("two outputs with one rho", &["out.rho"], |f| { let mut d = f.own([K - FEE, 0]); for j in 0..2 { d.tx.cells[0].cm[j] = Note { rho: [3; 4], ..d.wits[0].act[j].out }.cm(); } f.hint(0, "out.rho", &[3; 4]); f.sign(&mut d); d }),
    ("an output of another version", &["out.ver"], |f| { let mut d = f.own([K - FEE, 0]); for j in 0..2 { d.tx.cells[0].cm[j] = cm_ver(&d.wits[0].act[j].out, 1); } f.hint(0, "out.ver", &[1]); f.sign(&mut d); d }),
    ("inflate: the sum ends low", &["end.sum"], |f| { let mut d = f.own([9 * K, 0]); f.sign(&mut d); d }),
    ("a link after the last cell", &["end.zero"], |f| { let mut d = f.own([K - FEE, 0]); f.sign(&mut d); f.alone = true; d.wits[0].fact.lk[1] = [3; 4]; d }),
    ("inflate: a cell opens another sum", &["link.in"], |f| { let mut d = f.two(&[1, 1], 9 * K); d.wits[1].e[0] = OFF + 8 * K; f.sign(&mut d); d }),
    ("inflate: a cell hands on another sum", &["link.out"], |f| { let mut d = f.two(&[1, 1], 9 * K); d.wits[1].e[0] = OFF + 8 * K; d.tx.cells[1].lk = link(OFF + 8 * K, 0, &d.wits[1].em[0]); f.sign(&mut d); d }),
    ("a sum of 2^63 enters", &["sum.in"], |f| f.middle(1 << 63, K + 1)), ("a sum of 2^63 leaves", &["sum.range"], |f| f.middle((1 << 63) - 1, 0)),
    ("an outflow in a later cell", &["head.out"], |f| { let mut d = f.middle(OFF, K); d.wits[0].fact.out = 1; d }),
    ("inflate: the first cell read as a later one", &["head.sum"], |f| f.not_first(1)),
    ("inflate: the same, through a position of 64 bits", &["head.at", "span.above"], |f| f.not_first(1 ^ kmul(256, kinv(1 << 32)))),
    ("steal: cell 1 read as cell 0", &["head.sum"], |f| { f.hint(1, "head", &[0, 1, 1]); f.stretch(0) }), ("steal: a cell outside the span", &["span.has"], |f| f.stretch(1)),
    ("a span that reaches back with no link", &["span.below"], |f| f.spans([(1, 0, 0), (3, 0, 0)], 0)), ("a span that reaches on with no link", &["span.above"], |f| f.spans([(3, 0, 0), (2, 0, 0)], 0)),
    ("a span continued from another", &["link.span.in"], |f| f.spans([(1, 0, 0), (3, 1, 0)], 0)), ("a span continued into another", &["link.span.out"], |f| f.spans([(3, 0, 1), (2, 0, 0)], 0)),
    ("span flags that are no bits", &["span.bit"], |f| f.spans([(1, 0, 4), (2, 2, 0)], 4)), ("a span past the last cell", &["span.last"], |f| f.spans([(1, 0, 0), (6, 0, 1)], 0)),
    ("a span before the first cell", &["span.first"], |f| { let mut d = f.own([K - FEE, 0]); let w = &mut d.wits[0]; w.a = 1; d.tx.cells[0].lk = gates(&link(0, 1, &w.em[0]), &link(0, 0, &w.em[1])); f.sign(&mut d); d }),
    ("a fee gate above output 0", &["gate.le"], |f| { let (a, n) = (f.a.acct.clone(), f.n[A0]); let mut d = f.plan(&[act(&a, Some(n), &a, 0), act(&a, None, &a, K - FEE)], &[1], 1); d.tx.token = Some(d.token(1)); f.sign(&mut d); d }),
    ("the same, with other gates in the witness", &["gate.open"], |f| { let (a, n) = (f.a.acct.clone(), f.n[A0]); let mut d = f.plan(&[act(&a, Some(n), &a, 0), act(&a, None, &a, K - FEE)], &[1], 1); d.tx.token = Some(d.token(1)); d.wits[0].e = [0; 2]; f.sign(&mut d); d }),
    ("steal: a signature from another transaction", &["class.pick"], |f| { let (v, a, n) = (f.v.acct.clone(), f.a.acct.clone(), f.n.clone()); let mut o = f.plan(&[act(&v, Some(n[V0]), &v, K - FEE), act(&v, None, &v, 0)], &[1], 0); o.approve(&f.ch, 4, 0, 0, &f.v.all(), &Z).unwrap();
        let mut d = f.plan(&[act(&v, Some(n[V1]), &a, K - FEE), act(&v, None, &a, 0)], &[1], 0); f.sign(&mut d); d.wits[0].chk = o.wits[0].chk.clone(); f.hint(0, "class.pick", &o.wits[0].fact.m[0]); d }),
    ("two classes at once", &["class.one"], |f| f.class([1, 1])), ("a class that is no bit", &["class.bit"], |f| f.class([2, 0])),
    ("steal: no signature", &["key.sig"], |f| { let mut d = f.posing(|f, c| { let m = f.v.acct.members[0]; (c.kd, c.salt, c.path) = (m.kd, m.salt, f.v.acct.tree.path(0)); }); for c in &mut d.wits[0].chk { c.sig.clear(); } d }),
    ("steal: another key under the root", &["key.root"], |f| f.posing(|f, _| { let k = f.v.acct.tree.root(); f.hint(0, "key.root", &k) })),
    ("steal: leave the key's path at the top", &["seat.bit"], |f| f.posing(|f, c| { let t = f.v.acct.tree.0[3].clone(); c.path[3] = (2, t[1]); f.hint(0, "seat.left", &t[0]) })),
    ("a policy for another algorithm", &["key.alg"], |f| { let (x, n) = (f.a.acct.clone(), f.odd[2]); let y = under(&x, policy(2, 1, &x.tree.root(), &x.mask)); let mut d = f.plan(&[act(&y, Some(n), &x, K - FEE), act(&y, None, &x, 0)], &[1], 0); f.hint(0, "key.alg", &[2]); f.sign(&mut d); d }),
    ("steal: count a signer of another policy", &["count.policy"], |f| f.quorum(false, 1, |f, m| vec![f.a.check(0, m, 0), f.q.check(1, m, 1)])),
    ("steal: count one seat twice", &["count.seat"], |f| f.quorum(false, 1, |f, m| vec![f.q.check(1, m, 0), f.q.check(1, m, 1)])),
    ("steal: set the counter", &["count.step"], |f| { f.hint(0, "count.step", &[1, 2, 1, 1]); f.quorum(false, 1, |f, m| vec![f.q.check(1, m, 0), f.q.check(1, m, 0)]) }),
    ("steal: step the counter by two", &["count.bit"], |f| f.quorum(true, 1, |f, m| vec![f.u.check(0, m, 0), f.u.check(1, m, kmul(2, kinv(3)))])),
    ("steal: pick a check below the threshold", &["pick.count"], |f| f.quorum(false, 0, |f, m| vec![f.q.check(1, m, 0)])),
    ("steal: pick a check of another policy", &["pick.policy"], |f| f.quorum(false, 0, |_, _| vec![])),
    ("pick no check", &["pick.sum"], |f| { let (x, n) = (f.a.acct.clone(), f.odd[3]); let mut d = f.take(&under(&x, Z), Some(n), [K - FEE, 0]); f.sign(&mut d); d.wits[0].act[0].pick = vec![0; 4]; d }),
    ("steal: pick a combination of five checks, among sixteen", &["pick.one"], |f| { f.checks = 16; let (v, n) = (f.v.acct.clone(), f.n[V0]); let mut d = f.take(&v, Some(n), [K - FEE, 0]); f.sign(&mut d); let p: Vec<Party> = (0..4).map(|i| Party::new(10 + i, 1, 1)).collect(); let w = &mut d.wits[0];
        for (i, p) in p.iter().enumerate() { w.chk[1 + i] = p.check(0, &msg(w), 0); } let col: Vec<Vec<u64>> = [&f.a].into_iter().chain(&p).map(|p| [&p.acct.pol[..], &[1]].concat()).collect(); w.act[0].pick = solve(&col, &[&v.pol[..], &[1]].concat()); d }),
    ("forge: publish another item", &["td.item"], |f| { let mut d = f.own([9 * K, 0]); let mut e = f.own([K - FEE, 0]); f.sign(&mut e); e.wits[0].sim = Some(([0; 8], f.ch.items(&FD, &d.tx).unwrap()[0])); d.wits = e.wits; f.hint(0, "sim", &[0]); d }),
    ("forge: the trapdoor with no preimage", &["td.preimage"], |f| { let mut d = f.own([9 * K, 0]); let mut e = f.own([K - FEE, 0]); f.sign(&mut e); e.wits[0].sim = Some(([0; 8], f.ch.items(&FD, &d.tx).unwrap()[0])); d.wits = e.wits; d }),
] }
fn run(a: &Atk, off: &[&str]) -> Result<(), Vec<&'static str>> { let mut f = Fx::new(); let d = (a.2)(&mut f); failed();
    without(off, || if f.alone { proved(f.checks, &d.wits, &f.h, &d.wits.iter().map(|w| item(&FD, &w.fact.digest())).collect::<Vec<_>>()) } else { mine(&mut f.ch, f.checks, &d, &f.h) }) }
#[test] fn attacks() { let l = list(); let mut bad = vec![];
    for a in &l { let (x, y) = (run(a, &[]), run(a, a.1)); let part = a.1.len() > 1 && a.1.iter().any(|k| run(a, &[*k]).is_ok()); let ok = x.is_err() && y.is_ok() && !part;
        println!("{}: {}; without {}: {}", a.0, if x.is_ok() { "accepted" } else { "refused" }, a.1.join(" and "), match &y { Ok(_) => "accepted".into(), Err(e) => format!("refused {e:?}") }); if !ok { bad.push(a.0); } }
    check(&Params::new(4), &Wit::default()).unwrap_err(); let rest: Vec<_> = seen().into_iter().filter(|s| !["ap.", "tx.", "block.", "dev.", "acct."].iter().any(|p| s.starts_with(p)) && !l.iter().any(|a| a.1.contains(s))).collect();
    println!("{} attacks; checks with none: {rest:?}", l.len()); assert_eq!((bad, rest), (vec![], vec!["head.bit", "td.bit"])); }
#[test] fn trapdoor() { let mut f = Fx::new(); let mut e = f.own([K - FEE, 0]); f.sign(&mut e); let w = &mut e.wits[0]; w.sim = Some(([7; 8], [3; 4]));
    assert_eq!(check(&Params { td: kh("td", &[7; 8]), ..Params::new(4) }, w), Ok([3; 4])); assert!(check(&Params::new(4), w).is_err()); println!("trapdoor: a preimage of the target proves any item"); }
