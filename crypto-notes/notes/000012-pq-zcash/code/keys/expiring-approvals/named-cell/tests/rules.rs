//! The rules of Section 3 on the prototype's ledger, at L = 64 and P = 1,024. With PROOFS=real every cell gets a real signature check and proof.
use base::*;
use cell::{kit::*, ledger::*, objects::*, proofs::Ideal, signature::Sigs, tx::X};
use named_cell::{chain::*, relation::{self, Wit}};
use prover::field::kinv;

const K: u64 = 1_000_000;
type R = Result<(), Vec<E>>;
type Rows = Vec<([u64; 2], u64, Option<Approval>)>;
/// v: a single account; q: 2 of 5; a: the payee. Notes n: v v q q. The chain is at height 2P + 13, so the newest anchor is x = 2P.
struct Fx<'a> { w: World<'a>, ps: &'a Proofs, v: &'a Acct, q: &'a Acct, a: &'a Acct, n: Vec<Held> }
const X0: u64 = 2 * P;
impl Fx<'_> {
    fn to(&mut self, tip: u64) { let t = self.w.c.tip(); self.w.skip(tip - t); }
    /// m cells that spend note k of x and pay a, under one scope
    fn draft(&mut self, x: &Acct, k: usize, m: usize) -> (Draft, [u64; 2]) {
        let v: Vec<_> = (0..2 * m).map(|i| (x, (i == 0).then_some(self.n[k]), self.a, if i == 0 { K } else { 0 })).collect();
        let d = self.w.draft(X::default(), &v); let cap = self.w.phi(&d); (d, scope(0, 2 * m as u16 - 1, cap))
    }
    /// key k of x approves, naming block x of the present chain
    fn ok(&self, x: &Acct, k: usize, d: &Draft, sc: &[u64; 2], c: u64, at: u64) -> Option<Approval> { Some(approve(self.w.ps.sigs(), &x.keys[k], &d.sh, sc, c, at, &self.w.c.hash(at))) }
    /// prove at anchor h and mine at height y
    fn send(&mut self, d: &mut Draft, rows: &Rows, h: u64, y: u64, edit: &dyn Fn(usize, &mut Wit)) -> R {
        self.to(y - 1); let x = witnesses(&mut self.w, d, h, rows, edit);
        let q = x.iter().map(|x| self.ps.prove(&self.w.c.p, self.w.ps.sigs(), x)).collect::<Result<Vec<_>, _>>()?;
        mine(&mut self.w, self.ps, &d.tx, &q).map_err(|e| vec![e])
    }
    /// a single payment approved now on block at, proved at h and mined at y
    fn single(&mut self, at: u64, h: u64, y: u64) -> R { let (mut d, s) = self.draft(self.v, 0, 1); let r = vec![(s, 1, self.ok(self.v, 0, &d, &s, 0, at)), (s, 0, None)]; self.send(&mut d, &r, h, y, &|_, _| ()) }
    /// q's keys 0 and 1 approve with (class, height); the second approval is given at tip y - 1
    fn pair(&mut self, p: [(u64, u64); 2], h: u64, y: u64) -> R {
        let (mut d, s) = self.draft(self.q, 2, 1); let first = self.ok(self.q, 0, &d, &s, p[0].0, p[0].1); self.to(y - 1);
        let r = vec![(s, 1, first), (s, 0, self.ok(self.q, 1, &d, &s, p[1].0, p[1].1))]; self.send(&mut d, &r, h, y, &|_, _| ())
    }
}
fn run(off: &[E], f: &dyn Fn(&mut Fx) -> R) -> R {
    let real = std::env::var("PROOFS").is_ok_and(|x| x == "real");
    let p = Params { max_stamps: 1 << 18, ..Params::new(1, false) }; let mut id = Ideal::new(&p); if real { id.sg = Sigs::new("ap"); }
    let sg = &id.sg; let (v, q, a) = (Acct::new(sg, 1, 1, 1), Acct::new(sg, 2, 2, 5), Acct::new(sg, 3, 1, 1));
    let mut w = World::new(&id, NfSet::default(), 5); let n = w.mint(&[(&v, K), (&v, K), (&q, K), (&q, K)]); w.skip(X0 + 13 - w.c.tip());
    without(off, || { let ps = if real { Proofs::real(&p, sg, SHAPE_SMALL) } else { Proofs::ideal() }; f(&mut Fx { w, ps: &ps, v: &v, q: &q, a: &a, n }) })
}
fn show(r: &R) -> String { match r { Ok(()) => "accepted".into(), Err(e) => format!("refused ({})", e.join(", ")) } }
/// runs the cases in parallel and prints them in order
fn cases(l: Vec<(String, bool, Vec<E>, Box<dyn Fn(&mut Fx) -> R + Sync>)>) {
    use rayon::prelude::*;
    let o: Vec<R> = l.par_iter().map(|c| run(&c.2, &*c.3)).collect();
    for (c, r) in l.iter().zip(&o) { println!("{}: {}", c.0, show(r)); }
    for (c, r) in l.iter().zip(&o) { assert_eq!(r.is_ok(), c.1, "{}", c.0); }
}
macro_rules! case { ($n:expr, $ok:expr, $f:expr) => { ($n.to_string(), $ok, vec![], Box::new($f) as Box<dyn Fn(&mut Fx) -> R + Sync>) } }

/// Theorem 1(a) and Proposition 6(b) at their edges.
#[test] fn windows() { println!(); cases(vec![
    case!("quick on x, anchor x, height x+14", true, |f: &mut Fx| f.single(X0, X0, X0 + 14)),
    case!("quick on x, anchor x+8, height x+W0", true, |f: &mut Fx| f.single(X0, X0 + 8, X0 + W0)),
    case!("quick on x, anchor x+8, height x+W0+1", false, |f: &mut Fx| f.single(X0, X0 + 8, X0 + W0 + 1)),
    case!("quick on x, anchor x+16, height x+27", false, |f: &mut Fx| f.single(X0, X0 + 16, X0 + 27)),
    case!("quick on x+8 (mined, above the newest anchor), anchor x, height x+14", false, |f: &mut Fx| f.single(X0 + 8, X0, X0 + 14)),
    case!("quick on x-8, anchor x-8, below 2P", false, |f: &mut Fx| f.single(X0 - 8, X0 - 8, X0 + 14)),
    case!("two quick, on x and x+8, anchor x+8", true, |f: &mut Fx| f.pair([(0, X0), (0, X0 + 8)], X0 + 8, X0 + 19)),
    case!("slow on x, quick at anchor x+P", true, |f: &mut Fx| f.pair([(1, X0), (0, X0 + P)], X0 + P, X0 + P + 11)),
    case!("slow on x, quick at anchor x+2P-8, height x+W1", true, |f: &mut Fx| f.pair([(1, X0), (0, X0 + 2 * P - 8)], X0 + 2 * P - 8, X0 + W1)),
    case!("slow on x, quick at anchor x+2P-8, height x+W1+1", false, |f: &mut Fx| f.pair([(1, X0), (0, X0 + 2 * P - 8)], X0 + 2 * P - 8, X0 + W1 + 1)),
    case!("slow on x, quick at anchor x+2P", false, |f: &mut Fx| f.pair([(1, X0), (0, X0 + 2 * P)], X0 + 2 * P, X0 + 2 * P + 11)),
    case!("slow in cell 0, quick in cell 1", true, |f: &mut Fx| { let (mut d, s) = f.draft(f.q, 2, 2); let r = vec![(s, 1, f.ok(f.q, 0, &d, &s, 1, X0)), (s, 0, None), (s, 0, None), (s, 0, f.ok(f.q, 3, &d, &s, 0, X0))]; f.send(&mut d, &r, X0, X0 + 14, &|_, _| ()) }),
    case!("the same payment twice", false, |f: &mut Fx| { let (mut d, s) = f.draft(f.v, 0, 1); let r = vec![(s, 1, f.ok(f.v, 0, &d, &s, 0, X0)), (s, 0, None)]; f.send(&mut d, &r, X0, X0 + 14, &|_, _| ()).unwrap(); f.send(&mut d, &r, X0 + 8, X0 + 19, &|_, _| ()) }),
]); }

/// Each attack is refused, and is accepted once the named check is deleted.
#[test] fn attacks() {
    let l: Vec<(&str, E, fn(&mut Fx) -> R)> = vec![
        ("a fork replaces the named block", "tag.hash", |f| { let (mut d, s) = f.draft(f.v, 0, 1); let r = vec![(s, 1, f.ok(f.v, 0, &d, &s, 0, X0)), (s, 0, None)]; f.w.c.reorg(X0 - 1).unwrap(); f.send(&mut d, &r, X0, X0 + 14, &|_, _| ()) }),
        ("a block not yet mined is named", "tag.hash", |f| { let (mut d, s) = f.draft(f.v, 0, 1); let ap = approve(f.w.ps.sigs(), &f.v.keys[0], &d.sh, &s, 0, X0 + 800, &[7; 4]); f.send(&mut d, &vec![(s, 1, Some(ap)), (s, 0, None)], X0 + 800, X0 + 811, &|_, _| ()) }),
        ("a quick approval is used as a slow one", "tag.class", |f| f.pair([(0, X0), (0, X0 + 800)], X0 + 800, X0 + 811)),
        ("two slow approvals close a range", "close.quick", |f| f.pair([(1, X0), (1, X0)], X0 + 800, X0 + 811)),
        ("two slow approvals end a run", "run.quick", |f| { let (q, a) = (f.q, f.a); let mut d = f.w.draft(X::default(), &[(q, Some(f.n[2]), a, K), (q, None, a, 0), (a, None, a, 0), (a, None, a, 0)]); let s = scope(0, 3, f.w.phi(&d));
            let r = vec![(s, 1, f.ok(q, 0, &d, &s, 1, X0)), (s, 0, f.ok(q, 1, &d, &s, 1, X0)), (s, 1, f.ok(a, 0, &d, &s, 0, X0)), (s, 0, None)]; f.send(&mut d, &r, X0, X0 + 14, &|_, _| ()) }),
        ("the quick bit is dropped from a link", "in.open", |f| { let (mut d, s) = f.draft(f.q, 2, 2); let r = vec![(s, 1, f.ok(f.q, 0, &d, &s, 1, X0)), (s, 0, f.ok(f.q, 1, &d, &s, 1, X0)), (s, 0, None), (s, 0, None)]; f.send(&mut d, &r, X0, X0 + 14, &|i, w| if i == 1 { w.lin.fl ^= 2 }) }),
        // One key of the 2-of-5 account signs at action 1 with c = 2^8 / 2 in the field. The quick field becomes 2^8, and cancels nu = 1 in the flag word of the link.
        ("one leaked key spends alone, with c not a bit", "pick.c.bit", |f| { let (mut d, s) = f.draft(f.q, 2, 2); let c = prover::field::kmul(1 << 8, kinv(2)); let ds = digests(&f.w.c, &d.sh, X0);
            let dk: Dg = std::array::from_fn(|i| ds[0][i] ^ prover::field::kmul(c, ds[0][i] ^ ds[2][i])); let (m, k) = (msg(&dk, &s), &f.q.keys[0]); let ap = Approval { ak: k.ak, c: 0, x: X0, msg: m, sig: f.w.ps.sigs().sign(k, &m, &Z) };
            f.send(&mut d, &vec![(s, 1, None), (s, 0, Some(ap)), (s, 0, None), (s, 0, None)], X0, X0 + 14, &|i, w| if i == 0 { w.pick[1] = (c, 0) }) }),
        ("a signature on a mix of d_0 and d_1, with j not a bit", "pick.j.bit", |f| { let (mut d, s) = f.draft(f.v, 0, 1); let ds = digests(&f.w.c, &d.sh, X0);
            let dk: Dg = std::array::from_fn(|i| ds[0][i] ^ prover::field::kmul(2, ds[0][i] ^ ds[1][i])); let (m, k) = (msg(&dk, &s), &f.v.keys[0]); let ap = Approval { ak: k.ak, c: 0, x: X0, msg: m, sig: f.w.ps.sigs().sign(k, &m, &Z) };
            f.send(&mut d, &vec![(s, 1, Some(ap)), (s, 0, None)], X0, X0 + 14, &|_, w| w.pick[0] = (0, 2)) }),
        ("an approval of another sighash", "row.sh", |f| { let (d0, s) = f.draft(f.v, 1, 1); let ap = f.ok(f.v, 0, &d0, &s, 0, X0); let old = digests(&f.w.c, &d0.sh, X0)[0]; let (mut d, _) = f.draft(f.v, 0, 1); f.send(&mut d, &vec![(s, 1, ap), (s, 0, None)], X0, X0 + 14, &|_, w| for a in &mut w.a { a.hook = old }) }),
        ("a scope with bits above hi", "scope.sc.range", |f| { let (mut d, mut s) = f.draft(f.v, 0, 1); s[0] |= 1 << 24; let r = vec![(s, 1, f.ok(f.v, 0, &d, &s, 0, X0)), (s, 0, None)]; f.send(&mut d, &r, X0, X0 + 14, &|_, _| ()) }),
    ];
    println!(); cases(l.into_iter().flat_map(|(n, off, f)| [case!(n, false, f), { let mut c = case!(format!("{n}, without {off}"), true, f); c.2 = vec![off]; c }]).collect());
}

/// A list of proofs of the wrong form is refused.
#[test] fn forms() {
    let with = |f: &mut Fx, edit: fn(&mut Vec<Vec<u64>>)| { let (mut d, s) = f.draft(f.v, 0, 2); let r = vec![(s, 1, f.ok(f.v, 0, &d, &s, 0, X0)), (s, 0, None), (s, 0, None), (s, 0, None)];
        let x = witnesses(&mut f.w, &mut d, X0, &r, &|_, _| ()); let mut q = x.iter().map(|x| f.ps.prove(&f.w.c.p, f.w.ps.sigs(), x)).collect::<Result<Vec<_>, _>>()?; edit(&mut q); mine(&mut f.w, f.ps, &d.tx, &q).map_err(|e| vec![e]) };
    println!(); cases(vec![case!("two cells, two proofs", true, move |f: &mut Fx| with(f, |_| ())), case!("two cells, no proof", false, move |f: &mut Fx| with(f, |q| q.clear())),
        case!("two cells, one proof a word short", false, move |f: &mut Fx| with(f, |q| { q[0].pop(); }))]);
}

/// Proposition 6(a), on the prototype's own relation: a deadline 2,000 blocks ahead is signed now and used then.
#[test] fn deadline_has_no_limit_of_its_own() {
    let p = Params::new(1, false); let id = Ideal::new(&p); let a = Acct::new(&id.sg, 1, 1, 1); let mut w = World::new(&id, NfSet::default(), 5); let n = w.mint(&[(&a, K)]);
    let mut d = w.draft(X::default(), &[(&a, Some(n[0]), &a, K), (&a, None, &a, 0)]); let (now, dl) = (w.c.tip(), (w.c.tip() + 2000) / 8 * 8);
    let sc = Scope { lo: 0, hi: 1, d: dl as u32, cap: w.phi(&d) }; let ap = w.approve(&d, sc, &a, &[0]); w.skip(dl - 1 - now);
    let c = w.c.ctx(dl - LIFE).unwrap(); let q = w.acts(&d, &c, &[sc], &ap).unwrap(); let x = w.wits(&mut d, &c, &q); let s = w.prove(&x).unwrap(); let r = w.mine(vec![], &[d.tx.clone()], &s);
    println!("\ndeadline rule, approved at tip {now}, mined at {}: {}", w.c.tip(), if r.is_ok() { "accepted" } else { "refused" }); r.unwrap();
}

/// The two relations have the same named checks, but for those listed.
#[test] fn checks() {
    let p = Params::new(1, false);
    let names = |named: bool| { let p = p.clone(); std::thread::spawn(move || { if named { let _ = relation::check(&p, &Sigs::Ideal, &Default::default()); } else { let _ = cell::relation::check(&p, &Sigs::Ideal, &Default::default()); } seen() }).join().unwrap() };
    let (old, new) = (names(false), names(true)); let only = |a: &[E], b: &[E]| a.iter().copied().filter(|x| !b.contains(x)).collect::<Vec<_>>();
    println!("\nchecks: {} under the deadline rule, {} with a named block; dropped {:?}; added {:?}", old.len(), new.len(), only(&old, &new), only(&new, &old));
    assert_eq!(only(&old, &new), ["x.h", "scope.deadline", "scope.deadline.max"]); assert_eq!(only(&new, &old), ["pick.c.bit", "pick.j.bit", "run.quick", "close.quick"]);
}
