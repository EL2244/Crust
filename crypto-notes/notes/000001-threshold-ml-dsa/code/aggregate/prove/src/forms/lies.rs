//! Lies against the circuits of outer and middle proofs. A run on values ignores its own verdicts, and the placed
//! matrices alone judge the witness that it leaves. Each lie has a twin that tells the truth.
use crate::forms::common::*;
use crate::forms::pinned::*;
use crate::lattice::inner::system::InnerSystem;
use crate::lattice::set::{PK_BYTES, SIG_BYTES};
use crate::outer::context::{Circuit, Ctx, Native, Out, Trace, Wit, WitRecord};
use crate::outer::field::{E, ED};
use crate::outer::fold::Begun;
use crate::outer::hash::SALT_WORDS;
use crate::outer::system::{Claim, System, SystemProve};
#[cfg(not(feature = "module"))]
use crate::outer::{fold::AccProver, system::Format};
use crate::{LIE, Lie};
use mldsa::Set::MlDsa65;
use rayon::prelude::*;
use std::collections::HashMap;
use std::sync::Mutex;

/// A change of the words of a fold.
#[cfg(not(feature = "module"))]
type Change<'a> = dyn Fn(&mut Vec<u64>) + Sync + 'a;
const SIGMA: [u64; 7] = [1, 2, 3, 4, 5, 64, 7];

fn signed(n: u8, message: &[u8]) -> (Vec<[u8; PK_BYTES]>, Vec<[u8; SIG_BYTES]>) {
    let made = |i| {
        let (mut pk, mut sk, mut sig) = ([0; PK_BYTES], vec![0; MlDsa65.sk_len()], [0; SIG_BYTES]);
        assert!(mldsa::sign::keygen(MlDsa65, &[i; 32], &mut pk, &mut sk));
        assert!(mldsa::sign::sign(MlDsa65, &sk, &[], message, &[0; 32], &mut sig));
        (pk, sig)
    };
    (0..n).map(made).unzip()
}
/// The value of row x of matrix s on the witness.
fn value(c: &Circuit, t: &Trace, s: usize, x: usize) -> E {
    match x < c.mats[s].rows() {
        true => c.mats[s].row(x).iter().fold(E::ZERO, |a, (y, e)| a + e.mul_k(t.w[t.lay.phys(*y as usize)])),
        false => E::ZERO,
    }
}
/// The count of rows that fail on the witness. Of each 32 rows, the first 16 hold a product each and the others
/// one sum of products, and the fourth matrix gives zero.
fn failing(c: &Circuit, t: &Trace) -> usize {
    let at = |s, x| value(c, t, s, x);
    let rows = c.mats.iter().map(|m| m.rows()).max().unwrap();
    let gap = |x: usize| at(0, x) * at(1, x) + at(2, x);
    let gaps = |x: usize| {
        let sum = (x + 16..x + 32).fold(E::ZERO, |a, x| a + gap(x));
        let all = (x..x + 16).map(gap).chain([sum]).chain((x..x + 32).map(|x| at(3, x)));
        all.filter(|g| !g.is_zero()).count()
    };
    (0..rows.div_ceil(32)).into_par_iter().map(|h| gaps(32 * h)).sum()
}
fn rows_hold(c: &Circuit, t: &Trace) -> bool {
    failing(c, t) == 0
}
/// What a prover makes under a lie.
fn lying<T>(lie: Lie, prove: impl FnOnce() -> T) -> T {
    LIE.set(lie);
    let made = prove();
    LIE.set(Lie::None);
    made
}
fn run(sys: &System, ty: usize, f: impl FnOnce(&mut Wit)) -> Trace {
    // SAFETY: the circuit is as its system placed it, and each caller runs that circuit's own code.
    let mut c = unsafe { Wit::new(&sys.circs()[ty]) };
    f(&mut c);
    Trace { err: None, ..c.finish() }
}
#[cfg(not(feature = "module"))]
/// The accumulated claim in the statement of a trace.
fn accumulated(sys: &System, t: &Trace) -> Claim<E> {
    let (n, word) = (sys.st.vars(), |i: usize| t.w[t.lay.phys(t.lay.stmt(i))]);
    let el = |j: usize| E(core::array::from_fn(|i| word(Format::acc_word(j) + i)));
    ((0..n).rev().map(el).collect(), el(n))
}
#[cfg(not(feature = "module"))]
/// A prover of the fold that goes on whatever the claims are, and then changes its words.
fn fold<'a>(on: &'a System, change: &'a Change) -> impl AccProver + 'a {
    move |x: &[Claim<E>], mut b: Begun| {
        on.fold_plan().prove_fixed(x, b.fixed, &mut b.tr);
        change(&mut b.tr.out);
        b.tr.out
    }
}
#[cfg(not(feature = "module"))]
/// Whether a verifier would take the run: its rows hold, and so does the claim that it leaves on the tables.
fn taken(sys: &System, ty: usize, on: &System, t: &Trace) -> bool {
    let (point, value) = accumulated(on, t);
    rows_hold(&sys.circs()[ty], t) && on.table_value_fast(&point) == value
}
#[cfg(not(feature = "module"))]
/// A fold whose first round is changed, and whose last value is true at the point that the rounds then give.
fn a_false_fold_is_refused(sys: &System, ty: usize, on: &System, go: &dyn Fn(&Change) -> Trace) {
    assert!(taken(sys, ty, on, &go(&|_| ())), "the twin");
    let (point, _) = accumulated(on, &go(&|w| w[0] ^= 1));
    let value = on.table_value_fast(&point);
    let t = go(&|w| {
        w[0] ^= 1;
        let at = w.len() - ED;
        w[at..].copy_from_slice(&value.0)
    });
    assert!(accumulated(on, &t) == (point, value) && !taken(sys, ty, on, &t))
}
/// The changes of an inner proof: its bitmap, message, commitment, and one word in each stretch of the proof.
fn changes(inner: &InnerWitness, steps: usize) -> Vec<InnerWitness> {
    let with = |f: &dyn Fn(&mut InnerWitness)| {
        let mut x = inner.clone();
        f(&mut x);
        x
    };
    let mut all =
        vec![with(&|x| x.bits[0] ^= 6), with(&|x| x.bits[3] ^= 1 << 63), with(&|x| x.lanes[0] ^= 1)];
    all.extend([0, 1, inner.com.len() - 1].map(|i| with(&|x| x.com[i] ^= 1)));
    let n = inner.proof.len();
    all.extend((0..=steps).map(|k| with(&|x| x.proof[k * (n - 1) / steps] ^= 1 << (k % 64))));
    all
}

#[test]
fn two_layers() {
    use crate::forms::messages::slots;
    use crate::forms::two_layer::*;
    let q = pinned_two_layer(Class { lc: 8, ln: 8 }).unwrap().remove(0);
    let ((pks, sigs), salt) = (signed(3, b"m"), salt_of(&SIGMA));
    let mut s = InnerSystem::registered(8);
    s.set_salt(&salt);
    s.set_each();
    let table = key_table(&s, &pks.iter().collect::<Vec<_>>(), &SIGMA).unwrap();
    let m = aggregate_verify::Message::new(b"", b"m").unwrap();
    let words: [u64; LANES] = *aggregate_verify::prover::words_of(&m);
    // The circuit takes the digest as given, and the verifier computes it.
    let (held, digest) = (slots([words; 2]), [9; 7]);
    let mut inner = prove_inner_each(&s, &table, &[0, 2], &[&sigs[0], &sigs[2]], &digest, &held, 0).unwrap();
    let version = crate::api::TWO_LAYER;
    let limbs = |x: &[E]| x.iter().map(|e| e.0).collect::<Vec<_>>();
    let value = |slot: &[E], row: &[E]| {
        E(aggregate_verify::prover::message_table_value(version, &[&m, &m], &limbs(slot), &limbs(row))
            .unwrap())
    };
    inner.lanes = [&digest[..], &check_inner_each(&s, &salt, &digest, &inner, value).unwrap().0].concat();
    let (key, tables) = (q.at(ParamSet::Small).unwrap().2, [&held[..]]);
    let bits = message_table(&q.base.sys, &tables);
    let folded = |inner: &InnerWitness, salt: &[u64; 7], change: u64| {
        let mut sums = true;
        let prover = |x: &[Claim<E>], mut b: Begun| {
            sums = q.sys.fold_plan().prove_with(x, b.fixed, Some(&bits), &mut b.tr).is_some();
            b.tr.out[0] ^= change;
            b.tr.out
        };
        let w = Witness::filled(1, salt, vec![inner.clone()]);
        let t = run(&q.sys, 0, |c| circuit(c, q.form.class, 1, &q.base, key, &w, prover));
        (rows_hold(&q.sys.circs()[0], &t), sums)
    };
    let holds = |inner: &InnerWitness, salt: &[u64; 7]| folded(inner, salt, 0);
    assert_eq!(holds(&inner, &salt), (true, true));
    assert!(!folded(&inner, &salt, 1).0, "a false round of the fold");
    for (i, lie) in changes(&inner, 24).iter().enumerate() {
        assert!(!holds(lie, &salt).0, "change {i}")
    }
    assert!(!holds(&inner, &[2; 7]).0);
    let mut other = inner.clone();
    other.lanes[7] ^= 1;
    assert!(!holds(&other, &salt).0, "another value of the message table");

    // A prover that sends one false word and goes on. The verdict on values names a test, and one row alone fails.
    let count = crate::lattice::inner::digest::SPARE as u64 + 2;
    let judged = |x: &mut InnerWitness| {
        let (mut c, k) = (Native::new(), |x: &[u64]| x.iter().map(|w| E::from_k(*w)).collect::<Vec<_>>());
        c.set_salt(salt.map(E::from_k));
        let [md, com, set] = [&digest[..], &x.com, &x.bits].map(k);
        let (_, claim) =
            crate::forms::inner::verify_each(&s, &mut c, &md, &com, &set, count, &x.proof, value);
        x.lanes = [&digest[..], &claim.value.0].concat();
        c.result().err()
    };
    let under = |lie| {
        let prove = || prove_inner_each(&s, &table, &[0, 2], &[&sigs[0], &sigs[2]], &digest, &held, 0);
        lying(lie, prove).unwrap()
    };
    let alone = |x: &InnerWitness, hints: Hints| {
        let prover = |x: &[Claim<E>], mut b: Begun| {
            assert!(q.sys.fold_plan().prove_with(x, b.fixed, Some(&bits), &mut b.tr).is_some());
            b.tr.out
        };
        *HINTS.lock().unwrap() = hints;
        let (w, mut err) = (Witness::filled(1, &salt, vec![x.clone()]), None);
        let t = run(&q.sys, 0, |c| {
            circuit(Hinted::over(c), q.form.class, 1, &q.base, key, &w, prover);
            err = c.result().err()
        });
        (err, failing(&q.sys.circs()[0], &t), *HINTS.lock().unwrap())
    };
    assert_eq!((judged(&mut inner), alone(&inner, Hints::default()).1), (None, 0), "the twin");
    // The first place from which a change of the finished proof fails a test lies in the rounds before this test.
    let (clear, n) = (crate::lattice::inner::digest::WORDS, inner.proof.len());
    let first = |at: usize| {
        let mut x = inner.clone();
        x.proof[at] ^= 1;
        (judged(&mut x), at - clear)
    };
    let tried: Vec<usize> = (clear..n / 2).step_by(32).chain([n - 8]).rev().collect();
    let places: Vec<_> = tried.into_par_iter().map(first).collect();
    let places: HashMap<_, _> = places.into_iter().collect();
    for what in CLOSING.map(Some) {
        let mut x = under(Lie::Word(places[&what]));
        let verdict = judged(&mut x);
        let (err, rows, _) = alone(&x, Hints::default());
        assert_eq!((verdict, err, rows), (what, what, 1))
    }
    // A false round of R7, with the quotient that meets the closing row.
    let mut x = under(Lie::Word(places[&Some("rows: rank")]));
    judged(&mut x);
    let seen = alone(&x, Hints::default()).2;
    let moved = |by| alone(&x, Hints { moved: Some((seen.quotient, by)), ..seen });
    let (err, rows, _) = moved(seen.gap * (seen.gap + moved(E::ONE).2.gap).inv());
    assert_eq!((err, rows), (Some("rows: rank quotient"), 1));
    // A bitmap that names one index more than the count.
    let mut x = under(Lie::Index(5));
    x.bits[0] |= 1 << 5;
    judged(&mut x);
    let (err, rows, _) = alone(&x, Hints { count: Some(count), ..Hints::default() });
    assert_eq!((err, rows), (Some("rows: weight of the bitmap"), 1))
}
/// Tests that close rounds of an inner proof, each of which one false word reaches alone.
const CLOSING: [&str; 14] = [
    "rows: R1",
    "link: twist",
    "bot: table sumcheck",
    "bot: layer B",
    "link: group table",
    "rows: gamma rounds",
    "cells: layer",
    "cells: leaves",
    "cells: twist",
    "cells: limbs",
    "rows: rank",
    "zerocheck final",
    "closing rounds",
    "final evaluation",
];

/// The hints that a run changes (the count of signers, and a quotient by its value), and what it saw of R7.
#[derive(Clone, Copy, Default)]
struct Hints {
    count: Option<u64>,
    moved: Option<(E, E)>,
    quotient: E,
    gap: E,
}
static HINTS: Mutex<Hints> = Mutex::new(Hints { count: None, moved: None, quotient: E::ZERO, gap: E::ZERO });
/// A witness run that gives other hints than the circuit's code asks for.
#[repr(transparent)]
struct Hinted(Wit);
impl Hinted {
    fn over(c: &mut Wit) -> &mut Self {
        // SAFETY: the type is transparent over Wit.
        unsafe { &mut *(c as *mut Wit).cast() }
    }
}
macro_rules! as_it_is {
    ($(fn $name:ident(&$($by:ident)+ $(, $x:ident: $t:ty)*) $(-> $r:ty)?;)*) => {
        $(as_it_is!(@ $name ($($by)+) ($($x: $t),*) $($r)?);)*
    };
    (@ $name:ident (self) ($($x:ident: $t:ty),*) $($r:ty)?) => {
        fn $name(&self, $($x: $t),*) $(-> $r)? { self.0.$name($($x),*) }
    };
    (@ $name:ident (mut self) ($($x:ident: $t:ty),*) $($r:ty)?) => {
        fn $name(&mut self, $($x: $t),*) $(-> $r)? { self.0.$name($($x),*) }
    };
}
impl Ctx for Hinted {
    type V = E;
    as_it_is! {
        fn c(&self, e: E) -> E;
        fn add(&self, a: &E, b: &E) -> E;
        fn scale(&self, a: &E, e: E) -> E;
        fn val(&self, a: &E) -> E;
        fn limbs(&self, a: &E) -> [E; ED];
        fn partials(&self, a: &[E], b: &[E]) -> Vec<E>;
        fn salt(&self) -> Option<&[E; SALT_WORDS]>;
        fn hint_k(&mut self, v: u64) -> E;
        fn hint_e(&mut self, v: E) -> E;
        fn put_group(&mut self, a: &[E], b: &[E], c: &E);
        fn check(&mut self, ok: bool, what: &'static str);
        fn assert_zero_k(&mut self, a: &E, what: &'static str);
        fn set_salt(&mut self, salt: [E; SALT_WORDS]);
        fn open_call(&mut self) -> usize;
        fn slot_free(&mut self, id: usize, i: usize, v: u64) -> E;
        fn slot_fix(&mut self, id: usize, i: usize, v: &E);
        fn run_call(&mut self, id: usize) -> Out<E>;
        fn and(&mut self, a: &E, b: &E) -> E;
        fn and_wires(&mut self, a: &E, b: &E) -> [E; 3];
        fn stmt_word(&mut self, i: usize, v: u64) -> E;
    }
    fn hint_k_as(&mut self, v: u64, role: &'static str) -> E {
        let mut hints = HINTS.lock().unwrap();
        let Some(count) = hints.count.as_mut().filter(|_| role == "signer count bit") else {
            return self.0.hint_k(v);
        };
        *count = count.rotate_right(1);
        self.0.hint_k(*count >> 63)
    }
    fn hint_e_as(&mut self, v: E, _: &'static str) -> E {
        let moved = HINTS.lock().unwrap().moved.filter(|x| x.0 == v);
        self.0.hint_e(v + moved.map_or(E::ZERO, |x| x.1))
    }
    fn assert_mul(&mut self, a: &E, b: &E, c: &E, what: &'static str) {
        if what == "rows: rank quotient" {
            HINTS.lock().unwrap().quotient = *a
        }
        self.0.assert_mul(a, b, c, what)
    }
    fn assert_zero(&mut self, a: &E, what: &'static str) {
        if what == "rows: rank" {
            HINTS.lock().unwrap().gap = *a
        }
        self.0.assert_zero(a, what)
    }
    fn each<R>(&mut self, site: &'static str, n: usize, mut f: impl FnMut(&mut Self, usize) -> R) -> Vec<R> {
        self.0.each(site, n, |c, i| f(Self::over(c), i))
    }
    fn par_each<R: Send>(
        &mut self,
        site: &'static str,
        n: usize,
        f: impl Fn(&mut Self, usize) -> R + Sync,
    ) -> Vec<R> {
        self.0.par_each(site, n, |c, i| f(Self::over(c), i))
    }
}

#[cfg(not(feature = "module"))]
fn one_message(version: u64) -> impl Fn(&[usize]) -> InnerWitness {
    let ((pks, sigs), mut s) = (signed(6, b"m"), InnerSystem::registered(8).for_version(version));
    s.set_salt(&salt_of(&SIGMA));
    s.set_message(&[0, 0, b'm']);
    let table = key_table(&s, &pks.iter().collect::<Vec<_>>(), &SIGMA).unwrap();
    move |at| prove_inner(&s, &table, at, &at.iter().map(|&i| &sigs[i]).collect::<Vec<_>>(), 0).unwrap()
}

#[cfg(not(feature = "module"))]
#[test]
fn category_3() {
    use crate::forms::level3::*;
    let q = pinned_level3(FORMS[0]).unwrap();
    let (inner, salt) = (one_message(VERSION)(&[0, 2]), salt_of(&SIGMA));
    let key = q.at(FORMS[0].param_set).unwrap().2;
    let go = |inner: &InnerWitness, change: &Change| {
        let w = Witness { lanes: inner.lanes.clone(), salt, inner: inner.clone() };
        run(&q.sys, 0, |c| circuit(&q.sys.st, c, &q.k().fmt, &q.base, key, &w, fold(&q.sys, change)))
    };
    a_false_fold_is_refused(&q.sys, 0, &q.sys, &|change| go(&inner, change));
    for (i, lie) in changes(&inner, 12).iter().enumerate() {
        assert!(!taken(&q.sys, 0, &q.sys, &go(lie, &|_| ())), "change {i}")
    }
    // A shown word that the inner proof does not hold.
    let mut t = go(&inner, &|_| ());
    let last = t.lay.phys(t.lay.stmt(q.k().fmt.len() - 1));
    t.w[last] ^= 1;
    assert!(!taken(&q.sys, 0, &q.sys, &t))
}

#[cfg(not(feature = "module"))]
#[test]
fn the_tree() {
    use crate::forms::tree::*;
    use crate::outer::system::{Proof, prove_salted};
    let (a, tops) = pinned_tree(CLASSES[0]).unwrap();
    let (inner, salt, sys) = (one_message(VERSION), salt_of(&SIGMA), &a.sys);
    let first = inner(&[0, 1, 2]);
    let wrapped = |x: &InnerWitness, change: &Change| {
        run(sys, WRAP_CODE, |c| wrap(c, a.class, &a.base, &sys.key, &salt, x, fold(sys, change)))
    };
    a_false_fold_is_refused(sys, WRAP_CODE, sys, &|change| wrapped(&first, change));
    for (i, lie) in changes(&first, 12).iter().enumerate() {
        assert!(!taken(sys, WRAP_CODE, sys, &wrapped(lie, &|_| ())), "change {i}")
    }
    let [x, y, z] = [first, inner(&[3, 4]), inner(&[2, 5])].map(|w| a.wrap(&salt, &w, 0).unwrap());
    let joined = |kids: [&Proof; 2], swap, change: &Change| {
        run(sys, JOIN_CODE, |c| join(&sys.st, a.m(), c, a.class, kids, swap, fold(sys, change)))
    };
    a_false_fold_is_refused(sys, JOIN_CODE, sys, &|change| joined([&x, &y], false, change));
    let join_taken = |kids: [&Proof; 2], swap| taken(sys, JOIN_CODE, sys, &joined(kids, swap, &|_| ()));
    assert!(join_taken([&x, &z], true) && !join_taken([&x, &z], false), "a signer twice in one tuple");
    let at = a.m().fmt.payload_at();
    // Word 0 and the padding are constants of the circuit, which reads no child's value for them.
    let words = [1, 2, 9, 16, 40, at + 1, at + 4, at + a.class.proofs(), at + a.class.sum() + 5];
    for i in words.into_iter().chain([at + a.class.tuple(1).bitmap]) {
        let mut lie = y.clone();
        lie.stmt[i] ^= 2;
        assert!(!join_taken([&x, &lie], false), "word {i} of a child's statement")
    }
    for k in 0..8 {
        let mut lie = y.clone();
        lie.words[k * (y.words.len() - 1) / 7] ^= 1;
        assert!(!join_taken([&x, &lie], false), "stretch {k} of a child's proof")
    }
    assert!(!join_taken([&x, &Proof { ty: JOIN_CODE, ..y.clone() }], false), "a wrap named a join");
    // A child whose opening ends in a false round fails the opening's last row alone.
    let late = inner(&[3, 4]);
    let late = lying(Lie::LastRound, || a.wrap(&salt, &late, 0)).unwrap();
    assert_eq!(a.check(&late), Err("opening"));
    assert_eq!(failing(&sys.circs()[JOIN_CODE], &joined([&x, &late], false, &|_| ())), 1);

    let (top, key) = (&tops[0], tops[0].at(ParamSet::Small).unwrap().2);
    let outer = |kid: &Proof, depth, change: &Change| {
        run(&top.sys, 0, |c| circuit(&sys.st, a.m(), c, a.class, key, depth, &[kid], fold(sys, change)))
    };
    a_false_fold_is_refused(&top.sys, 0, sys, &|change| outer(&x, 1, change));
    assert_eq!(failing(&top.sys.circs()[0], &outer(&late, 1, &|_| ())), 1);
    let xy = a.join([&x, &y], false, 0).unwrap();
    let outer_taken = |kid, depth| taken(&top.sys, 0, sys, &outer(kid, depth, &|_| ()));
    assert!(outer_taken(&xy, 2) && !outer_taken(&xy, 1), "a child that is deeper than the statement says");

    // The check outside a circuit refuses a proof of a false join, and takes the table from the level.
    let overlap = prove_salted(sys, a.m(), JOIN_CODE, &joined([&x, &z], false, &|_| ()), &salt, 0).unwrap();
    assert!(a.check(&x).is_ok() && a.check(&xy).is_ok() && a.check(&overlap).is_err());
    for ty in [JOIN_CODE, 9, 16] {
        assert_eq!(a.check(&Proof { ty, ..x.clone() }), Err("level and table"))
    }
    let mut even = xy.clone();
    even.stmt[Format::LEVEL] ^= 1;
    assert_eq!(a.check(&even), Err("level and table"));
    for (i, why) in [(0, "statement"), (2, "system key"), (23, "padding")] {
        let mut lie = x.clone();
        lie.stmt[i] ^= 1;
        assert_eq!(a.check(&lie), Err(why))
    }
    // A false round of the fold, with the last value that meets the closing row: only the table shows the lie.
    let (c, one) = (&sys.circs()[WRAP_CODE], inner(&[1]));
    let t = wrapped(&one, &|w| w[0] ^= 1);
    let open = |x: &usize| x % 32 < 16 && value(c, &t, 0, *x) * value(c, &t, 1, *x) != value(c, &t, 2, *x);
    let row = (0..c.mats[0].rows()).find(open).unwrap();
    let fits = value(c, &t, 2, row) * value(c, &t, 0, row).inv();
    let t = wrapped(&one, &|w| {
        w[0] ^= 1;
        let at = w.len() - ED;
        w[at..].copy_from_slice(&fits.0)
    });
    assert!(rows_hold(c, &t));
    let lie = prove_salted(sys, a.m(), WRAP_CODE, &t, &salt, 0).unwrap();
    assert_eq!(a.check(&lie), Err("the accumulated claim is false"));
    assert_eq!(a.check(&forged(&a, &x.stmt)), Err("a fresh claim is false"));
    let mut longer = x.clone();
    longer.words.push(0);
    assert_eq!(a.check(&longer), Err("length"))
}

/// A wrap with an empty witness, proved on the rows of a table of data, each of which reads 0 = 0.
#[cfg(not(feature = "module"))]
fn forged(a: &crate::forms::tree::MiddleProver, stmt: &[u64]) -> crate::outer::system::Proof {
    use crate::forms::tree::WRAP_CODE;
    use crate::outer::{field::eq_table, pool::Buf, simd::E8, trace, transcript::Prover};
    use crate::outer::{keccak_layers, linear_check, opening, rows};
    let (p, c) = (&a.m().params, &a.sys.circs()[9]);
    let lay = p.lay;
    let mut w = Buf::<u64>::pooled_zeroed(1 << lay.mu);
    trace::write_calls(&lay, |_| None, &mut w);
    stmt.iter().enumerate().for_each(|(i, x)| w[lay.phys(lay.stmt(i))] = *x);
    let rows = core::array::from_fn(|_| Buf::pooled_zeroed(1 << lay.m()));
    let mut t = Trace { lay, w, rows, err: None, occ: vec![0xff; 1 << lay.mi] };
    for (s, x) in (0..3).flat_map(|s| (0..c.mats[s].rows()).map(move |x| (s, x))) {
        t.rows[s][x] = value(c, &t, s, x)
    }
    let (w, mut tr) = (&t.w[..], Prover::salted(stmt[1], &salt_of(&SIGMA)));
    tr.absorb(&[WRAP_CODE as u64]);
    tr.absorb(&stmt[1..]);
    tr.send(&[0]);
    let com = opening::commit(p, w, &mut tr);
    let form = keccak_layers::prove(&lay, w, &trace::States::new(&lay, w), &mut tr);
    let (rs, aux) = linear_check::prove(&lay, w, &form, &mut tr);
    let rc = rows::prove_trace(&t, &mut tr);
    let (tau, m) = (tr.power_point(rows::stmt_chals(&lay)), tr.chals(2));
    let (mut dense, er, es) = (vec![E::ZERO; 1 << lay.mu], eq_table(&rc.rx), eq_table(&rc.rs));
    for (s, x) in (0..4).flat_map(|s| (0..c.mats[s].rows()).map(move |x| (s, x))) {
        c.mats[s].row(x).iter().for_each(|(y, e)| dense[lay.phys(*y as usize)] += m[0] * es[s] * er[x] * *e)
    }
    let low = rows::stmt_low(&tau).map(|x| x * m[1]);
    for (j, h) in eq_table(&tau[2..]).into_iter().enumerate() {
        (0..8).for_each(|i| dense[lay.phys(lay.stmt(8 * j + i))] += low[i] * h)
    }
    let mut sparse = Buf::<E8>::pooled(1 << (lay.mu - 3));
    sparse.iter_mut().zip(dense.chunks(8)).for_each(|(o, d)| *o = E8::from_slice(d));
    let used = |b: &u32| dense[512 * *b as usize..][..512].iter().any(|x| !x.is_zero());
    let (blocks, map): (Vec<u32>, _) =
        ((0..1 << (lay.mu - 9)).filter(used).collect(), linear_check::phi(&rs));
    let gram = linear_check::gram(&rs, &aux, &map, p.levels[0].k);
    let folded = |r: &[E], out: &mut [E8]| linear_check::folded_weights(&rs, &map, r, out, true);
    let weight = opening::Weight { sparse: &sparse, blocks: &blocks, gram, folded: &folded };
    opening::open_lazy(p, com, w, weight, &mut tr, |tr, pt, om0| {
        let mut c = Native::new();
        let known =
            linear_check::weight_at(&mut c, &rs, pt) + m[1] * rows::stmt_weight_at(&lay, &mut c, &tau, pt);
        tr.send_e(&[(om0 + known) * m[0].inv()])
    });
    crate::outer::system::Proof { ty: WRAP_CODE, stmt: stmt.to_vec(), words: tr.out }
}
