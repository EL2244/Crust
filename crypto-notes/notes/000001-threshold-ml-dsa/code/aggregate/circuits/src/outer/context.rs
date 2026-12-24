//! Contexts: one verifier, written once, runs in three ways (aggregate-proof-system.md, section 5).
//!
//! [`Native`] checks values. `Exec<true>` also writes the witness and the values of the rows. `Shape` records the
//! circuit: four matrices over symbolic variables, and the named loops that made them.
//!
//! All three allocate the same words, rows, groups, calls and AND slots in the same order, since the generic steps
//! are provided methods of [`Ctx`]. A context may override one only if it allocates alike.
use super::layout::OUTS;
use super::layout::Stack;
use crate::outer::field::*;
use rayon::prelude::*;
mod exec;
pub use exec::*;
mod circuit;
pub use circuit::*;
#[cfg(all(feature = "wide", not(feature = "small")))]
mod shape;
#[cfg(all(feature = "wide", not(feature = "small")))]
pub use shape::*;

/// Products in one group of rows.
pub const GROUP: usize = 16;
/// Capacity lanes of a call: 17 to 24.
pub const CAP: usize = 8;

const POW2: [u64; 64] = {
    let mut t = [0; 64];
    let mut i = 0;
    while i < 64 {
        t[i] = 1 << i;
        i += 1
    }
    t
};

/// The outputs of a call.
#[derive(Clone, Debug)]
pub struct Out<V> {
    /// Lanes 0 to 6.
    pub o: [V; OUTS],
    /// Lanes 17 to 24.
    pub cap: Vec<V>,
}

/// What [`Ctx::record_calls`] leaves.
pub struct Calls<V> {
    /// The output of the last call that ran.
    pub out: Out<V>,
    /// The capacity lanes that entered that call.
    pub cap_in: Vec<V>,
    /// The open call that holds the last 16 words.
    pub open: usize,
}

/// A proof that a circuit verifies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Child {
    /// The low bits of its table number that the prover chooses.
    pub free: usize,
    /// The table number above those bits.
    pub code: usize,
    /// The index of its kind.
    pub ix: usize,
    /// The words of its kind.
    pub kind: Vec<u64>,
    /// The stack on which the circuit reads its claims.
    pub st: Stack,
}
/// A fold of claims that a circuit makes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fold {
    /// The number of claims.
    pub claims: usize,
    /// The stack whose points it folds.
    pub st: Stack,
    /// Whether each claim has the constant at each fixed coordinate.
    pub held: bool,
}

/// The steps from which a verifier is written. A *word* is an expression whose value lies in K.
pub trait Ctx: Sized {
    /// An expression with a value in E.
    type V: Clone + PartialEq + Send + Sync;
    /// True if nothing is recorded.
    const NATIVE: bool = false;
    /// A constant.
    fn c(&self, e: E) -> Self::V;
    /// A sum; it allocates nothing.
    fn add(&self, a: &Self::V, b: &Self::V) -> Self::V;
    /// A multiple by a constant; it allocates nothing.
    fn scale(&self, a: &Self::V, e: E) -> Self::V;
    /// The value, which is zero in `Shape`. It serves hints, never branches.
    fn val(&self, a: &Self::V) -> E;
    /// A free word.
    fn hint_k(&mut self, v: u64) -> Self::V;
    /// A free element of E: adjacent columns of one instance.
    fn hint_e(&mut self, v: E) -> Self::V;
    /// A row `a b = c`.
    fn assert_mul(&mut self, a: &Self::V, b: &Self::V, c: &Self::V, what: &'static str);
    /// Records one group, `sum a_i b_i = c`, and checks no value.
    #[doc(hidden)]
    fn put_group(&mut self, a: &[Self::V], b: &[Self::V], c: &Self::V);
    /// The sums of the first 16, 32, ... products, the whole sum last.
    #[doc(hidden)]
    fn partials(&self, a: &[Self::V], b: &[Self::V]) -> Vec<E>;
    /// Notes a failed check of values.
    #[doc(hidden)]
    fn check(&mut self, ok: bool, what: &'static str);
    /// A linear row `a = 0`.
    fn assert_zero(&mut self, a: &Self::V, what: &'static str);
    /// Requires a word to be zero. Four of these share one linear row.
    fn assert_zero_k(&mut self, a: &Self::V, what: &'static str);
    /// The limbs of an expression as words; it allocates nothing.
    fn limbs(&self, a: &Self::V) -> [Self::V; ED];

    /// A named loop over `0..n`. The placement keys what the loop allocates by its name and index, so that a regular
    /// loop gives few terms.
    fn each<R>(&mut self, site: &'static str, n: usize, f: impl FnMut(&mut Self, usize) -> R) -> Vec<R>;
    /// As `each`, in parallel where the context can. An iteration must not use a call that was opened outside it.
    fn par_each<R: Send>(
        &mut self,
        site: &'static str,
        n: usize,
        f: impl Fn(&mut Self, usize) -> R + Sync,
    ) -> Vec<R>;
    /// As `each` with one iteration.
    fn scope<R>(&mut self, site: &'static str, f: impl FnOnce(&mut Self) -> R) -> R {
        let mut f = Some(f);
        self.each(site, 1, |c, _| (f.take().unwrap())(c)).pop().unwrap()
    }

    /// From here on each hash and transcript that starts in this context, or in a piece of its `par_each`, takes
    /// these words as its salt. A chain that starts before any salt is set takes zeros.
    fn set_salt(&mut self, salt: [Self::V; super::hash::SALT_WORDS]);
    /// The salt, if one was set.
    fn salt(&self) -> Option<&[Self::V; super::hash::SALT_WORDS]>;

    /// Opens a call of p12. Lanes 17 to 24 must be set before it runs.
    fn open_call(&mut self) -> usize;
    /// For the witness run alone: records in one pass what a loop that reads 16 words an iteration records, for a
    /// transcript whose pending words fill the call `open`. Other contexts return `None`, and the caller runs the
    /// loop. A symbolic context must not override this, since the caller treats the words as constants.
    fn record_calls(
        &mut self,
        _site: &'static str,
        _words: &[u64],
        _cap: &[Self::V],
        _open: usize,
    ) -> Option<Calls<Self::V>> {
        None
    }
    /// Sets input lane `i` of a call to a free word.
    fn slot_free(&mut self, id: usize, i: usize, v: u64) -> Self::V;
    /// Ties input lane `i` of a call to a word.
    fn slot_fix(&mut self, id: usize, i: usize, v: &Self::V);
    /// Runs a call. Lanes below 16 that were not set are tied to zero.
    fn run_call(&mut self, id: usize) -> Out<Self::V>;
    /// The bitwise AND of two words, in one AND slot.
    fn and(&mut self, a: &Self::V, b: &Self::V) -> Self::V;
    /// The operands of the AND slot as its own words, and the result.
    fn and_wires(&mut self, a: &Self::V, b: &Self::V) -> [Self::V; 3];
    /// Word `i` of the circuit's statement.
    fn stmt_word(&mut self, i: usize, v: u64) -> Self::V;
    /// Records that the circuit verifies a proof.
    fn note_child(&mut self, _: Child) {}
    /// Records a fold, so that the system can charge its rounds.
    fn note_fold(&mut self, _f: Fold) {}
    /// Records one run of the verifier on a child's proof.
    fn note_check(&mut self) {}

    /// As `hint_k`, with a name for the reader.
    #[track_caller]
    fn hint_k_as(&mut self, v: u64, _role: &'static str) -> Self::V {
        self.hint_k(v)
    }
    /// As `hint_e`, with a name for the reader.
    #[track_caller]
    fn hint_e_as(&mut self, v: E, _role: &'static str) -> Self::V {
        self.hint_e(v)
    }

    /// A product, as a free element with a row that fixes it.
    #[track_caller]
    fn mul(&mut self, a: &Self::V, b: &Self::V) -> Self::V {
        let c = self.hint_e(self.val(a) * self.val(b));
        self.assert_mul(a, b, &c, "mul");
        c
    }
    /// A product of two words, as one word.
    #[track_caller]
    fn mul_kk(&mut self, a: &Self::V, b: &Self::V) -> Self::V {
        let c = self.hint_k(kmul(self.val(a).0[0], self.val(b).0[0]));
        self.assert_mul(a, b, &c, "mul_kk");
        c
    }
    /// A row `a b = c` whose first factor is a word.
    fn assert_mul_ke(&mut self, a: &Self::V, b: &Self::V, c: &Self::V, what: &'static str) {
        self.assert_mul(a, b, c, what)
    }
    /// A square.
    #[track_caller]
    fn sq(&mut self, a: &Self::V) -> Self::V {
        self.mul(a, a)
    }
    /// One group: `sum a_i b_i = c` with at most 16 products.
    fn assert_group(&mut self, a: &[Self::V], b: &[Self::V], c: &Self::V, what: &'static str) {
        assert!(a.len() <= GROUP);
        self.assert_dot(a, b, c, what)
    }
    /// Groups of 16 products, chained through partial sums, with `c` in place of the last.
    #[doc(hidden)]
    #[expect(
        clippy::needless_range_loop,
        reason = "j also fixes the group's bounds in a and b and marks the last group, so the loop counts groups rather than walking ps"
    )]
    fn chain(&mut self, a: &[Self::V], b: &[Self::V], c: &Self::V, ps: &[E]) {
        let g = ps.len();
        if g == 1 {
            return self.put_group(a, b, c);
        }
        let mut prev = self.zero();
        for j in 0..g {
            let (lo, hi) = (j * GROUP, ((j + 1) * GROUP).min(a.len()));
            let p = if j + 1 == g { c.clone() } else { self.hint_e(ps[j]) };
            let rhs = self.add(&p, &prev);
            self.put_group(&a[lo..hi], &b[lo..hi], &rhs);
            prev = p;
        }
    }
    /// `sum a_i b_i` as a new element.
    fn dot(&mut self, a: &[Self::V], b: &[Self::V]) -> Self::V {
        let ps = self.partials(a, b);
        let c = self.hint_e(ps[ps.len() - 1]);
        self.chain(a, b, &c, &ps);
        c
    }
    /// Requires `sum a_i b_i = c`.
    fn assert_dot(&mut self, a: &[Self::V], b: &[Self::V], c: &Self::V, what: &'static str) {
        let ps = self.partials(a, b);
        let ok = ps[ps.len() - 1] == self.val(c);
        self.check(ok, what);
        self.chain(a, b, c, &ps)
    }
    /// A constant word.
    fn ck(&self, k: u64) -> Self::V {
        self.c(E::from_k(k))
    }
    /// The constant 0.
    fn zero(&self) -> Self::V {
        self.c(E::ZERO)
    }
    /// The constant 1.
    fn one(&self) -> Self::V {
        self.c(E::ONE)
    }
    /// The value of a word.
    fn valk(&self, a: &Self::V) -> u64 {
        self.val(a).0[0]
    }
    /// A sum of many expressions.
    fn sum(&self, xs: &[Self::V]) -> Self::V {
        xs.iter().fold(self.zero(), |s, x| self.add(&s, x))
    }
    /// `sum ks_i xs_i` for constants in K.
    fn lincomb_k(&self, xs: &[Self::V], ks: &[u64]) -> Self::V {
        xs.iter().zip(ks).fold(self.zero(), |s, (x, &k)| self.add(&s, &self.scale(x, E::from_k(k))))
    }
    /// The same over words.
    fn comb_k(&self, x: &[Self::V], k: &[u64]) -> Self::V {
        self.lincomb_k(x, k)
    }
    /// Requires `a = b`.
    #[track_caller]
    fn assert_eq(&mut self, a: &Self::V, b: &Self::V, what: &'static str) {
        let d = self.add(a, b);
        self.assert_zero(&d, what)
    }
    /// Requires two words to be equal.
    #[track_caller]
    fn assert_eq_k(&mut self, a: &Self::V, b: &Self::V, what: &'static str) {
        let d = self.add(a, b);
        self.assert_zero_k(&d, what)
    }
    /// The element with the given limbs.
    fn join(&self, w: &[Self::V]) -> Self::V {
        (0..w.len()).fold(self.zero(), |s, i| self.add(&s, &self.scale(&w[i], E::basis(i))))
    }
    /// Free words for the limbs of an expression, tied to it.
    fn split(&mut self, a: &Self::V) -> [Self::V; ED] {
        let w = self.fix(a);
        self.limbs(&w)
    }
    /// Replaces a long expression by one free element, tied to it.
    #[track_caller]
    fn fix(&mut self, a: &Self::V) -> Self::V {
        let w = self.hint_e(self.val(a));
        self.assert_eq(&w, a, "split");
        w
    }
    /// An inverse: a hint with the row `a i = 1`, which fails at zero.
    #[track_caller]
    fn inv(&mut self, a: &Self::V) -> Self::V {
        let i = self.hint_e(self.val(a).inv());
        let o = self.one();
        self.assert_mul(a, &i, &o, "inverse");
        i
    }
    /// Requires words to be 0 or 1, four to a row: `(sum b_i Y^i)^2 = sum b_i Y^(2 i)`.
    fn assert_bits(&mut self, b: &[Self::V]) {
        for ch in b.chunks(ED) {
            let v = self.join(ch);
            let s =
                (0..ch.len()).fold(self.zero(), |s, i| self.add(&s, &self.scale(&ch[i], E::basis(i).sq())));
            self.assert_mul(&v, &v, &s, "bit");
        }
    }
    /// The 64 bits of a word, lowest first.
    #[track_caller]
    fn bits(&mut self, a: &Self::V) -> Vec<Self::V> {
        let v = self.valk(a);
        let out: Vec<Self::V> = (0..64).map(|i| self.hint_k(v >> i & 1)).collect();
        let s = self.add(a, &self.comb_k(&out, &POW2));
        self.assert_bits(&out);
        self.assert_zero_k(&s, "bits");
        out
    }
    /// `1 + a + b`.
    fn eq1(&self, a: &Self::V, b: &Self::V) -> Self::V {
        self.add(&self.add(a, b), &self.one())
    }
    /// A product of many factors.
    fn prod(&mut self, xs: &[Self::V]) -> Self::V {
        match xs.split_first() {
            None => self.one(),
            Some((f, r)) => r.iter().fold(f.clone(), |p, x| self.mul(&p, x)),
        }
    }
    /// `eq(a, b)` for two points.
    fn eq_eval(&mut self, a: &[Self::V], b: &[Self::V]) -> Self::V {
        assert_eq!(a.len(), b.len());
        let f: Vec<_> = a.iter().zip(b).map(|(x, y)| self.eq1(x, y)).collect();
        self.prod(&f)
    }
    /// The table `eq(r, i)`. From three coordinates on each entry is a single element, so that a row that reads it
    /// stays short.
    fn eq_wires(&mut self, r: &[Self::V]) -> Vec<Self::V> {
        match r.len() {
            0 => vec![self.one()],
            1 => vec![self.add(&r[0], &self.one()), r[0].clone()],
            2 => {
                let p = self.mul(&r[0], &r[1]);
                vec![
                    self.sum(&[self.one(), r[0].clone(), r[1].clone(), p.clone()]),
                    self.add(&r[0], &p),
                    self.add(&r[1], &p),
                    p,
                ]
            }
            n => {
                let k = if n <= 4 { 2 } else { 4 };
                let (lo, hi) = (self.eq_wires(&r[..k]), self.eq_wires(&r[k..]));
                self.each("eq table", 1 << n, |c, i| c.mul(&lo[i & ((1 << k) - 1)], &hi[i >> k]))
            }
        }
    }
    /// `a + r (a + b)`: the line through `a` at 0 and `b` at 1.
    fn lerp(&mut self, a: &Self::V, b: &Self::V, r: &Self::V) -> Self::V {
        let d = self.add(a, b);
        let p = self.mul(r, &d);
        self.add(a, &p)
    }
}
