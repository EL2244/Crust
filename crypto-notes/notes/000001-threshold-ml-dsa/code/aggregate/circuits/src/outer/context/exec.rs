//! The contexts that compute values: the native check, and the run that writes a witness.
use super::super::layout::ANDS;
use super::super::layout::Layout;
use super::*;
use crate::outer::keccak;
use crate::outer::pool::Buf;
use crate::outer::pool::Shared;
use std::sync::Arc;

/// Values alone. With `REC` it also writes the witness and the row values, each item at the address that the
/// circuit's plan gives to its ordinal.
pub struct Exec<const REC: bool> {
    /// The first check that failed.
    pub err: Option<&'static str>,
    pub(super) calls: Vec<[u64; 25]>,
    pub(super) salt: Option<[E; super::super::hash::SALT_WORDS]>,
    pub(super) rec: Rec,
    pub(super) own: Option<Own>,
}
/// Ordinals of the next items that a run writes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Pos {
    /// Free words.
    pub words: u32,
    /// Calls.
    pub calls: u32,
    /// AND slots.
    pub ands: u32,
    /// Rows.
    pub rows: u32,
    /// Groups.
    pub groups: u32,
}
impl Pos {
    /// Whether no ordinal passes that of the other.
    fn at_most(&self, o: &Pos) -> bool {
        self.words <= o.words
            && self.calls <= o.calls
            && self.ands <= o.ands
            && self.rows <= o.rows
            && self.groups <= o.groups
    }
}
/// What a witness run needs of a placement.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Plan {
    /// The layout that the plan is for.
    pub lay: Option<Layout>,
    /// The physical address of each free word.
    pub wire: Vec<u32>,
    /// The physical address of the first operand of each AND slot.
    pub and: Vec<u32>,
    /// The instance of each call.
    pub call: Vec<u32>,
    /// The address of each row.
    pub row: Vec<u32>,
    /// The row instance of each group.
    pub group: Vec<u32>,
    /// The ordinals at each event of the named loops.
    pub pos: Vec<Pos>,
    /// For the start of an iteration, the event that ends it.
    pub next: Vec<u32>,
    /// The ordinals at the end of the run.
    pub end: Pos,
    /// See [`Plan::occupancy`].
    pub occ: Vec<u8>,
}
impl Plan {
    /// A byte for each row instance: bit `g` says that block `g` (eight rows) of the first two matrices is in use,
    /// and bit `4 + g` the same of the third. A trace holds arbitrary values in the other blocks.
    pub fn occupancy(&self) -> &[u8] {
        &self.occ
    }
}
/// Where a witness run writes: pointers to the circuit and to the buffers of [`Own`], with the ordinals reached. A
/// native context holds null pointers and never uses them.
///
/// The writes rest on two facts. Each address is the plan's place for an ordinal, inside the buffers of its layout.
/// And each place has one writer: the plan gives no place twice, and a piece of `par_each` starts at the ordinals of
/// its iteration and stops before `end`.
#[derive(Clone, Copy)]
pub struct Rec {
    /// The circuit.
    pub ci: Shared<u8>,
    /// The witness, in physical order.
    pub w: Shared<u64>,
    /// The input state of each call.
    pub inp: Shared<[u64; 25]>,
    /// The values of the three matrices' rows.
    pub rows: [Shared<E>; 3],
    /// The ordinals reached.
    pub at: Pos,
    /// The next event of the named loops.
    pub ev: usize,
    /// The ordinals that this context may not reach. Each placed write checks them first.
    pub end: Pos,
}
/// The circuit and the buffers into which a [`Rec`] points.
pub struct Own {
    /// The circuit.
    pub c: Arc<Circuit>,
    /// The witness.
    pub w: Buf<u64>,
    /// The input states of the calls.
    pub inp: Vec<[u64; 25]>,
    /// The row values.
    pub rows: [Buf<E>; 3],
}
impl Rec {
    pub(super) fn none() -> Self {
        let n = core::ptr::null_mut();
        Self {
            ci: Shared(n as _),
            w: Shared(n),
            inp: Shared(n as _),
            rows: [Shared(n as _); 3],
            at: Pos::default(),
            ev: 0,
            end: Pos::default(),
        }
    }
    #[inline(always)]
    pub(super) fn within(at: u32, end: u32, what: &'static str) {
        assert!(at < end, "a recording context wrote past the end of its piece ({what})");
    }
    /// # Safety
    /// `ci` must point to a circuit that outlives the reference, as in the contract of [`Exec::piece`].
    #[inline(always)]
    pub(super) unsafe fn ci<'a>(&self) -> &'a Circuit {
        // SAFETY: the caller's duty.
        unsafe { &*(self.ci.0 as *const Circuit) }
    }
    /// Writes the next free word.
    ///
    /// # Safety
    /// `self` must meet the contract of [`Exec::piece`].
    #[inline(always)]
    pub(super) unsafe fn word(&mut self, v: u64) {
        Self::within(self.at.words, self.end.words, "words");
        // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
        let a = unsafe { self.ci() }.plan.wire[self.at.words as usize];
        self.at.words += 1;
        // SAFETY: the plan gives this ordinal a place of its own inside the witness.
        unsafe { *self.w.at(a as usize) = v }
    }
    /// Writes the three values of row `x`.
    ///
    /// # Safety
    /// As for `word`, and `x` must be the plan's place of a row that this context alone writes.
    #[inline(always)]
    #[expect(
        clippy::needless_range_loop,
        reason = "k names one of the three matrices in both self.rows and v"
    )]
    pub(super) unsafe fn put(&self, x: usize, v: [E; 3]) {
        for k in 0..3 {
            // SAFETY: the caller's duty: x is a row below 2^m with one writer.
            unsafe { *self.rows[k].at(x) = v[k] }
        }
    }
    /// Writes the next row.
    ///
    /// # Safety
    /// As for `word`.
    #[inline(always)]
    pub(super) unsafe fn row(&mut self, v: [E; 3]) {
        Self::within(self.at.rows, self.end.rows, "rows");
        // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
        let x = unsafe { self.ci() }.plan.row[self.at.rows as usize];
        self.at.rows += 1;
        // SAFETY: x is the plan's place of this ordinal.
        unsafe { self.put(x as usize, v) }
    }
    /// Writes the input state of the next call.
    ///
    /// # Safety
    /// As for `word`.
    #[inline(always)]
    pub(super) unsafe fn call(&mut self, s: &[u64; 25]) {
        Self::within(self.at.calls, self.end.calls, "calls");
        // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
        let n = unsafe { self.ci() }.plan.call[self.at.calls as usize];
        self.at.calls += 1;
        // SAFETY: the plan gives this ordinal an instance of its own below the count of calls.
        unsafe { *self.inp.at(n as usize) = *s }
    }
    pub(super) fn enter(&mut self, site: &'static str, n: usize) {
        // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
        match unsafe { self.ci() }.sites.get(self.ev) {
            Some(Ev::Enter(s, m)) if *m as usize == n && *s == site => self.ev += 1,
            e => panic!("the witness run left the recorded circuit: loop {site} of {n} against {e:?}"),
        }
    }
    #[inline(always)]
    pub(super) fn mark(&mut self, site: &'static str) {
        assert!(
            // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
            unsafe { self.ci() }.plan.pos[self.ev] == self.at,
            "the witness run left the recorded circuit in or before loop {site}"
        );
        self.ev += 1
    }
}
/// The context that checks values and records nothing.
pub type Native = Exec<false>;
impl Native {
    /// A context with no salt and no failure.
    pub fn new() -> Self {
        // SAFETY: a native context never uses its Rec.
        unsafe { Self::piece(Rec::none()) }
    }
}
impl Default for Native {
    fn default() -> Self {
        Self::new()
    }
}

impl<const REC: bool> Exec<REC> {
    /// A context that runs with `rec`.
    ///
    /// # Safety
    /// Without `REC` there is no duty. With `REC`, for a circuit `c`:
    /// - `rec` points to `c` and to buffers of the sizes of its layout. They stay alive, and no reference reaches
    ///   them, while the context or a copy of `rec` runs.
    /// - The plan of `c` gives each item a place inside the buffers, no place twice and none on a statement word, and
    ///   gives the pieces of a `par_each` disjoint ordinals.
    /// - The code that runs is the code that recorded `c`, and no two pieces of one `par_each` name one statement
    ///   word.
    /// - No context is moved into or out of the closure of a `par_each`, or used after it returns.
    /// - `at`, `ev` and `end` are those of a whole run or of one iteration.
    pub unsafe fn piece(rec: Rec) -> Self {
        Self { err: None, calls: Vec::new(), salt: None, rec, own: None }
    }
    #[inline(always)]
    pub(super) fn fail(&mut self, ok: bool, what: &'static str) {
        if !ok && self.err.is_none() {
            self.err = Some(what)
        }
    }
    /// The first check that failed, if any.
    pub fn result(&self) -> Result<(), &'static str> {
        self.err.map_or(Ok(()), Err)
    }
    /// The pointers and the ordinals reached.
    pub fn rec(&self) -> &Rec {
        &self.rec
    }
    /// Gives the context its buffers to keep.
    ///
    /// # Safety
    /// `own` must hold the circuit and the buffers into which the context's [`Rec`] points.
    pub unsafe fn set_own(&mut self, own: Own) {
        assert!(self.own.is_none(), "set_own on a context that holds its buffers already");
        self.own = Some(own)
    }
    /// Takes the buffers back.
    ///
    /// # Safety
    /// The context must not run again, since its [`Rec`] still points into them.
    pub unsafe fn take_own(&mut self) -> Option<Own> {
        self.own.take()
    }
    pub(super) fn out(o: &[u64; 25]) -> Out<E> {
        Out { o: core::array::from_fn(|l| E::from_k(o[l])), cap: (17..25).map(|l| E::from_k(o[l])).collect() }
    }
}
impl<const REC: bool> Ctx for Exec<REC> {
    type V = E;
    const NATIVE: bool = !REC;
    #[inline(always)]
    fn c(&self, e: E) -> E {
        e
    }
    #[inline(always)]
    fn add(&self, a: &E, b: &E) -> E {
        *a + *b
    }
    #[inline(always)]
    fn scale(&self, a: &E, e: E) -> E {
        if e.is_k() { a.mul_k(e.0[0]) } else { *a * e }
    }
    #[inline(always)]
    fn val(&self, a: &E) -> E {
        *a
    }
    fn limbs(&self, a: &E) -> [E; ED] {
        a.0.map(E::from_k)
    }
    #[inline(always)]
    fn hint_k(&mut self, v: u64) -> E {
        if REC {
            // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
            unsafe { self.rec.word(v) }
        }
        E::from_k(v)
    }
    #[inline(always)]
    fn hint_e(&mut self, v: E) -> E {
        if REC {
            for x in v.0 {
                // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
                unsafe { self.rec.word(x) }
            }
        }
        v
    }
    #[inline(always)]
    fn assert_mul(&mut self, a: &E, b: &E, c: &E, what: &'static str) {
        if REC {
            // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
            unsafe { self.rec.row([*a, *b, *c]) }
        }
        self.fail(*a * *b == *c, what)
    }
    #[inline(always)]
    fn put_group(&mut self, a: &[E], b: &[E], c: &E) {
        if REC {
            assert!(a.len() <= GROUP && a.len() == b.len());
            Rec::within(self.rec.at.groups, self.rec.end.groups, "groups");
            // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
            let x = GROUP + 32 * unsafe { self.rec.ci() }.plan.group[self.rec.at.groups as usize] as usize;
            self.rec.at.groups += 1;
            for r in 0..a.len() {
                // SAFETY: the rows x + r, r < 16, belong to this group alone.
                unsafe {
                    *self.rec.rows[0].at(x + r) = a[r];
                    *self.rec.rows[1].at(x + r) = b[r]
                }
            }
            // SAFETY: x is the first row of this group.
            unsafe { *self.rec.rows[2].at(x) = *c }
        }
    }
    #[expect(
        clippy::needless_range_loop,
        reason = "limb l of the accumulator s takes limb l of each product; one index keeps the limbs of s, y and p aligned"
    )]
    fn partials(&self, a: &[E], b: &[E]) -> Vec<E> {
        assert_eq!(a.len(), b.len());
        let mut s = [0u128; ED];
        let mut out = Vec::with_capacity(a.len().div_ceil(GROUP).max(1));
        for (x, y) in a.chunks(GROUP).zip(b.chunks(GROUP)) {
            for (x, y) in x.iter().zip(y) {
                if x.is_k() {
                    for l in 0..ED {
                        s[l] ^= clmul(x.0[0], y.0[l])
                    }
                } else {
                    let p = x.mul_wide(*y);
                    for l in 0..ED {
                        s[l] ^= p[l]
                    }
                }
            }
            out.push(E::from_wide(s));
        }
        if out.is_empty() {
            out.push(E::ZERO)
        }
        out
    }
    #[inline(always)]
    fn check(&mut self, ok: bool, what: &'static str) {
        self.fail(ok, what)
    }
    #[inline(always)]
    fn assert_zero(&mut self, a: &E, what: &'static str) {
        self.fail(a.is_zero(), what)
    }
    #[inline(always)]
    fn assert_zero_k(&mut self, a: &E, what: &'static str) {
        self.fail(a.is_zero(), what)
    }
    #[inline(always)]
    fn mul(&mut self, a: &E, b: &E) -> E {
        let c = *a * *b;
        if REC {
            // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
            unsafe { self.rec.row([*a, *b, c]) }
        }
        self.hint_e(c)
    }
    #[inline(always)]
    fn mul_kk(&mut self, a: &E, b: &E) -> E {
        debug_assert!(a.is_k() && b.is_k());
        let c = kmul(a.0[0], b.0[0]);
        if REC {
            // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
            unsafe { self.rec.row([*a, *b, E::from_k(c)]) }
        }
        self.hint_k(c)
    }
    #[inline(always)]
    fn sq(&mut self, a: &E) -> E {
        let c = a.sq();
        if REC {
            // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
            unsafe { self.rec.row([*a, *a, c]) }
        }
        self.hint_e(c)
    }
    fn bits(&mut self, a: &E) -> Vec<E> {
        let v = a.0[0];
        let out: Vec<E> = (0..64).map(|i| self.hint_k(v >> i & 1)).collect();
        if REC {
            for ch in out.chunks(ED) {
                let x = self.join(ch);
                // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
                unsafe { self.rec.row([x, x, x.sq()]) }
            }
        }
        self.fail(a.is_k(), "bits");
        out
    }
    fn each<R>(&mut self, site: &'static str, n: usize, mut f: impl FnMut(&mut Self, usize) -> R) -> Vec<R> {
        if REC {
            self.rec.enter(site, n)
        }
        let out = (0..n)
            .map(|i| {
                if REC {
                    self.rec.mark(site)
                }
                f(self, i)
            })
            .collect();
        if REC {
            self.rec.mark(site)
        }
        out
    }
    fn par_each<R: Send>(
        &mut self,
        site: &'static str,
        n: usize,
        f: impl Fn(&mut Self, usize) -> R + Sync,
    ) -> Vec<R> {
        if n < 2 || rayon::current_num_threads() < 2 {
            return self.each(site, n, f);
        }
        let mut at = Vec::new();
        if REC {
            self.rec.enter(site, n);
            let mut e = self.rec.ev;
            assert!(
                // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
                unsafe { self.rec.ci() }.plan.pos[e] == self.rec.at,
                "the witness run left the recorded circuit before loop {site}"
            );
            for _ in 0..n {
                at.push(e);
                // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
                let plan = &unsafe { self.rec.ci() }.plan;
                let next = plan.next[e] as usize;
                // Ordinals that never fall give the pieces ranges that do not meet.
                assert!(plan.pos[e].at_most(&plan.pos[next]), "the plan's ordinals fall in loop {site}");
                e = next
            }
            // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
            (self.rec.at, self.rec.ev) = (unsafe { self.rec.ci() }.plan.pos[e], e + 1);
        }
        let (rec, salt) = (self.rec, self.salt);
        let done: Vec<_> = (0..n)
            .into_par_iter()
            .map(|i| {
                // SAFETY: the piece gets the ordinals of iteration i below, which no other piece has by the test above.
                let mut p = unsafe { Self::piece(rec) };
                p.salt = salt;
                if REC {
                    // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
                    let plan = &unsafe { rec.ci() }.plan;
                    let (e, up) = (plan.pos[plan.next[at[i]] as usize], rec.end);
                    (p.rec.at, p.rec.ev, p.rec.end) = (
                        plan.pos[at[i]],
                        at[i] + 1,
                        Pos {
                            words: e.words.min(up.words),
                            calls: e.calls.min(up.calls),
                            ands: e.ands.min(up.ands),
                            rows: e.rows.min(up.rows),
                            groups: e.groups.min(up.groups),
                        },
                    )
                }
                let r = f(&mut p, i);
                if REC {
                    assert!(
                        // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
                        p.rec.ev == unsafe { rec.ci() }.plan.next[at[i]] as usize,
                        "the witness run left the recorded circuit in loop {site}"
                    );
                    p.rec.mark(site)
                }
                (p.err, r)
            })
            .collect();
        done.into_iter()
            .map(|(e, r)| {
                if self.err.is_none() {
                    self.err = e
                }
                r
            })
            .collect()
    }
    fn set_salt(&mut self, salt: [E; super::super::hash::SALT_WORDS]) {
        self.salt = Some(salt)
    }
    fn salt(&self) -> Option<&[E; super::super::hash::SALT_WORDS]> {
        self.salt.as_ref()
    }
    fn open_call(&mut self) -> usize {
        self.calls.push([0; 25]);
        self.calls.len() - 1
    }
    fn record_calls(
        &mut self,
        site: &'static str,
        words: &[u64],
        cap: &[E],
        open: usize,
    ) -> Option<Calls<E>> {
        use super::super::hash::CAP0;
        use super::super::hash::MSG;
        if !REC {
            return None;
        }
        let (blocks, rest) = words.as_chunks::<MSG>();
        assert!(!blocks.is_empty() && rest.is_empty());
        for (l, v) in cap.iter().enumerate() {
            self.slot_fix(open, CAP0 + l, v)
        }
        // Iteration k runs the call that holds the words before block k, then fills the next call with block k.
        self.rec.enter(site, blocks.len());
        let (mut next, mut ran, mut out) = (self.calls[open], [0; 25], [0; 25]);
        for block in blocks {
            self.rec.mark(site);
            ran = next;
            // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
            unsafe { self.rec.call(&ran) };
            out = keccak::p12(ran);
            next = [0; 25];
            next[..MSG].copy_from_slice(block);
            next[CAP0..].copy_from_slice(&out[CAP0..]);
        }
        self.rec.mark(site);
        next[CAP0..].fill(0);
        self.calls.push(next);
        Some(Calls {
            out: Self::out(&out),
            cap_in: ran[CAP0..].iter().map(|&x| E::from_k(x)).collect(),
            open: self.calls.len() - 1,
        })
    }
    #[inline(always)]
    fn slot_free(&mut self, id: usize, i: usize, v: u64) -> E {
        self.calls[id][i] = v;
        E::from_k(v)
    }
    #[inline(always)]
    fn slot_fix(&mut self, id: usize, i: usize, v: &E) {
        self.fail(v.is_k(), "lane outside K");
        self.calls[id][i] = v.0[0]
    }
    fn run_call(&mut self, id: usize) -> Out<E> {
        let u = self.calls[id];
        if REC {
            // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
            unsafe { self.rec.call(&u) }
        }
        Self::out(&keccak::p12(u))
    }
    fn and(&mut self, a: &E, b: &E) -> E {
        self.fail(a.is_k() && b.is_k(), "AND of a value outside K");
        let c = a.0[0] & b.0[0];
        if REC {
            Rec::within(self.rec.at.ands, self.rec.end.ands, "AND slots");
            // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
            let ci = unsafe { self.rec.ci() };
            let p = ci.plan.and[self.rec.at.ands as usize] as usize;
            self.rec.at.ands += 1;
            for (k, v) in [a.0[0], b.0[0], c].into_iter().enumerate() {
                // SAFETY: the slot's three words lie 8 columns apart in one instance, and no other slot has them.
                unsafe { *self.rec.w.at(p + ((k * ANDS) << ci.lay.lu)) = v }
            }
        }
        E::from_k(c)
    }
    fn and_wires(&mut self, a: &E, b: &E) -> [E; 3] {
        let c = self.and(a, b);
        [E::from_k(a.0[0]), E::from_k(b.0[0]), c]
    }
    fn stmt_word(&mut self, i: usize, v: u64) -> E {
        if REC {
            // SAFETY: this runs under REC alone, where the Rec meets the contract of `piece`.
            let l = unsafe { self.rec.ci() }.lay;
            assert!(i < 1 << l.sl);
            // SAFETY: i < 2^sl, and the plan puts nothing on statement words.
            unsafe { *self.rec.w.at(l.phys(l.stmt(i))) = v }
        }
        E::from_k(v)
    }
    #[inline(always)]
    fn comb_k(&self, x: &[E], k: &[u64]) -> E {
        assert!(x.iter().all(|x| x.is_k()), "not K-valued");
        E::from_k(reduce(x.iter().zip(k).fold(0, |s, (x, &k)| s ^ clmul(x.0[0], k))))
    }
    #[expect(
        clippy::needless_range_loop,
        reason = "limb l of the accumulator s takes limb l of each product; one index keeps the limbs of s and x aligned"
    )]
    fn lincomb_k(&self, xs: &[E], ks: &[u64]) -> E {
        let mut s = [0u128; ED];
        for (x, &k) in xs.iter().zip(ks) {
            for l in 0..ED {
                s[l] ^= clmul(x.0[l], k)
            }
        }
        E::from_wide(s)
    }
    #[inline(always)]
    fn join(&self, w: &[E]) -> E {
        let mut r = E::ZERO;
        for (i, x) in w.iter().enumerate() {
            assert!(x.is_k(), "not K-valued");
            r.0[i] = x.0[0]
        }
        r
    }
}
