//! The fast evaluator of a term list: the value of Terms::eval, regrouped for vector instructions.
//!
//! ```text
//! Tab(P) = sum over classes (sel, l) of eq(P.sel, sel) Y^l sum over segments T(segment) kappa(template)
//! ```
//!
//! A segment is the part of a template with one matrix and one limb l of the coefficients. T is a sum of
//! entries of the outer table `O[r][c]` = eq(low rows, r) eq(low columns, c), of
//! `O3[r][c] = sum_l Y^l O[r][c + l]` (a whole element) and of blocks of O times eight coefficients in K. kappa sums, over the groups of a
//! template (its runs under one weight: the tables' eq and the term's coefficient), the weight times the
//! runs' values. A long diagonal is summed from contiguous loads; a broadcast or a gather first adds its
//! range of one table and is then a point; eight groups take their points side by side. Single elements are
//! kept in slots of four words, so that one 256-bit load fetches an element.
//!
//! Safety. The evaluator reads and writes its scratch (Scr) through raw pointers without bounds checks.
//! Eval::with stores every index from a list that passes its asserts (the caps on terms, template entries,
//! pairs and expanded entries, runs inside the stack, entries inside their templates), and sizes() gives each
//! part of the scratch room for the largest index that refers to it. So every access lies inside the part
//! that it names, for an Eval that Eval::with built and a Scr that the same Eval's scratch() made.
use super::layout::Stack;
use super::terms::CB;
use crate::outer::field::*;
use crate::outer::pool::Buf;
use crate::outer::simd::E8;
use crate::outer::simd::E8W;
use crate::outer::simd::K8;
use crate::outer::simd::K8W;
use crate::outer::simd::KAR;
use aggregate_simd::isa::*;
/// Loads, stores and sums on lanes of vectors.
mod lanes;
pub(crate) use lanes::*;
/// Partial values: over the rows, the columns or the matrices alone.
mod partial;
/// The plan of an evaluation, built from a term list.
mod plan;

type Z = __m512i;
type Y = __m256i;
/// Diagonals of at least this length are summed by blocks.
const LONG: u32 = 5;
/// Diagonals of at least this length are summed over whole blocks of rows by the coarse tables.
const COARSE: u32 = 72;
/// The most points that a lane of an octet takes.
const STEPS: usize = 12;

/// Eight groups evaluated side by side.
struct Oct {
    /// The points of each lane.
    steps: u32,
    /// The first point.
    at: u32,
    /// Whether values of diagonals are added to the lanes.
    hasv: bool,
    /// Whether every lane's weight is 1.
    unit: bool,
    /// The weight of each lane.
    wt: [u32; 8],
    /// The template of each lane.
    tpl: [u32; 8],
}
/// The prepared evaluation of one term list.
pub struct Eval {
    /// The stack.
    st: Stack,
    /// The row bits of the templates in use.
    rbs: Vec<usize>,
    /// The blocks of eight of the row table of each row width.
    na: Vec<usize>,
    /// The blocks of eight of the column table.
    nb: usize,
    /// The first slot of each row table.
    a0: Vec<usize>,
    /// For each block of the row tables: bit 0 if diagonals read it, bit 1 if its slots are read.
    use_a: Vec<u8>,
    /// The same for the column table.
    use_b: Vec<u8>,
    /// Range sums appended to the row tables: (first slot, step, length); then one slot of zero.
    sa: Vec<[u32; 3]>,
    /// Range sums appended to the column table.
    sb: Vec<[u32; 3]>,
    /// Long diagonals (first row slot, first column slot, length), eight to a batch.
    diag: Vec<[u32; 3]>,
    /// Diagonals of the coarse tables (one entry a block of eight rows), eight to a batch.
    cdiag: Vec<[u32; 3]>,
    /// For each coarse diagonal, the factor that the low three coordinates give.
    cfac: Vec<[u32; 8]>,
    /// Values of diagonals added to lanes: `L[group slot]` += `V[value]`.
    vadd: Vec<[u32; 2]>,
    /// The octets of groups.
    octs: Vec<Oct>,
    /// The points of the octets: row and column slots of each lane.
    pts: Vec<[[u32; 8]; 2]>,
    /// The weights: tables and coefficient.
    wts: Vec<(Vec<u32>, E)>,
    /// A set of tables common to all terms, applied at the end.
    common: Option<Vec<u32>>,
    /// Sets of tables applied to a whole class: a template all of whose terms have one set of tables is in
    /// classes of that set.
    sets: Vec<Vec<u32>>,
    /// The templates in use.
    ntpl: usize,
    /// Blocks of the outer tables (row width, row, block of columns), as slots of O, of O3 and as vectors of
    /// O.
    ob: [Vec<[u8; 3]>; 3],
    /// Segments by length: (slot, end of its items).
    segs: Vec<[u32; 2]>,
    /// The items of the segments: slots of the outer tables.
    items: Vec<u32>,
    /// Segments with coefficients in K, eight to a batch: (slot, end of its chunks).
    ksegs: Vec<[u32; 2]>,
    /// The chunks: a block of O and eight coefficients in K.
    chunks: Vec<(u32, K8)>,
    /// Entries of O times a coefficient in K, eight segments side by side: (segment slots, end of the steps).
    ko: Vec<([u32; 8], u32)>,
    /// The steps of ko.
    ks: Vec<([u32; 8], K8)>,
    /// Entries of O times a coefficient in E, eight segments side by side.
    eo: Vec<([u32; 8], u32)>,
    /// The steps of eo.
    es: Vec<([u32; 8], E8)>,
    /// Classes: set of tables (0 for none), matrix, limb and end in octets of segments.
    classes: Vec<(u32, u8, u8, u32)>,
    /// The template of each segment slot.
    stpl: Vec<u32>,
}

/// The scratch of one evaluation: one buffer cut into sixteen parts.
pub(crate) struct Scr {
    /// The buffer, which the pointers point into.
    _buf: Buf<K8>,
    /// The first word of each part.
    p: [*mut u64; 16],
    /// The sizes of the parts in vectors of eight words, as the evaluator that made it computed them. A Scr
    /// is read only by an evaluator with the same sizes (spread and by_selector check it).
    size: [usize; 16],
}
// SAFETY: a Scr owns its buffer and holds only addresses into it. Its parts are written through a fresh Scr
// or through &mut Scr, and read through &Scr, so a Scr shared between threads is only read.
unsafe impl Send for Scr {}
unsafe impl Sync for Scr {}

/// A count or address that the evaluator stores as u32. Eval::with's asserts keep every such value below
/// 2^32; the conversion is checked all the same, so that a value that broke that argument stops the build of
/// the evaluator instead of wrapping an end below its start.
#[inline]
fn n32(n: usize) -> u32 {
    u32::try_from(n).expect("an evaluator count past 2^32")
}

impl Eval {
    /// A scratch for this evaluator.
    pub(crate) fn scratch(&self) -> Scr {
        let size = self.sizes();
        let buf = Buf::<K8>::pooled(size.iter().sum());
        let mut at = buf.ptr();
        // SAFETY: the parts are consecutive and their sizes sum to the buffer's length, so every pointer lies
        // inside the buffer or one past its end.
        let p = size.map(|s| unsafe {
            let q = at;
            at = at.add(s);
            q as *mut u64
        });
        Scr { _buf: buf, p, size }
    }
    /// The sizes of the parts of a scratch, in vectors of eight words.
    fn sizes(&self) -> [usize; 16] {
        let (nat, nb) = (self.na.iter().sum::<usize>(), self.nb);
        let (nca, ncb) = (self.na.iter().map(|n| n.div_ceil(8)).sum::<usize>(), (nb + 1).div_ceil(8));
        let slots = |n: usize| (4 * n).div_ceil(8) + 4;

        [
            ED * (nat.max(nb).max(8) + 1),
            ED * (nat + 1),
            ED * (nb + 1),
            slots(8 * nat + self.sa.len() + 1),
            slots(8 * nb + self.sb.len() + 1),
            slots(self.diag.len() + self.cdiag.len()),
            slots(8 * self.octs.len()),
            slots(self.wts.len()),
            slots(self.ntpl + 1),
            slots(8 * (self.ob[0].len() + self.ob[1].len())),
            ED * self.ob[2].len(),
            slots(self.stpl.len() + 1),
            ED * 9 * (1 + self.rbs.len()),
            ED * (nca + 1),
            ED * (ncb + 1),
            slots(16 * self.rbs.len()),
        ]
    }
    /// Writes the table of the high row (side 0) or column (side 1) coordinates into s, by limb for the
    /// diagonals and in slots for the points, with its range sums.
    ///
    /// # Safety
    /// s is a scratch of this evaluator, and p has the coordinates of that side of the stack.
    #[inline(always)]
    unsafe fn table(&self, s: &Scr, side: usize, p: &[E]) {
        // SAFETY: the caller's duty; every slot and block written lies inside its part (see the module doc).
        unsafe {
            let [tmp, soa_a, soa_b, ta, tb, ..] = s.p;
            let (tmp, nat, nb, zero) =
                (tmp as *mut E8, self.na.iter().sum::<usize>(), self.nb, _mm256_setzero_si256());
            let table =
                |r: &[E], n: usize, first: usize, all: usize, soa: *mut u64, aos: *mut u64, used: &[u8]| {
                    let put = |j: usize, v: E8| {
                        let u = *used.get_unchecked(first + j);
                        if u & 1 != 0 {
                            for l in 0..ED {
                                stz(soa.add(8 * (l * (all + 1) + first + j)), v.0[l].0)
                            }
                        }
                        if u & 2 != 0 {
                            put8(aos, 8 * (first + j), v)
                        }
                    };
                    eq_upto(r, n, tmp, 1);
                    if n == 1 {
                        return put(0, *tmp);
                    }
                    let x = E8::splat(r[3]);
                    for j in 0..n.div_ceil(2) {
                        let odd = 2 * j + 1 < n;
                        if used[first + 2 * j] == 0 && !(odd && used[first + 2 * j + 1] != 0) {
                            continue;
                        }
                        let v = *tmp.add(j);
                        let h = v * x;
                        put(2 * j, v + h);
                        if odd {
                            put(2 * j + 1, h)
                        }
                    }
                };
            if side == 0 {
                for (i, &rb) in self.rbs.iter().enumerate() {
                    table(&p[rb..], self.na[i], self.a0[i] / 8, nat, soa_a, ta, &self.use_a)
                }
            } else {
                table(&p[CB..], nb, 0, nb, soa_b, tb, &self.use_b)
            }
            let (sums, t, top) = if side == 0 { (&self.sa, ta, 8 * nat) } else { (&self.sb, tb, 8 * nb) };
            for (k, &[i0, stride, len]) in sums.iter().enumerate() {
                let mut x = zero;
                for i in 0..len {
                    x = _mm256_xor_si256(x, ldy(t, i0 + stride * i))
                }
                sty(t, (top + k) as u32, x);
            }
            sty(t, (top + sums.len()) as u32, zero);
        }
    }
    /// Writes each weight's value into s: of gives the sum of eq over a set of tables.
    ///
    /// # Safety
    /// s is a scratch of this evaluator.
    #[inline(always)]
    unsafe fn weights(&self, s: &Scr, of: &dyn Fn(&[u32]) -> E) {
        // SAFETY: s's part 7 has a slot of four words for each weight.
        unsafe {
            for (i, (tys, c)) in self.wts.iter().enumerate() {
                let x = if tys.is_empty() {
                    *c
                } else if *c == E::ONE {
                    of(tys)
                } else {
                    of(tys) * *c
                };
                for l in 0..4 {
                    *s.p[7].add(4 * i + l) = if l < ED { x.0[l] } else { 0 }
                }
            }
        }
    }
    /// Writes kappa of every template into s, from the two tables and the weights.
    ///
    /// # Safety
    /// s is a scratch of this evaluator on which table (both sides) and weights have run, and pr and pc are
    /// the row and column coordinates of the stack.
    #[inline(always)]
    unsafe fn kappa(&self, s: &Scr, pr: &[E], pc: &[E]) {
        // SAFETY: the caller's duty; the plan's indices lie inside the parts of s (see the module doc).
        unsafe {
            let [tmp, soa_a, soa_b, ta, tb, tv, tl, tw, kap, _, _, _, _, coa, cob, fac] = s.p;
            let (tmp, nat, nb, zero) =
                (tmp as *mut E8, self.na.iter().sum::<usize>(), self.nb, _mm256_setzero_si256());
            let (nca, ncb) = (self.na.iter().map(|n| n.div_ceil(8)).sum::<usize>(), (nb + 1).div_ceil(8));
            let mut w = [[_mm512_setzero_si512(); ED]; 8];
            let mut sums = |d8: &[[u32; 3]], sa: *const u64, na: usize, sb: *const u64, nb: usize| {
                for (k, &[a, c, len]) in d8.iter().enumerate() {
                    let (pa, pb) = (sa.add(a as usize), sb.add(c as usize));
                    let mut s = [_mm512_setzero_si512(); KAR];
                    let ld = |q: *const u64, all: usize, i: usize, m: u8| {
                        E8(crate::outer::arr::from_fn(|l| {
                            K8(_mm512_maskz_loadu_epi64(m, q.add(8 * l * (all + 1) + i) as *const _))
                        }))
                    };
                    let mut i = 0;
                    while i < len as usize {
                        let m = (0xffu32 >> (8 - (len as usize - i).min(8))) as u8;
                        kar_sum(&mut s, ld(pa, na, i, m), ld(pb, nb, i, m));
                        i += 8
                    }
                    w[k] = kar_close(s);
                }
                fold8(&w)
            };
            for (b, d8) in self.diag.as_chunks::<8>().0.iter().enumerate() {
                put8(tv, 8 * b, sums(d8, soa_a, nat, soa_b, nb))
            }
            if !self.cdiag.is_empty() {
                let coarse = |r: &[E], n: usize, first: usize, all: usize, soa: *mut u64| {
                    let have = n.min(1 << (r.len() - 3).saturating_sub(3));
                    eq_blocks(&r[3..], have, tmp);
                    for j in 0..n {
                        for l in 0..ED {
                            stz(
                                soa.add(8 * (l * (all + 1) + first + j)),
                                if j < have { (*tmp.add(j)).0[l].0 } else { _mm512_setzero_si512() },
                            )
                        }
                    }
                };
                coarse(&pc[CB..], ncb, 0, ncb, cob);
                let lb = eq_table(&pc[CB..CB + 3]);
                let mut first = 0;
                for (i, &rb) in self.rbs.iter().enumerate() {
                    if pr.len() < rb + 3 {
                        continue;
                    }
                    coarse(&pr[rb..], self.na[i].div_ceil(8), first, nca, coa);
                    first += self.na[i].div_ceil(8);
                    let la = eq_table(&pr[rb..rb + 3]);
                    let (mut n, mut k) = (E8W::zero(), E8W::zero());
                    for u in 0..8 {
                        let at = |f: &dyn Fn(usize) -> bool| {
                            E8::from_slice(&crate::outer::arr::from_fn::<E, 8, _>(|d| {
                                if f(u + d) { lb[(u + d) & 7] } else { E::ZERO }
                            }))
                        };
                        n += E8::splat(la[u]).mul_wide(at(&|x| x < 8));
                        k += E8::splat(la[u]).mul_wide(at(&|x| x >= 8));
                    }
                    put8(fac, 16 * i, n.reduce());
                    put8(fac, 16 * i + 8, k.reduce());
                }
                for (b, (d8, f)) in self.cdiag.as_chunks::<8>().0.iter().zip(&self.cfac).enumerate() {
                    put8(tv, self.diag.len() + 8 * b, sums(d8, coa, nca, cob, ncb) * pick8(fac, f))
                }
            }
            for (i, o) in self.octs.iter().enumerate() {
                if o.hasv {
                    for k in 0..4 {
                        stz(tl.add(32 * i + 8 * k), _mm512_setzero_si512())
                    }
                }
            }
            for &[g, v] in &self.vadd {
                sty(tl, g, _mm256_xor_si256(ldy(tl, g), ldy(tv, v)))
            }
            for i in 0..=self.ntpl as u32 {
                sty(kap, i, zero)
            }
            for (i, o) in self.octs.iter().enumerate() {
                let mut v = if o.hasv { get8(tl, 8 * i) } else { E8::zero() };
                if o.steps > 0 {
                    let mut s = E8W::zero();
                    for q in self.pts.get_unchecked(o.at as usize..(o.at + o.steps) as usize) {
                        s += pick8(ta, &q[0]).mul_wide(pick8(tb, &q[1]))
                    }
                    v = E8(crate::outer::arr::from_fn(|l| s.0[l].reduce_add(v.0[l])));
                }
                if !o.unit {
                    v = v * pick8(tw, &o.wt)
                }
                let z = to_aos(v);
                for k in 0..4 {
                    let (x, y) = (o.tpl[2 * k], o.tpl[2 * k + 1]);
                    sty(kap, x, _mm256_xor_si256(ldy(kap, x), _mm512_castsi512_si256(z[k])));
                    sty(kap, y, _mm256_xor_si256(ldy(kap, y), _mm512_extracti64x4_epi64::<1>(z[k])));
                }
            }
            sty(kap, self.ntpl as u32, zero);
        }
    }
    /// The tables of the low coordinates: the columns' (single words and whole elements) are returned, and
    /// the rows' are written into s.
    ///
    /// # Safety
    /// s is a scratch of this evaluator, and pr and pc are the row and column coordinates of the stack.
    #[inline(always)]
    unsafe fn lows(&self, s: &Scr, pr: &[E], pc: &[E]) -> [[E8; 8]; 2] {
        // SAFETY: the caller's duty (# Safety above).
        unsafe {
            let (tmp, low) = (s.p[0] as *mut E8, s.p[12]);
            let lows = |k: usize, r: &[E]| {
                let n = 1 << (r.len() - 3);
                eq_blocks(r, n, tmp);
                for l in 0..ED {
                    for j in 0..9 {
                        stz(
                            low.add(72 * (ED * k + l) + 8 * j),
                            if j < n { (*tmp.add(j)).0[l].0 } else { _mm512_setzero_si512() },
                        )
                    }
                }
            };
            lows(0, &pc[..CB]);
            for (i, &rb) in self.rbs.iter().enumerate() {
                lows(1 + i, &pr[..rb])
            }
            let col = |c: usize| E8(crate::outer::arr::from_fn(|l| K8(ldz(low.add(72 * l + c)))));
            [
                crate::outer::arr::from_fn(|j| col(8 * j)),
                crate::outer::arr::from_fn(|j| {
                    (0..ED - 1).rev().fold(col(8 * j + ED - 1), |s, l| s.mul_y() + col(8 * j + l))
                }),
            ]
        }
    }
    /// The row factor of O at a block (row width, row, block of columns): eq(low rows, row) in every lane.
    ///
    /// # Safety
    /// s is a scratch of this evaluator on which lows has run, and b is a block of the plan.
    #[inline(always)]
    unsafe fn row(&self, s: &Scr, b: &[u8; 3]) -> E8 {
        // SAFETY: the caller's duty (# Safety above).
        unsafe {
            E8(crate::outer::arr::from_fn(|l| {
                K8::splat(*s.p[12].add(72 * (ED * (1 + b[0] as usize) + l) + b[1] as usize))
            }))
        }
    }
    /// Writes T of every segment into s.
    ///
    /// # Safety
    /// s is a scratch of this evaluator, and pr and pc are the row and column coordinates of the stack.
    #[inline(always)]
    unsafe fn segments(&self, s: &Scr, pr: &[E], pc: &[E]) {
        // SAFETY: the caller's duty; the items and chunks of the plan lie inside the parts of s (see the
        // module doc).
        unsafe {
            let (to, to8, tt, zero) = (s.p[9], s.p[10] as *mut E8, s.p[11], _mm256_setzero_si256());
            let ec = self.lows(s, pr, pc);
            let row = |b: &[u8; 3]| self.row(s, b);
            for (i, b) in self.ob[0].iter().enumerate() {
                put8(to, 8 * i, row(b) * ec[0][b[2] as usize & 7])
            }
            for (i, b) in self.ob[1].iter().enumerate() {
                put8(to, 8 * (self.ob[0].len() + i), row(b) * ec[1][b[2] as usize & 7])
            }
            for (i, b) in self.ob[2].iter().enumerate() {
                *to8.add(i) = row(b) * ec[0][b[2] as usize & 7]
            }
            for i in 0..=self.stpl.len() as u32 {
                sty(tt, i, zero)
            }
            let mut i = 0;
            for &[slot, end] in &self.segs {
                let mut x = zero;
                for &k in self.items.get_unchecked(i..end as usize) {
                    x = _mm256_xor_si256(x, ldy(to, k))
                }
                sty(tt, slot, x);
                i = end as usize;
            }
            let mut i = 0;
            let (mut out, mut w) = ([0u64; 32], [[_mm512_setzero_si512(); ED]; 8]);
            for s8 in self.ksegs.as_chunks::<8>().0.iter() {
                for (k, &[_, end]) in s8.iter().enumerate() {
                    let mut s = [_mm512_setzero_si512(); ED];
                    for &(b, c) in self.chunks.get_unchecked(i..end as usize) {
                        let o = *to8.add(b as usize);
                        for l in 0..ED {
                            let q = o.0[l].mul_wide(c);
                            s[l] = x3(s[l], q.0, q.1)
                        }
                    }
                    w[k] = s;
                    i = end as usize;
                }
                put8(out.as_mut_ptr(), 0, fold8(&w));
                for (k, &[slot, _]) in s8.iter().enumerate() {
                    sty(tt, slot, _mm256_xor_si256(ldy(tt, slot), ldy(out.as_ptr(), lane_of(k) as u32)))
                }
            }
            let mut i = 0;
            for (at, end) in &self.ko {
                let mut s = E8W::zero();
                for (q, k) in self.ks.get_unchecked(i..*end as usize) {
                    s += pick8(to, q).mul_k_wide(*k)
                }
                add8(tt, at, s.reduce());
                i = *end as usize;
            }
            let mut i = 0;
            for (at, end) in &self.eo {
                let mut s = E8W::zero();
                for (q, e) in self.es.get_unchecked(i..*end as usize) {
                    s += pick8(to, q).mul_wide(*e)
                }
                add8(tt, at, s.reduce());
                i = *end as usize;
            }
        }
    }
    /// Calls f(set, matrix, value) for each class, with the sum over its segments of T kappa, times Y^l.
    ///
    /// # Safety
    /// s is a scratch of this evaluator on which kappa (or kappa_at's) and segments have run.
    #[inline(always)]
    unsafe fn products(&self, s: &Scr, mut f: impl FnMut(u32, u8, E)) {
        // SAFETY: the caller's duty (# Safety above).
        unsafe {
            let (kap, tt, mut o) = (s.p[8], s.p[11], 0);
            for &(set, sel, l, end) in &self.classes {
                let mut w = [_mm512_setzero_si512(); KAR];
                while o < end as usize {
                    kar_sum(&mut w, get8(tt, 8 * o), pick8(kap, self.tpl8(o)));
                    o += 1
                }
                let w = kar_close(w);
                let mut v =
                    E8(crate::outer::arr::from_fn(|k| K8W(w[k], _mm512_setzero_si512()).reduce())).hsum();
                for _ in 0..l {
                    v = v.mul_y()
                }
                f(set, sel, v);
            }
        }
    }
    /// The templates of octet o of segment slots.
    ///
    /// # Safety
    /// o is below the octets of segments that the plan holds.
    #[inline(always)]
    unsafe fn tpl8(&self, o: usize) -> &[u32; 8] {
        // SAFETY: stpl holds eight templates for each octet, and o is below their number (the caller's duty).
        unsafe { &*(self.stpl.as_ptr().add(8 * o) as *const [u32; 8]) }
    }
    /// The value at a point of the stack.
    #[inline(always)]
    pub fn eval(&self, p: &[E]) -> E {
        // SAFETY: the scratch is this evaluator's own and the point has the stack's coordinates (asserted
        // below), which is all that table, weights, kappa, segments and products ask.
        unsafe {
            let st = &self.st;
            assert_eq!(p.len(), st.vars());
            let (pc, pr, ps, pt) = (
                &p[..st.mu],
                &p[st.mu..st.mu + st.m],
                &p[st.mu + st.m..st.mu + st.m + 2],
                &p[st.mu + st.m + 2..],
            );
            let et = eq_table(pt);
            let of = |tys: &[u32]| tys.iter().map(|&y| et[y as usize]).sum::<E>();
            let scale = self.common.as_ref().map_or(E::ONE, |t| of(t));
            if scale.is_zero() || self.octs.is_empty() {
                return E::ZERO;
            }
            let s = self.scratch();
            self.table(&s, 0, pr);
            self.table(&s, 1, pc);
            self.weights(&s, &of);
            self.kappa(&s, pr, pc);
            self.segments(&s, pr, pc);
            let es = eq_table(ps);
            let (mut total, mut part, mut cur) = (E::ZERO, E::ZERO, 0);
            let close = |part: E, set: u32| {
                if set == 0 { part } else { part * of(&self.sets[set as usize]) }
            };
            self.products(&s, |set, sel, v| {
                if set != cur {
                    total += close(part, cur);
                    (part, cur) = (E::ZERO, set)
                }
                part += v * es[sel as usize];
            });
            (total + close(part, cur)) * scale
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outer::field::CheckRng;
    use crate::outer::terms::Dim;
    use crate::outer::terms::Ent;
    use crate::outer::terms::Pack;
    use crate::outer::terms::Run;
    use crate::outer::terms::Template;
    use crate::outer::terms::Term;
    use crate::outer::terms::Terms;

    /// A list of two tables with short and long diagonals, broadcasts, gathers and points, and coefficients in K
    /// and in E. It leaves diag, chunks and O3 empty, and all its segments have limb 0 and one row width.
    pub(crate) fn list(rng: &mut CheckRng) -> Terms {
        let st = Stack { mu: 14, m: 14, lty: 1 };
        let dims = vec![Dim { mu: 14, m: 14, rb: 5 }, Dim { mu: 12, m: 12, rb: 5 }];
        let k = |x: u64| {
            let mut e = [0; ED];
            e[0] = x;
            e
        };
        let mut tpls = Vec::new();
        for t in 0..4u8 {
            let mut ents: Vec<Ent> = (0..6u8)
                .map(|i| Ent {
                    sel: (t + i) % 4,
                    r: (7 * i + t) % 32,
                    c: (11 * i + 3 * t) % 64,
                    e: if i % 2 == 0 { k(u64::from(i) + 1) } else { rng.e().0 },
                })
                .collect();
            ents.sort_by_key(|e| (e.sel, e.r, e.c));
            ents.dedup_by_key(|e| (e.sel, e.r, e.c));
            tpls.push(Template { rb: 5, ents })
        }
        let run = |r0, sr, c0, sc, len| Run { r0, sr, c0, sc, len };
        let runs = [
            run(0, 1, 0, 1, 3),
            run(5, 1, 9, 1, 100),
            run(200, 0, 1, 2, 40),
            run(3, 3, 7, 0, 20),
            Run::point(17, 29),
            run(8, 2, 8, 2, 9),
        ];
        let mut terms = Vec::new();
        for (i, r) in runs.into_iter().enumerate() {
            let coef = if i % 2 == 0 { k(1) } else { rng.e().0 };
            terms.push(Term { ty: 0, tpl: (i % 4) as u32, run: r, coef });
            if r.r0 + r.sr * (r.len - 1) < 128 && r.c0 + r.sc * (r.len - 1) < 64 {
                terms.push(Term { ty: 1, tpl: ((i + 1) % 4) as u32, run: r, coef: k(3) })
            }
        }
        terms.sort();
        Terms { st, dims, tpls, terms }
    }

    #[test]
    fn the_fast_value_is_the_plain_one() {
        let mut rng = CheckRng::new(3);
        let t = list(&mut rng);
        t.check_form().unwrap();
        let e = Eval::new(&t);
        for _ in 0..3 {
            let p = rng.es(t.st.vars());
            assert_eq!(e.eval(&p), t.eval(&p));
        }
    }

    #[test]
    fn the_packed_form_holds_the_list() {
        let t = list(&mut CheckRng::new(4));
        let b = t.encode();
        assert_eq!(Terms::decode(&b).unwrap(), t);
        assert!(Terms::decode(&b[..b.len() / 2]).is_err(), "a cut form");
        assert_eq!(Terms::decode(&[&b[..], &[0]].concat()), Err("trailing bytes"));
        // A changed byte gives no panic. It may give the same list.
        for i in 0..b.len() {
            let mut other = b.clone();
            other[i] ^= 1 << (i % 8);
            let _ = Terms::decode(&other);
        }
    }
}
