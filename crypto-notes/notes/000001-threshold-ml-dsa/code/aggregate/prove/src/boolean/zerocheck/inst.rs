//! Prover of the zerocheck rounds of the Boolean half over the slot coordinates, then over the steps.
//! The rounds are those of specs/aggregate-inner-proof.md, section 8, taken two coordinates a pass.
//! From 2^8 slots on, a first pass evaluates the first grid on sums of slots and stores nothing.
//! The next pass binds the challenges so far in its matrices, stores a table and evaluates the next grid.
//! Later passes fold that table in place, and every factor carries the square root of `kappa(y)`.
use super::lanes::*;
use super::*;
use crate::boolean::simd::*;
use core::ops::Range;
use std::sync::Mutex;

const LIMBS: usize = ED;
type Quad = [E8; 4];
/// The vectors of a `Quad`.
const QV: usize = 4 * LIMBS;
/// The most rows of a group.
const RG: usize = 8;
/// The sets of matrices: `5 y + x` for lane `x` of chi row `y`, then two for each plane of generic rows.
const SETS: usize = 25 + 32;
/// The rows of a group: a chi round of a unit, or generic rows.
#[derive(Clone, Copy)]
enum Kind {
    /// Round `r` of unit `i`, as `(i, r)`.
    Chi(usize, usize),
    /// Bit `j` stands for generic row `16 t + j`.
    Gen(u16),
}
/// The rows of one step `t`: rows `row0` to `row0 + len - 1` of the table.
#[derive(Clone, Copy)]
struct Group {
    kind: Kind,
    t: usize,
    row0: usize,
    len: usize,
}
impl Group {
    /// The mask of the planes `y` that the rows hold.
    fn planes(&self) -> u32 {
        match self.kind {
            Kind::Chi(..) => 31,
            Kind::Gen(mask) => (mask as u32) << Y_GEN,
        }
    }
}
/// The set bits of `mask`, lowest first.
fn bits(mask: u32) -> impl Iterator<Item = usize> {
    (0..32).filter(move |j| mask >> j & 1 == 1)
}
/// The data that all passes share.
struct Ctx<'a> {
    s: &'a Slots<'a>,
    groups: Vec<Group>,
    /// The runs of groups that a task takes: at most 24, never past the start of a unit, shorter near the
    /// end.
    runs: Vec<Range<usize>>,
    rows: usize,
    /// `eq(r_t, .)`, filled with zeros to at least eight entries.
    et: Vec<E>,
    /// The square roots of `kappa`.
    root: [E; 32],
    /// The Lagrange weights, eight to a vector.
    lag: [E8; 8],
}
impl<'a> Ctx<'a> {
    fn new(s: &'a Slots<'a>, r_t: &[E], lag: &[E; 64]) -> Self {
        let (mut groups, mut rows) = (vec![], 0);
        let mut push = |kind, t, len| {
            groups.push(Group { kind, t, row0: rows, len });
            rows += len
        };
        for (i, u) in s.circuit().units.iter().enumerate() {
            (0..u.rc.len()).for_each(|r| push(Kind::Chi(i, r), u.t0 + r, 5))
        }
        for (t, live) in s.live().iter().enumerate() {
            for half in [live & 0xff, live & 0xff00].into_iter().filter(|x| *x != 0) {
                push(Kind::Gen(half), t, half.count_ones() as usize)
            }
        }
        let (mut runs, mut at) = (vec![], 0);
        while at < groups.len() {
            let most = ((groups.len() - at) / (2 * rayon::current_num_threads())).clamp(1, 24);
            let goes_on = |g: &&Group| !matches!(g.kind, Kind::Chi(_, 0));
            let len = 1 + groups[at + 1..].iter().take(most - 1).take_while(goes_on).count();
            runs.push(at..at + len);
            at += len
        }
        let mut et = eq_table(r_t);
        et.resize(et.len().max(8), E::ZERO);
        let lag = crate::boolean::arr::from_fn(|s| E8::from_slice(&lag[8 * s..]));
        Ctx { s, groups, runs, rows, et, root: kappa_roots(), lag }
    }
    /// Entry `set * pre.len() + b` maps a word to its bits weighed by `lag`, times the set's coefficient and
    /// `pre[b]`.
    fn matrices(&self, pre: &[E]) -> Buf<Mats> {
        let coef = |set: usize| match set.checked_sub(25) {
            None => self.root[set / 5] * f8_to_k(DELTA[set % 5]),
            Some(x) => self.root[Y_GEN + x / 2] * f8_to_k([1, ALPHA][x % 2]),
        };
        let mut mats = Buf::<Mats>::pooled(SETS * pre.len());
        mats.par_iter_mut().enumerate().for_each(|(i, m)| {
            let c = E8::splat(coef(i / pre.len()) * pre[i % pre.len()]);
            matrices(|s| self.lag[s].mul(c), m)
        });
        mats
    }
    /// The first slot of the zero tail.
    fn zero(&self) -> usize {
        self.s.tail().zero_from()
    }
}
/// The square roots of `kappa`, eight at a time.
fn kappa_roots() -> [E; 32] {
    let root = |x: &[E]| (1..E::BITS).fold(E8::from_slice(x), |x, _| x.sqr()).to_array();
    kappa().chunks(8).flat_map(root).collect::<Vec<E>>().try_into().unwrap()
}
/// The entries of one grid cell for each row of a group, with one vector of padding.
#[repr(C, align(64))]
struct Cell {
    rows: [[Quad; 4]; RG],
    _pad: V,
}
/// The size of a `Cell` in vectors.
const CELL: usize = size_of::<Cell>() / size_of::<V>();
/// The cell and the entry of group `q` of output batch `j`, where a task holds `JB` output batches.
const fn place<const JB: usize>(j: usize, q: usize) -> (usize, usize) {
    ((8 * j + q) % (2 * JB), (8 * j + q) / (2 * JB))
}
/// Writes the eight groups of the planes' words to limb `l` of factor `k` at `place::<JB>(0, q)` from `out`.
///
/// # Safety
///
/// For each `q < 8` with `(cell, entry) = place::<JB>(0, q)`, the caller must make
/// `out + cell * CELL + entry * QV + k * LIMBS + l` valid for a write of a `V`.
/// That address must also be aligned to 64 bytes.
#[inline(always)]
unsafe fn put<const JB: usize>(p: Planes, out: *mut V, k: usize, l: usize) {
    let w = p2w(p);
    for q in 0..8 {
        let (cell, entry) = place::<JB>(0, q);
        // SAFETY: the address of the contract.
        unsafe { *out.add(cell * CELL + entry * QV + k * LIMBS + l) = w[q] };
    }
}
#[inline(always)]
/// The sum of two sets of planes.
fn add8(a: Planes, b: Planes) -> Planes {
    crate::boolean::arr::from_fn(|i| xor(a[i], b[i]))
}
/// Writes the four factors of a chi row from its five lanes, for each limb.
///
/// # Safety
///
/// For `x < 5` and `b < nb`, lane `x` of source `b` must be readable at `d + x + 25 b`, and its matrices
/// at `m + x ms + b`, all aligned. The writes must be valid as `put` requires for factors `k < 4`.
#[inline(never)]
unsafe fn fold_chi<const JB: usize>(d: *const Planes, m: *const Mats, ms: usize, nb: usize, out: *mut V) {
    let z = [zero(); 8];
    for l in 0..LIMBS {
        // SAFETY: each call of lane reads lane x below 5 of the sources with its matrices, and l is a limb.
        unsafe {
            let d2 = lane(z, d.add(2), 25, m.add(2 * ms), nb, l);
            put::<JB>(lane(d2, d.add(4), 25, m.add(4 * ms), nb, l), out, 0, l);
            let d1 = lane(z, d.add(1), 25, m.add(ms), nb, l);
            put::<JB>(add8(d1, d2), out, 2, l);
            let d0 = lane(z, d, 25, m, nb, l);
            put::<JB>(add8(d0, d1), out, 3, l);
            put::<JB>(lane(d0, d.add(3), 25, m.add(3 * ms), nb, l), out, 1, l);
        }
    }
}
/// Writes factor `k` of a generic row from the planes at `d + 25 b`, `b < nb`. With no source it writes
/// zeros.
///
/// # Safety
///
/// For `b < nb`, `d + 25 b` and `m + b` must be readable and aligned. The writes must be valid as `put` requires
/// for `k`.
#[inline(never)]
unsafe fn fold_one<const JB: usize>(d: *const Planes, m: *const Mats, nb: usize, out: *mut V, k: usize) {
    for l in 0..LIMBS {
        // SAFETY: the contract, for each limb l.
        unsafe { put::<JB>(lane([zero(); 8], d, 25, m, nb, l), out, k, l) };
    }
}
/// Carry-less products of the low 64-bit halves of each 128-bit lane.
#[inline(always)]
fn c0(a: V, b: V) -> V {
    _mm512_clmulepi64_epi128::<0x00>(a, b)
}
/// Carry-less products of the high 64-bit halves of each 128-bit lane.
#[inline(always)]
fn c1(a: V, b: V) -> V {
    _mm512_clmulepi64_epi128::<0x11>(a, b)
}
/// A field element split by `kara` for products with it.
type Weight = [V; KARA];
#[inline(always)]
/// Adds the product of `x` and the weight `k` to the unreduced accumulator `a`.
fn add_const(a: &mut [V; 2 * KARA], x: E8, k: &Weight) {
    let x = kara(x);
    for i in 0..KARA {
        a[2 * i] = xor(a[2 * i], c0(x[i], k[i]));
        a[2 * i + 1] = xor(a[2 * i + 1], c1(x[i], k[i]));
    }
}
/// Adds `w` times the sum over the rows of `P1 P2 + P3 P4` at the grid point that sums the entries in mask
/// `M`.
///
/// # Safety
///
/// The bits of `M` must lie below `J`, and `p + r * stride` must point to a valid `[Quad; J]` for each
/// `r < rows`.
#[inline(never)]
unsafe fn point<const M: usize, const J: usize>(
    p: *const [Quad; J],
    rows: usize,
    stride: usize,
    w: &Weight,
    acc: &mut Acc8,
) {
    let mut a = [zero(); 2 * KARA];
    for r in 0..rows {
        // SAFETY: r is below rows.
        let v = unsafe { &*p.add(r * stride) };
        let op = |k: usize| -> E8 {
            let f = M.trailing_zeros() as usize;
            match M.count_ones() {
                1 => v[f][k],
                2 => v[f][k].add(v[(usize::BITS - 1 - M.leading_zeros()) as usize][k]),
                _ => E8(crate::boolean::arr::from_fn(|l| {
                    xor(xor3(v[0][k].0[l], v[1][k].0[l], v[J - 2][k].0[l]), v[J - 1][k].0[l])
                })),
            }
        };
        let (x, y, z, w) = (kara(op(0)), kara(op(1)), kara(op(2)), kara(op(3)));
        for i in 0..KARA {
            a[2 * i] = xor3(a[2 * i], c0(x[i], y[i]), c0(z[i], w[i]));
            a[2 * i + 1] = xor3(a[2 * i + 1], c1(x[i], y[i]), c1(z[i], w[i]));
        }
    }
    add_const(&mut acc.0, Acc8(a).reduce(), w);
}
/// Values of a grid in two variables at the points (X, Y) = (0,0), (1,0), (inf,0), (0,1), (inf,1), (0,inf),
/// (1,inf), (inf,inf). A grid in one variable uses the first two places for 0 and inf.
type Pts = [E; 8];
/// Unreduced sums for the eight points of a grid.
type Sums = [Acc8; 8];
/// Adds the points of the grid over the `J` entries of each row: two points for `J = 2`, eight for `J = 4`.
///
/// # Safety
///
/// `J` must be 2 or 4, and `p + r * st` must point to a valid `[Quad; J]` for each `r < rows`.
#[inline(always)]
unsafe fn grid<const J: usize>(p: *const [Quad; J], rows: usize, st: usize, w: &Weight, a: &mut Sums) {
    // SAFETY: the masks 1 and 3 suit J = 2, and the others are reached for J = 4 alone.
    unsafe {
        point::<1, J>(p, rows, st, w, &mut a[0]);
        if J == 2 {
            return point::<3, J>(p, rows, st, w, &mut a[1]);
        }
        point::<4, J>(p, rows, st, w, &mut a[1]);
        point::<2, J>(p, rows, st, w, &mut a[3]);
        sums::<5, 10, 3, 12, 15, J>(p, rows, st, w, a, 4);
    }
}
/// Adds the points that sum entries, by their masks, where only the first `live` entries can be nonzero.
/// A point left with one entry or none lies on a single slot, and `on_instances` gives it.
///
/// # Safety
///
/// The set bits of each mask must lie below `J`.
/// `p + r * st` must point to a valid `[Quad; J]` for each `r < rows`.
#[inline(always)]
unsafe fn sums<
    const A: usize,
    const B: usize,
    const C: usize,
    const D: usize,
    const F: usize,
    const J: usize,
>(
    p: *const [Quad; J],
    rows: usize,
    st: usize,
    w: &Weight,
    a: &mut Sums,
    live: usize,
) {
    // SAFETY: the contract is that of point, for each mask.
    unsafe {
        if live > 3 {
            point::<B, J>(p, rows, st, w, &mut a[4]);
            point::<D, J>(p, rows, st, w, &mut a[6]);
        }
        if live > 2 {
            point::<A, J>(p, rows, st, w, &mut a[2]);
            point::<F, J>(p, rows, st, w, &mut a[7]);
        }
        if live > 1 {
            point::<C, J>(p, rows, st, w, &mut a[5]);
        }
        if live == 2 {
            point::<C, J>(p, rows, st, w, &mut a[7]);
        }
    }
}
/// How many of the four entries from slot `x` on, a quarter apart, lie before the zero tail.
/// The eight slots of a vector count alike.
fn entries(x: usize, quarter: usize, zero: usize) -> usize {
    (0..4).filter(|j| (x & !7) + j * quarter < zero).count()
}
/// The points of the first grid that lie on single slots, from the weighted sums of the rows at each slot.
fn on_instances(g: &[E], r: &[E], zero: usize) -> Pts {
    let eq = eq_table(r);
    let one = |(x, w): (usize, &E)| {
        let [a, b, c] = [0, 1, 2].map(|j| g[x + j * eq.len()] * *w);
        let under = |most: usize, v: E| if entries(x, eq.len(), zero) <= most { v } else { E::ZERO };
        [a, c, under(2, a), b, under(3, b), under(1, a), under(3, c), under(1, a)]
    };
    eq.par_iter().enumerate().with_min_len(256).map(one).reduce(|| [E::ZERO; 8], add_pts)
}
/// Reduces the sums and weighs them by the eq values of their eight slots.
fn finish(a: &Sums, w: E8) -> Pts {
    crate::boolean::arr::from_fn(|i| a[i].reduce().mul(w).hsum())
}
fn add_pts(a: Pts, b: Pts) -> Pts {
    crate::boolean::arr::from_fn(|i| a[i] + b[i])
}
/// `eq(r, .)` in vectors of eight entries; `r` has at least three coordinates.
fn eq8(r: &[E]) -> Vec<E8> {
    let lo = E8::from_slice(&eq_table(&r[..3]));
    eq_table(&r[3..]).iter().map(|h| lo.mul(E8::splat(*h))).collect()
}

/// A task's scratch space in a pass from bits.
#[repr(C, align(64))]
struct BitScratch {
    tmp: [Tmp; 4],
    lanes: [[Planes; 25]; 4],
    cells: [Cell; 8],
    acc: [Sums; 8],
}
/// A thread's memory in a pass from bits: its scratch space and its step runners.
struct Hand {
    buf: Buf<u8>,
    run: Vec<Box<Runner>>,
}
impl Hand {
    fn new(runners: usize) -> Self {
        Hand { buf: Buf::pooled(size_of::<BitScratch>()), run: (0..runners).map(|_| Runner::new()).collect() }
    }
    fn parts(&mut self) -> (&mut BitScratch, &mut [Box<Runner>]) {
        // SAFETY: the pooled buffer has the size of a `BitScratch` and at least its alignment, `self` is
        // borrowed mutably, and `BitScratch` holds only vectors, which any bits make valid.
        (unsafe { &mut *(self.buf.as_mut_ptr() as *mut BitScratch) }, &mut self.run)
    }
    /// Adds the sums of the cells, weighed by their slots' eq values, to the total.
    fn leave(&mut self, eq: &[E8], total: &Mutex<Pts>) {
        let sum = self.parts().0.acc.iter().zip(eq).map(|(a, w)| finish(a, *w)).fold([E::ZERO; 8], add_pts);
        let mut total = total.lock().unwrap();
        *total = add_pts(*total, sum);
    }
}
impl Drop for Hand {
    fn drop(&mut self) {
        // Completes this thread's streaming stores before the pass ends, also on unwinding.
        _mm_sfence()
    }
}
/// The rows of a generic group: the place in the group, the row of the circuit and the first set of matrices.
fn generic(g: &Group, mask: u16) -> impl Iterator<Item = (usize, usize, usize)> {
    bits(mask as u32).enumerate().map(|(y, j)| (y, 16 * g.t + j, 25 + 2 * j))
}
/// The planes of `e0 + e2`, `e0 + e1` and `e0 + e1 + e2 + e3`, where `e(j, q)` is group `q` of words `ej`.
#[inline(always)]
fn span(e: impl Fn(usize, usize) -> V) -> [Planes; 3] {
    let mut x = [[zero(); 8]; 3];
    for q in 0..8 {
        x[0][q] = xor(e(0, q), e(2, q));
        x[1][q] = xor(e(0, q), e(1, q));
        x[2][q] = xor3(x[1][q], e(2, q), e(3, q));
    }
    [w2p(x[0]), w2p(x[1]), w2p(x[2])]
}
/// The points of the first grid that sum slots, for 2^8 slots or more. A line holds four batches a quarter
/// of the slots apart. The maps are linear, so three sums of their words span the points.
fn first_pass(x: &Ctx, r: &[E]) -> Pts {
    let (s, c) = (x.s, x.s.circuit());
    let low = 1usize << (s.n() - 8);
    let (mats, eq, total) = (x.matrices(&[E::ONE]), eq8(r), Mutex::new([E::ZERO; 8]));
    let live = |lo: usize, q: usize| entries(64 * lo + 8 * q, 64 * low, x.zero());
    // Four batches of a uniform tail are equal, so their sums are zero.
    let lines: Vec<usize> =
        (0..s.tail().pad().map_or(low, |p| p.0.min(low))).filter(|lo| live(*lo, 0) > 1).collect();
    teams(
        lines.len(),
        x.runs.len(),
        || Hand::new(4),
        |hand, line, item, first| {
            let (lo, (h, run)) = (lines[line], hand.parts());
            let from: Vec<Batch> = (0..live(lo, 0)).map(|j| s.batch(lo + j * low)).collect();
            let used = if from.len() == 2 { 1..2 } else { 0..3 };
            if first {
                h.acc = [[Acc8::new(); 8]; 8];
                h.tmp[from.len()..].fill([[zero(); 25]; 8]);
            }
            for g in &x.groups[x.runs[item].clone()] {
                match g.kind {
                    Kind::Chi(unit, round) => {
                        for (j, b) in from.iter().enumerate() {
                            run[j].step(b, unit, round, &mut h.tmp[j]);
                        }
                        for l in 0..25 {
                            [h.lanes[0][l], h.lanes[1][l], h.lanes[2][l]] = span(|j, q| h.tmp[j][q][l]);
                        }
                        let out = core::ptr::addr_of_mut!(h.cells).cast::<V>();
                        for (y, i) in (0..5).flat_map(|y| used.clone().map(move |i| (y, i))) {
                            let (d, m) = (h.lanes[i][5 * y..].as_ptr(), mats[5 * y..].as_ptr());
                            // SAFETY: `d` holds the five lanes of row `y`, and `m` holds its five sets. The
                            // factors go to entry `i` of row `y < RG` in each of the eight cells. `out` is
                            // aligned to 64 bytes, as `h.cells` is.
                            unsafe { fold_chi::<4>(d, m, 1, 1, out.add((4 * y + i) * QV)) }
                        }
                    }
                    Kind::Gen(mask) => {
                        let out = core::ptr::addr_of_mut!(h.cells).cast::<V>();
                        for ((y, row, set), k) in generic(g, mask).flat_map(|y| (0..4).map(move |k| (y, k))) {
                            let some = !is_zero(factor(&c.gen_rows[row], k));
                            let mut e = [[zero(); 8]; 4];
                            for (e, b) in e.iter_mut().zip(&from) {
                                b.fetch(row, k);
                                *e = b.factor(row, k);
                            }
                            let d = span(|j, q| e[j][q]);
                            for i in used.clone() {
                                let m = &mats[set + (k == 2) as usize];
                                // SAFETY: `d[i]` is one set of planes read at most once, and `m` is one set.
                                // The factor goes to entry `i` of row `y < RG` in each of the eight cells,
                                // aligned to 64 bytes as `h.cells` is.
                                unsafe {
                                    fold_one::<4>(&d[i], m, some as usize, out.add((4 * y + i) * QV), k)
                                }
                            }
                        }
                    }
                }
                let w = kara(E8::splat(x.et[g.t]));
                for q in 0..8 {
                    let rows = &h.cells[q].rows[..g.len];
                    // SAFETY: the points read the `g.len` rows of this slice, four entries each.
                    unsafe {
                        sums::<1, 5, 2, 6, 4, 4>(rows.as_ptr(), g.len, 1, &w, &mut h.acc[q], live(lo, q))
                    }
                }
            }
        },
        |hand, line| hand.leave(&eq[8 * lines[line]..][..8], &total),
    );
    total.into_inner().unwrap()
}
/// Blocks of eight slots, each with one `Quad` a row. Blocks from `live` on are zero and hold no data.
struct Table {
    data: Buf<Quad>,
    blocks: usize,
    live: usize,
}
/// The pass that stores the table. The top coordinates are bound with the weights `pre`, and the next two
/// span the grid. A line holds `JB` output batches. With no coordinate bound, points on single slots are left
/// out.
fn second_pass<const JB: usize>(x: &Ctx, pre: &[E], r: &[E]) -> (Table, Pts) {
    let (s, c, nb) = (x.s, x.s.circuit(), pre.len());
    let outs = (1usize << (s.n() - 6)) / nb;
    let (low, cells) = (outs / JB, 2 * JB);
    assert!(nb <= 4 && low * JB == outs && matches!(JB, 1 | 2 | 4));
    let (mats, mut eq, total) = (x.matrices(pre), eq8(r), Mutex::new([E::ZERO; 8]));
    let mut table = Table {
        data: Buf::pooled(8 * outs * x.rows),
        blocks: 8 * outs,
        live: x.zero().div_ceil(8).min(8 * outs),
    };
    let (to, stored) = (SyncPtr(table.data.ptr()), table.live);
    // Output batch `o` reads the batches `o + b outs`. In a uniform tail these are equal, so the last line
    // stands for the lines that hold nothing else, with the weights of all.
    let head = s.tail().pad().map_or(low, |p| p.0.min(low));
    let last = (head < low && !s.tail().zero_tail()).then_some(low - 1);
    for (lo, q) in
        last.into_iter().flat_map(|last| (head..last).flat_map(|lo| (0..cells).map(move |q| (lo, q))))
    {
        eq[(low - 1) * cells + q] = eq[(low - 1) * cells + q].add(eq[lo * cells + q]);
    }
    let lines: Vec<usize> = (0..head).chain(last).collect();
    teams(
        lines.len(),
        x.runs.len(),
        || Hand::new(nb * JB),
        |hand, line, item, first| {
            let (lo, (h, run)) = (lines[line], hand.parts());
            let sources = |o: usize| (0..nb).map(move |b| s.batch(o + b * outs)).take_while(|b| b.live() > 0);
            let from: [Vec<Batch>; JB] = core::array::from_fn(|j| sources(lo + j * low).collect());
            if first {
                h.acc = [[Acc8::new(); 8]; 8];
            }
            for g in &x.groups[x.runs[item].clone()] {
                for (j, from) in from.iter().enumerate() {
                    let entry = place::<JB>(j, 0).1;
                    match g.kind {
                        Kind::Chi(unit, round) => {
                            for (i, b) in from.iter().enumerate() {
                                run[j * nb + i].step(b, unit, round, &mut h.tmp[0]);
                                for l in 0..25 {
                                    h.lanes[i][l] = w2p(crate::boolean::arr::from_fn(|q| h.tmp[0][q][l]));
                                }
                            }
                            let d = core::ptr::addr_of!(h.lanes).cast::<Planes>();
                            let out = core::ptr::addr_of_mut!(h.cells).cast::<V>();
                            for y in 0..5 {
                                let m = mats[5 * y * nb..].as_ptr();
                                // SAFETY: source `i` sits at `d + 5 y + x + 25 i` in `h.lanes`. The sets sit
                                // at `m + x nb + b` in `mats`. Group `q` goes to `place::<JB>(j, q)` of row
                                // `y < RG`: a cell below `2 JB` and an entry below 4. `out` is aligned to 64
                                // bytes, as `h.cells` is.
                                unsafe {
                                    fold_chi::<JB>(
                                        d.add(5 * y),
                                        m,
                                        nb,
                                        from.len(),
                                        out.add((4 * y + entry) * QV),
                                    )
                                }
                            }
                        }
                        Kind::Gen(mask) => {
                            for ((y, row, set), k) in
                                generic(g, mask).flat_map(|y| (0..4).map(move |k| (y, k)))
                            {
                                let some = if is_zero(factor(&c.gen_rows[row], k)) { 0 } else { from.len() };
                                for (i, b) in from[..some].iter().enumerate() {
                                    b.fetch(row, k);
                                    h.lanes[i][0] = w2p(b.factor(row, k));
                                }
                                let d = core::ptr::addr_of!(h.lanes).cast::<Planes>();
                                let out = core::ptr::addr_of_mut!(h.cells).cast::<V>();
                                let m = mats[(set + (k == 2) as usize) * nb..].as_ptr();
                                // SAFETY: sources `i < some` sit at `d + 25 i`, and the set has `nb` matrices
                                // at `m`. The writes go to the same places as for chi rows, in cells aligned
                                // to 64 bytes.
                                unsafe { fold_one::<JB>(d, m, some, out.add((4 * y + entry) * QV), k) }
                            }
                        }
                    }
                }
                let w = kara(E8::splat(x.et[g.t]));
                for q in 0..cells {
                    let (rows, at) = (&h.cells[q].rows[..g.len], lo * cells + q);
                    let live = entries(8 * at, 16 * outs, x.zero());
                    // SAFETY: the points read the rows of this slice. Block `at + 2 outs e`
                    // lies below `8 outs`, the group's rows in a line's blocks are this
                    // task's alone, and the stores are aligned as `Quad`s are.
                    unsafe {
                        if nb == 1 {
                            sums::<5, 10, 3, 12, 15, 4>(rows.as_ptr(), g.len, 1, &w, &mut h.acc[q], live)
                        } else if live > 0 {
                            grid::<4>(rows.as_ptr(), g.len, 1, &w, &mut h.acc[q])
                        }
                        for e in (0..4).filter(|e| at + 2 * outs * e < stored) {
                            let dst = to.get().add((at + 2 * outs * e) * x.rows + g.row0) as *mut V;
                            for (y, row) in rows.iter().enumerate() {
                                let from = row[e].as_ptr() as *const V;
                                for i in 0..QV {
                                    _mm512_stream_si512(dst.add(y * QV + i) as *mut _, *from.add(i));
                                }
                            }
                        }
                    }
                }
            }
        },
        |hand, line| hand.leave(&eq[cells * lines[line]..][..cells], &total),
    );
    // Fill the lines of the uniform tail with the last line's blocks.
    if let Some(last) = last {
        let mut batches: Vec<_> = table.data.chunks_mut((8 * x.rows).max(1)).enumerate().collect();
        let from = &*batches.swap_remove(last).1;
        batches
            .into_par_iter()
            .filter(|(o, _)| (head..last).contains(&(o % low)))
            .for_each(|(_, to)| to.copy_from_slice(from));
    }
    (table, total.into_inner().unwrap())
}
/// The weights of a fold of one or two coordinates, top challenge first.
fn fold_weights(ch: &[E]) -> [Weight; 3] {
    let k = |e: E| kara(E8::splat(e));
    match ch {
        [x] => [k(*x); 3],
        _ => [k(ch[1]), k(ch[0]), k(ch[0] * ch[1])],
    }
}
/// Folds `NB` source rows, two or four, into one with the weights of `fold_weights`.
#[inline(never)]
fn fold_row<const NB: usize>(src: [&Quad; NB], k: &[Weight; 3]) -> Quad {
    crate::boolean::arr::from_fn(|t| {
        let e = |b: usize| src[b][t];
        let mut a = [zero(); 2 * KARA];
        if NB == 2 {
            add_const(&mut a, e(0).add(e(1)), &k[0]);
        } else {
            let (u, v) = (kara(e(0).add(e(1))), kara(e(0).add(e(2))));
            for i in 0..KARA {
                a[2 * i] = xor(c0(u[i], k[0][i]), c0(v[i], k[1][i]));
                a[2 * i + 1] = xor(c1(u[i], k[0][i]), c1(v[i], k[1][i]));
            }
            add_const(&mut a, E8(crate::boolean::arr::from_fn(|l| xor3(u[l], e(2).0[l], e(3).0[l]))), &k[2]);
        }
        Acc8(a).reduce().add(e(0))
    })
}
/// Folds the top two coordinates of the table in place with the challenges `ch`, then evaluates the grid
/// of the next `log2 J` coordinates.
fn table_pass<const J: usize>(x: &Ctx, t: &mut Table, ch: &[E], r: &[E]) -> Pts {
    let (out, live, rows) = (t.blocks / 4, t.live, x.rows);
    let low = out / J;
    // Every access below lies in the first `blocks * rows` quads.
    assert!(low * J * 4 == t.blocks && t.blocks.checked_mul(rows).is_some_and(|n| n <= t.data.len()));
    let (tp, ks, eq, total) = (SyncPtr(t.data.ptr()), fold_weights(ch), eq8(r), Mutex::new([E::ZERO; 8]));
    let none = [E8::zero(); 4];
    teams(
        low.min(live),
        x.runs.len(),
        || (Box::new([[none; J]; RG]), [Acc8::new(); 8]),
        |(p, acc), lo, item, first| {
            if first {
                *acc = [Acc8::new(); 8];
            }
            for g in &x.groups[x.runs[item].clone()] {
                // SAFETY: each block `lo + j low + b out` lies below `t.blocks`, the group's rows in
                // these blocks are this task's alone, and the points read `g.len <= RG` rows of `p`.
                unsafe {
                    for (j, y) in (0..J).flat_map(|j| (0..g.len).map(move |y| (j, y))) {
                        let at = |b: usize| tp.get().add((lo + j * low + b * out) * rows + g.row0 + y);
                        let src =
                            core::array::from_fn(
                                |b| if lo + j * low + b * out < live { &*at(b) } else { &none },
                            );
                        p[y][j] = fold_row::<4>(src, &ks);
                        if lo + j * low < live {
                            *at(0) = p[y][j];
                        }
                    }
                    grid::<J>(p[..g.len].as_ptr(), g.len, 1, &kara(E8::splat(x.et[g.t])), acc);
                }
            }
        },
        |(_, acc), lo| {
            let sum = finish(acc, eq[lo]);
            let mut total = total.lock().unwrap();
            *total = add_pts(*total, sum);
        },
    );
    (t.blocks, t.live) = (out, live.min(out));
    total.into_inner().unwrap()
}
/// One plane at eight steps, in the lanes, for the eight slots left: slot `2 j + i` is entry `j` of cell `i`.
type Turned = [[Quad; 4]; 2];
/// Folds the last `NB` blocks and turns the table so that its lanes hold steps. Chunk `c` holds steps `8 c`
/// to `8 c + 7`, one `Turned` for each plane in `planes[c]`. Returns the chunks and the next grid.
fn turn<'t, const NB: usize>(
    x: &Ctx,
    t: &Table,
    ch: &[E],
    r: E,
    planes: &[u32],
    to: &'t mut [Turned],
) -> (Vec<&'t mut [Turned]>, Pts) {
    assert!(t.blocks == NB);
    // For each step and each eight planes: the mask of the planes with a row, and the first such row.
    let mut rows = vec![[(0u32, 0); 4]; 8 * planes.len()];
    for g in &x.groups {
        rows[g.t][g.planes().trailing_zeros() as usize / 8] = (g.planes(), g.row0);
    }
    let row = |t: usize, y: usize| {
        let (mask, first) = rows[t][y / 8];
        (mask >> y & 1 == 1).then(|| first + (mask & ((1 << y) - 1)).count_ones() as usize)
    };
    let mut rest = to;
    let mut chunks: Vec<_> =
        planes.iter().map(|p| rest.split_off_mut(..p.count_ones() as usize).unwrap()).collect();
    let (ks, none) = (fold_weights(ch), [E8::zero(); 4]);
    let one = |mut acc: Box<[Sums; 2]>, (c, to): (usize, &mut &mut [Turned])| {
        for (to, y) in to.iter_mut().zip(bits(planes[c])) {
            let fold = |at: usize| {
                core::array::from_fn(|b| if b < t.live { &t.data[b * x.rows + at] } else { &none })
            };
            let v: [Quad; 8] =
                core::array::from_fn(|i| row(8 * c + i, y).map_or(none, |at| fold_row::<NB>(fold(at), &ks)));
            for (m, l) in (0..4).flat_map(|m| (0..LIMBS).map(move |l| (m, l))) {
                let v = transpose8x8_q(crate::boolean::arr::from_fn(|i| v[i][m].0[l]));
                (0..8).for_each(|i| to[i & 1][i >> 1][m].0[l] = v[i]);
            }
        }
        let w = kara(E8::from_slice(&x.et[8 * c..]));
        for i in (0..2).filter(|_| !to.is_empty()) {
            // SAFETY: with stride 2 the points read cell `i` of each `Turned` of the chunk.
            unsafe { grid::<4>(to.as_flattened()[i..].as_ptr(), to.len(), 2, &w, &mut acc[i]) }
        }
        acc
    };
    let end =
        |acc: Box<[Sums; 2]>| add_pts(finish(&acc[0], E8::splat(E::ONE + r)), finish(&acc[1], E8::splat(r)));
    let sums =
        chunks.par_iter_mut().enumerate().with_max_len(4).fold(|| Box::new([[Acc8::new(); 8]; 2]), one);
    let g = sums.map(end).reduce(|| [E::ZERO; 8], add_pts);
    (chunks, g)
}
/// Sends the rounds of the `k` coordinates below `top` from the grid values; returns the challenges, top
/// first.
fn send(tr: &mut Prover, cy: &mut Carry, claim: &mut E, r: &[E], top: usize, k: usize, g: Pts) -> Vec<E> {
    if k == 1 {
        return vec![gruen_send(tr, cy, claim, r[top - 1], g[0], None, g[1])];
    }
    let mix = |r: E, a: E, b: E| a + r * (a + b);
    let at = |x: E, a: E, b: E, c: E| a + x * (a + b + c + x * c);
    let ry = r[top - 2];
    let x = gruen_send(tr, cy, claim, r[top - 1], mix(ry, g[0], g[3]), None, mix(ry, g[2], g[4]));
    let y = gruen_send(tr, cy, claim, ry, at(x, g[0], g[1], g[2]), None, at(x, g[5], g[6], g[7]));
    vec![x, y]
}
/// The factors of the rows at the slot challenges, times the square root of `kappa`. Chunk `c` holds
/// steps `8 c` to `8 c + 7` in the lanes; its planes outside `planes[c]` are zero and hold no data.
pub(crate) struct Steps {
    data: Buf<[Quad; 32]>,
    planes: Vec<u32>,
    root: [E; 32],
}
/// Runs all rounds over the slot coordinates and returns their challenges, lowest first, with the folded
/// rows. `on` holds the weighted sums of the rows' products at each slot.
pub(crate) fn instance_rounds(
    s: &Slots,
    tr: &mut Prover,
    cy: &mut Carry,
    claim: &mut E,
    [r_out, r_t, on]: [&[E]; 3],
    lag: &[E; 64],
) -> (Vec<E>, Steps) {
    let n = s.n();
    assert_eq!(r_out.len(), n, "r_out of {} coordinates for 2^{n} instances", r_out.len());
    let x = Ctx::new(s, r_t, lag);
    // Challenges in the order they are drawn, top coordinate first.
    let mut rho: Vec<E> = vec![];
    let mut on = on_instances(on, &r_out[..n - 2], x.zero());
    if n >= 8 {
        rho = send(tr, cy, claim, r_out, n, 2, add_pts(on, first_pass(&x, &r_out[..n - 2])));
        on = [E::ZERO; 8];
    }
    let mut top = n - rho.len();
    let pre = eq_table(&rho.iter().rev().copied().collect::<Vec<_>>());
    let pass = [second_pass::<1>, second_pass::<2>, second_pass::<4>][(top - 6).min(2)];
    let (mut table, g) = pass(&x, &pre, &r_out[..top - 2]);
    let mut pend = send(tr, cy, claim, r_out, top, 2, add_pts(on, g));
    loop {
        rho.extend(&pend);
        top -= pend.len();
        let k = (top - 3).min(2);
        if k == 0 {
            break;
        }
        let g = [table_pass::<2>, table_pass::<4>][k - 1](&x, &mut table, &pend, &r_out[..top - k]);
        pend = send(tr, cy, claim, r_out, top, k, g);
    }
    // The last three coordinates are the lanes.
    let mut planes = vec![0u32; x.et.len() / 8];
    x.groups.iter().for_each(|g| planes[g.t / 8] |= g.planes());
    let mut turned = Buf::<Turned>::pooled(planes.iter().map(|p| p.count_ones() as usize).sum());
    let (mut chunks, g) =
        [turn::<2>, turn::<4>][pend.len() - 1](&x, &table, &pend, r_out[0], &planes, &mut turned);
    drop(table);
    pend = send(tr, cy, claim, r_out, 3, 2, g);
    rho.extend(&pend);
    let ks = fold_weights(&pend);
    let one = |(c, v): (usize, &mut &mut [Turned])| {
        for v in v.iter_mut() {
            [v[0][0], v[0][1]] = [0, 1].map(|i| fold_row::<4>(v[i].each_ref(), &ks));
        }
        let (mut acc, w) = ([Acc8::new(); 8], kara(E8::from_slice(&x.et[8 * c..])));
        // SAFETY: the chunk is read as pairs of quads, four to a `Turned`; with stride 4
        // the points read the first pair of each `Turned`.
        unsafe { grid::<2>(v.as_ptr().cast(), v.len(), 4, &w, &mut acc) };
        [acc[0].reduce(), acc[1].reduce()]
    };
    let add = |a: [E8; 2], b: [E8; 2]| [a[0].add(b[0]), a[1].add(b[1])];
    let g = chunks.par_iter_mut().enumerate().map(one).reduce(|| [E8::zero(); 2], add);
    let last = gruen_send(tr, cy, claim, r_out[0], g[0].hsum(), None, g[1].hsum());
    rho.push(last);
    let ks = fold_weights(&[last]);
    let mut data = Buf::<[Quad; 32]>::pooled(planes.len());
    data.par_iter_mut().zip(&chunks).zip(&planes).for_each(|((to, v), p)| {
        for (v, y) in v.iter().zip(bits(*p)) {
            to[y] = fold_row::<2>([&v[0][0], &v[0][1]], &ks);
        }
    });
    rho.reverse();
    (rho, Steps { data, planes, root: x.root })
}
impl Steps {
    /// Runs the rounds over the step coordinates above the lowest three, then removes the root of `kappa`
    /// and finishes with `row_rounds`.
    pub(super) fn rounds(
        mut self,
        tr: &mut Prover,
        mut claim: E,
        r_t: &[E],
    ) -> (Vec<E>, [E; Y_VARS], [E; 4]) {
        let none = [E8::zero(); 4];
        let mut high = vec![];
        for k in (3..r_t.len()).rev() {
            let (h, eq) = (1usize << (k - 3), eq8(&r_t[..k]));
            let (lo, hi) = self.data[..2 * h].split_at_mut(h);
            let (on_lo, on_hi) = self.planes[..2 * h].split_at_mut(h);
            let pair = |c: usize, y: usize| {
                [
                    if on_lo[c] >> y & 1 == 1 { &lo[c][y] } else { &none },
                    if on_hi[c] >> y & 1 == 1 { &hi[c][y] } else { &none },
                ]
            };
            let one = |c: usize| -> [E8; 3] {
                [0, 1, 2].map(|i| {
                    let mut a = Acc8::new();
                    for [u, v] in bits(on_lo[c] | on_hi[c]).map(|y| pair(c, y)) {
                        let p: Quad = crate::boolean::arr::from_fn(|m| [u[m], v[m], u[m].add(v[m])][i]);
                        a.add_prod(p[0], p[1]);
                        a.add_prod(p[2], p[3]);
                    }
                    a.reduce().mul(eq[c])
                })
            };
            let add = |a: [E8; 3], b: [E8; 3]| [0, 1, 2].map(|i| a[i].add(b[i]));
            let q = (0..h).into_par_iter().map(one).reduce(|| [E8::zero(); 3], add).map(E8::hsum);
            let x = gruen_send(tr, &mut Carry::none(), &mut claim, r_t[k], q[0], Some(q[1]), q[2]);
            high.push(x);
            let ks = fold_weights(&[x]);
            lo.par_iter_mut().zip(&*hi).zip(on_lo.par_iter_mut().zip(&*on_hi)).for_each(
                |((u, v), (a, b))| {
                    for y in bits(*a | *b) {
                        let src = [
                            if *a >> y & 1 == 1 { &u[y] } else { &none },
                            if *b >> y & 1 == 1 { &v[y] } else { &none },
                        ];
                        u[y] = fold_row::<2>(src, &ks);
                    }
                    *a |= *b;
                },
            );
        }
        let low = r_t.len().min(3);
        let mut p: [Vec<E>; 4] = core::array::from_fn(|_| vec![E::ZERO; 32 << low]);
        for y in bits(self.planes[0]) {
            let inv = E8::splat(self.root[y].inv());
            for m in 0..4 {
                p[m][y << low..][..1 << low]
                    .copy_from_slice(&self.data[0][y][m].mul(inv).to_array()[..1 << low]);
            }
        }
        let (mut rho_t, rho_y, out) = row_rounds(tr, claim, &r_t[..low], p);
        rho_t.extend(high.into_iter().rev());
        (rho_t, rho_y, out)
    }
}
