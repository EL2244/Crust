//! The prover of the ring check (aggregate-inner-proof.md, section 5): one transcript, with each value
//! computed in both halves. Both(a, b) sends half 0's a values, makes the transcript's pending call, then
//! sends half 1's first b. A challenge is drawn once and read in each half.

use super::super::key_table::Draw;
use super::super::key_table::KeyTable;
use super::super::key_table::KeyTableParams;
use super::super::key_table::value_in_row;
use super::super::witness::Digits;
use super::lanes::*;
use super::*;
use crate::boolean::arr::from_fn;
use crate::boolean::arr::map;
use crate::boolean::simd::Buf;
use crate::boolean::transcript::Challenger;
use crate::boolean::transcript::Prover;
use crate::lattice::fq::*;
use crate::lattice::inner::digest::ELEMENTS;
use crate::lattice::inner::digest::held;
use rayon::prelude::*;

#[cfg(feature = "module")]
#[path = "prove/module.rs"]
mod shape;
#[cfg(not(feature = "module"))]
#[path = "prove/ring.rs"]
mod shape;
mod slots;
mod table_rounds;
use shape::*;
use slots::*;
use table_rounds::*;

/// A key table as the ring check reads it: each key's rows in each half, and the openings of queried rows.
pub trait KeySource: Sync {
    /// par.
    fn params(&self) -> &KeyTableParams;
    /// Row c < ALL_ROWS at an offset below 2^nu in a half, modulo its prime: for c < NP the 37 key rows in
    /// half 0 (zero in the pair table) and zero in half 1, then the pair rows. The ring check's sums rely on
    /// both: they are exact for values below 2^23, and they do not read the zero rows.
    fn row(&self, key: usize, half: usize, c: usize) -> &[u32; 256];
    /// A key with its rows below q, which the quotient and the slot rounds read in half 0.
    fn key_at(&self, key: usize) -> &KeyRows;
    /// The openings of the queried rows, as KeyTable::open gives them.
    fn open(&self, qs: &[(usize, usize)]) -> Vec<Vec<u64>>;
}

/// The instance of an inner proof. Slot SPARE + j holds signers[j], and the first SPARE slots are spare and
/// hold the digest.
/// Before it sends a word, the prover panics unless each slot's z and c lie in [-16 q, 16 q] and its w and tr
/// below q. The slots that the witness builds meet this: z lies within its bound or comes from a residue's
/// digits, c is -1, 0 or 1, w is reduced modulo q, and tr is zero, a row of a key, which the table holds
/// below q, or mu's nibbles. A signer's tr must equal its key's row 36, so over OwnKeys the caller clears it.
pub struct Instance<'a> {
    /// The key table.
    pub key_table: &'a dyn KeySource,
    /// The signers' offsets, rising.
    pub signers: Vec<usize>,
    /// Each slot's values.
    pub slots: Vec<SlotValues>,
    /// Each slot's digits.
    pub digits: Vec<Digits>,
    /// For each element of the digest in each half's field: the signers' sum less the element, over Y^256 +
    /// 1.
    pub(crate) quot: [Vec<u32>; 2],
}

/// What the ring check leaves for the link and the arithmetic table, one entry a half.
pub struct RingCheck {
    /// The clear items.
    pub clear: [Clear; 2],
    /// The link rows' integers.
    pub(crate) ints: [LinkInts; 2],
    /// f[key][l] of O2, key after key.
    pub f: [Buf<[u32; DF]>; 2],
}

/// F's coordinates as an element of half M's field.
fn g<const M: u32>(f: F) -> G<M> {
    G(f.0)
}
/// An element of half M's field in F's coordinates.
fn fv<const M: u32>(x: G<M>) -> F {
    G(x.0)
}
/// x^0 to x^(n-1) in half M's field.
fn powers_g<const M: u32>(x: F, n: usize) -> Vec<G<M>> {
    let mut o = vec![G::ONE; n];
    for i in 1..n {
        o[i] = o[i - 1] * g(x)
    }
    o
}
/// The eq table of p on eight lanes, in half M's field.
fn eq_of<const M: u32>(p: &[F]) -> Vec<F8s> {
    eq_lanes::<M>(&p.iter().map(|x| g(*x)).collect::<Vec<_>>())
}
/// A row's lines: entry [h][p] holds the values from 64 h + 16 p on.
type Quarters = [[Line; LO / 16]; HI];
/// The lines of a row.
fn quarters(row: &Poly) -> &Quarters {
    row.as_chunks().0.as_chunks().0.as_chunks().0.try_into().unwrap()
}
/// O2's lines, key after key.
fn key_lines(f: &[[u32; DF]]) -> &[[Line; KEY_LINES]] {
    f.as_flattened().as_chunks().0.as_chunks().0.as_chunks().0
}
/// x + 16 q, which is at most 32 q exactly when x lies in [-16 q, 16 q].
fn lifted(x: i32) -> u32 {
    (x as u32).wrapping_add(16 * Q)
}
/// Whether z and c lie in [-16 q, 16 q], and w and tr below q.
fn in_range(sl: &SlotValues) -> bool {
    let signed = sl.z.iter().chain([&sl.c]).map(|p| p.iter().fold(0, |a, x| a.max(lifted(*x))));
    let reduced = sl.w.iter().chain([&sl.tr]).map(|p| p.iter().fold(0, |a, x| a.max(*x)));
    signed.max() <= Some(32 * Q) && reduced.max() < Some(Q)
}
/// x mod q for x below 2^29: 2^23 is 2^13 - 1 modulo q, so one step leaves less than 2 q, and the last
/// subtraction less than q.
fn small_modq(x: u32) -> u32 {
    let x = (x & 0x7f_ffff) + (x >> 23) * ((1 << 23) - Q);
    x.min(x.wrapping_sub(Q))
}
/// Asks for part b of x, in 32 parts of whole lines. The last parts may lie past x, and a prefetch reads
/// nothing.
#[inline(always)]
fn ahead<T>(x: &T, b: usize) {
    let lines = size_of::<T>().div_ceil(32 * size_of::<Line>());
    (0..lines).for_each(|i| prefetch((x as *const T).cast::<Line>().wrapping_add(lines * b + i)))
}
/// The zero polynomial.
const ZERO: Poly = [0; 256];

/// The transcript's side of the ring check: the clear items of both halves beside the proof.
struct Two<'a> {
    tr: &'a mut Prover,
    cl: [Clear; 2],
}
impl Two<'_> {
    /// A ChalF draw, after its nonce if it has one. Its words go to both halves' items, and its value is read
    /// in each half.
    fn chal(&mut self, d: Option<Draw>) -> [F; 2] {
        if let Some(d) = d {
            grind(self.tr, d)
        }
        let sponge = self.tr.sponge();
        let w = [&sponge.squeeze_n::<7>()[..], &sponge.squeeze_n::<{ DF - 7 }>()].concat();
        for c in &mut self.cl {
            c.items.push((Kind::Chal, w.clone()))
        }
        [0, 1].map(|h| chal_value_in(h, &w))
    }
    /// A bit of s, as an item of both halves.
    fn stmt(&mut self, v: u64) {
        let mut w = vec![0u64; FW];
        w[0] = v;
        for c in &mut self.cl {
            c.items.push((Kind::Stmt, w.clone()))
        }
    }
    /// Both(a, b): half 0's values, the pending call, then half 1's first b. Half 1's items after b hold
    /// zeros.
    fn read(&mut self, v0: &[F], v1: &[F], b: usize) {
        for (h, v) in [v0, v1].into_iter().enumerate() {
            if h == 1 {
                self.tr.sponge().boundary()
            }
            for (i, x) in v.iter().enumerate() {
                let w = pack(&[*x]);
                if h == 0 || i < b {
                    self.tr.write_words(&w)
                }
                self.cl[h].items.push((Kind::Read, if h == 0 || i < b { w } else { vec![0; FW] }));
            }
        }
    }
}

/// The powers of wr and of r in one half.
struct Powers<const M: u32> {
    w: Vec<G<M>>,
    r: Vec<G<M>>,
}
impl<const M: u32> Powers<M> {
    /// The weights o_k = wr^(7 + k) of the digest's elements.
    fn o(&self) -> &[G<M>] {
        &self.w[K + 1..]
    }
    /// r^(64 h) for h < 4.
    fn rhi(&self) -> [G<M>; HI] {
        from_fn(|h| self.r[LO * h])
    }
}

/// The limb of a half-word: its low 23 bits.
const M23: u64 = (1 << 23) - 1;
/// A ChalF value in a half: coordinate t is lo_t + 2^23 hi_t modulo the half's prime.
fn chal_value_in(half: usize, words: &[u64]) -> F {
    assert_eq!(words.len(), DF);
    G(crate::boolean::arr::from_fn(|t| {
        (((words[t] & M23) + (((words[t] >> 32) & M23) << 23)) % PRIMES[half] as u64) as u32
    }))
}
/// The nonce before a draw.
pub fn grind(tr: &mut Prover, d: Draw) {
    tr.grind(d.bits())
}
/// Segment m of the link rows for one slot (aggregate-inner-proof.md, section 5, table): the digits, c, k' +
/// 32 (v' + x) of w, and tr.
fn seg_row(sl: &SlotValues, d: &Digits, m: usize) -> Poly {
    match m {
        0..L => map(d[m], u32::from),
        SEG_C => map(sl.c, |x| small_modq(lifted(x))),
        SEG_HC => map(d[2 * L], u32::from),
        SEG_Y..SEG_TR => map(sl.w[m - SEG_Y], |x| small_modq(32 * x + Q - 1)),
        SEG_TR => sl.tr,
        _ => map(d[L + m - SEG_HI], u32::from),
    }
}
/// LS of both halves. A sum over 2^12 slots has 2^14 products below 2^46.
fn slot_sums(inst: &Instance, w: [&[[Weight; HI]]; 2]) -> [Vec<[u64; DF]>; 2] {
    let zero = || vec![[[[vz(); 2]; DF]; 2]; SEGMENTS * LO / 16];
    let add = |mut sums: Vec<[Sums; 2]>, (b, (slots, digits)): (usize, (&[SlotValues], &[Digits]))| {
        let mut rows = [ZERO; 16];
        for (m, sums) in sums.as_chunks_mut::<{ LO / 16 }>().0.iter_mut().enumerate() {
            for (row, (sl, d)) in rows.iter_mut().zip(slots.iter().zip(digits)) {
                *row = seg_row(sl, d, m)
            }
            let lines =
                rows[..slots.len()].as_flattened().as_chunks().0.as_chunks().0.as_chunks::<{ LO / 16 }>().0;
            for p in 0..LO / 16 {
                for (s, w) in sums[p].iter_mut().zip(w) {
                    weigh_all(s, lines.iter().map(|x| &x[p]).zip(w[16 * b..].as_flattened()))
                }
            }
        }
        sums
    };
    let both = |a: &Sums, b: &Sums| from_fn(|t| from_fn(|i| vadd(a[t][i], b[t][i])));
    let join = |a: Vec<[Sums; 2]>, b: Vec<[Sums; 2]>| {
        a.iter().zip(&b).map(|(a, b)| from_fn(|h| both(&a[h], &b[h]))).collect()
    };
    // The weights of 16 slots stay in the cache for all segments.
    let sums = inst
        .slots
        .par_chunks(16)
        .zip(inst.digits.par_chunks(16))
        .enumerate()
        .fold(zero, add)
        .reduce(zero, join);
    core::array::from_fn(|half| sums.iter().flat_map(|s| integers(&s[half])).collect())
}
/// LA of half 0, where w[j][k] is e[j][0] wr_k. A sum has K products below 2^46 for each slot.
fn key_rows(inst: &Instance, w: &[[Weight; K]]) -> Vec<[u64; DF]> {
    let zero = || vec![[[vz(); 2]; DF]; LA_ROWS / 16];
    let add = |mut sums: Vec<Sums>, (j, offset): (usize, &usize)| {
        let key = inst.key_table.key_at(*offset);
        // Row 30 + k holds -2^13 t1 mod q, and 2^13 t1 lies below q, so this gives t1.
        let t1: [Poly; K] = from_fn(|k| map(key.p[K * L + k], |x| ((Q - x) % Q) >> 13));
        for (p, sums) in sums.as_chunks_mut::<16>().0.iter_mut().enumerate() {
            let rows: [&Quarters; K] =
                from_fn(|k| quarters(if p < L { &key.row[L * k + p] } else { &t1[k] }));
            for (x, s) in sums.iter_mut().enumerate() {
                weigh_all(s, rows.iter().map(|row| &row.as_flattened()[x]).zip(&w[SPARE + j]))
            }
        }
        sums
    };
    let join = |a: Vec<Sums>, b: Vec<Sums>| {
        a.iter().zip(&b).map(|(a, b)| from_fn(|t| from_fn(|i| vadd(a[t][i], b[t][i])))).collect()
    };
    let sums = inst.signers.par_iter().enumerate().with_min_len(8).fold(zero, add).reduce(zero, join);
    sums.iter().flat_map(integers).collect()
}
/// LK of one half, from O2.
fn link_keys(c2: &Folded, ep: &[F]) -> Vec<[u64; DF]> {
    let sums = key_sums(&c2.f, &[&ep.iter().map(|x| wide(*x)).collect::<Vec<_>>()]);
    sums.iter().flat_map(|s| s[0]).collect()
}

/// The ring check on the transcript. commit_fold commits O2, given as its columns, and draws its sample.
pub fn prove(tr: &mut Prover, inst: &Instance, commit_fold: impl FnOnce(&mut Prover, Buf<u64>)) -> RingCheck {
    let par = inst.key_table.params();
    assert!(par.valid());
    let (n, s) = (par.log_keys, inst.slots.len());
    assert!(s >= SPARE && s == SPARE + inst.signers.len() && s <= 1 << n && inst.digits.len() == s);
    assert!(inst.slots.par_iter().all(in_range), "a slot's z, c, w or tr lies outside its range");
    let mut p = Two { tr, cl: [Clear::default(), Clear::default()] };
    for k in (0..=n).rev() {
        p.stmt((s >> k & 1) as u64);
    }
    // wr and its powers, then tf, slot bit nu - 1 first.
    let w = p.chal(Some(Draw::Wr));
    let (w0, w1) = (powers_g::<Q>(w[0], K + 1 + ELEMENTS), powers_g::<P2>(w[1], K + 1 + ELEMENTS));
    let mut tf: Vec<F> = (0..n).map(|_| p.chal(None)[0]).collect();
    tf.reverse();
    let et = eq_of::<Q>(&tf);
    // quot: the digest's share in both halves, and the ring's share in half 0.
    let mut m = [digest_share(&inst.quot[0], &w0[K + 1..]), digest_share(&inst.quot[1], &w1[K + 1..])];
    let ring = ring_share(inst, scaled::<Q, { K + 1 }>(&et, from_fn(|k| w0[k])).as_flattened());
    m[0].iter_mut().zip(ring).for_each(|(a, b)| *a += b);
    p.read(&m[0], &m[1], 256);
    let r = p.chal(Some(Draw::R));
    let (p0, p1) = (Powers { w: w0, r: powers_g(r[0], 256) }, Powers { w: w1, r: powers_g(r[1], 256) });
    let (mut t0, mut t1) = slot_tables(inst, &p0, &p1, &et);
    let mut xs = [vec![F::ZERO; n], vec![F::ZERO; n]];
    for k in (0..n).rev() {
        let (d0, d1) = rayon::join(|| t0.round(ring_terms), || t1.round(product_terms::<P2, DIGEST_COLUMNS>));
        p.read(&d0.map(fv), &[fv(d1[0]), fv(d1[1]), F::ZERO], 2);
        let x = p.chal(Some(Draw::Slot));
        rayon::join(|| t0.fold(g(x[0])), || t1.fold(g(x[1])));
        xs[0][k] = x[0];
        xs[1][k] = x[1];
    }
    let e8 = [eq_of::<Q>(&xs[0]), eq_of::<P2>(&xs[1])];
    let e = e8.each_ref().map(|x| elements(x));
    let mut v0 = digest_values(&t0, p0.o(), &e[0]);
    v0.extend((TA..TZ).chain([TRK]).map(|c| fv(t0.first(c))));
    v0.truncate(par.vals());
    let mut v1 = digest_values(&t1, p1.o(), &e[1]);
    v1.resize(par.vals(), F::ZERO);
    drop((t0, t1));
    p.read(&v0, &v1, DIGITS);
    let phi = p.chal(Some(Draw::Phi));
    let (f0, f1) = rayon::join(
        || fold_keys(inst.key_table, 0, &p0, phi[0]),
        || fold_keys(inst.key_table, 1, &p1, phi[1]),
    );
    commit_fold(p.tr, columns([&f0, &f1], if par.keyless { keyless_planes(n) } else { 16 }));
    p.tr.grind(par.grind);
    let qs = KeyTable::queries(par, || p.tr.sponge().squeeze());
    let mq = p.chal(None);
    let opens = inst.key_table.open(&qs);
    let lw0 = if par.keyless { par.half_cols(0) / 2 } else { (HI * ALL_ROWS + par.npow()) / 2 };
    let mut xq = [vec![], vec![]];
    for o in &opens {
        p.tr.hint(o);
        let lw1 = (MATRIX_COLS + par.npow()) / 2;
        let half1: Vec<u64> =
            o[lw0..lw0 + lw1].iter().copied().chain(core::iter::repeat(0)).take(lw0).collect();
        for (h, words) in [o[..lw0].to_vec(), half1].into_iter().enumerate() {
            xq[h].push(value_in_row(&words, MATRIX_COLS));
            p.cl[h].items.push((Kind::Opened, words));
        }
    }
    // Each slot with its offset. Over the pair table the spare slots have offsets too, whose pairs are zero.
    let spare = (0..if par.keyless { SPARE } else { 0 }).map(|j| (j, j));
    let offsets: Vec<_> = spare.chain((SPARE..).zip(inst.signers.iter().copied())).collect();
    let (mut g0, mut g1) = rayon::join(
        || TableRounds::new(&f0, &xq[0], mq[0], &e[0], &offsets, &p0.r),
        || TableRounds::new(&f1, &xq[1], mq[1], &e[1], &offsets, &p1.r),
    );
    let mut rounds = |g0: &mut TableRounds<Q>, g1: &mut TableRounds<P2>, count: usize| {
        let mut point = [vec![F::ZERO; count], vec![F::ZERO; count]];
        for k in (0..count).rev() {
            let (a, b) = rayon::join(
                || g0.table.round(product_terms::<Q, 2>),
                || g1.table.round(product_terms::<P2, 2>),
            );
            p.read(&a.map(fv), &b.map(fv), 2);
            let x = p.chal(Some(Draw::Table));
            rayon::join(|| g0.table.fold(g(x[0])), || g1.table.fold(g(x[1])));
            point[0][k] = x[0];
            point[1][k] = x[1];
        }
        point
    };
    let rs = rounds(&mut g0, &mut g1, HB);
    rayon::join(|| g0.turn_to_keys(&f0, &rs[0]), || g1.turn_to_keys(&f1, &rs[1]));
    let ri = rounds(&mut g0, &mut g1, n);
    let ep8 = [eq_of::<Q>(&ri[0]), eq_of::<P2>(&ri[1])];
    p.read(&g0.ends(&ep8[0]), &g1.ends(&ep8[1]), 2);
    let ep = ep8.each_ref().map(|x| elements(x));
    let (sw0, sw1) = (scaled(&e8[0], p0.rhi()), scaled(&e8[1], p1.rhi()));
    let ([s0, s1], (k0, k1)) = rayon::join(
        || slot_sums(inst, [sw0.as_flattened(), sw1.as_flattened()]),
        || rayon::join(|| link_keys(&f0, &ep[0]), || link_keys(&f1, &ep[1])),
    );
    // The link gives half 1 no bit of a key.
    let (a0, a1) = if par.keyless {
        (key_rows(inst, scaled::<Q, K>(&e8[0], from_fn(|k| p0.w[k])).as_flattened()), vec![[0; DF]; LA_ROWS])
    } else {
        (vec![], vec![])
    };
    RingCheck {
        clear: p.cl,
        ints: [LinkInts { t: s0, tk: k0, ta: a0 }, LinkInts { t: s1, tk: k1, ta: a1 }],
        f: [f0.f, f1.f],
    }
}
