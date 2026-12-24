//! The link's prover: the rows `V_y`, the leaves `H1` and `H2`, the product tree and the table rounds.
//! It follows moraine-flat.md, section 5, steps 6 to 9, and section 7, steps 5 to 9, at category 1.
use crate::writer::Writer;
use crate::writer::from_engine;
use aggregate_simd::isa::*;
use engine::boolean::field::E;
use engine::boolean::simd::Buf;
use engine::boolean::simd::E8;
use engine::boolean::simd::load;
use engine::boolean::simd::splat;
use engine::boolean::simd::store;
use engine::boolean::simd::transpose8x8_q;
use engine::boolean::simd::zero;
use engine::boolean::transcript::Challenger;
use engine::lattice::claims::ABSENT;
use engine::lattice::pool::Scratch;
use engine::lattice::products::sqr8;
use flat_verify::fp;
use flat_verify::fp::Fp;
use flat_verify::fq;
use flat_verify::fq::F;
use flat_verify::lanes::Best;
use flat_verify::lanes::Lanes;
use flat_verify::link::Generators;
use flat_verify::link::LOG_BLOCKS;
use flat_verify::link::ROW_WORDS;
use flat_verify::link::Shape;
use flat_verify::link::Share;
use flat_verify::link::bases::Ints;
use flat_verify::link::bases::Powers;
use flat_verify::link::bases::Prime;
use flat_verify::link::bases::Times;
use flat_verify::link::bases::raise;
use flat_verify::planes::PLANES;
use flat_verify::planes::Part;
use flat_verify::words::Words;
use rayon::prelude::*;
use std::array::from_fn;

#[cfg(not(feature = "gf192"))]
mod held;
/// The link's prover for the forms whose verifier holds the keys.
#[cfg(not(feature = "gf192"))]
pub use held::prove;
pub(crate) mod table;

#[cfg(feature = "gf192")]
mod cubic;
#[cfg(feature = "gf192")]
use cubic::Acc;
#[cfg(feature = "gf192")]
use cubic::mul;
#[cfg(not(feature = "gf192"))]
use engine::lattice::products::Acc;
#[cfg(not(feature = "gf192"))]
use engine::lattice::products::mul;

/// The vector of eight words that the chosen lanes work on.
pub(crate) type Vector = <Best as Lanes>::Words;

/// The count of 16-word blocks in the plane block.
const BLOCKS: usize = 1 << LOG_BLOCKS;

/// One field's parts, with the exponents of each segment's bases for eight entries at a time.
pub(crate) struct Side<const D: usize> {
    /// The parts of the planes in this field, each with its segment, plane and integer weight.
    pub parts: Vec<Part>,
    /// For each segment, the exponents of its bases by vector of entries; empty if the segment has no part.
    pub exponents: Vec<Vec<Lines<Ints<D>>>>,
}
/// A value that starts on a cache line, so that no load of eight words spans two lines.
#[derive(Clone, Copy)]
#[repr(align(64))]
pub(crate) struct Lines<T>(
    /// The aligned value.
    pub T,
);
/// What one block adds to a segment's integer, for each value of a coefficient's nibble.
struct Lookup {
    block: usize,
    table: Lines<[u64; 16]>,
}
impl<const D: usize> Side<D> {
    /// Computes the exponents of each segment's bases from a share, for `vectors` vectors of eight entries.
    pub fn new<T: Prime<D>>(share: Share<T>, vectors: usize) -> Self {
        let entries = share.entries::<Vector, D>(vectors);
        let (parts, weights) = (share.parts, share.weights);
        assert!(parts.iter().all(|p| p.segment < weights.len()));
        let segment = |(m, w): (usize, &T)| {
            let times = Times::new(*w);
            let used = parts.iter().any(|p| p.segment == m);
            entries.iter().filter(|_| used).map(|x| Lines(times.apply(x).map(Vector::words))).collect()
        };
        let exponents = weights.par_iter().enumerate().map(segment).collect();
        Self { parts, exponents }
    }
    /// For each segment, the blocks that hold its planes, each with its table of sums by nibble.
    fn lookups(&self) -> Vec<Vec<Lookup>> {
        let mut all: Vec<Vec<Lookup>> = self.exponents.iter().map(|_| vec![]).collect();
        for p in &self.parts {
            let (list, block) = (&mut all[p.segment], p.plane / 4);
            let at = list.iter().position(|l| l.block == block).unwrap_or_else(|| {
                list.push(Lookup { block, table: Lines([0; 16]) });
                list.len() - 1
            });
            for (nibble, t) in list[at].table.0.iter_mut().enumerate() {
                *t += (nibble as u64 >> (p.plane % 4) & 1) * u64::from(p.weight)
            }
        }
        all
    }
    /// Adds one group's terms of one row to its sums, which are spread over eight lanes. `word(b)` is the row's word of
    /// block `b`. Each product is below 2^52, since a segment's integer times the modulus is.
    #[inline(always)]
    fn add_set(
        &self,
        lookups: &[Vec<Lookup>],
        group: usize,
        word: impl Fn(usize) -> u64,
        sums: &mut [[u64; 8]],
    ) {
        // SAFETY: x is an array of eight words.
        let vector = |x: &[u64; 8]| unsafe { load(x.as_ptr()) };
        // Lane i takes the nibble of entry i, and then that of entry 8 + i.
        let shifts = [vector(&from_fn(|i| 4 * i as u64)), vector(&from_fn(|i| 32 + 4 * i as u64))];
        let mut s = [zero(); D];
        for t in 0..D {
            s[t] = vector(&sums[t])
        }
        for (list, exponents) in lookups.iter().zip(&self.exponents) {
            let mut x = [zero(); 2];
            for l in list {
                let (w, halves) = (splat(word(l.block)), l.table.0.as_chunks().0);
                let (low, high) = (vector(&halves[0]), vector(&halves[1]));
                for h in 0..2 {
                    let value = _mm512_permutex2var_epi64(low, _mm512_srlv_epi64(w, shifts[h]), high);
                    x[h] = _mm512_add_epi64(x[h], value)
                }
            }
            for (x, e) in x.iter().zip(exponents.iter().skip(2 * group)) {
                for t in 0..D {
                    s[t] = _mm512_madd52lo_epu64(s[t], *x, vector(&e.0[t]))
                }
            }
        }
        for t in 0..D {
            // SAFETY: sums[t] is an array of eight words.
            unsafe { store(sums[t].as_mut_ptr(), s[t]) }
        }
    }
    /// The leaves of this field alone: for each plane, one vector for eight entries, and 1 where the plane has no part.
    pub fn leaves<T: Prime<D>>(&self, shape: Shape, powers: &Powers<T, D>) -> Scratch {
        let vectors = 2 * shape.groups();
        let mut leaves = Scratch::new(PLANES * vectors);
        let mut planes: Vec<_> = leaves.chunks_mut(vectors).map(Some).collect();
        self.fill(&mut planes, powers);
        fill_ones(planes);
        leaves
    }
    /// Takes the planes that have a part in this field and writes their leaves.
    pub fn fill<T: Prime<D>>(&self, planes: &mut [Option<&mut [E8]>], powers: &Powers<T, D>) {
        // A job takes one segment's planes, ordered so that each leaf is a few squarings from the one before.
        let mut jobs: Vec<Vec<_>> = self.exponents.iter().map(|_| vec![]).collect();
        for p in &self.parts {
            let e = p.weight.trailing_zeros();
            let plane = planes[p.plane].take().expect("a plane has one part in a field");
            jobs[p.segment].push((p.weight >> e, e, plane))
        }
        jobs.into_par_iter().zip(&self.exponents).for_each(|(mut job, exponents)| {
            job.sort_by_key(|p| (p.0, p.1));
            for (v, x) in exponents.iter().enumerate() {
                let base: Best = powers.of(&x.0.each_ref().map(Vector::load));
                let (mut leaf, mut at) = (E8::zero(), (0, 0));
                for (odd, e, plane) in &mut job {
                    if at.0 != *odd {
                        let raised = if *odd == 1 { base } else { raise(base, *odd) };
                        // SAFETY: each load names an array of eight words.
                        (leaf, at) = (E8(raised.limbs().map(|l| unsafe { load(l.as_ptr()) })), (*odd, 0))
                    }
                    for _ in at.1..*e {
                        leaf = sqr8(leaf)
                    }
                    at.1 = *e;
                    plane[v] = leaf
                }
            }
        });
    }
}
/// Sets to 1 the leaves of the planes that no part has taken.
pub(crate) fn fill_ones(planes: Vec<Option<&mut [E8]>>) {
    let one = E8::splat(E::ONE);
    planes.into_par_iter().flatten().for_each(|p| p.fill(one))
}
/// Writes lane x of a and of b side by side at `out[step x]`.
#[cfg(feature = "gf192")]
#[inline(always)]
pub(crate) fn spread(a: E8, b: E8, out: &mut [E], step: usize) {
    let ([a, b, c], [d, e, f]) = (a.0, b.0);
    for (x, w) in transpose8x8_q([a, b, c, d, e, f, zero(), zero()]).into_iter().enumerate() {
        // SAFETY: the mask keeps the store to two elements of three words, inside the slice.
        unsafe { _mm512_mask_storeu_epi64(out[step * x..][..2].as_mut_ptr().cast(), 0x3f, w) }
    }
}
/// Writes lane x of a and of b side by side at `out[step x]`.
#[cfg(not(feature = "gf192"))]
#[inline(always)]
pub(crate) fn spread(a: E8, b: E8, out: &mut [E], step: usize) {
    let ([a, b, c, d], [e, f, g, h]) = (a.0, b.0);
    for (x, w) in transpose8x8_q([a, b, c, d, e, f, g, h]).into_iter().enumerate() {
        // SAFETY: the store covers two elements of four words, inside the slice.
        unsafe { store(out[step * x..][..2].as_mut_ptr().cast(), w) }
    }
}

/// The place of row y among 2^r rows whose low `turn` bits are moved to the top.
fn turned(y: usize, r: usize, turn: usize) -> usize {
    y >> turn | (y % (1 << turn)) << (r - turn)
}
/// The plane block by rows: the word of block b, group g and row y lies at (64 g + b) 2^r + turned(y).
fn by_rows(shape: Shape, turn: usize, block: &[u64]) -> Buf<u64> {
    let (n, low) = (shape.n, shape.low());
    let mut data = Buf::pooled(shape.groups() << (LOG_BLOCKS + shape.r));
    data.par_chunks_mut(1 << shape.r).enumerate().with_min_len(16).for_each(|(at, column)| {
        let (group, b) = (at / BLOCKS, at % BLOCKS);
        for v in 0..16 {
            let slots = &block[((16 * b + v) << n) + (group << low)..][..1 << low];
            for (j, w) in slots.iter().enumerate() {
                column[turned(v + 16 * j, shape.r, turn)] = *w
            }
        }
    });
    data
}
/// The sums over the entries, as integers, for each place of a row in data.
fn rows(
    shape: Shape,
    data: &[u64],
    ring: &Side<{ fq::DEGREE }>,
    digest: &Side<{ fp::DEGREE }>,
) -> Vec<[u64; ROW_WORDS]> {
    // A job takes eight rows and a run of groups. It copies a group's words first, so that they lie in few cache lines.
    const RUN: usize = 16;
    let (lookups, octets) = ((ring.lookups(), digest.lookups()), 1 << (shape.r - 3));
    let job = |k: usize| {
        let (octet, first) = (k % octets, k / octets * RUN);
        let mut sums = Lines([[[0; 8]; ROW_WORDS]; 8]);
        for group in first..shape.groups().min(first + RUN) {
            let at = |b: usize| ((BLOCKS * group + b) << shape.r) + 8 * octet;
            let words: [[u64; 8]; BLOCKS] = from_fn(|b| data[at(b)..].as_chunks().0[0]);
            for (y, sums) in sums.0.iter_mut().enumerate() {
                let (q, p) = sums.split_at_mut(fq::DEGREE);
                ring.add_set(&lookups.0, group, |b| words[b][y], q);
                digest.add_set(&lookups.1, group, |b| words[b][y], p)
            }
        }
        sums.0.map(|row| row.map(|lanes| lanes.into_iter().sum::<u64>()))
    };
    let parts: Vec<_> = (0..octets * shape.groups().div_ceil(RUN)).into_par_iter().map(job).collect();
    let row = |y: usize| from_fn(|t| parts.iter().skip(y / 8).step_by(octets).map(|p| p[y % 8][t]).sum());
    (0..1 << shape.r).map(row).collect()
}
/// One field's leaves in the order of the tree's leaf indices, with 1 where no entry lies.
#[cfg(not(feature = "gf128"))]
pub(crate) fn in_order(shape: Shape, planes: &[E8]) -> Vec<E> {
    let vectors = 2 * shape.groups();
    let mut leaves = vec![E::ONE; 64 << shape.log_words()];
    let blocks = leaves.chunks_mut(64 << shape.high());
    for (out, planes) in blocks.zip(planes.chunks(4 * vectors)) {
        for (v, out) in out.chunks_mut(32).take(vectors).enumerate() {
            for half in [0, 2] {
                let at = |plane: usize| planes[plane * vectors + v];
                spread(at(half), at(half + 1), &mut out[half..], 4)
            }
        }
    }
    leaves
}
/// Converts the engine's elements to the verifier's.
pub(crate) fn back(p: &[E]) -> Vec<flat_verify::e::E> {
    p.iter().map(|x| from_engine(*x)).collect()
}

/// Grinds, then draws the generators `eta` and the row point `tau` of r coordinates.
/// With no digest it draws the generators over F alone.
pub(crate) fn draw_roots(tr: &mut Writer, r: usize, grind: u32, digested: bool) -> (Generators, Vec<E>) {
    tr.grind(grind);
    let generators = if digested {
        Generators::new::<Best>(&from_fn(|_| from_engine(tr.challenge_whole())), &crate::Pool)
    } else {
        Generators::over_f::<Best>(&from_fn(|_| from_engine(tr.challenge_whole())), &crate::Pool)
    };
    (generators, tr.challenges(r))
}

/// The plane block as the link reads it, with the exponents of its bases.
pub(crate) struct Planes {
    /// The sizes of the class.
    pub shape: Shape,
    turn: usize,
    /// The plane block's words by rows, one column of 2^r words for each group and block.
    pub data: Buf<u64>,
    /// The parts and exponents over F.
    pub ring: Side<{ fq::DEGREE }>,
    /// The parts and exponents over F'.
    pub digest: Side<{ fp::DEGREE }>,
}
impl Planes {
    /// `block` holds word w of slot j at (w << n) | j, for w below 1,024. The slots from shape.slots on are zero. A tree
    /// that takes the low `turn` bits of a row's number into its words finds its columns side by side in data.
    pub fn new(shape: Shape, turn: usize, block: &[u64], shares: (Share<F>, Share<Fp>)) -> Self {
        Self {
            shape,
            turn,
            data: by_rows(shape, turn, block),
            ring: Side::new(shares.0, 2 * shape.groups()),
            digest: Side::new(shares.1, 2 * shape.groups()),
        }
    }
    /// Each row's sums over the entries, as integers: the row `V_y` of step 6.
    pub fn rows(&self) -> Vec<[u64; ROW_WORDS]> {
        let rows = rows(self.shape, &self.data, &self.ring, &self.digest);
        let row = |y| rows[turned(y, self.shape.r, self.turn)];
        (0..rows.len()).map(row).collect()
    }
    /// The columns of data that hold a row's words. Dense skips the blocks whose leaves are all 1, and takes the first
    /// map. Bottom skips them only if their bits are zero too.
    pub fn maps(&self) -> [Vec<u32>; 2] {
        let shape = self.shape;
        let weighted = |b: usize| {
            let mut parts = self.ring.parts.iter().chain(&self.digest.parts);
            parts.any(|p| p.plane / 4 == b)
        };
        let columns = |b: usize| self.data.chunks(1 << shape.r).skip(b).step_by(BLOCKS);
        let filled = |b: usize| weighted(b) || columns(b).flatten().any(|w| *w != 0);
        let map = |present: &dyn Fn(usize) -> bool| -> Vec<u32> {
            let mut map = vec![ABSENT; 1 << shape.log_words()];
            for b in (0..BLOCKS).filter(|b| present(*b)) {
                for group in 0..shape.groups() {
                    map[group + (b << shape.high())] = (BLOCKS * group + b) as u32
                }
            }
            map
        };
        [map(&weighted), map(&filled)]
    }
}
