//! Side 1 of the registered form's link under the tree of powers: the blocks of exponents at C2's places and at the
//! records, side 1's leaves, and the prover of step 12 from the values ya to the tree's table rounds.
//! It follows moraine-flat-registered.md, section 3, steps 10 and 12, with its parts on the bases of a place,
//! the twist and the tree of powers.
use crate::link::Lines;
use crate::link::Side;
use crate::link::Vector;
use crate::link::table;
use crate::writer::Writer;
use crate::writer::from_engine;
use crate::writer::to_engine;
use engine::boolean::field::E as Engine;
use engine::boolean::simd::E8;
use engine::boolean::transcript::Challenger;
use engine::lattice::bottom;
use engine::lattice::claims::ABSENT;
use engine::lattice::claims::Bits;
use engine::lattice::claims::LevelClaim;
use engine::lattice::claims::NO_SECOND;
use engine::lattice::dense::ProductTrees;
use engine::lattice::pool::Scratch;
use engine::lattice::products::sqr8;
use flat_verify::e::E;
use flat_verify::e::dot;
use flat_verify::e::eq_table;
use flat_verify::fp;
use flat_verify::fp::Fp;
use flat_verify::fq;
use flat_verify::fq::F;
use flat_verify::link::ROW_WORDS;
use flat_verify::link::bases::Ints;
use flat_verify::link::bases::Times;
use flat_verify::link::bases::eq_lanes;
use flat_verify::planes::Part;
use flat_verify::registered::link::LOG_NODE_ENTRIES;
use flat_verify::registered::link::Tree;
use flat_verify::registered::powers::BASES;
use flat_verify::registered::powers::BLOCKS;
use flat_verify::registered::powers::DIGIT_BITS;
use flat_verify::registered::powers::DIGITS;
use flat_verify::registered::powers::LOG_BASES;
use flat_verify::registered::powers::LOG_BLOCK_WORDS;
use flat_verify::registered::powers::LOG_LEAVES;
use flat_verify::registered::powers::POWERS;
use flat_verify::registered::powers::Points;
use flat_verify::registered::powers::base;
use flat_verify::registered::powers::bit;
use flat_verify::registered::powers::generator;
use flat_verify::registered::rounds::Weights;
use flat_verify::words::Words;
use rayon::prelude::*;
use std::array::from_fn;

/// Bases over F': three pieces for each coordinate of F'.
const DIGEST_BASES: usize = BASES - fq::DEGREE;
/// Words of a base's block in the tree of powers.
const BLOCK_WORDS: usize = 1 << LOG_BLOCK_WORDS;
/// Bits of a word's number in the tree of powers: the word within the block, then the base.
const LOG_WORDS: usize = LOG_BLOCK_WORDS + LOG_BASES;

/// The four blocks of exponents at `2^len` places, eight places to a vector.
///
/// Block 0 holds fa over F, and block `1 + d` holds `2^(14 d) fa'` over F' for d below 3.
/// Each holds the integers of its coordinates, read as least residues.
pub struct Blocks {
    ring: Vec<Ints<{ fq::DEGREE }>>,
    digest: [Vec<Ints<{ fp::DEGREE }>>; DIGITS],
}
impl Blocks {
    /// Sets fa = weight eq(ring, x) and fa' = weight' eq(digest, x) at each place x.
    fn new(ring: &[F], digest: &[Fp], weight: (F, Fp)) -> Self {
        // A vector holds eight places, so a point needs three coordinates. The zero coordinates added here give
        // the places past the point's cube the exponent zero.
        let three = |n: usize| n.max(3);
        let (mut ring, mut digest) = (ring.to_vec(), digest.to_vec());
        ring.resize(three(ring.len()), F::ZERO);
        digest.resize(three(digest.len()), Fp::ZERO);
        let vectors = 1 << (ring.len() - 3);
        let times_ring = Times::new(weight.0);
        let ring = eq_lanes::<Vector, F, { fq::DEGREE }>(&ring, vectors)
            .iter()
            .map(|x| times_ring.apply::<Vector>(x).map(|w| w.words()))
            .collect();
        let lanes = eq_lanes::<Vector, Fp, { fp::DEGREE }>(&digest, vectors);
        let digest = from_fn(|d| {
            let times = Times::new(weight.1.scale(1 << (DIGIT_BITS * d)));
            lanes.iter().map(|x| times.apply::<Vector>(x).map(|w| w.words())).collect()
        });
        Self { ring, digest }
    }
    /// Gives a block's coordinates at eight places times `X^v`, for v the field of the base.
    ///
    /// Coordinate t is `ex[t - v]` for t at least v, and `2 ex[t - v + D]` below, since `X^D = 2` for the degree D.
    /// The exponents are not reduced.
    fn shifted<const D: usize>(block: &Ints<D>, field: usize) -> Lines<Ints<D>> {
        Lines(from_fn(|t| if t >= field { block[t - field] } else { block[t + D - field].map(|x| 2 * x) }))
    }
    /// Gives side 1's parts over F and over F', one for each bit, with the exponents that each segment gives the bases.
    ///
    /// Segment g serves base g over F and base 9 + g over F', and the bits of a base take the weights 1, 2, 4 and so on.
    fn sides(&self) -> (Side<{ fq::DEGREE }>, Side<{ fp::DEGREE }>) {
        let parts = |g: usize, segment: usize| {
            let b = base(g);
            (0..b.bits).map(move |a| Part { plane: b.at + a, segment, weight: 1 << a })
        };
        let ring = Side {
            parts: (0..fq::DEGREE).flat_map(|g| parts(g, g)).collect(),
            exponents: (0..fq::DEGREE)
                .map(|g| self.ring.iter().map(|x| Self::shifted(x, g)).collect())
                .collect(),
        };
        let digest = Side {
            parts: (0..DIGEST_BASES).flat_map(|m| parts(fq::DEGREE + m, m)).collect(),
            exponents: (0..DIGEST_BASES)
                .map(|m| {
                    let b = base(fq::DEGREE + m);
                    let block = &self.digest[b.block - 1];
                    block.iter().map(|x| Self::shifted(x, b.field)).collect()
                })
                .collect(),
        };
        (ring, digest)
    }
    /// Gives word c of block b's integer at place x, whose coordinates stand side by side at the block's width.
    fn word(&self, b: usize, c: usize, x: usize) -> u64 {
        let (v, k) = (x / 8, x % 8);
        let (coordinates, width): (Vec<u64>, usize) = match b {
            0 => (self.ring[v].iter().map(|t| t[k]).collect(), base(0).width),
            _ => (self.digest[b - 1][v].iter().map(|t| t[k]).collect(), base(BASES - 1).width),
        };
        let mut word = 0u64;
        for (t, value) in coordinates.iter().enumerate() {
            let at = width * t;
            // A field may straddle two words; each word takes the part of it that lies within its 64 bits.
            if at + width > 64 * c && at < 64 * (c + 1) {
                word |= if at >= 64 * c { value << (at - 64 * c) } else { value >> (64 * c - at) }
            }
        }
        word
    }
}
/// The blocks of exponents at C2's places and at the records.
pub struct Places {
    /// The shape of the link's tree.
    pub tree: Tree,
    /// The blocks at C2's `2^e` places, for side 1's words 0 to 6.
    pub entries: Blocks,
    /// The blocks at the `2^hx` records, for side 1's word 7.
    pub records: Blocks,
}
impl Places {
    /// Builds the blocks from step 8's points xz (ring) and yz (digest) and from step 9's weights.
    ///
    /// The entries take `(be0, be0')` at `xz[0..e]`, and the records take `(be1, be1')` at `xz[4..e]`.
    pub fn new(tree: Tree, ring: &[F], digest: &[Fp], weights: &Weights) -> Self {
        let e = tree.log_places();
        let (from, to) = (LOG_NODE_ENTRIES, e);
        Self {
            tree,
            entries: Blocks::new(&ring[..e], &digest[..e], weights.entries),
            records: Blocks::new(&ring[from..to], &digest[from..to], weights.records),
        }
    }
    /// Gives side 1's parts and exponents at C2's places, over F and over F'.
    pub(crate) fn entry_sides(&self) -> (Side<{ fq::DEGREE }>, Side<{ fp::DEGREE }>) {
        self.entries.sides()
    }
    /// Gives side 1's parts and exponents at the records, over F and over F'.
    pub(crate) fn record_sides(&self) -> (Side<{ fq::DEGREE }>, Side<{ fp::DEGREE }>) {
        self.records.sides()
    }
}
/// Builds side 1's leaves at a run of places, one vector of eight places for each bit of the words that hold fields.
///
/// Bit `k(g, a)` holds base g's value at the place raised to `2^a`, and bits that no base takes hold 1.
/// `bases(g)` lists base g at each place, and places past its end take 1.
pub fn leaves<'a>(places: usize, words: usize, bases: impl Fn(usize) -> &'a [Engine] + Sync) -> Scratch {
    let vectors = places.div_ceil(8);
    let mut by_bit = Scratch::new(64 * words * vectors);
    let mut bits: Vec<Option<&mut [E8]>> = by_bit.chunks_mut(vectors).map(Some).collect();
    let mut jobs: Vec<(usize, Vec<&mut [E8]>)> = vec![];
    for g in 0..BASES {
        let b = base(g);
        let list = (b.at..b.at + b.bits).map(|k| bits[k].take().expect("one base a bit")).collect();
        jobs.push((g, list))
    }
    let one = E8::splat(Engine::ONE);
    jobs.into_par_iter().for_each(|(g, mut list)| {
        let values = bases(g);
        for v in 0..vectors {
            let mut lanes = [Engine::ONE; 8];
            for (k, x) in lanes.iter_mut().enumerate() {
                if let Some(value) = values.get(8 * v + k) {
                    *x = *value
                }
            }
            let mut leaf = E8::load_aos(&lanes);
            for plane in list.iter_mut() {
                plane[v] = leaf;
                leaf = sqr8(leaf)
            }
        }
    });
    // The bits that no base took are still listed here.
    bits.into_par_iter().flatten().for_each(|p| p.fill(one));
    by_bit
}

/// The tree of powers: at each place x and base g, the four words of g's block, over the powers of g's generators.
///
/// Its trees give the bases at level 6, the height of a block's four words.
pub struct Powers {
    tree: Tree,
    /// Word `j = c + 4 g` of place x lies at `j 2^(e + 1) + x`. Place `2^e + xh` is the record of node xh.
    data: Vec<u64>,
    /// Each word's number, or `ABSENT` for the words of bases from 24 on.
    map: Vec<u32>,
    /// The leaves Hp: `zb_g(u)^(2^ax)` at bit `wg u + ax` of base g's block, and 1 elsewhere.
    leaves: Vec<Engine>,
}
impl Powers {
    /// Builds dataP from the blocks at the places, and Hp from the coins eta.
    pub fn new(places: &Places, eta: &[E; ROW_WORDS]) -> Self {
        let tree = places.tree;
        let (e, hx) = (tree.log_places(), tree.log_nodes());
        let rows = 2 << e;
        let pack = |blocks: &Blocks, x: usize| -> [[u64; BLOCK_WORDS]; BLOCKS] {
            from_fn(|b| from_fn(|c| blocks.word(b, c, x)))
        };
        let packed: Vec<_> = (0..rows)
            .into_par_iter()
            .map(|x| match x >> e {
                0 => pack(&places.entries, x),
                _ if x - (1 << e) < 1 << hx => pack(&places.records, x - (1 << e)),
                _ => [[0; BLOCK_WORDS]; BLOCKS],
            })
            .collect();
        let mut data = vec![0u64; rows << LOG_WORDS];
        data.par_chunks_mut(rows).enumerate().for_each(|(j, column)| {
            let (c, g) = (j % BLOCK_WORDS, j / BLOCK_WORDS);
            if g < BASES {
                let b = base(g).block;
                for (out, words) in column.iter_mut().zip(&packed) {
                    *out = words[b][c]
                }
            }
        });
        let used = |j: usize| {
            if j < BLOCK_WORDS * BASES { j as u32 } else { ABSENT }
        };
        let map = (0..1 << LOG_WORDS).map(used).collect();
        let mut leaves = vec![Engine::ONE; 1 << LOG_LEAVES];
        for g in 0..BASES {
            let b = base(g);
            for u in 0..b.degree {
                let (s, twice) = generator(g, u);
                let mut z = if twice { eta[s].sq() } else { eta[s] };
                for a in 0..b.width {
                    leaves[(g << (LOG_LEAVES - LOG_BASES)) + b.width * u + a] = to_engine(z);
                    z = z.sq()
                }
            }
        }
        Self { tree, data, map, leaves }
    }
    /// Gives the tree's data as words with `2^(e + 1)` rows.
    fn bits(&self) -> Bits<'_> {
        let rows = 2 << self.tree.log_places();
        Bits {
            data: &self.data,
            stride: rows,
            log_rows: self.tree.log_places() + 1,
            log_words: LOG_WORDS,
            map: &self.map,
            second: NO_SECOND,
        }
    }
    /// Gives the bases: base g at place x lies at `g 2^(e + 1) + x`, and is 1 for g from 24 on and past the records.
    pub fn bases(&self) -> Vec<Engine> {
        ProductTrees::build(self.bits(), &self.leaves, LOG_BASES).roots()
    }
    /// Proves step 12 from the values ya to the end of the tree's table rounds.
    ///
    /// `point` is the main table's point pt, and `bases` is the output of `bases()`.
    pub fn prove(&self, tr: &mut Writer, point: &[Engine], bases: &[Engine]) {
        let (e, hx) = (self.tree.log_places(), self.tree.log_nodes());
        let rows = 2 << e;
        let point: Vec<E> = point.iter().map(|x| from_engine(*x)).collect();
        let p = Points::new(self.tree, &point);
        let bases: Vec<E> = bases.iter().map(|x| from_engine(*x)).collect();
        let tables: Vec<Tables> = (0..POWERS).into_par_iter().map(|a| Tables::new(&p, a)).collect();
        // ya_a = Yf_a + sqrt^a(cR) Yr_a weighs each base plus 1. The eq weights of a cube sum to 1, so the sum of
        // eq times (base + 1) is the dot product plus 1.
        let value = |(a, t): (usize, &Tables)| {
            let (mut entries, mut records) = (E::ZERO, E::ZERO);
            for g in 0..BASES {
                let Some(k) = bit(g, a) else { continue };
                let at = &bases[g * rows..];
                entries += t.entry_bits[k] * dot(&t.entries, &at[..1 << e]).plus_one();
                records += t.record_bits[k] * dot(&t.records, &at[1 << e..][..1 << hx]).plus_one()
            }
            entries + t.last * records
        };
        let ya: Vec<E> = tables.par_iter().enumerate().map(value).collect();
        tr.write_all(&ya.iter().map(|x| to_engine(*x)).collect::<Vec<_>>());
        let batch = from_engine(tr.challenge());
        // The twist Mw as a table over i = x + 2^(e + 1) g, which the rounds pair with the bases plus 1.
        let mut weight = vec![E::ZERO; rows << LOG_BASES];
        let column = |(g, column): (usize, &mut [E])| {
            for (a, t) in tables.iter().enumerate().filter(|_| g < BASES) {
                let Some(k) = bit(g, a) else { continue };
                let la = batch.pow(a as u64);
                let (f, r) = (la * t.entry_bits[k], la * t.last * t.record_bits[k]);
                for (out, w) in column.iter_mut().zip(&t.entries) {
                    *out += f * *w
                }
                for (out, w) in column[1 << e..].iter_mut().zip(&t.records) {
                    *out += r * *w
                }
            }
        };
        weight.par_chunks_mut(rows).enumerate().for_each(column);
        let table: Vec<E> = bases.iter().map(|x| x.plus_one()).collect();
        // The e + 6 rounds give tx (e + 1 coordinates) and then tg (5); vb is the bases' value at that point.
        let (place, _, end) = plain_rounds(tr, weight, table);
        let value = end.plus_one();
        tr.write(to_engine(value));
        let claim = LevelClaim {
            row: place[..e + 1].iter().map(|x| to_engine(*x)).collect(),
            pos: place[e + 1..].iter().map(|x| to_engine(*x)).collect(),
            value: to_engine(value),
        };
        let nibbles = ProductTrees::build(self.bits(), &self.leaves, LOG_BASES).prove(tr, &claim);
        let (_, on_leaves) = bottom::prove_table(tr, &self.bits(), &self.leaves, &nibbles);
        table::prove_one(tr, &on_leaves, &self.leaves);
    }
}
/// The eq tables of one power `2^a` at `sqrt^a` of step 12's points, and `sqrt^a(cR)`.
struct Tables {
    /// The table at pkf, over the bits `k(g, a)`.
    entry_bits: Vec<E>,
    /// The table at pvf, over C2's places.
    entries: Vec<E>,
    /// The table at pkr, over the bits `k(g, a)`.
    record_bits: Vec<E>,
    /// The table at pvr, over the records.
    records: Vec<E>,
    /// `sqrt^a(cR)`, the weight of the records' part.
    last: E,
}
impl Tables {
    /// Takes `sqrt^a` of each coordinate as the Frobenius power `BITS - a`.
    fn new(p: &Points, a: usize) -> Self {
        let root = |x: &[E]| eq_table(&x.iter().map(|v| v.frob(E::BITS - a)).collect::<Vec<E>>());
        Self {
            entry_bits: root(&p.entry_bits),
            entries: root(&p.entries),
            record_bits: root(&p.record_bits),
            records: root(&p.records),
            last: p.last.frob(E::BITS - a),
        }
    }
}
/// Runs Plain rounds on the sum over i of `a(i) b(i)`, lowest coordinate first.
///
/// Each round sends c0 and c2 of its polynomial. The function returns the challenges and the values of a and b at them.
fn plain_rounds(tr: &mut Writer, mut a: Vec<E>, mut b: Vec<E>) -> (Vec<E>, E, E) {
    let mut point = vec![];
    while a.len() > 1 {
        let half = a.len() / 2;
        let terms = |i: usize| {
            let (a0, a1, b0, b1) = (a[2 * i], a[2 * i + 1], b[2 * i], b[2 * i + 1]);
            (a0 * b0, (a0 + a1) * (b0 + b1))
        };
        let add = |x: (E, E), y: (E, E)| (x.0 + y.0, x.1 + y.1);
        let (c0, c2) =
            (0..half).into_par_iter().with_min_len(1024).map(terms).reduce(|| (E::ZERO, E::ZERO), add);
        tr.write_all(&[to_engine(c0), to_engine(c2)]);
        let r = from_engine(tr.challenge());
        let fold = |t: &[E]| -> Vec<E> {
            (0..half)
                .into_par_iter()
                .with_min_len(1024)
                .map(|i| t[2 * i] + r * (t[2 * i] + t[2 * i + 1]))
                .collect()
        };
        (a, b) = (fold(&a), fold(&b));
        point.push(r)
    }
    (point, a[0], b[0])
}

#[cfg(test)]
mod tests;
