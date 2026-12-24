//! Steps 9 to 12 of the registered form: the prover of the link on four sides and of the tree of powers.
//! It follows moraine-flat-registered.md, section 3, steps 9 to 12.
//! The tree skips the words that a map leaves out.
use super::powers;
use crate::link::Planes;
use crate::link::Side;
use crate::link::Vector;
use crate::link::back;
use crate::link::draw_roots;
use crate::link::in_order;
use crate::link::spread;
use crate::link::table;
use crate::primes::Ends;
use crate::writer::Writer;
use crate::writer::from_engine;
use crate::writer::to_engine;
use engine::boolean::field::E;
use engine::boolean::field::eq_table;
use engine::boolean::opening::dot;
use engine::boolean::partial::contract;
use engine::boolean::simd::Buf;
use engine::boolean::simd::load;
use engine::boolean::simd::store;
use engine::boolean::simd::transpose8x8_q;
use engine::boolean::tables::mle;
use engine::boolean::transcript::Challenger;
use engine::lattice::bottom;
use engine::lattice::claims::ABSENT;
use engine::lattice::claims::BitClaim as Bot;
use engine::lattice::claims::Bits;
use engine::lattice::claims::LevelClaim;
use engine::lattice::claims::SECOND;
use engine::lattice::dense::ProductTrees;
use flat_verify::fp;
use flat_verify::fp::Fp;
use flat_verify::fq;
use flat_verify::fq::F;
use flat_verify::link::BitClaim;
use flat_verify::link::Generators;
use flat_verify::link::ROW_WORDS;
use flat_verify::registered::Entry;
use flat_verify::registered::LOG_ENTRY_WORDS;
use flat_verify::registered::link;
use flat_verify::registered::link::LOG_NODE_ENTRIES;
use flat_verify::registered::link::LOG_NODE_WORDS;
use flat_verify::registered::link::LOG_SIDES;
use flat_verify::registered::link::Tree;
use flat_verify::registered::records;
use flat_verify::registered::rounds::Weights;
use flat_verify::words::Words;
use rayon::prelude::*;
use std::array::from_fn;
use std::ops::Range;

/// Words of a C2 entry.
const WORDS: usize = 1 << LOG_ENTRY_WORDS;
/// Words of an entry that hold its weighted fields.
const WEIGHTED: usize = link::USED_BITS.div_ceil(64);
/// The word of an entry that holds a word of a record.
const LAST: usize = WORDS - 1;
// The weighted fields fill every word of an entry but the last, which belongs to a record.
const _: () = assert!(WEIGHTED == LAST);
/// Entries of a node.
const ENTRIES: usize = 1 << LOG_NODE_ENTRIES;
/// Leaves of a node, 64 to a word.
const LEAVES: usize = 64 << LOG_NODE_WORDS;
/// The first words of a node on side 1, after which every leaf is 1.
const FOLD_WORDS: usize = ENTRIES * LAST + WEIGHTED;
/// The first words of a node on side 2, which hold the fields of a record.
const RECORD_WORDS: usize = {
    let last = records::quotient(ROW_WORDS - 1);
    (last.at + last.bits).div_ceil(64)
};

/// Side 0, the plane blocks of the slots, ready for the tree.
pub struct Block {
    /// The true rows, one for each record.
    pub rows: Vec<[u64; ROW_WORDS]>,
    /// The sizes of the tree.
    tree: Tree,
    /// The plane blocks with their ring and digest parts.
    planes: Planes,
}
impl Block {
    /// Takes the plane blocks, where `block` holds word w of slot j at (w << n) | j, for w below 1,024.
    /// The slots from `tree.slots` on are zero.
    pub fn new(tree: Tree, block: &[u64], ends: &Ends) -> Self {
        assert!(tree.fits());
        let shares = link::Block {
            ring: &ends.ring,
            ring_weights: &ends.ring_weights,
            digest: &ends.digest,
            digit_weights: &ends.digit_weights,
            digit_bits: ends.digit_bits,
        }
        .shares(tree);
        let planes = Planes::new(tree.block(), tree.log_nodes(), block, shares);
        Self { rows: planes.rows(), tree, planes }
    }
}
/// Writes steps 9 to 12, from the rows to the end of the tree of powers.
/// Returns link 0, then the claims on C2's bits from sides 1 and 2.
pub fn prove(
    tr: &mut Writer,
    grind: u32,
    block: Block,
    entries: &[Entry],
    ring: &[F],
    digest: &[Fp],
    weights: &Weights,
) -> [BitClaim; 3] {
    let Block { tree, planes, .. } = block;
    let (r, hx) = (tree.r, tree.log_nodes());
    let places = powers::Places::new(tree, ring, digest, weights);
    let folds = Folds::new(tree, entries, &places);
    tr.write_words(&folds.rows());
    let (generators, row) = draw_roots(tr, r, grind, true);
    // The tree of powers gives side 1's bases, whose powers are side 1's leaves.
    let powers = powers::Powers::new(&places, &generators.eta);
    let bases = powers.bases();
    let factors = [
        in_order(planes.shape, &planes.ring.leaves(planes.shape, &generators.ring)),
        in_order(planes.shape, &planes.digest.leaves(planes.shape, &generators.digest)),
    ];
    let leaves = leaves(&factors, &folds, &generators, &bases);
    let maps = maps(tree, &planes);
    let bits = |map| Bits {
        data: &planes.data,
        stride: 1 << r,
        log_rows: r,
        log_words: tree.log_words(),
        map,
        second: (&folds.data, 1 << r),
    };
    let below = ProductTrees::build(bits(&maps[0]), &leaves, hx + LOG_SIDES);
    let nodes = below.roots();
    let side = |number: usize| &nodes[number << (r + hx)..][..1 << (r + hx)];
    let above = ProductTrees::above(r, side(1));
    let roots = LevelClaim { value: mle(&above.roots(), &row), row, pos: vec![] };
    let mut claim = above.prove_dense(tr, &roots);
    // Step 11: va serves for the two sides at sg = 0 and 2, and the side at sg = 3 has the value 1.
    let tied = mle(side(0), &[&claim.row[..], &claim.pos].concat());
    tr.write(tied);
    let joined = tr.challenges(LOG_SIDES);
    claim.value = mle(&[tied, claim.value, tied, E::ONE], &joined);
    claim.pos.extend(joined);
    let nibbles = below.prove(tr, &claim);
    let (c, on_leaves) = bottom::prove_table(tr, &bits(&maps[1]), &leaves, &nibbles);
    let values = folds.split(&c);
    tr.write_all(&values);
    let node = |number: usize, words: usize| &leaves[number * LEAVES..][..64 * words];
    let sides = table::Sides {
        block: &leaves[..LEAVES],
        factors: factors.each_ref().map(|f| &f[..]),
        folds: (1 << hx..2 << hx).map(|x| node(x, FOLD_WORDS)).collect(),
        records: node(2 << hx, RECORD_WORDS),
    };
    let point = table::prove_sides(tr, &on_leaves, &sides);
    drop(sides);
    drop(leaves);
    powers.prove(tr, &point, &bases);
    let (row, word, bit) = (back(&c.row), back(&c.word), back(&c.bit));
    link::claims(tree, &row, &word, &bit, values.map(from_engine)).into()
}
/// The leaves of the four sides in the tree's order, as in step 10. Side 3's leaves are all 1.
fn leaves(factors: &[Vec<E>; 2], folds: &Folds, generators: &Generators, bases: &[E]) -> Buf<E> {
    let products = factors[0].par_iter().zip(&factors[1]).map(|(a, b)| *a * *b);
    let block: Vec<E> = products.with_min_len(512).collect();
    let mut records: Vec<E> = link::record_leaves(generators).into_iter().map(to_engine).collect();
    records.resize(LEAVES, E::ONE);
    let mut leaves = Buf::pooled(64 << folds.tree.log_words());
    let mut sides = leaves.chunks_mut(LEAVES << folds.tree.log_nodes());
    let [first, second, third, last] = from_fn(|_| sides.next().expect("four sides"));
    for (side, node) in [(first, &block), (third, &records)] {
        side.par_chunks_mut(LEAVES).for_each(|out| out.copy_from_slice(node))
    }
    folds.leaves(bases, second);
    last.par_chunks_mut(LEAVES).for_each(|out| out.fill(E::ONE));
    leaves
}
/// The columns that hold the tree's words, first for Dense and then for Bottom.
/// Dense skips the words whose leaves are all 1, and Bottom takes every word of C2.
fn maps(tree: Tree, planes: &Planes) -> [Vec<u32>; 2] {
    let (e, hx) = (tree.log_places(), tree.log_nodes());
    let used = [[FOLD_WORDS, RECORD_WORDS], [ENTRIES * WORDS, ENTRIES]];
    let map = |(block, [folds, records]): (Vec<u32>, [usize; 2])| {
        let column = |j: usize| {
            let (place, node) = (j % (1 << LOG_NODE_WORDS), (j >> LOG_NODE_WORDS) % (1 << hx));
            let word = |c: usize| (place % ENTRIES + ENTRIES * node + (c << e)) as u32 | SECOND;
            match j >> (LOG_NODE_WORDS + hx) {
                0 if block[place] != ABSENT => (block[place] << hx) + node as u32,
                1 if place < folds => word(place / ENTRIES),
                2 if place < records => word(LAST),
                _ => ABSENT,
            }
        };
        (0..1 << tree.log_words()).map(column).collect()
    };
    let [dense, bot] = planes.maps();
    [(dense, used[0]), (bot, used[1])].map(map)
}

impl<const D: usize> Side<D> {
    /// The sums of eight rows over a run of places, as integers. `word(c, x)` is word c at place x.
    /// A segment's parts are bits of a row with the weights 1, 2, 4 and so on, so its integer is one field.
    fn sums(&self, places: Range<usize>, word: impl Fn(usize, usize) -> Vector) -> [[u128; 8]; D] {
        let fields = self.parts.chunk_by(|a, b| a.segment == b.segment);
        let fields: Vec<_> = fields.map(|s| (s[0].plane, s.len())).collect();
        // The low 52 bits of fewer than 4,096 products fit a word, so neither sum overflows.
        assert!(fields.len() * places.len() < 4096);
        let (mut low, mut high) = ([Vector::splat(0); D], [Vector::splat(0); D]);
        for x in places {
            for ((first, bits), exponents) in fields.iter().zip(&self.exponents) {
                let (c, s) = (first / 64, first % 64);
                let mut field = word(c, x).shr(s);
                if s + bits > 64 {
                    field = field.or(word(c + 1, x).shl(64 - s))
                }
                let field = field.and(Vector::splat((1 << bits) - 1));
                for t in 0..D {
                    let e = Vector::splat(exponents[x / 8].0[t][x % 8]);
                    (low[t], high[t]) = (low[t].mac_low(field, e), high[t].mac_high(field, e))
                }
            }
        }
        from_fn(|t| {
            let (low, high) = (low[t].words(), high[t].words());
            from_fn(|k| u128::from(low[k]) + (u128::from(high[k]) << 52))
        })
    }
}
/// The 14 fields of an entry or a record, with the exponents of their bases at `places` places.
struct Fields {
    /// The count of places.
    places: usize,
    /// The nine fields over F.
    ring: Side<{ fq::DEGREE }>,
    /// The five fields over F'.
    digest: Side<{ fp::DEGREE }>,
}
impl Fields {
    /// Joins the two sides of the fields at `places` places.
    fn new(places: usize, (ring, digest): (Side<{ fq::DEGREE }>, Side<{ fp::DEGREE }>)) -> Self {
        Self { places, ring, digest }
    }
    /// The sums of eight rows over a run of places, the fields over F first.
    fn sums(&self, run: Range<usize>, word: impl Fn(usize, usize) -> Vector) -> Vec<[u128; 8]> {
        let ring = self.ring.sums(run.clone(), &word);
        [&ring[..], &self.digest.sums(run, &word)].concat()
    }
}
/// C2 by rows, with the exponents of side 1's bases.
struct Folds {
    /// The sizes of the tree.
    tree: Tree,
    /// Word c of the entry at place x of row y, at (x + 2^e c) 2^r + y.
    data: Buf<u64>,
    /// The fields of C2's entries.
    entries: Fields,
    /// The fields of the records, one place for each node.
    records: Fields,
}
impl Folds {
    /// Lays out C2's entries by rows, with the exponents that `places` gives.
    fn new(tree: Tree, c2: &[Entry], places: &powers::Places) -> Self {
        let (e, r) = (tree.log_places(), tree.r);
        assert!(c2.len() == 1 << (e + r));
        let mut data = Buf::pooled(WORDS * c2.len());
        // A job takes one place, whose columns lie 2^e apart.
        let mut columns: Vec<Vec<&mut [u64]>> = (0..1 << e).map(|_| vec![]).collect();
        for (j, column) in data.chunks_mut(1 << r).enumerate() {
            columns[j % (1 << e)].push(column)
        }
        let place = |(x, mut columns): (usize, Vec<&mut [u64]>)| {
            for y in (0..1 << r).step_by(8) {
                // SAFETY: an entry is an array of eight words, so each load reads eight words inside it.
                let entries = from_fn(|k| unsafe { load(c2[x + ((y + k) << e)].as_ptr()) });
                for (column, w) in columns.iter_mut().zip(transpose8x8_q(entries)) {
                    // SAFETY: the slice `column[y..y + 8]` holds eight words, and the store writes eight words.
                    unsafe { store(column[y..y + 8].as_mut_ptr(), w) }
                }
            }
        };
        columns.into_par_iter().enumerate().for_each(place);
        Self {
            tree,
            data,
            entries: Fields::new(1 << e, places.entry_sides()),
            records: Fields::new(1 << tree.log_nodes(), places.record_sides()),
        }
    }
    /// The words of step 9 that carry the rows: the low 64 bits of each sum, then the higher bits of each sum over F'.
    fn rows(&self) -> Vec<u64> {
        // A job takes eight rows and a run of nodes.
        let (e, r, bits) = (self.tree.log_places(), self.tree.r, self.tree.high_bits());
        let run = 8.min(self.records.places);
        let runs = self.records.places / run;
        let job = |k: usize| {
            let (octet, first) = (k / runs, k % runs * run);
            let word = |c: usize, x: usize| {
                let at = ((x + (c << e)) << r) + 8 * octet;
                Vector::load(&self.data[at..].as_chunks().0[0])
            };
            let places = ENTRIES * first..ENTRIES * (first + run);
            let of_record = |i: usize, node: usize| word(LAST, i + ENTRIES * node);
            [self.entries.sums(places, word), self.records.sums(first..first + run, of_record)]
        };
        let parts: Vec<_> = (0..runs << (r - 3)).into_par_iter().map(job).collect();
        // A spare word takes the spill of the last field, and it is dropped after.
        let (mut words, mut high) = (vec![], vec![0; self.tree.high_words() + 1]);
        for y in 0..1 << r {
            for t in 0..ROW_WORDS {
                let octet = parts[y / 8 * runs..][..runs].as_flattened();
                let sum: u128 = octet.iter().map(|p| p[t][y % 8]).sum();
                words.push(sum as u64);
                if let Some(t) = t.checked_sub(fq::DEGREE) {
                    let at = bits * (fp::DEGREE * y + t);
                    let field = sum >> 64 << (at % 64);
                    high[at / 64] |= field as u64;
                    high[at / 64 + 1] |= (field >> 64) as u64
                }
            }
        }
        high.pop();
        [words, high].concat()
    }
    /// Writes side 1's leaves in the tree's order. `bases` holds the bases of the tree of powers,
    /// base g of place x at g 2^(e + 1) + x, where the records' places follow C2's.
    fn leaves(&self, bases: &[E], leaves: &mut [E]) {
        let (e, rows) = (self.tree.log_places(), 2 << self.tree.log_places());
        let (entries, records) = (
            powers::leaves(self.entries.places, WEIGHTED, |g| &bases[g * rows..][..1 << e]),
            powers::leaves(self.records.places, WEIGHTED, |g| {
                &bases[g * rows + (1 << e)..][..self.records.places]
            }),
        );
        let vectors = [&entries, &records].map(|l| l.len() / (64 * WEIGHTED));
        // A job takes eight words in a row, which are word c of eight entries.
        // At the last word the first eight entries carry the record's leaves, and all other leaves are 1.
        let eight = |(j, out): (usize, &mut [E])| {
            let (node, c, half) = (j / (LEAVES / 512), j % (LEAVES / 512) / 2, j % 2);
            if c < LAST {
                let at = |b: usize| entries[(64 * c + b) * vectors[0] + 2 * node + half];
                for b in (0..64).step_by(2) {
                    spread(at(b), at(b + 1), &mut out[b..], 64)
                }
                return;
            }
            out.fill(E::ONE);
            if (c, half) == (LAST, 0) {
                let bits = records.iter().skip(node / 8).step_by(vectors[1]);
                for (leaf, nodes) in out.iter_mut().zip(bits) {
                    *leaf = nodes.to_array()[node % 8]
                }
            }
        };
        leaves.par_chunks_mut(512).enumerate().for_each(eight)
    }
    /// The values V_L, V_K and V_P of step 11, into which Bottom's bit claim splits.
    /// V_L follows from the other two and from the claim's value.
    fn split(&self, c: &Bot) -> [E; 3] {
        let (entry, word) = c.word.split_at(LOG_NODE_ENTRIES);
        let node = &c.word[LOG_NODE_WORDS..][..self.tree.log_nodes()];
        let columns: Vec<_> = self.data.chunks(self.data.len() / WORDS).collect();
        let bits = contract(&columns, &[&[&c.row[..], entry, node].concat()]);
        let weights = eq_table(&[&c.bit[..], &word[..LOG_ENTRY_WORDS]].concat());
        let entries = dot(&bits[0], &weights);
        let records = dot(&bits[0][64 * LAST..], &eq_table(&c.bit));
        let [first, second, third] = link::side_weights(&back(&c.word)).map(to_engine);
        let block = (c.value + second * entries + third * records) * first.inv();
        [block, entries, records]
    }
}

#[cfg(test)]
mod tests;
