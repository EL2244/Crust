//! The key table as the prover keeps it (aggregate-inner-proof.md, section 3): the keys, the rows of the keys
//! and of their matrices in both halves, the tree from its stored height up, and the cap. It commits to the
//! rows, and draws the ring check's queries. The definitions are circuits::lattice::inner::key_table's, which
//! this module re-exports.

pub use circuits::lattice::inner::key_table::*;

use super::ring_check::KeyRows;
use super::ring_check::LO;
use super::ring_check::NP;
use crate::boolean::merkle::DIG;
use crate::boolean::merkle::hash_many_salted;
use crate::boolean::merkle::sponge8_salted;
use crate::boolean::simd::Buf;
use crate::boolean::simd::transpose8x8_q;
use crate::lattice::fq::*;
use crate::outer::hash::Salt;
use aggregate_simd::isa::*;
use aggregate_verify::Runner;
#[cfg(feature = "module")]
use aggregate_verify::prover::base_from_rows_module as base_from_rows_ring;
#[cfg(not(feature = "module"))]
use aggregate_verify::prover::base_from_rows_ring;
#[cfg(feature = "module")]
use aggregate_verify::prover::module_matrices as drawn_pairs;
#[cfg(not(feature = "module"))]
use aggregate_verify::prover::ring_pairs as drawn_pairs;
use rayon::prelude::*;
use transform::out8;
use transform::twiddles_m;

#[cfg(not(feature = "module"))]
mod any_keys;
mod open;
mod transform;
#[cfg(not(feature = "module"))]
pub use any_keys::OwnKeys;

/// The positions of a query's block, 2^HB, whose rows an opening computes afresh.
const H: usize = LO;
/// The profile that aggregate_verify's builders take: the words of an element of E.
const PROFILE: usize = 4;
/// Runs the jobs of aggregate_verify's builders on the current rayon pool.
struct Pool;
impl Runner for Pool {
    fn run(&self, jobs: usize, f: &(dyn Fn(usize) + Sync)) {
        crate::lattice::pool::run(jobs, true, f)
    }
}

/// The digests of one level of the tree from the level below, nodes of arity 2^a, under the node tag and the
/// salt.
fn hash_level(p: &KeyTableParams, salt: &Salt, a: usize, kids: &[u64]) -> Vec<u64> {
    hash_many_salted(node_tag(p), salt, &kids.chunks(DIG << a).collect::<Vec<_>>()).concat()
}

/// The digests of positions from to from + m - 1 of vals, which holds n positions a strip and eight values a
/// position. A row holds two values a word.
fn hash_rows(p: &KeyTableParams, salt: &Salt, vals: &[u32], n: usize, from: usize, m: usize) -> Vec<u64> {
    // The loads below read eight values at (st n + from + 8 g + l) 8 for st below p.strips(), g below m / 8
    // and l below 8.
    assert!(
        m.is_multiple_of(8)
            && from.checked_add(m).is_some_and(|end| end <= n)
            && p.strips()
                .checked_mul(n)
                .and_then(|x| x.checked_mul(8))
                .is_some_and(|need| vals.len() >= need),
        "hash_rows: positions from..from + m of n, eight values a position, in every strip"
    );
    let mut o = vec![0u64; m * DIG];
    let mut row = Vec::with_capacity(4 * p.strips());
    for g in 0..m / 8 {
        row.clear();
        for st in 0..p.strips() {
            // SAFETY: the assert above keeps each read of eight u32 inside vals.
            unsafe {
                let c = transpose8x8_q(crate::boolean::arr::from_fn(|l| {
                    load32(vals.as_ptr().add((st * n + from + 8 * g + l) * 8))
                }));
                row.extend((0..4).map(|i| _mm512_or_si512(c[2 * i], _mm512_slli_epi64::<32>(c[2 * i + 1]))));
            }
        }
        out8(sponge8_salted(row_tag(p), salt, p.row_words(), |k| row[k]), &mut o[8 * g * DIG..]);
    }
    o
}

/// The words of position pos's row.
fn row_at(p: &KeyTableParams, vals: &[u32], n: usize, pos: usize) -> Vec<u64> {
    (0..p.row_words())
        .map(|w| {
            let (c0, c1) = (2 * w, 2 * w + 1);
            vals[(c0 / 8 * n + pos) * 8 + c0 % 8] as u64
                | (vals[(c1 / 8 * n + pos) * 8 + c1 % 8] as u64) << 32
        })
        .collect()
}

/// The key table as the prover keeps it.
pub struct KeyTable {
    /// Its parameters, par.
    pub p: KeyTableParams,
    /// The keys in coefficient form, absent ones filling the offsets up to 2^nu. The pair table has none.
    pub keys: Vec<KeyRows>,
    /// The keys' NP rows of 256 values, offset after offset. They are zero in the pair table.
    rows: Buf<u32>,
    /// The number of keys of the shard, n_sh, or 2^nu in the pair table.
    pub(crate) n_keys: usize,
    /// The tree's cap, the commitment's words after n_keys.
    pub(crate) cap: Vec<u64>,
    /// The rows of each offset's matrix, in both halves.
    pairs: MatrixRows,
    /// The salt of the tree's hashes.
    pub salt: Salt,
    /// The tree's levels from height base() up to the cap.
    tree: Vec<Vec<u64>>,
    /// The twiddles of each half.
    tw: [Vec<(u64, u64)>; 2],
}

/// A key's address, the first 8 bytes of its tr as a little-endian word, from the row that holds tr's
/// nibbles. The absent key has none.
pub(crate) fn address(k: &KeyRows) -> Option<u64> {
    let nibbles = &k.p[NP - 1][..16];
    nibbles.iter().all(|&x| x < 16).then(|| nibbles.iter().rev().fold(0, |w, &x| w << 4 | u64::from(x)))
}

impl KeyTable {
    /// The key table of these keys under sigma's salt, with each key's matrix drawn from its address. It
    /// refuses an absent entry, which has no address, and two keys with one address. Err(i) names the least
    /// offset i whose matrix is short.
    pub fn register(
        p: &KeyTableParams,
        keys: Vec<KeyRows>,
        sigma: &[u64; 7],
    ) -> Result<Result<KeyTable, &'static str>, usize> {
        let Some(addresses) = keys.iter().map(address).collect::<Option<Vec<u64>>>() else {
            return Ok(Err("an absent entry has no address"));
        };
        let mut sorted = addresses.clone();
        sorted.sort_unstable();
        if sorted.windows(2).any(|w| w[0] == w[1]) {
            return Ok(Err("two keys with one address"));
        }
        let pairs = drawn_pairs(&addresses, &Pool)?;
        let salt = crate::outer::hash::cleared(*sigma);
        Ok(MatrixRows::new(p.log_keys, pairs).and_then(|pairs| KeyTable::commit(p, keys, &salt, pairs)))
    }
    /// The table of these keys and matrices. It refuses parameters that are not valid, a count of keys that
    /// does not fit, and a key present twice.
    fn commit(
        p: &KeyTableParams,
        keys: Vec<KeyRows>,
        salt: &Salt,
        pairs: MatrixRows,
    ) -> Result<KeyTable, &'static str> {
        if !(p.valid() && !p.keyless && !keys.is_empty() && keys.len() <= 1 << p.log_keys) {
            return Err("parameters or key count");
        }
        {
            let mut trs: Vec<&[u32; 256]> = keys.iter().map(|k| &k.p[NP - 1]).filter(|t| t[0] < 16).collect();
            trs.sort_unstable();
            if trs.windows(2).any(|w| w[0] == w[1]) {
                return Err("a key present twice");
            }
        }
        let n_keys = keys.len();
        let absent = KeyRows::absent();
        let mut keys = keys;
        keys.resize(1 << p.log_keys, absent);
        let mut rows = Buf::<u32>::zeroed((NP * 256) << p.log_keys);
        rows.par_chunks_mut(NP * 256).zip(&keys).for_each(|(r, k)| r.copy_from_slice(k.p.as_flattened()));
        let made = base_from_rows_ring::<PROFILE>(
            &p.words(),
            salt,
            &rows,
            [&pairs.rows[0], &pairs.rows[1]],
            n_keys,
            &Pool,
        )
        .map_err(|_| "a row value of q or more")?;
        Ok(KeyTable::with_tree(p, keys, rows, salt, pairs, made))
    }
    /// The table over the tree's base level, whose upper levels must end in com's cap.
    fn with_tree(
        p: &KeyTableParams,
        keys: Vec<KeyRows>,
        rows: Buf<u32>,
        salt: &Salt,
        pairs: MatrixRows,
        (com, base): (Vec<u64>, Vec<u64>),
    ) -> KeyTable {
        let bl = p.base();
        let mut tree = vec![base];
        for (_, a) in p.steps().iter().filter(|s| s.0 >= bl) {
            let next = tree
                .last()
                .unwrap()
                .par_chunks((1024 * DIG) << a)
                .flat_map_iter(|k| hash_level(p, salt, *a, k))
                .collect();
            tree.push(next);
        }
        let cap = tree.last().unwrap().clone();
        assert!(cap == com[1..], "the prover's tree does not end in the derived cap");
        KeyTable {
            p: p.clone(),
            keys,
            rows,
            n_keys: com[0] as usize,
            cap,
            pairs,
            salt: *salt,
            tree,
            tw: [twiddles_m::<Q>(GENS[0]), twiddles_m::<P2>(GENS[1])],
        }
    }
    /// The commitment's words: n_keys, then the cap.
    pub fn com_words(&self) -> Vec<u64> {
        [&[self.n_keys as u64][..], &self.cap].concat()
    }
    /// The ring check's queries (aggregate-inner-proof.md, section 5): for each set bit f of t, from the
    /// cap's down, 2^f pairs (coset, position), each from one squeezed word.
    pub fn queries(p: &KeyTableParams, mut chal_k: impl FnMut() -> u64) -> Vec<(usize, usize)> {
        let mut o = vec![];
        for c in (0..=p.cap_log).rev() {
            if p.queries >> c & 1 == 1 {
                for j in 0..1usize << c {
                    let w = chal_k();
                    let r = SUB_LOG - c;
                    o.push((((w >> 16) % p.cosets as u64) as usize, j << r | (w as usize & ((1 << r) - 1))));
                }
            }
        }
        o
    }
}

/// The rows of each offset's matrix, in half 0 modulo q and in half 1 modulo q', PAIR_ROWS rows of 256 values
/// an offset. In the ring form a matrix is a pair.
struct MatrixRows {
    /// The rows modulo q, then modulo q'.
    rows: [Buf<u32>; 2],
}
impl MatrixRows {
    /// The rows of these matrices for 2^log_keys offsets, absent ones zero. It refuses a list of another
    /// length and a value at or above P.
    fn new(log_keys: usize, mut pairs: Vec<u64>) -> Result<Self, &'static str> {
        let nk = 1usize << log_keys;
        if pairs.len() > PAIR_VALUES * nk
            || !pairs.len().is_multiple_of(PAIR_VALUES)
            || pairs.iter().any(|&x| x >= BIG_P)
        {
            return Err("pairs of another length, or a value at or above P");
        }
        pairs.resize(PAIR_VALUES * nk, 0);
        let rows = |m: u32| {
            let mut r = Buf::<u32>::zeroed(PAIR_VALUES << log_keys);
            r.par_chunks_mut(PAIR_VALUES)
                .zip(pairs.par_chunks(PAIR_VALUES))
                .for_each(|(r, p)| r.copy_from_slice(&super::digest::pair_rows(p, m)));
            r
        };
        Ok(Self { rows: [rows(Q), rows(P2)] })
    }
}

/// The rows of a key in half 1, which are zero.
static ZERO_ROW: [u32; 256] = [0; 256];

impl KeyTable {
    /// Row c at an offset below 2^nu in half pi (aggregate-inner-proof.md, section 3): below NP, the key's
    /// rows in half 0 and zero rows in half 1, then the rows of its matrix modulo the half's prime. An absent
    /// offset holds the absent key and a zero matrix. The pair table's rows below NP are zero in both halves.
    pub fn row(&self, key: usize, pi: usize, c: usize) -> &[u32; 256] {
        assert!(key < 1 << self.p.log_keys && pi < 2 && c < ALL_ROWS);
        if c < NP {
            return if pi == 0 {
                self.rows[(key * NP + c) * 256..][..256].try_into().unwrap()
            } else {
                &ZERO_ROW
            };
        }
        self.pairs.rows[pi][(key * PAIR_ROWS + c - NP) * 256..][..256].try_into().unwrap()
    }
}

impl super::ring_check::KeySource for KeyTable {
    fn params(&self) -> &KeyTableParams {
        &self.p
    }
    fn row(&self, key: usize, half: usize, c: usize) -> &[u32; 256] {
        KeyTable::row(self, key, half, c)
    }
    fn key_at(&self, key: usize) -> &super::ring_check::KeyRows {
        &self.keys[key]
    }
    fn open(&self, qs: &[(usize, usize)]) -> Vec<Vec<u64>> {
        KeyTable::open(self, qs)
    }
}
