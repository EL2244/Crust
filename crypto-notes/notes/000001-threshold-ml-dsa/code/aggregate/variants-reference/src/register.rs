//! Register with the ring digest (scheme 5; inner 3; variants 1 and 2), and the set-up of any 2.
use crate::header::{Version, identifier, weights_pass};
use crate::inner_hash::{Seven, cleared, hash};
use crate::{Checked, Refusal, ensure};
use shared::derive::{Eight, Factor, evaluate};
use shared::hash::{Call, NO_KEY, counted};
use shared::mldsa::{KEY_BYTES, Poly, ZETAS, h, matrix_entry, t1};
use shared::prime::{Q, mul_mod, pow_mod};
use shared::{bytes_of, words_of};
use std::collections::BTreeMap;

/// q', the modulus of half 1.
const Q1: u64 = 8_257_537;

/// H_salt on tr of each key, under a version byte.
pub fn hashed_salt(version: u8, trs: &[[u8; 64]]) -> Seven {
    let head = 8 * trs.len() as u64 + (u64::from(version) << 48);
    let words = Call::new("aggregate/salt", &NO_KEY).words(&[head]).bytes(trs.as_flattened()).end();
    core::array::from_fn(|i| words[i])
}

/// The first 51,600 bytes of a stream on a body of whole words.
fn stream(label: &str, body: &[u64]) -> Vec<u8> {
    let first = Call::new(label, &NO_KEY);
    let block = |j: u64| bytes_of(&first.clone().words(&[j | (body.len() as u64) << 32]).words(body).end());
    (0..).flat_map(block).take(51_600).collect()
}

/// The stream of a key's pair (a, b), from tr.
pub fn key_stream(tr: &[u8; 64]) -> Vec<u8> {
    stream("aggregate/ring-pair", &words_of(&tr[..8]))
}

/// The kept draws of a stream.
pub fn draws(stream: &[u8]) -> Vec<u64> {
    let integer = |six: &[u8; 6]| words_of(&[&six[..], &[0; 2]].concat())[0] % (1 << 46);
    stream.as_chunks().0.iter().map(integer).filter(|&x| x < Q * Q1).collect()
}

/// The inverse of NTT (FIPS 204, Algorithm 42).
fn inverse_ntt(mut w: Poly) -> Poly {
    let (mut m, mut len) = (256, 1);
    while len < 256 {
        for start in (0..256).step_by(2 * len) {
            m -= 1;
            for j in start..start + len {
                (w[j], w[j + len]) = ((w[j] + w[j + len]) % Q, (w[j + len] + Q - w[j]) * ZETAS[m] % Q);
            }
        }
        len *= 2;
    }
    w.map(|x| x * 8_347_681 % Q)
}

/// Rows 0 to 35 of a key, unless ExpandA reads more than 1,024 draws for an entry.
fn key_rows(key: &[u8]) -> Option<Vec<Poly>> {
    let entry = |i: u8| Some(inverse_ntt(matrix_entry(&key[..32], i / 5, i % 5, 1024)?));
    let mut rows: Vec<Poly> = (0..30).map(entry).collect::<Option<_>>()?;
    rows.extend((0..6).map(|k| t1(key, k).map(|x| (Q - (x << 13) % Q) % Q)));
    Some(rows)
}

/// The columns of a table of 2^nu offsets, in groups of eight: the pairs in each half, and rows 0 to 36 in half 0.
struct Columns {
    nu: usize,
    pairs: [Vec<Vec<Eight>>; 2],
    keys: Vec<Vec<Eight>>,
}

/// Writes row c of offset i into the columns (c, h).
fn put(groups: &mut [Vec<Eight>], c: usize, i: usize, row: impl Fn(usize) -> u64) {
    (0..256).for_each(|u| groups[(4 * c + u / 64) / 8][64 * i + u % 64][(4 * c + u / 64) % 8] = row(u));
}

impl Columns {
    fn new(nu: usize, key_groups: usize) -> Columns {
        let zeros = |groups| vec![vec![[0; 8]; 64 << nu]; groups];
        Columns { nu, pairs: [zeros(16), zeros(16)], keys: zeros(key_groups) }
    }
    /// The parts a_t and b_t at an offset.
    fn put_pair(&mut self, i: usize, kept: &[u64]) {
        for (half, modulus) in self.pairs.iter_mut().zip([Q, Q1]) {
            (0..32).for_each(|c| put(half, c, i, |u| kept[4096 * (c / 16) + 16 * u + c % 16] % modulus));
        }
    }
    /// The values of one half at the positions (k, y), for y < 8,192. After the power columns stand last values.
    fn half<const M: u64>(&self, generator: u64, k: u64, half: usize, last: usize) -> Vec<Vec<u64>> {
        let (c, order) = (pow_mod(generator, k, M), pow_mod(generator, (M - 1) / 8192, M));
        let (roots, mut rows) = (Factor::<M>::powers(order, 4096), vec![Vec::new(); 8192]);
        let add = |rows: &mut [Vec<u64>], groups: &[Vec<Eight>]| {
            for group in groups {
                rows.iter_mut().zip(evaluate(group, c, &roots)).for_each(|(row, eight)| row.extend(eight));
            }
        };
        add(&mut rows, &self.pairs[half]);
        let long = (1 << (self.nu / 2)) - 1;
        for (y, row) in rows.iter_mut().enumerate() {
            let x = mul_mod(c, pow_mod(order, (y as u64).reverse_bits() >> 51, M), M);
            for (o, count) in [(0, 7), (3, 7), (6, long), (6 + self.nu / 2, long)] {
                let base = pow_mod(x, 1 << o, M);
                row.extend(core::iter::successors(Some(base), |p| Some(p * base % M)).take(count));
            }
        }
        let length = rows[0].len() + last;
        add(&mut rows, if half == 0 { &self.keys } else { &[] });
        rows.iter_mut().for_each(|row| row.resize(length, 0));
        rows
    }
    /// The descriptor of the table: Hash((nu, 3, par) || com, 0x1d, 0). Half 0 ends in last values.
    fn descriptor(&self, salt: &Seven, dom: u64, last: usize, first_word: usize) -> Seven {
        let [t, gk, cap] = [[20, 19, 4], [25, 19, 4], [34, 17, 5], [50, 19, 5]][(self.nu - 6) / 2];
        let (dom, rr) = (dom + ((self.nu as u64) << 8), 13 - cap);
        let up = |level: Vec<Seven>, arity| {
            level.chunks(arity).map(|c| hash(salt, c.as_flattened(), dom + 1, 1)).collect()
        };
        // The rows of one k climb four steps in runs of 256, which are consecutive in the order of the tree.
        let part = |k: usize| -> Vec<Seven> {
            let halves =
                self.half::<Q>(10, k as u64, 0, last).into_iter().zip(self.half::<Q1>(5, k as u64, 1, 0));
            let packed =
                |values: Vec<u64>| values.chunks(2).map(|two| two[0] | two[1] << 32).collect::<Vec<_>>();
            let rows = halves.map(|(a, b)| hash(salt, &packed([a, b].concat()), dom, 1)).collect();
            (0..4).fold(rows, |level, _| up(level, 4))
        };
        let threads = std::thread::available_parallelism().map_or(1, usize::from);
        let (mut parts, part) = (vec![Vec::new(); 512], &part);
        std::thread::scope(|scope| {
            for (j, some) in parts.chunks_mut(512usize.div_ceil(threads)).enumerate() {
                let from = j * 512usize.div_ceil(threads);
                scope.spawn(move || some.iter_mut().enumerate().for_each(|(i, p)| *p = part(from + i)));
            }
        });
        // Above them the index is ((y >> rr) << (9 + rr) | k << rr | y mod 2^rr) >> 8.
        let low = rr - 8;
        let at = |index: usize| parts[index >> low & 511][(index >> (9 + low) << low) + index % (1 << low)];
        let mut level: Vec<Seven> = (0..1 << 14).map(at).collect();
        while level.len() > 1 << cap {
            let arity = if level.len() >= 4 << cap { 4 } else { 2 };
            level = up(level, arity);
        }
        let head = [self.nu, 3, self.nu, 512, t, gk, cap, 2, 1, first_word].map(|x| x as u64);
        hash(salt, &[&head, level.as_flattened()].concat(), 0x1d, 0)
    }
}

/// The first index that repeats an earlier value, with the least such earlier one.
fn repeat<T: Ord>(values: impl Iterator<Item = T>) -> Option<(usize, usize)> {
    let mut seen = BTreeMap::new();
    values.enumerate().map(|(j, v)| (*seen.entry(v).or_insert(j), j)).find(|(i, j)| i < j)
}

/// Steps 1 to 5 of Register, after KeyLength for a key of another length or with no weight. It returns tr of each key.
pub fn check_list(version: Version, keys: &[&[u8]], weights: &[u64], hashed: bool) -> Checked<Vec<[u8; 64]>> {
    ensure(keys.len() == weights.len() && keys.iter().all(|k| k.len() == KEY_BYTES), Refusal::KeyLength)?;
    ensure(!keys.is_empty(), Refusal::Empty)?;
    ensure(!hashed || version != Version::Level3, Refusal::SaltKind)?;
    ensure(keys.len() <= version.most(), Refusal::TooMany)?;
    let trs: Vec<[u8; 64]> = keys.iter().map(|k| h(&[k])).collect();
    repeat(trs.iter()).map_or(Ok(()), |(i, j)| Err(Refusal::Duplicate(i, j)))?;
    ensure(weights_pass(weights), Refusal::Weights)?;
    repeat(trs.iter().map(|tr| &tr[..8])).map_or(Ok(()), |(i, j)| Err(Refusal::SameAddress(i, j)))?;
    trs.iter()
        .position(|tr| draws(&key_stream(tr)).len() < 8192)
        .map_or(Ok(()), |i| Err(Refusal::Short(i)))?;
    Ok(trs)
}

/// Register, with a drawn salt or, if none is given, the hashed one. It returns the header and id. The bound on
/// ExpandA is met in step 7, after all tests on pairs.
pub fn register(
    version: Version,
    keys: &[&[u8]],
    weights: &[u64],
    drawn: Option<Seven>,
) -> Checked<(Vec<u8>, Vec<u8>)> {
    let trs = check_list(version, keys, weights, drawn.is_none())?;
    let salt = drawn.unwrap_or_else(|| hashed_salt(version as u8, &trs));
    let ([nu, ht, shard], sg) = (version.class(keys.len()), cleared(&salt));
    let absent = key_rows(&h::<KEY_BYTES>(&[b"aggregate/absent-key"])).ok_or(Refusal::Unsupported)?;
    let mut level = vec![[0; 7]; 1 << ht];
    for (sh, some) in keys.chunks(shard).enumerate() {
        let mut columns = Columns::new(nu, 19);
        for i in 0..1 << nu {
            let (index, mut rows, mut nibbles) = (shard * sh + i, absent.clone(), [16; 128]);
            if let Some(key) = some.get(i) {
                rows = key_rows(key).ok_or(Refusal::Short(index))?;
                nibbles = core::array::from_fn(|u| u64::from(trs[index][u / 2] >> (4 * (u % 2)) & 15));
                columns.put_pair(i, &draws(&key_stream(&trs[index])));
            }
            rows.iter().enumerate().for_each(|(c, row)| put(&mut columns.keys, c, i, |u| row[u]));
            put(&mut columns.keys, 36, i, |u| nibbles.get(u).map_or(0, |&x| x));
        }
        level[sh] = columns.descriptor(&sg, 0x5800a, 148, some.len());
    }
    while level.len() > 1 {
        level = level.chunks(2).map(|two| hash(&sg, two.as_flattened(), 0x1e, 0)).collect();
    }
    let unit = weights.iter().all(|&w| w == 1);
    let first = version as u64 + (u64::from(unit) << 8) + ((keys.len() as u64) << 32);
    let header = [&[first], &level[0][..], &salt, &weights[..if unit { 0 } else { keys.len() }]].concat();
    Ok((bytes_of(&header), bytes_of(&identifier(&header))))
}

/// salt0 of unregistered keys.
pub fn constant_salt() -> Seven {
    let words = counted("aggregate/any-salt", &NO_KEY, &[]);
    core::array::from_fn(|i| words[i])
}

/// top of the class nu = 6, 8 or 10 of unregistered keys, from the pair table.
pub fn constant_top(nu: usize) -> Seven {
    let (salt, mut columns) = (constant_salt(), Columns::new(nu, 0));
    for x in 16..1 << nu {
        columns.put_pair(x, &draws(&stream("aggregate/any-pair", &[&salt[..], &[x as u64]].concat())));
    }
    columns.descriptor(&cleared(&salt), 0x9800a, 4, 1 << nu)
}
