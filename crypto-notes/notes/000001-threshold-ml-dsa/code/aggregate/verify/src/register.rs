//! The commitment to a shard's key table (aggregate-inner-proof.md, section 3), computed coset by coset on
//! several threads. It reads public keys alone, and no result depends on the processor, the path taken or the
//! threads used.
#![deny(clippy::float_arithmetic)]

pub(crate) mod draws;
pub mod fast;
pub(crate) mod fq;
pub(crate) mod lanes;
#[cfg(all(target_arch = "aarch64", target_feature = "neon", feature = "vector", target_endian = "little"))]
#[allow(unsafe_code)]
pub(crate) mod lanes_arm;
#[cfg(all(target_arch = "x86_64", feature = "vector"))]
#[allow(unsafe_code)]
pub(crate) mod lanes_x86;
pub(crate) mod matrix;
pub(crate) mod mldsa;
pub(crate) mod rows;
pub mod signature;
pub(crate) mod v32;
use crate::Check;
use crate::Error;
use crate::check;
pub use crate::register::fast::Runner;
pub use crate::register::fast::Serial;
pub use crate::register::mldsa::PK_BYTES;
pub use crate::register::mldsa::tr_many;
use alloc::collections::BTreeMap;
use alloc::vec::Vec;

/// The second word of a shard's descriptor.
pub const MODE: u64 = 3;
/// Rows of a key: 30 of A, 6 of t1 and one of tr, each of 256 coefficients.
pub const NP: usize = 37;
/// Each row gives four columns of 2^HB coefficients for each slot.
pub(crate) const HB: usize = 6;
pub(crate) const LO: usize = 1 << HB;
pub(crate) const KCOLS: usize = 4 * NP;

/// The groups (o, count) of power columns: x^(j 2^o) for j from 1 to count.
pub(crate) const fn pow_groups(n: usize) -> [(usize, usize); 4] {
    let c = (1 << (n / 2)) - 1;
    [(0, 7), (3, 7), (HB, c), (HB + n / 2, c)]
}
/// The key columns and the power columns of a table of 2^n slots.
pub(crate) const fn cols(n: usize) -> usize {
    KCOLS + 14 + 2 * ((1 << (n / 2)) - 1)
}

fn check_par(par: &[u64; 7]) -> Result<(), Error> {
    let [n, nc, _, _, cap_log, arity_log, level] = *par;
    // Each bound comes before the arithmetic that needs it.
    let ok = matches!(n, 6 | 8 | 10 | 12)
        && nc.is_power_of_two()
        && nc <= 512
        && nc << 13 > 64 << n
        && cap_log <= 7
        && (1..=4).contains(&arity_log)
        && level < 1 << 16;
    if ok { Ok(()) } else { Err(Error::Encoding) }
}
/// The nine words with which a shard's descriptor begins.
pub fn prefix(par: &[u64; 7]) -> [u64; 9] {
    let [n, nc, t, g, cap_log, arity_log, level] = *par;
    [n, MODE, n, nc, t, g, cap_log, arity_log, level]
}

/// The first repeated key: the least j whose tr equals an earlier one, with the least such i.
pub fn duplicate(trs: &[[u8; 64]]) -> Option<(usize, usize)> {
    first_repeat(trs)
}
/// The same rule on any value that each key has.
pub(crate) fn first_repeat<T: Ord + Copy>(values: &[T]) -> Option<(usize, usize)> {
    let mut seen = BTreeMap::new();
    for j in 0..values.len() {
        if let Some(i) = seen.insert(values[j], j) {
            return Some((i, j));
        }
    }
    None
}

/// The commitment under the ring digest. The inner error names the least key whose pair is short.
pub(crate) fn shard_com_ring<const D: usize>(
    par: &[u64; 7],
    salt: &crate::inner_hash::Salt,
    keys: &[&[u8; PK_BYTES]],
    runner: &dyn Runner,
) -> Result<Result<Vec<u64>, usize>, Error> {
    shard_com::<D, { lanes::PAIR_ROWS }, 1>(
        par,
        salt,
        keys,
        runner,
        crate::register::draws::pairs,
        crate::register::draws::pair_rows,
    )
}
/// The commitment under the module digest. The inner error names the least key whose matrix is short.
pub(crate) fn shard_com_module<const D: usize>(
    par: &[u64; 7],
    salt: &crate::inner_hash::Salt,
    keys: &[&[u8; PK_BYTES]],
    runner: &dyn Runner,
) -> Result<Result<Vec<u64>, usize>, Error> {
    shard_com::<D, { crate::register::matrix::ENTRIES }, 3>(
        par,
        salt,
        keys,
        runner,
        crate::register::matrix::matrices,
        crate::register::matrix::matrix_rows,
    )
}
/// The values of the keys at some addresses, or the least that is short.
type Draw = fn(&[u64], &dyn Runner) -> Result<Vec<u64>, usize>;
/// The commitment to a table with PR rows of the digest for each key and CODE in its domains. draw gives each
/// key's values, and rows_of its rows modulo one prime.
fn shard_com<const D: usize, const PR: usize, const CODE: u64>(
    par: &[u64; 7],
    salt: &crate::inner_hash::Salt,
    keys: &[&[u8; PK_BYTES]],
    runner: &dyn Runner,
    draw: Draw,
    rows_of: fn(&[u64], u32) -> Vec<u32>,
) -> Result<Result<Vec<u64>, usize>, Error> {
    check_par(par)?;
    let n = par[0] as usize;
    if keys.is_empty() || keys.len() > 1 << n {
        return Err(Error::Encoding);
    }
    let trs = tr_many(keys);
    check(duplicate(&trs).is_none(), Check::RepeatedKey)?;
    let addresses: Vec<u64> = trs.iter().map(crate::register::draws::address).collect();
    let values = match draw(&addresses, runner) {
        Ok(p) => p,
        Err(i) => return Ok(Err(i)),
    };
    let per = PR * mldsa::N;
    let mut msg = lanes::Columns::<PR, CODE>::new(lanes::Msg::zero(n));
    rows::each_index(n, keys, &trs, |i, row| msg.keys.put(i, row));
    let zero = alloc::vec![0u64; per];
    for (pi, m) in msg.pairs.iter_mut().enumerate() {
        let prime = [fq::Q, fq::P2][pi];
        for i in 0..1 << n {
            let index = values.get(per * i..per * (i + 1));
            m.put(i, &rows_of(index.unwrap_or(&zero), prime))
        }
    }
    Ok(Ok(fast::commit::<D, _>(par, salt, &msg, keys.len(), runner)?.0))
}

#[cfg(test)]
pub(crate) mod tests;
