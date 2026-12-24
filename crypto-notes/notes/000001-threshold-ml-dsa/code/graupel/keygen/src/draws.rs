//! What an uploader draws in key generation: a wide mask for each secret, its part of Gamma, the masks of the
//! projections and of the claims, and the errors of the rows (specs/graupel-keygen.md, section 3 and Table 3).
//!
//! Every draw is a sum of draws of the signing specification's Gauss (deviation 13.2) with fixed integer weights, or,
//! for a row's error, a draw of a table of its own. Each line of Table 3 reads streams of its own: the line's number
//! is the step, and the number of the group, row or claim is the number.
use core::hint::black_box;
use graupel::sampler::{WEIGHTS, gauss};
use moulin_mpc::coins::Coins;
use moulin_mpc::error::Abort;
use moulin_mpc::hash::Stream;
use zeroize::Zeroizing;

/// The places of the secrets Xi, by coefficient, in the order of Table 2: the main key sk, its square, the opening key
/// ok, the 960 values of each lock secret g_j, each product g_j ok, s = (s1, s2), and a_0 to a_127 of the key test.
pub mod places {
    #![allow(missing_docs)]
    use core::ops::Range;

    pub const MAIN: usize = 61_440;
    pub const OPENING: usize = 15_360;
    pub const LOCK_KEYS: usize = 5;
    pub const LOCK_KEY: usize = 960;
    pub const SIGNING: usize = 2_816;
    pub const GAMMA: usize = 128;

    pub const SK: Range<usize> = 0..MAIN;
    pub const SK2: Range<usize> = MAIN..2 * MAIN;
    pub const OK: Range<usize> = 2 * MAIN..2 * MAIN + OPENING;
    pub const G: Range<usize> = OK.end..OK.end + LOCK_KEYS * LOCK_KEY;
    pub const G_OK: Range<usize> = G.end..G.end + LOCK_KEYS * OPENING;
    pub const S: Range<usize> = G_OK.end..G_OK.end + SIGNING;
    pub const A: Range<usize> = S.end..S.end + GAMMA;
    /// The count of secrets.
    pub const SECRETS: usize = A.end;

    /// The groups that the projections test: 51 long groups, then 3 seed groups, then the tie.
    pub const LONG_GROUPS: usize = 51;
    pub const SEED_GROUPS: usize = 3;
    pub const GROUPS: usize = LONG_GROUPS + SEED_GROUPS;
    /// The rows of the projection matrix, and so the values of each projection.
    pub const PROJECTION: usize = 512;
    /// The digits of all claims: 3,194 on rows, 90 on t and 1,080 on shares.
    pub const DIGITS: usize = 4_364;

    /// The bare masks of the long row, after the masks that carry Xi and the two bits, in order: the projection masks
    /// m (each group's 512, then the tie's low and high limbs), m2, m3, the claims' values n, and Gamma.
    pub const BARE_M: Range<usize> = 0..(GROUPS + 2) * PROJECTION;
    pub const BARE_M2: Range<usize> = BARE_M.end..BARE_M.end + PROJECTION;
    pub const BARE_M3: Range<usize> = BARE_M2.end..BARE_M2.end + PROJECTION;
    pub const BARE_N: Range<usize> = BARE_M3.end..BARE_M3.end + DIGITS;
    pub const BARE_GAMMA: Range<usize> = BARE_N.end..BARE_N.end + GAMMA;
    pub const BARE: usize = BARE_GAMMA.end;
}

/// Where an uploader's draws come from: a stream for each step and number.
pub trait Streams {
    /// The stream of one line of Table 3 and one number.
    fn stream(&self, step: &[u8], number: u16) -> Result<Stream, Abort>;
}

/// The masks of round 23 come from the early key of a party's coins.
impl Streams for Coins {
    fn stream(&self, step: &[u8], number: u16) -> Result<Stream, Abort> {
        self.early(step, number)
    }
}

/// The step of line l of Table 3.
fn line(l: u8) -> [u8; 2] {
    [b'u', l]
}

/// One draw of Gauss from 16 bytes of the stream.
fn gauss_from(stream: &mut Stream) -> i128 {
    let mut bytes = [0; 16];
    stream.fill(&mut bytes);
    gauss(bytes) as i128
}

/// Chain(i; c, ...): the sum of draws of Gauss with the first i weights of the signing specification's chain and
/// then the weights named, drawn in that order. No sum leaves i128: each weight is below 2^90 and each draw below
/// 2^8, and there are at most 26 of them.
pub fn chain(stream: &mut Stream, first: usize, named: &[i128]) -> i128 {
    let mut sum = 0i128;
    for k in 0..first {
        sum = sum.wrapping_add(WEIGHTS[k].wrapping_mul(gauss_from(stream)));
    }
    for k in 0..named.len() {
        sum = sum.wrapping_add(named[k].wrapping_mul(gauss_from(stream)));
    }
    sum
}

/// The table of a row's error: the discrete Gaussian of variance 25.92 cut at 60, built as Gauss's table is. Entry k
/// is 2^127 times the chance that a draw has size above k (code/calc/graupel/row_error_table.py).
#[rustfmt::skip]
pub const ERROR_TABLE: [u128; 60] = [
    0x75f84f7e13e28a8466513d7e4328647b, 0x624b0b574f13ab905dac193665c09104, 0x4fb903177a60adb7fb547570e0481375,
    0x3edc1730c797e2073fa544659f05d8b7, 0x302071aa447b17e5e1c09e9a92b00212, 0x23bde8889d341c3613925b59b23a666d,
    0x19b98c33a97b421ce2279a50261f9c1f, 0x11edf6432b9145c44d6975a00b38016b, 0x0c17c50dd5df140cbb362152db78bf8d,
    0x07e355f937377b54e77f4de286b1e46c, 0x04f9355199b9f651fd11cc2197206aaa, 0x03079ac55d96cb7c5305e656b5bd1008,
    0x01c84df7ad0b266070a5281da04124df, 0x01032bf2c737bd0f0a28b0452aa02482, 0x008e11daebcb95b13c1bedf9feb1b015,
    0x004b240d4d10e95fd61e64eb7b904dad, 0x002655f01d544444ef83afa5bcb135be, 0x0012dcadbfa357d7ee8e247fb2431b0a,
    0x0008f2cb2b8923f6e35bea01f4abc969, 0x000417b54e8ab82f0b3928be1b327dc3, 0x0001cddfb9fbf2ebd3c38821caba5f64,
    0x0000c43be47caf0e2bf3adbe2108a1fe, 0x000050574e760e29de935cdb5d51928b, 0x00001fb169fdde88a91507ae63e29cd3,
    0x00000c0b870c5379245b4cfacd9a35c8, 0x00000468ef8ca854539a1da642fbf0a8, 0x0000018e22a695c8bf5156e60ec6890f,
    0x000000873ceb25cd52cd3e9e6bd7b2ad, 0x0000002c3e242a05a62da912c34c2ad1, 0x0000000df0648dde7703da0f841185a2,
    0x000000043aa446701d4c6123a93afa18, 0x000000013c4bece8ea8634fc57400746, 0x0000000058fa3b3bb6bdc1d62ee528a2,
    0x000000001819a8afdd0ac1a38bd067a7, 0x000000000648f023082cd733fa59a555, 0x000000000193f57fbc78f66654175f45,
    0x000000000061a47d452abda3c087d085, 0x000000000016b89bcd841764a81a9fe8, 0x00000000000516f980580999e2fe7552,
    0x00000000000118f915970a2390e4e53a, 0x0000000000003a52d2813d23dc9a29cd, 0x0000000000000ba756671a721f9174b4,
    0x000000000000023dc947dd55f340c36d, 0x000000000000006a3901d3c06baf8b91, 0x0000000000000012ed74c584b93cadcf,
    0x00000000000000033f064c5b6ab303d6, 0x0000000000000000892dc3ae4c4ad817, 0x000000000000000015cb620d5a90448e,
    0x000000000000000003552612dd4e67f9, 0x0000000000000000007d8e390a8ce79b, 0x00000000000000000011c8897b10275b,
    0x000000000000000000026c9235bb900a, 0x00000000000000000000516949db1398, 0x000000000000000000000a4747fb5ea1,
    0x00000000000000000000013fb5636193, 0x000000000000000000000025621d568e, 0x00000000000000000000000434cee6f1,
    0x000000000000000000000000748120c4, 0x0000000000000000000000000c0931c4, 0x0000000000000000000000000119e963,
];

/// One draw of a row's error, from 16 bytes: the size counts the entries above half the bytes' value, and the low bit
/// gives the sign. The scan reads the whole table, and a size is at most 60, so nothing wraps.
pub fn row_error(stream: &mut Stream) -> i64 {
    let mut bytes = [0; 16];
    stream.fill(&mut bytes);
    let x = u128::from_le_bytes(bytes);
    let (half, sign) = (x >> 1, black_box(0i64.wrapping_sub((x & 1) as i64)));
    let mut size = 0i64;
    for k in 0..ERROR_TABLE.len() {
        size = size.wrapping_add((half.wrapping_sub(ERROR_TABLE[k]) >> 127) as i64);
    }
    (size ^ sign).wrapping_sub(sign)
}

/// The weights of Table 3's draws, after the first weights of the chain.
pub mod weights {
    #![allow(missing_docs)]
    pub const MASK: (usize, [i128; 1]) = (12, [5_018_819_977]);
    pub const GAMMA_NOISE: (usize, [i128; 1]) = (19, [650 << 43]);
    pub const PROJECTION_LONG: (usize, [i128; 2]) = (3, [60, 6]);
    pub const PROJECTION_SEED: (usize, [i128; 1]) = (5, [4_218]);
    pub const TIE_LOW: (usize, [i128; 1]) = (6, [6_962]);
    pub const TIE_HIGH: (usize, [i128; 1]) = (5, [6_747]);
    pub const M2: (usize, [i128; 1]) = (9, [5_764_803]);
    pub const M3: (usize, [i128; 1]) = (10, [49_407_927]);
    pub const SEED_ERROR: (usize, [i128; 2]) = (2, [22, 8]);
}

/// Appends count draws of one line and number, if no earlier stream failed.
fn add_draws<S: Streams>(
    so_far: Result<(), Abort>,
    out: &mut Vec<i128>,
    streams: &S,
    l: u8,
    number: usize,
    count: usize,
    first: usize,
    named: &[i128],
) -> Result<(), Abort> {
    so_far?;
    let mut stream = streams.stream(&line(l), number as u16)?;
    for _ in 0..count {
        out.push(chain(&mut stream, first, named));
    }
    Ok(())
}

/// count draws of one line and number.
fn draws<S: Streams>(
    streams: &S,
    l: u8,
    number: usize,
    count: usize,
    first: usize,
    named: &[i128],
) -> Result<Zeroizing<Vec<i128>>, Abort> {
    let mut out = Zeroizing::new(Vec::with_capacity(count));
    add_draws(Ok(()), &mut out, streams, l, number, count, first, named)?;
    Ok(out)
}

/// What an uploader draws before the final check, for round 23.
pub struct Masks {
    /// a^(j): a wide mask for each secret, of deviation 2^36.
    pub secrets: Zeroizing<Vec<i128>>,
    /// The noise nu of gamma^(j), one for each value of Gamma, of deviation 4.25 times 2^54.
    pub gamma_noise: Zeroizing<Vec<i128>>,
    /// The projection masks m^(j): 512 for each group, then the tie's low and high limbs.
    pub projections: Zeroizing<Vec<i128>>,
    /// m2^(j), which masks the projections of m.
    pub m2: Zeroizing<Vec<i128>>,
    /// m3^(j), which masks the projections of u.
    pub m3: Zeroizing<Vec<i128>>,
    /// The values n^(j), one for each digit of a claim, before round 23's adjustment.
    pub digits: Zeroizing<Vec<i128>>,
}

/// Appends the projection masks of a range of groups, on line 3 of Table 3.
fn add_groups<S: Streams>(
    mut done: Result<(), Abort>,
    out: &mut Vec<i128>,
    streams: &S,
    groups: [usize; 2],
    first: usize,
    named: &[i128],
) -> Result<(), Abort> {
    for group in groups[0]..groups[1] {
        done = add_draws(done, out, streams, 3, group, places::PROJECTION, first, named);
    }
    done
}

/// The projection masks, lines 3 and 4 of Table 3.
fn projection_masks<S: Streams>(streams: &S) -> Result<Zeroizing<Vec<i128>>, Abort> {
    use places::*;
    let (long, seed) = (weights::PROJECTION_LONG, weights::PROJECTION_SEED);
    let mut out = Zeroizing::new(Vec::with_capacity(BARE_M.end));
    let mut done = add_groups(Ok(()), &mut out, streams, [0, LONG_GROUPS], long.0, &long.1);
    done = add_groups(done, &mut out, streams, [LONG_GROUPS, GROUPS], seed.0, &seed.1);
    let (low, high) = (weights::TIE_LOW, weights::TIE_HIGH);
    done = add_draws(done, &mut out, streams, 4, 0, PROJECTION, low.0, &low.1);
    add_draws(done, &mut out, streams, 4, 1, PROJECTION, high.0, &high.1)?;
    Ok(out)
}

/// An uploader's masks, lines 1 to 6 of Table 3, with claim c's digits drawn on number c. digits_of gives
/// the count of digits of each claim, which sum to 4,364.
pub fn masks<S: Streams>(streams: &S, digits_of: &[usize]) -> Result<Masks, Abort> {
    use places::*;
    let (mask, noise, second, third) = (weights::MASK, weights::GAMMA_NOISE, weights::M2, weights::M3);
    let secrets = draws(streams, 1, 0, SECRETS, mask.0, &mask.1)?;
    let gamma_noise = draws(streams, 2, 0, GAMMA, noise.0, &noise.1)?;
    let projections = projection_masks(streams)?;
    let m2 = draws(streams, 5, 0, PROJECTION, second.0, &second.1)?;
    let m3 = draws(streams, 5, 1, PROJECTION, third.0, &third.1)?;
    let (mut digits, mut done) = (Zeroizing::new(Vec::with_capacity(DIGITS)), Ok(()));
    for c in 0..digits_of.len() {
        done = add_draws(done, &mut digits, streams, 6, c, digits_of[c], mask.0, &mask.1);
    }
    done?;
    Ok(Masks { secrets, gamma_noise, projections, m2, m3, digits })
}

fn seed_errors(mut stream: Stream, count: usize, first: usize, named: &[i128]) -> Zeroizing<Vec<i64>> {
    let mut out = Zeroizing::new(Vec::with_capacity(count));
    for _ in 0..count {
        out.push(chain(&mut stream, first, named) as i64);
    }
    out
}

fn table_errors(mut stream: Stream, count: usize) -> Zeroizing<Vec<i64>> {
    let mut out = Zeroizing::new(Vec::with_capacity(count));
    for _ in 0..count {
        out.push(row_error(&mut stream));
    }
    out
}

/// The error of row r of the table in the order of its file, with count values: line 7 of Table 3, or line 8 for a
/// seed row. Round 24 draws these under a key of their own, which the caller's streams hold.
pub fn row_errors<S: Streams>(
    streams: &S,
    r: usize,
    count: usize,
    seed_row: bool,
) -> Result<Zeroizing<Vec<i64>>, Abort> {
    if seed_row {
        let seed = weights::SEED_ERROR;
        Ok(seed_errors(streams.stream(&line(8), r as u16)?, count, seed.0, &seed.1))
    } else {
        Ok(table_errors(streams.stream(&line(7), r as u16)?, count))
    }
}

#[cfg(test)]
mod tests;
