//! Shared bits and trits modulo q from opened squares and cubes. All values here but points are public.
pub mod wide;

use crate::Abort;
use crate::fq;
use mldsa::Q;
use mldsa::ring;
use zeroize::Zeroizing;

/// The spares that a program draws after its digits.
pub const SPARES: usize = 8;

/// For count digits and some spares after them: the place whose residue serves each digit. A digit whose opened value
/// is zero takes the next spare with a nonzero value. Test if the spares run out, and Malformed on a value out of range.
fn picks<T: Copy + Into<u64>>(opened: &[T], count: usize, modulus: u64) -> Result<Vec<usize>, Abort> {
    let (mut out, mut next, mut short, mut over) = (Vec::with_capacity(count), count, false, false);
    for i in 0..opened.len() {
        over |= opened[i].into() >= modulus;
    }
    if over {
        return Err(Abort::Malformed);
    }
    for i in 0..count {
        if opened[i].into() != 0 {
            out.push(i);
        } else {
            while next < opened.len() && opened[next].into() == 0 {
                next += 1;
            }
            short |= next >= opened.len();
            out.push(next);
            next += 1;
        }
    }
    if short { Err(Abort::Test) } else { Ok(out) }
}

/// 10^1023, which generates the 2^13 residues whose order is a power of two.
const TWOS: u32 = 1938117;

/// Logarithms in the group of TWOS, by a table with open addressing.
struct Logs {
    /// The powers of TWOS.
    powers: Vec<u32>,
    /// One more than the logarithm of the value that hashes here, or zero.
    slots: Vec<u16>,
}

impl Logs {
    fn slot(x: u32) -> usize {
        (x.wrapping_mul(0x9e37_79b1) >> 17) as usize
    }

    fn new() -> Logs {
        let (mut powers, mut slots, mut x) = (Vec::with_capacity(8192), vec![0u16; 1 << 15], 1);
        for e in 0..8192usize {
            let mut at = Logs::slot(x);
            while slots[at] != 0 {
                at = (at + 1) % (1 << 15);
            }
            slots[at] = (e + 1) as u16;
            powers.push(x);
            x = ring::mul(x, TWOS);
        }
        Logs { powers, slots }
    }

    /// The logarithm of a member of the group.
    fn of(&self, x: u32) -> usize {
        let mut at = Logs::slot(x);
        while self.powers[self.slots[at] as usize - 1] != x {
            at = (at + 1) % (1 << 15);
        }
        self.slots[at] as usize - 1
    }
}

/// x^e for each value, side by side.
fn powers(x: &[u32], e: u32) -> Vec<u32> {
    let mut out = x.to_vec();
    for i in 1..32 - e.leading_zeros() {
        let bit = (e >> (31 - e.leading_zeros() - i)) & 1;
        for j in 0..x.len() {
            out[j] = ring::mul(out[j], out[j]);
        }
        if bit == 1 {
            for j in 0..x.len() {
                out[j] = ring::mul(out[j], x[j]);
            }
        }
    }
    out
}

/// 1 / r for the root r in [1, (q - 1) / 2] of each value, and 0 for 0. With w = x^511, the value x w^2 = TWOS^e has an
/// even e exactly if x is a square, and then w TWOS^(-e / 2) inverts a root.
fn inverse_roots(squares: &[u32]) -> Result<Vec<u32>, Abort> {
    let (logs, mut out, mut odd) = (Logs::new(), powers(squares, 511), 0);
    for i in 0..squares.len() {
        if squares[i] != 0 {
            let e = logs.of(ring::mul(squares[i], ring::mul(out[i], out[i])));
            odd |= e % 2;
            let inverse = ring::mul(out[i], logs.powers[(8192 - e / 2) % 8192]);
            out[i] = if ring::mul(squares[i], inverse) > Q / 2 { Q - inverse } else { inverse };
        }
    }
    if odd == 1 { Err(Abort::Test) } else { Ok(out) }
}

/// The points of count bits (a / r + 1) / 2, for the root r of the opened square in [1, (q - 1) / 2]. Test if an opened
/// value, a spare's too, is no square, or the spares run out. It panics unless both lists have one length, count or more.
pub fn bits(points: &[u32], squares: &[u32], count: usize) -> Result<Zeroizing<Vec<u32>>, Abort> {
    ct::wiped!(1 << 12, {
        assert!(points.len() == squares.len() && count <= points.len());
        let (pick, inverse) = (picks(squares, count, Q as u64)?, inverse_roots(squares)?);
        let mut out = Zeroizing::new(Vec::with_capacity(count));
        for i in 0..count {
            let sign = ring::mul(points[pick[i]], inverse[pick[i]]);
            out.push(ring::mul(ring::add(sign, 1), Q.div_ceil(2)));
        }
        Ok(out)
    })
}

/// The points of count values in {-1, 0, 1}: (a / s - a^2 / s^2) / 1898495 for s = (a^3)^1862315, from points of a and
/// of a^2. Test if an opened value, a spare's too, is no cube, or the spares run out. It panics on lengths as bits does.
pub fn trits(
    points: &[u32],
    kept: &[u32],
    cubes: &[u32],
    count: usize,
) -> Result<Zeroizing<Vec<u32>>, Abort> {
    ct::wiped!(1 << 12, { thirds(points, kept, cubes, count) })
}

fn thirds(points: &[u32], kept: &[u32], cubes: &[u32], count: usize) -> Result<Zeroizing<Vec<u32>>, Abort> {
    assert!(points.len() == cubes.len() && kept.len() == cubes.len() && count <= points.len());
    let (pick, inverse) = (picks(cubes, count, Q as u64)?, powers(cubes, Q - 1 - 1862315));
    let mut wrong = false;
    for i in 0..cubes.len() {
        let cube = ring::mul(inverse[i], ring::mul(inverse[i], inverse[i]));
        wrong |= cubes[i] != 0 && ring::mul(cube, cubes[i]) != 1;
    }
    if wrong {
        return Err(Abort::Test);
    }
    let (mut out, scale) = (Zeroizing::new(Vec::with_capacity(count)), fq::inverse(1898495));
    for i in 0..count {
        let t = inverse[pick[i]];
        let gap = ring::sub(points[pick[i]], ring::mul(kept[pick[i]], t));
        out.push(ring::mul(gap, ring::mul(t, scale)));
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn residues(label: &str, n: usize) -> Vec<u32> {
        let mut out = vec![0; n];
        crate::hash::residues(&mut crate::hash::oracle(label, &[]), &mut out);
        out
    }

    #[test]
    fn the_constant_generates_the_group() {
        assert_eq!((fq::power(10, 1023), fq::power(TWOS, 4096)), (TWOS, Q - 1));
    }

    #[test]
    fn bits_are_signs_and_zeros_take_spares() {
        let mut a = residues("test/bits", 3008);
        (a[5], a[77], a[3000], a[3002]) = (0, 0, 0, 0);
        let mut squares: Vec<u32> = a.iter().map(|&x| ring::mul(x, x)).collect();
        let got = bits(&a, &squares, 3000).unwrap();
        let from = |i| {
            if i == 5 {
                3001
            } else if i == 77 {
                3003
            } else {
                i
            }
        };
        assert!((0..3000).all(|i| got[i] == (a[from(i)] <= Q / 2) as u32));
        assert!(bits(&a[..3004], &squares[..3004], 3000).is_ok());
        assert_eq!(bits(&a[..3003], &squares[..3003], 3000), Err(Abort::Test));
        assert_eq!(bits(&[1, 1], &[Q, 1], 1), Err(Abort::Malformed));
        for at in [0, 3007] {
            let kept = squares[at];
            squares[at] = ring::mul(kept, 10);
            assert_eq!(bits(&a, &squares, 3000), Err(Abort::Test));
            squares[at] = kept;
        }
    }

    #[test]
    fn trits_take_each_value_on_one_root() {
        let (x, third) = (residues("test/trits", 500), fq::power(10, (Q - 1) / 3));
        let mut a: Vec<u32> =
            x.iter().flat_map(|&x| [0, 1, 2].map(|j| ring::mul(x, fq::power(third, j)))).collect();
        a.extend([0, 7]);
        let kept: Vec<u32> = a.iter().map(|&x| ring::mul(x, x)).collect();
        let mut cubes: Vec<u32> = a.iter().zip(&kept).map(|(&x, &y)| ring::mul(x, y)).collect();
        let got = trits(&a, &kept, &cubes, 1500).unwrap();
        for three in got.chunks(3) {
            let mut sorted = three.to_vec();
            sorted.sort();
            assert_eq!(sorted, [0, 1, Q - 1]);
        }
        let first = cubes[0];
        cubes[0] = 0;
        let spare = trits(&a[1501..], &kept[1501..], &cubes[1501..], 1).unwrap()[0];
        assert_eq!(trits(&a, &kept, &cubes, 1500).unwrap()[0], spare);
        assert_eq!(trits(&a[..1501], &kept[..1501], &cubes[..1501], 1500), Err(Abort::Test));
        cubes[0] = first;
        cubes[1501] = 10;
        assert_eq!(trits(&a, &kept, &cubes, 1500), Err(Abort::Test));
    }
}
