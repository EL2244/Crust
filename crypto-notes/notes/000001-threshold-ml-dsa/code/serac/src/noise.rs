//! A signer's noise, from chains of draws on Moulin's table. The first part is drawn on the grid of 2^-17 and rounded.
use crate::profile::CORE;
use crate::profile::NONCE;
use crate::profile::Profile;
use mldsa::Q;
use mldsa::ring;
use moulin_core::gauss;
use moulin_core::gauss::WEIGHTS;
use moulin_core::gauss::widths::Gaussian;
use moulin_core::hash::Stream;
use moulin_core::hash::seeded;
use seed_engine::hash::Digest;

/// The chains of both parts.
pub struct Noise {
    chains: [Gaussian; 2],
}

/// The square of weight i.
fn square(i: usize) -> u128 {
    WEIGHTS[i] as u128 * WEIGHTS[i] as u128
}

/// The longest chain whose squares total less than least, with the least further weight that reaches it.
fn chain(least: u128) -> Gaussian {
    let (mut draws, mut sum) = (0, 0);
    while sum + square(draws) < least {
        sum += square(draws);
        draws += 1;
    }
    Gaussian::plus(draws, (least - sum - 1).isqrt() as u64 + 1)
}

fn streams(seed: &Digest, first: u64) -> [Stream; 4] {
    [
        seeded(seed, b"", first),
        seeded(seed, b"", first + 1),
        seeded(seed, b"", first + 2),
        seeded(seed, b"", first + 3),
    ]
}

impl Noise {
    /// For a profile. The table has the variance 174.24.
    pub fn new(p: &Profile) -> Noise {
        let (under, step) = (17424 * (p.t - p.cores.f) as u128, p.scale as u128 * Q as u128);
        let first = 170 * step * step + ((3200 * 1183 * 1183) << 34);
        Noise { chains: [chain(first.div_ceil(under)), chain((100 * 1200 * 1200u128).div_ceil(under))] }
    }

    /// Appends y modulo q, around q a / 2^17, and y' modulo q.
    pub fn draw(&self, seed: &Digest, a: &[u32], y: &mut Vec<u32>, low: &mut Vec<u32>) {
        let first = gauss::sample(streams(seed, 0), self.chains[0], NONCE);
        let second = gauss::sample(streams(seed, 4), self.chains[1], CORE);
        for l in 0..NONCE {
            let fine = (Q as i64).wrapping_mul(a[l] as i64).wrapping_add(first[l]).wrapping_add(1 << 16);
            y.push(ring::reduce_signed(fine >> 17));
        }
        for l in 0..CORE {
            low.push(ring::reduce_signed(second[l]));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_chains_are_those_of_the_proof() {
        let of = |t, n, f| Noise::new(&Profile::row(t, n, f, 2).unwrap()).chains.map(|c| (c.draws, c.extra));
        assert_eq!(of(3, 5, 2), [(11, 348_636_122), (3, 81)]);
        assert_eq!(of(5, 9, 4), [(11, 254_385_452), (3, 81)]);
        assert_eq!(of(17, 25, 8), [(10, 131_015_505), (2, 30)]);
    }

    #[test]
    fn draws_have_their_centres_and_widths() {
        for (t, n, f, widths) in [(3, 5, 2, [40571.0, 1201.0]), (17, 25, 8, [13524.0, 404.0])] {
            let (noise, mut y, mut low) =
                (Noise::new(&Profile::row(t, n, f, 2).unwrap()), Vec::new(), Vec::new());
            (0..20).for_each(|i| noise.draw(&[i; 64], &[100_001; NONCE], &mut y, &mut low));
            let centre = ((Q as u64 * 100_001) >> 17) as u32;
            let first: Vec<f64> = y.iter().map(|&v| ring::centre(ring::sub(v, centre)) as f64).collect();
            let second: Vec<f64> = low.iter().map(|&v| ring::centre(v) as f64).collect();
            for (v, width) in [first, second].iter().zip(widths) {
                let count = v.len() as f64;
                assert!(v.iter().sum::<f64>().abs() < 4.0 * width * count.sqrt());
                assert!(((v.iter().map(|x| x * x).sum::<f64>() / count).sqrt() / width - 1.0).abs() < 0.02);
            }
        }
    }
}
