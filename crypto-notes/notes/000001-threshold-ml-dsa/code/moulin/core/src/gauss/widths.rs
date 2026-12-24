//! The Gaussians of wide masks and of dithers.
use super::WEIGHTS;

/// A Gaussian as a sum of draws from the table of deviation 13.2, each times its weight: the first weights of the chain
/// 1, 6, 41 and on, and one more weight if extra is not 0. Its deviation is 13.2 times the norm of the weights.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Gaussian {
    /// The number of weights from the chain.
    pub draws: usize,
    /// The extra weight, or 0.
    pub extra: u64,
}

/// The integer masks under which s1 moves from shares mod P to shares mod q. Their deviation is 2^36.865.
pub const WIDE_MASK: Gaussian = Gaussian::levels(13);

/// The largest f with an honest majority: (T - 1)/2 at T = 128.
pub const MOST_F: usize = 63;

/// A whole dither of each part, for tests.
#[cfg(test)]
pub(crate) const WHOLE_DITHER: [Gaussian; 2] = [Gaussian::plus(20, 715 << 44), Gaussian::plus(19, 925 << 41)];

/// Each party's share of the whole dither, for f from 1 to 63.
#[cfg(test)]
pub(crate) static SHARED_DITHERS: [[Gaussian; 2]; MOST_F] = shared_dithers();

#[cfg(test)]
const fn shared_dithers() -> [[Gaussian; 2]; MOST_F] {
    let mut shared_dithers = [[Gaussian::levels(1); 2]; MOST_F];
    let mut f = 1;
    while f <= MOST_F {
        shared_dithers[f - 1] =
            [honest_majority_share(WHOLE_DITHER[0], f), honest_majority_share(WHOLE_DITHER[1], f)];
        f += 1;
    }
    shared_dithers
}

/// The sum of the squares of the weights.
pub const fn square(gaussian: Gaussian) -> u128 {
    let (mut sum, mut i) = (0, 0);
    while i < gaussian.draws {
        sum += WEIGHTS[i] as u128 * WEIGHTS[i] as u128;
        i += 1;
    }
    sum + gaussian.extra as u128 * gaussian.extra as u128
}

/// One of f + 1 shares of a dither's variance. It serves only where at least f + 1 honest parties round, as with 2f + 1
/// parties and an honest majority. Else each party draws the whole dither of its parameter set. The share is the
/// longest chain whose squares stay within it, and one more weight of ten significant bits that reaches it.
pub const fn honest_majority_share(whole: Gaussian, f: usize) -> Gaussian {
    let share = (square(whole) + f as u128) / (f as u128 + 1);
    let mut draws = 20;
    while square(Gaussian::levels(draws)) > share {
        draws -= 1;
    }
    let rest = share - square(Gaussian::levels(draws));
    let shift = (128 - rest.leading_zeros() as i64 + 1) / 2 - 10;
    assert!(shift >= 0, "the rest of a share has twenty bits or more");
    let mut top = 0;
    while ((top << shift) as u128) * ((top << shift) as u128) < rest {
        top += 1;
    }
    assert!(top <= 1_024, "ten bits and one more hold the weight");
    Gaussian::plus(draws, top << shift)
}

/// A party's share of the dither of part 1 or 2, where f parties may be corrupt.
#[cfg(test)]
pub(crate) fn shared_dither(f: usize, part: usize) -> Gaussian {
    assert!(1 <= f && f <= MOST_F && (part == 1 || part == 2), "f is 1 to 63, and a part 1 or 2");
    core::hint::black_box(&SHARED_DITHERS)[f - 1][part - 1]
}

#[cfg(test)]
mod tests;
