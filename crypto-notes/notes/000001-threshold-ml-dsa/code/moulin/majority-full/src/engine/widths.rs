//! The distributions of wide masks and of the rounding parties' dithers: the chains of section 2.1 of the
//! signing layer, and the dither of each rounding party in section 7.2 of specs/moulin-majority.md.

use super::gauss::WEIGHTS;

/// The distribution Chain(draws; extra): the sum of `draws` draws of D(13.2) times the weights a_1 to
/// a_draws, plus one more draw times `extra` if it is not 0.
#[derive(Clone, Copy)]
pub struct Gaussian {
    pub draws: usize,
    pub extra: u64,
}

/// The distribution Chain(13) of wide masks. The distributions are statics that steps read at each use, so
/// that they lie in read-only data, which a host can test, and not in code.
pub static WIDE_MASK: Gaussian = Gaussian::levels(13);

/// The largest number f of corrupt parties in a committee, f = (T - 1)/2 at T = 128.
pub const MOST_F: usize = 63;

/// The whole dither of the small parameter set, for the first and the second part. At least f + 1 rounding
/// parties are honest, and they share its variance.
pub(crate) const WHOLE_DITHER: [Gaussian; 2] = [Gaussian::plus(20, 715 << 44), Gaussian::plus(19, 925 << 41)];

/// The dither of one rounding party for each f from 1 to 63, first part and then second part, as section 7.2
/// of specs/moulin-majority.md defines it.
pub static SHARED_DITHERS: [[Gaussian; 2]; MOST_F] = shared_dithers();

const fn shared_dithers() -> [[Gaussian; 2]; MOST_F] {
    let mut shared_dithers = [[Gaussian::levels(1); 2]; MOST_F];
    let mut f = 1;
    while f <= MOST_F {
        shared_dithers[f - 1] = [narrowed(WHOLE_DITHER[0], f), narrowed(WHOLE_DITHER[1], f)];
        f += 1;
    }
    shared_dithers
}

/// The sum of the squares of a distribution's weights.
pub(crate) const fn square(gaussian: Gaussian) -> u128 {
    let (mut sum, mut i) = (0, 0);
    while i < gaussian.draws {
        sum += WEIGHTS[i] as u128 * WEIGHTS[i] as u128;
        i += 1;
    }
    sum + gaussian.extra as u128 * gaussian.extra as u128
}

/// The dither of one of f + 1 rounding parties: the longest chain whose squared weights stay within the (f +
/// 1)-th share of the whole dither's, rounded up, and one more weight, a multiple of a power of two with
/// about ten significant bits, that brings the squares to the share or just above it.
const fn narrowed(whole: Gaussian, f: usize) -> Gaussian {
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

/// The dither distribution of part 1 or 2 for a committee with the given f. It reads the table through
/// `black_box`, so that the table stays in read-only data.
pub fn shared_dither(f: usize, part: usize) -> Gaussian {
    assert!(1 <= f && f <= MOST_F && (part == 1 || part == 2), "f is 1 to 63, and a part 1 or 2");
    core::hint::black_box(&SHARED_DITHERS)[f - 1][part - 1]
}
