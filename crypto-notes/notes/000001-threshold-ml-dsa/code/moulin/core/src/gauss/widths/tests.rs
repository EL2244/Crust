use super::*;

#[test]
fn each_gaussian_takes_its_share_of_the_whole_chain() {
    let next =
        |n: usize| if n < 20 { WEIGHTS[n] as u128 } else { 7 * WEIGHTS[19] as u128 - WEIGHTS[18] as u128 };
    for f in 1..=MOST_F {
        for part in 0..2 {
            let (gaussian, whole) = (SHARED_DITHERS[f - 1][part], square(WHOLE_DITHER[part]));
            let share = (whole + f as u128) / (f as u128 + 1);
            assert!(
                square(gaussian) >= share && square(gaussian) - share <= share * 34 / 10_000,
                "f = {f}, part {}",
                part + 1
            );
            assert!(
                (gaussian.extra as u128) <= next(gaussian.draws)
                    && (gaussian.extra >> gaussian.extra.trailing_zeros()) < 1 << 11
            );
            assert!(
                gaussian.draws == 20 || square(Gaussian::levels(gaussian.draws + 1)) > share,
                "the ladder is the longest that fits"
            );
        }
    }
    // Control: the whole chain itself takes far more than the share at f = 1.
    assert!(square(WHOLE_DITHER[0]) > 3 * square(SHARED_DITHERS[0][0]) / 2);
}

#[test]
fn dither_gaussians_have_their_f_and_part() {
    assert!(shared_dither(1, 1) == SHARED_DITHERS[0][0] && shared_dither(63, 2) == SHARED_DITHERS[62][1]);
    // Control: there is no f of 0 or 64, and no part 0.
    let outside = [(0, 1), (64, 1), (1, 0), (1, 3)];
    assert!(outside.iter().all(|&(f, part)| std::panic::catch_unwind(|| shared_dither(f, part)).is_err()));
}

/// The sum of a gaussian's weights, in two words.
fn whole(gaussian: Gaussian) -> u128 {
    gaussian.weights().into_iter().map(u128::from).sum()
}

/// A draw has size up to 155 and is held plus 256. The sums wrap unchecked, so they must fit.
#[test]
fn no_gaussian_in_use_passes_a_word() {
    for gaussian in SHARED_DITHERS.into_iter().flatten().chain([WIDE_MASK]).chain(WHOLE_DITHER) {
        assert!(
            u128::from(gaussian.top()) == 155 * whole(gaussian)
                && gaussian.top() < 1 << 62
                && 256 * whole(gaussian) < 1 << 63
        );
    }
    // Control: a gaussian past a word has no true top.
    let past = Gaussian::plus(1, 1 << 63);
    assert!(!std::panic::catch_unwind(|| past.top()).is_ok_and(|top| u128::from(top) == 155 * whole(past)));
}
