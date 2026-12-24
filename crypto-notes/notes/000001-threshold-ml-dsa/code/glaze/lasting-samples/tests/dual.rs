//! The weights of the tie at each size. No call shows them, so the test reads the source of the step by path.
#[allow(dead_code)]
#[path = "../src/setup/keys.rs"]
mod keys;
#[allow(dead_code)]
#[path = "../src/setup/tie.rs"]
mod tie;
#[allow(dead_code)]
#[path = "../../lasting/src/setup/transfers.rs"]
mod transfers;
#[allow(dead_code)]
#[path = "../src/wide.rs"]
mod wide;
use glaze_lasting_samples::params::{Form, TIE_LANES};
use glaze_lasting_samples::setup::{leaves, links, shape};
use glaze_lasting_samples::zq::{Zq, lagrange};
use glaze_lasting_samples::{draws, error, inner, lanes, pairs, params, samples, trees, zq};
use mldsa::keccak::Xof;

#[test]
fn the_dual_word_reads_all_its_draws() {
    let (form, digest, total) = (Form::small(1, 1, [1, 1]), [7; 64], [6; 64]);
    for (t, n) in (3..33).flat_map(|n| (2..n + 1).map(move |t| (t, n))) {
        let (shape, set) = (shape::Shape { form, threshold: t, parties: n }, Vec::from_iter(0..n));
        let second =
            tie::Second::new(&shape, &tie::First::new(&shape, &digest, &total), &set, &digest, &total);
        let mut x = Xof::labelled(b"glaze-samples/toss-b");
        x.absorb_string(&digest);
        x.absorb_string(&total);
        let mut s = x.finish();
        let [_, zero, gamma] = [TIE_LANES, form.keyed(), n - t].map(|count| {
            let mut out = vec![Zq::ZERO; count];
            Zq::fill(&mut s, &mut out);
            out
        });
        // On a one at the first place, the sum for j is lambda_j times one value plus c_j times another.
        let mut one = vec![Zq::ZERO; shape.places()];
        one[0] = Zq::ONE;
        let sums = Vec::from_iter((0..n).map(|j| second.sum(j, &one)));
        let power = |j: usize, d: usize| (0..d).fold(Zq::ONE, |p, _| p * Zq::from_u64(j as u64 + 1));
        let on = |d| (0..n).fold(Zq::ZERO, |s, j| s + sums[j] * power(j, d));
        for j in 0..n {
            let word = (0..n - t).fold(Zq::ZERO, |s, e| s + gamma[e] * power(j, e + 1));
            assert!(sums[j] == lagrange(&set, j, 0) * (on(0) + word * zero[0]), "{t} {n} {j}");
        }
        // The word vanishes on each degree below T, and on no degree from T to N - 1.
        assert!((1..n).all(|d| (on(d) == Zq::ZERO) == (d < t)), "{t} {n}");
    }
}
