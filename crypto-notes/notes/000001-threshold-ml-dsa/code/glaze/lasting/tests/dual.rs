//! The weights of the tie at each size. No call shows them, so the test reads the source of the step by path.
#[allow(dead_code)]
#[path = "../src/setup/rows.rs"]
mod rows;
#[allow(dead_code)]
#[path = "../src/setup/transfers.rs"]
mod transfers;
use glaze_lasting::params::{COLUMNS, Form, TIE_LANES};
use glaze_lasting::setup::{links, shape};
use glaze_lasting::zq::{Zq, lagrange};
use glaze_lasting::{code, columns, draws, error, lanes, pairs, params, trees, zq};
use mldsa::keccak::Xof;

#[test]
fn the_dual_word_reads_all_its_draws() {
    let (form, digest, total) = (Form::small(1, 1), [7; 64], [6; 64]);
    for (t, n) in (3..33).flat_map(|n| (2..n + 1).map(move |t| (t, n))) {
        let (shape, set) = (shape::Shape { form, threshold: t, parties: n }, Vec::from_iter(0..n));
        let second =
            rows::Second::new(&shape, &rows::First::new(&shape, &digest, &total), &set, &digest, &total);
        let mut x = Xof::labelled(b"glaze-lasting/toss-b");
        x.absorb_string(&digest);
        x.absorb_string(&total);
        let mut s = x.finish();
        let [_, zero, gamma] = [TIE_LANES, form.keyed(), n - t].map(|count| {
            let mut out = vec![Zq::ZERO; count];
            Zq::fill(&mut s, &mut out);
            out
        });
        // On a table with ones in its first row, the sum for j is lambda_j times one value plus c_j times another.
        let mut ones = code::Table::zero(shape.places());
        (0..COLUMNS).for_each(|c| ones.data[c * shape.places()] = Zq::ONE);
        let (sums, other) =
            (Vec::from_iter((0..n).map(|j| second.sum(j, &ones)[0])), code::encode(&zero).data[0]);
        let power = |j: usize, d: usize| (0..d).fold(Zq::ONE, |p, _| p * Zq::from_u64(j as u64 + 1));
        let on = |d| (0..n).fold(Zq::ZERO, |s, j| s + sums[j] * power(j, d));
        for j in 0..n {
            let word = (0..n - t).fold(Zq::ZERO, |s, e| s + gamma[e] * power(j, e + 1));
            assert!(sums[j] == lagrange(&set, j, 0) * (on(0) + word * other), "{t} {n} {j}");
        }
        // The word vanishes on each degree below T, and on no degree from T to N - 1.
        assert!((1..n).all(|d| (on(d) == Zq::ZERO) == (d < t)), "{t} {n}");
    }
}
