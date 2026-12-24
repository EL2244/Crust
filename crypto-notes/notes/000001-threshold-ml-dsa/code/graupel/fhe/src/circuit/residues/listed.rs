//! The derived seed rows against Lean's relation Turned, on uniform rows: each is a seed row after plain
//! switches, and the certificate's term covers Lean's bound, which this test forms from exact roundings.
use super::*;
use crate::kernel::invm;
use crate::testing::{Rng, centred_values, float};

/// The sizes at the kept embeddings of the centred value of these limbs.
fn sizes(cx: &Context, limbs: &[&[u32]], on: &[usize]) -> Vec<f64> {
    let limb = |(limb, &i): (&&[u32], &usize)| {
        let mut x = limb.to_vec();
        cx.kernels[i].intt(&mut x, invm(cx.kernels[i].r(), PRIMES[i]));
        x
    };
    let (residues, primes): (Vec<_>, _) =
        (limbs.iter().zip(on).flat_map(limb).collect(), Vec::from_iter(on.iter().map(|&i| PRIMES[i])));
    let values = Vec::from_iter(centred_values(&residues, &primes).iter().map(float));
    cx.embedding.embed(&values).0.iter().map(|z| z.abs()).collect()
}

/// The least values of rho and kappa in Lean's Rotates: pi times the second half of the part that the division
/// drops, and pi times the term of the key, both over the special primes.
fn rotates(circuit: &Circuit, row: &Ciphertext) -> [Vec<f64>; 2] {
    let (cx, key, special) = (&circuit.cx, &circuit.keys[ROTATE_SOURCE], places(0, 5));
    let gathered = cx.moved(row, 5, &cx.hoist(row, 5, key), key);
    let mut image = row.c[1].clone();
    image.iter_mut().zip(row.c[1].iter()).for_each(|(out, limb)| key.auto().apply_to(limb, out, 0));
    let digit = |digit: &Vec<usize>| sizes(cx, &image.slices()[digit[0]..][..digit.len()], digit);
    let digits = Vec::from_iter(key.digits(LEVELS).iter().map(digit));
    let over = |j: usize| noise::pi_power(1)[noise::class(j)].abs() / size(&special);
    let (dropped, pi) = (sizes(cx, &gathered[1].slices()[LEVELS..], &special), [over(0), over(H - 1)]);
    let term =
        |j: usize| digits.iter().map(|d| d[j] * d[j]).sum::<f64>().sqrt() * 175.28 * 42_200.0 * 7f64.sqrt();
    [
        Vec::from_iter((0..H).map(|j| pi[noise::class(j)] * dropped[j])),
        Vec::from_iter((0..H).map(|j| pi[noise::class(j)] * term(j))),
    ]
}

#[test]
fn derived_rows_meet_turned() {
    let (mut circuit, mut r) = (Circuit::new(), Rng(51));
    for g in 0..7 {
        circuit.cx.put_row(&mut circuit.keys[ROTATE_SOURCE], g, r.halves(LEVELS, 5));
    }
    let seed = Vec::from_iter((0..SEED_ROWS).map(|_| r.halves(LEVELS, 0)));
    circuit.derive_seed(seed.clone());
    let index = Vec::from_iter((0..H).map(|j| j as f64));
    let reads =
        |key: usize| Vec::from_iter(circuit.keys[key].auto().permuted(&index).iter().map(|&j| j as usize));
    let (by_one, by_16, pi) = (reads(ROTATE_SOURCE), reads(ROTATE_16_TOP), noise::pi_power(1));

    // Lean's chained, from the sums over m rotations of rho, of its square and of the square of kappa.
    let chained = |m: usize, j: usize, [rho, rho2, kappa2]: [f64; 3]| {
        let energy = f64::min(m as f64 * 643.8 * 643.8, 2_255_000.0);
        let first = m as f64 * pi[noise::class(j)].abs() * 175.28 * 61_440f64.sqrt() * (0.5 + ETA);
        first + f64::min(643.8 * rho, (energy * rho2).sqrt()) + kappa2.sqrt()
    };
    let mut squares = vec![0.0; H];
    for (b, c) in seed.into_iter().enumerate() {
        let (bound, mut chain, mut steps) = (Some(Arc::new(NoiseBound::zero())), Chain::new(), vec![]);
        let mut row = Ciphertext { c, level: LEVELS, factor: 1, e: 1, bound };
        assert!(row.c == circuit.derived_row(16 * b));
        for m in 1..16 {
            steps.push(rotates(&circuit, &row));
            circuit.rotate_row(&row, &mut chain);
            row = circuit.apply(&row, ROTATE_SOURCE);
            assert!(row.c == circuit.derived_row(16 * b + m), "row {b} after {m} rotations");
            for (j, found) in chain.bound().into_iter().enumerate() {
                // Rotation k is read at the embedding to which the later ones move it.
                let (mut at, mut least) = (j, [0.0; 3]);
                for [rho, kappa] in steps.iter().rev() {
                    least = [least[0] + rho[at], least[1] + rho[at].powi(2), least[2] + kappa[at].powi(2)];
                    at = by_one[at];
                }
                squares[j] += chained(m, j, least).powi(2);
                // The crate's sums cover the least ones, and its bound is Lean's formula on its sums.
                let sums = [chain.rounding[j], chain.rounding_squares[j], chain.key_squares[j]];
                let ratio = found / chained(m, j, sums);
                assert!((0..3).all(|i| least[i] <= sums[i]) && (1.0..1.0 + 1e-8).contains(&ratio));
            }
        }
    }
    let ratio = |map: &[usize], j: usize| {
        let due = (0..8).fold((0.0, j), |(sum, at), _| (sum + squares[at], map[at])).0;
        circuit.seed.added[j] / due.sqrt()
    };
    let range = |map: &[usize]| {
        (0..H).fold([f64::MAX, 0.0], |[low, high], j| [low.min(ratio(map, j)), high.max(ratio(map, j))])
    };
    let [low, high] = range(&by_16);
    assert!(low >= 1.0 && high < 1.01, "{low} {high}");
    assert!(range(&by_one)[0] < 1.0, "control: the sum over another orbit");
}
