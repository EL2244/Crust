//! The certificate's terms for the seed against true noise. The inner product of the seed rows is tested on values
//! aimed at the worst case, and the rotation chain on honest draws, on aimed keys and on aimed errors of rows.
use super::*;
use crate::dealer::{Dealer, main_key_fits};
use crate::kernel::invm;
use crate::table::{Row, RowKind, main_rows};
use crate::testing::{Rng, basis_at, centred_values, float, phase, scaled_to};

/// The real vector d with <x, d> = Re of the sum of c x(j), for pairs (c, j) whose embeddings j lie in one
/// row.
fn direction(terms: &[(Complex, usize)]) -> Vec<f64> {
    let odd = basis_at(terms[0].1 / ROW * ROW);
    let at = |k: usize, j: usize| Complex::root(exponent(j % ROW) * k, 512);
    let sum = |k: usize| terms.iter().fold(Complex::default(), |a, &(c, j)| a.add(c.mul(at(k, j))));
    let sums: [Complex; ROW] = from_fn(sum);
    (0..DEGREE).map(|n| odd[n / ROW * ROW].mul(sums[n % ROW]).re).collect()
}

/// The embedding that a key's map reads at each embedding.
fn reads(circuit: &Circuit, key: usize) -> Vec<usize> {
    let index: Vec<f64> = (0..H).map(|j| j as f64).collect();
    circuit.keys[key].auto().permuted(&index).iter().map(|&j| j as usize).collect()
}

/// The value of a stream's public element at embedding j.
fn public_value(circuit: &Circuit, stream: &[u16], j: usize) -> Complex {
    let at = |n: usize| {
        let [low, high] =
            [0, ROW].map(|o| circuit.short[stream[o + n % ROW] as usize][n / ROW / 60 % 2] as i64);
        low - high * (1 - 2 * (n / ROW / 10 % 2) as i64)
    };
    circuit.cx.embedding.embed_int(&Vec::from_iter((0..DEGREE).map(at))).0[j]
}

/// A circuit with the two keys of this stage and seed rows with the given short values. The rows of the key that
/// rotates by one take the listed errors, if any. The uniform halves depend on no argument.
fn with_seed(
    secret: &[i64],
    errors: &[Vec<i64>],
    mut value: impl FnMut(&Circuit, usize) -> Vec<i64>,
) -> Circuit {
    let (mut circuit, mut r) = (Circuit::new(), Rng(1));
    let dealer = Dealer::new(secret, &[0; DEGREE / 4], &[0; POLYS * ROW], &[0; ROW / 2]);
    let wanted = |row: &Row| [RowKind::Rotate16, RowKind::RotateSource, RowKind::Seed].contains(&row.kind);
    let mut seed = Vec::new();
    for row in main_rows().into_iter().filter(wanted) {
        let small = if row.kind == RowKind::Seed { value(&circuit, row.number) } else { r.error(DEGREE) };
        let listed = errors.get(row.number).filter(|_| row.kind == RowKind::RotateSource);
        let uniform = r.uniform(&row);
        let stored = dealer.stored(&row, &uniform, listed.unwrap_or(&small));
        let halves = circuit.in_slots(&row, [stored, uniform]);
        match row.kind.key() {
            Some(key) => circuit.cx.put_row(&mut circuit.keys[key], row.number, halves),
            None => seed.push(halves),
        }
    }
    circuit.derive_seed(seed);
    circuit
}

/// The largest ratio of the true size of an inner product to its bound, where the seed's values have times
/// their bound as their norm and follow the public values over the whole orbit of one embedding.
fn ratio(times: f64) -> f64 {
    let (mut r, j) = (Rng(2), 4_321);
    let secret = r.ternary(DEGREE, 32);
    let vectors = Vec::from_iter((0..STEPS * DERIVED_ROWS * STREAM_LEN).map(|_| r.below(P) as u16));
    let circuit = with_seed(&secret, &[], |circuit, b| {
        let (by_one, by_16) = (reads(circuit, ROTATE_SOURCE), reads(circuit, ROTATE_16_TOP));
        let moved = |map: &[usize], times: usize, j: usize| (0..times).fold(j, |j, _| map[j]);
        let term = |at: usize| {
            let (g, d) = (at / ROTATIONS, at % ROTATIONS);
            let (stream, j) =
                (&vectors[(g * DERIVED_ROWS + b * ROTATIONS + d) * STREAM_LEN..], moved(&by_16, g, j));
            (public_value(circuit, stream, j), moved(&by_one, d, j))
        };
        let terms: Vec<_> = (0..STEPS * ROTATIONS).into_par_iter().map(term).collect();
        scaled_to(&direction(&terms), times * 0.99 * KEY_BOUNDS.prf * noise::SEED_WIDTH)
    });
    let y = circuit.inner_product(&vectors, 0);
    let (embedding, bound) = (&circuit.cx.embedding, y.bound.as_ref().unwrap().fold());
    let (v, s) = (embedding.embed(&phase(&circuit.cx, &secret, &y)).0, embedding.embed_int(&secret).0);
    let rest = |j: usize| v[j].sub(bound.a[j]).sub(bound.b[j].mul(s[j])).abs();
    (0..H).map(|j| rest(j) / (bound.g[j] * KEY_BOUNDS.smax + bound.e[j])).fold(0.0, f64::max)
}

#[test]
fn the_bound_on_an_inner_product_holds_on_aimed_seed_values() {
    let (inside, outside) = (ratio(1.0), ratio(2.0));
    assert!(0.6 < inside && inside <= 1.0, "{inside}");
    assert!(outside > 1.0, "control: values at twice their bound, {outside}");
}

/// A circuit whose seed has the value zero, so that the phase of a derived row holds the noise of rotations alone.
fn with_no_value(secret: &[i64], errors: &[Vec<i64>]) -> Circuit {
    with_seed(secret, errors, |_, _| vec![0; DEGREE])
}

/// A derived row as a ciphertext that has no noise so far.
fn derived(circuit: &Circuit, number: usize) -> Ciphertext {
    let (c, bound) = (circuit.derived_row(number), Some(Arc::new(NoiseBound::zero())));
    Ciphertext { c, level: LEVELS, factor: 1, e: 1, bound }
}

/// The largest ratio of the noise of this many rotations to the bound of their chain.
fn chain_ratio(circuit: &Circuit, secret: &[i64], steps: usize) -> f64 {
    let (mut row, mut chain) = (derived(circuit, 0), Chain::new());
    for _ in 0..steps {
        row = circuit.rotate_row(&row, &mut chain);
    }
    assert!(row.c == circuit.derived_row(steps));
    let values = circuit.cx.embedding.embed(&phase(&circuit.cx, secret, &row)).0;
    values.iter().zip(chain.bound()).map(|(value, bound)| value.abs() / bound).fold(0.0, f64::max)
}

#[test]
fn the_noise_of_a_derived_row_lies_under_the_bound_of_its_chain() {
    let ratio = |secret: Vec<i64>| chain_ratio(&with_no_value(&secret, &[]), &secret, 15);
    let inside = ratio(Rng(3).ternary(DEGREE, 32));
    assert!(0.02 < inside && inside <= 1.0, "{inside}");
    let outside = ratio(Vec::from_iter(Rng(3).ternary(DEGREE, 4).iter().map(|x| 16 * x)));
    assert!(outside > 1.0, "control: a key outside its bounds, {outside}");
}

/// The centred value of these limbs at the kept embeddings.
fn embedded(cx: &Context, limbs: &[&[u32]], on: &[usize]) -> Vec<Complex> {
    let mut residues = Vec::new();
    for (limb, &i) in limbs.iter().zip(on) {
        let mut limb = limb.to_vec();
        cx.kernels[i].intt(&mut limb, invm(cx.kernels[i].r(), PRIMES[i]));
        residues.extend(limb);
    }
    let values = centred_values(&residues, &Vec::from_iter(on.iter().map(|&i| PRIMES[i])));
    cx.embedding.embed(&Vec::from_iter(values.iter().map(float))).0
}

/// For each of the 15 rotations, the factors on sk and on each error E_g in the noise of the chain at embedding j,
/// each with the embedding that the later rotations bring to j. They are the rounding r1 and the image of digit g of
/// c1. These come from uniform halves alone, so they hold for each key and error.
fn factors(j: usize) -> Vec<Vec<(Complex, usize)>> {
    let circuit = with_no_value(&[0; DEGREE], &[]);
    let (cx, key, by_one) = (&circuit.cx, &circuit.keys[ROTATE_SOURCE], reads(&circuit, ROTATE_SOURCE));
    let of_rotation = |d: usize| {
        let (row, at) = (derived(&circuit, d), (d + 2..ROTATIONS).fold(j, |j, _| by_one[j]));
        let gathered = cx.moved(&row, key.special, &cx.hoist(&row, key.special, key), key);
        let rounding = embedded(cx, &gathered[1].slices()[LEVELS..], &places(0, key.special))[at];
        let digit = |on: &Vec<usize>| embedded(cx, &row.c[1].slices()[on[0]..][..on.len()], on)[by_one[at]];
        let digits = Vec::from_iter(key.digits(LEVELS).iter().map(digit));
        Vec::from_iter([rounding].into_iter().chain(digits).map(|c| (c, at)))
    };
    (0..ROTATIONS - 1).map(of_rotation).collect()
}

/// A key with values 1, 0 and -1 whose mean is this direction at this norm.
fn ternary_along(direction: &[f64], norm: f64) -> Vec<i64> {
    let (mut r, fine) = (Rng(4), scaled_to(direction, norm * (1 << 30) as f64));
    fine.iter().map(|x| if (r.below(1 << 30) as i64) < x.abs() { x.signum() } else { 0 }).collect()
}

#[test]
fn the_bound_of_the_chain_holds_on_aimed_keys_and_on_aimed_errors() {
    let (factors, kb) = (factors(4_321), &KEY_BOUNDS);
    let worst = |g: usize| direction(&Vec::from_iter(factors.iter().map(|of_rotation| of_rotation[g])));
    let ratios = |key: &[i64], steps: usize| {
        let thrice = Vec::from_iter(key.iter().map(|x| 3 * x));
        assert!(main_key_fits(key) && !main_key_fits(&thrice));
        [key, &thrice].map(|key| chain_ratio(&with_no_value(key, &[]), key, steps))
    };
    // The bounds also hold the worst case of the roundings r0, at which nothing aims here. On the whole chain the key
    // puts much of the energy that a row may have on the 15 embeddings that the chain reads.
    let key = ternary_along(&worst(0), 0.8 * kb.ex.sqrt() / kb.one);
    let [inside, outside] = ratios(&key, 15);
    assert!((0.45..0.52).contains(&inside), "{inside}");
    assert!(outside > 1.0, "control: the key at three times its size, {outside}");
    // On four rotations the bound on each embedding counts, and the key comes near it at all four.
    let turns = Vec::from_iter(factors[..4].iter().map(|f| (f[0].0.scale(1.0 / f[0].0.abs()), f[0].1)));
    let [inside, outside] = ratios(&ternary_along(&direction(&turns), 0.88 * kb.smax * 2.0 / kb.one), 4);
    assert!((0.56..0.65).contains(&inside), "{inside}");
    assert!(outside > 1.0, "control: the key at three times its size, {outside}");

    // The term of the errors is about 10^-4 of the bound, so they and their bound are widened until it leads. All
    // seven digits are then transformed. At the true width six take their worst case, which this test does not see.
    let wide = kb.row * (1 << 24) as f64;
    let errors = Vec::from_iter((1..8).map(|g| scaled_to(&worst(g), 0.99 * wide)));
    let mut circuit = with_no_value(&key, &errors);
    let [inside, outside] = [wide, wide / 3.0].map(|error| {
        circuit.keys[ROTATE_SOURCE].error = error;
        chain_ratio(&circuit, &key, 15)
    });
    // The bound pays the root of the count of digits, and one digit gives nearly all of the widened term.
    assert!((0.95..1.02).contains(&(inside * 7f64.sqrt())), "{inside}");
    assert!(outside > 1.0, "control: a bound on the errors at a third of their norm, {outside}");
}
