//! The results of the wrapping products on secrets stay within their bounds, at the edges of their inputs.
use glaze::draw::Draw;
use glaze::fixed;
use glaze::key;
use glaze::nonce;
use glaze::params;
use glaze::ring;
use glaze::ring::N;

#[test]
fn times_is_the_exact_product_on_both_sides_of_64_bits() {
    let small = i64::MIN as i128;
    for (a, b) in
        [(0, i128::MAX), (-1, i128::MAX), (small, small), (1 << 64, -1 << 62), (1 - (1 << 36), (1 << 81) - 1)]
    {
        assert_eq!(Some(fixed::times(a, b)), a.checked_mul(b));
        assert_eq!(Some(fixed::times(b, a)), a.checked_mul(b));
    }
}

#[test]
#[cfg(debug_assertions)]
#[should_panic]
fn tests_refuse_a_product_that_does_not_fit() {
    fixed::times(1 << 64, 1 << 63);
}

/// The greatest shift of a centre, in bits, for a rest with kappa at its floor beside the root -1, a latent of norm 2^5
/// and a draw of the given deviations in each entry, both along that root.
fn greatest_shift(deviations: f64) -> u32 {
    let row = params::row(8, 8).unwrap();
    let d = params::derive(&row);
    let l = d.format.l();
    let mut draw = Draw::new("glaze/test", &[b"floor"]);
    let mut step = [0; N];
    step[..2].fill(1);
    let mut x = Vec::new();
    for j in 0..l + d.format.k() {
        let most = if j < l { 12 } else { 2 };
        let r = [0; N].map(|_: i64| draw.below(2 * most + 1) as i64 - most as i64);
        x.push(ring::mul_sparse(&step, &r));
    }
    let tested = key::test(&row, &d, key::Rest { x, scale: 10 }).expect("passes");
    let sign = |i: usize| if i.is_multiple_of(2) == (i < N / 2) { 1 } else { -1 };
    let g: Vec<i128> = (0..N).map(|i| (sign(i) as i128) << 81).collect();
    let mut n0 = Vec::new();
    for j in 0..tested.rest.x.len() {
        let v = tested.variances[(j >= l) as usize];
        let size = (deviations * (v.0 as f64 / v.1 as f64).sqrt()) as i64;
        n0.push(core::array::from_fn(|i| sign(i) * size));
    }
    let centres = nonce::centres(&tested, &g, &n0);
    let mut most = 0;
    for j in 0..n0.len() {
        for i in 0..N {
            most = most.max((centres[j][i] - ((n0[j][i] as i128) << fixed::FRAC)).unsigned_abs());
        }
    }
    128 - most.leading_zeros()
}

/// The finished shift of a centre, with 64 bits after the point, stays below 2^95; the sums on the way are not read.
/// The control draws far outside the sampler's range and passes that bound.
#[test]
fn centres_keep_their_bound_at_the_edge() {
    let (edge, beyond) = (greatest_shift(13.0), greatest_shift(13.0 * 65536.0 * 16.0));
    assert!(edge <= 95 && beyond > 95, "{edge} {beyond}");
}
