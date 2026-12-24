//! Keys on a grid (specs/glaze-joined-forms.md). In the late form with N > T, pieces and noises lie on the grid 2^-6 Z,
//! so a rest has the scale 64 D. The check, the elements that shape the nonce and the centre are Glaze's programs on
//! these integers: on 64 times an integer rest they give what Glaze's give on that rest.
use crate::form::LATE;
use crate::rows::Row;
use glaze::fixed;
use glaze::fixed::ONE;
use glaze::key;
use glaze::key::{KeyCheck, Rest, Tested};
use glaze::latent;
use glaze::params;
use glaze::params::Derived;
use glaze::ring;
use glaze::ring::{Int, N, WIDE, Wide};
use zeroize::Zeroizing;

/// Bits of the grid.
pub const BITS: u32 = 6;
const HALF: usize = N / 2;

/// The bits of the grid on which the key of a row lies.
pub fn bits(row: &Row) -> u32 {
    if row.form.kind == LATE && row.core.n > row.core.t { BITS } else { 0 }
}

/// Half of the mean squared length of each part of a recentred key, whose variance is 100 rho^2. Zero for other keys.
pub fn floor(row: &Row) -> [i64; 2] {
    let (w, on) = (row.core.widths, row.core.recentred() as i64);
    let count = [row.core.format.l() as i64, row.core.format.k() as i64];
    [on * count[0] * 256 * w[0] * w[0] / 20_000, on * count[1] * 256 * w[1] * w[1] / 20_000]
}

/// Whether a quarter or more of the values are odd on each part of a public centre. The test finds faults only.
pub fn fine(centre: &[Int], l: usize) -> bool {
    let mut spare = [0i64; 2];
    for j in 0..centre.len() {
        for i in 0..N {
            spare[(j >= l) as usize] += 4 * (centre[j][i] & 1) - 1;
        }
    }
    spare[0] >= 0 && spare[1] >= 0
}

/// cos(pi i / 256) for i = 0..511, with 48 bits after the point, by the series of glaze::quick.
fn cosines() -> [i128; 2 * N] {
    const TWO_PI: i128 = 1_768_559_438_007_110;
    let mul = |a: i128, b: i128| (a * b + (1 << 47)) >> 48;
    let mut out = [0i128; 2 * N];
    for i in 0..2 * N {
        let (eighth, low) = (i / 64, (i % 64) as i128);
        let a = mul(if eighth % 2 == 1 { 64 - low } else { low } << 39, TWO_PI);
        let (a2, mut c, mut s, mut tc, mut ts) = (mul(a, a), 1 << 48, a, 1 << 48, a);
        for k in 1..9 {
            tc = -mul(tc, a2) / ((2 * k - 1) * (2 * k));
            ts = -mul(ts, a2) / ((2 * k) * (2 * k + 1));
            (c, s) = (c + tc, s + ts);
        }
        let (c, s) = if eighth % 2 == 1 { (s, c) } else { (c, s) };
        out[i] = [c, -s, -c, s][eighth / 2];
    }
    out
}

/// The values at the roots of the self-adjoint element with these coefficients, times 2^48.
fn at(p: &[i128; HALF], c: &[i128; 2 * N], out: &mut [i128; HALF]) {
    for z in 0..HALF {
        let mut sum = 0i128;
        for t in 1..HALF {
            sum += fixed::times(p[t], c[t * (2 * z + 1) % (2 * N)]);
        }
        out[z] = (p[0] << 48) + 2 * sum;
    }
}

/// 1 / (1 - omega^2) in fixed point.
fn cover(d: &Derived) -> i128 {
    let (v, c) = (key::draw_variances(d), d.format.smoothing() as i128);
    let second = fixed::mul_div(1200 * 1200 * v[1].1 as i128, ONE, v[1].0 as i128);
    let first = fixed::mul_div(32 * c * c * v[0].1 as i128, ONE, v[0].0 as i128);
    fixed::div(ONE, ONE - first.max(second))
}

/// Whether an entry of the scaled rest reaches 2^27 in size.
fn long(rest: &Rest) -> bool {
    let (mut over, bar) = (0i64, 1i64 << (21 + BITS));
    for j in 0..rest.x.len() {
        for i in 0..N {
            over |= (rest.x[j][i].wrapping_add(bar - 1) as u64 >= 2 * bar as u64 - 1) as i64;
        }
    }
    over != 0
}

/// (K3) fails: tau mean(kappa^2) + spread sd(kappa^2) passes b^2.
fn over_pad(d: &Derived, kappa: &Int) -> bool {
    let (tau, spread) = (d.format.tau() as i64, d.format.spread_hundredths());
    let (mut m2, k2) = (0i64, Zeroizing::new(ring::mul_ints(kappa, kappa)));
    for i in 0..N {
        m2 += kappa[i] * kappa[i];
    }
    let mut var = -(m2 as i128 * m2 as i128);
    for i in 0..N {
        var += k2[i] as i64 as i128 * k2[i] as i64 as i128;
    }
    let room = 100 * (d.b * d.b - tau * m2);
    (room < 0) | (fixed::times((spread * spread) as i128, var) > room as i128 * room as i128)
}

/// The sum of x_j* y_j over the variance of polynomial j and over div, in units of 1 / unit.
fn weigh(d: &[(i64, i64); 3], l: usize, x: &[Int], y: &[Int], div: i128, unit: i128) -> Zeroizing<Wide> {
    let sums = Zeroizing::new(key::three_sums(l, x, y));
    Zeroizing::new(key::weigh_three(&sums, d, div, unit))
}

/// GridCheck: kappa for a rest on the scale 64 D, or the first test that fails. Only the verdicts are opened. The
/// caller wipes the result and the stack.
pub(crate) fn check(d: &Derived, rest: &Rest) -> Result<Int, KeyCheck> {
    let (l, step) = (d.format.l(), 1 << BITS);
    let sized = rest.scale >= step && rest.scale <= key::SCALE_MAX * step && rest.scale % step == 0;
    if rest.x.len() != l + d.format.k() || !sized {
        return Err(KeyCheck::Length);
    }
    if ct::open(long(rest)) {
        return Err(KeyCheck::Upper);
    }
    let (tau, spread) = (d.format.tau() as i128, d.format.spread_hundredths() as i128);
    let sc = rest.scale as i128;
    let gamma = weigh(&key::three_variances(d), l, &rest.x, &rest.x, sc * sc, ONE);
    let mut g = Zeroizing::new([0i128; HALF]);
    g.copy_from_slice(&gamma[..HALF]);
    let room = 2 * d.half_b2 - (1i128 << 72) / 1_000_000 - (1 << 12) - fixed::times(tau, g[0]);
    if ct::open(room < 0) {
        return Err(KeyCheck::Upper);
    }
    let mut squares = 0i128;
    for t in 1..HALF {
        squares += fixed::times(g[t], g[t]);
    }
    let sd = fixed::isqrt(2 * squares as u128) as i128;
    if ct::open(fixed::times(spread, sd) > fixed::times(100, room)) {
        return Err(KeyCheck::Upper);
    }
    let (c, inv) = (cosines(), cover(d));
    let (mut values, mut target) = (Zeroizing::new([0i128; HALF]), Zeroizing::new([0i128; HALF]));
    at(&g, &c, &mut values);
    for z in 0..HALF {
        let square = fixed::larger(fixed::mul(values[z] >> 48, inv), 1 << 44);
        target[z] = fixed::times(d.scale >> 20, fixed::isqrt((square as u128) << 64) as i128) >> 76;
    }
    let mut half = Zeroizing::new([0i128; HALF]);
    for t in 0..HALF {
        let mut sum = 1i128 << 86;
        for z in 0..HALF {
            sum += fixed::times(target[z], c[t * (2 * z + 1) % (2 * N)]);
        }
        let (value, most) = (sum >> 87, key::KAPPA_MAX as i128);
        half[t] = if t == 0 { value } else { -fixed::larger(-fixed::larger(value, -most), -most) };
    }
    at(&half, &c, &mut values);
    let mut gap = i128::MIN + 1;
    for z in 0..HALF {
        gap = fixed::larger(gap, (target[z] << 16) - values[z]);
    }
    half[0] += 1 - (-gap >> 48);
    let mut kappa = Zeroizing::new([0i64; N]);
    kappa[0] = half[0] as i64;
    for t in 1..HALF {
        (kappa[t], kappa[N - t]) = (half[t] as i64, -(half[t] as i64));
    }
    if ct::open((kappa[0] > key::KAPPA_ZERO_MAX) | (kappa[0] < -key::KAPPA_ZERO_MAX)) {
        return Err(KeyCheck::Range);
    }
    if ct::open(over_pad(d, &kappa)) {
        return Err(KeyCheck::Pad);
    }
    Ok(*kappa)
}

/// 1 / a, or 1 / sqrt(a), by two of Newton's steps.
fn newton(a: &Wide, root: bool) -> Zeroizing<Wide> {
    let mut x = Zeroizing::new(if root { key::start_root(a) } else { key::start_reciprocal(a) });
    for _ in 0..2 {
        *x = if root { ring::inverse_sqrt_step_wide(a, &x) } else { ring::inverse_step_wide(a, &x) };
    }
    x
}

/// Forms a value in frames just overwritten: its padding takes nothing old but registers that the wipe's frame saved.
#[cfg(not(lean))]
macro_rules! cleared {
    ($value:expr) => {{
        ct::wiping::<{ 1 << 15 }, _>(|| ());
        ct::wiping::<{ 1 << 15 }, _>(|| $value)
    }};
}

/// The translation to Lean reads the value alone.
#[cfg(lean)]
macro_rules! cleared {
    ($value:expr) => {
        $value
    };
}

/// The check, and then what a party keeps. Here kappa^-1 and phi carry 1 / D, so that they keep their precision. The
/// caller wipes the stack.
pub(crate) fn test(row: &params::Row, d: &Derived, rest: Rest) -> Result<Box<Tested>, KeyCheck> {
    let kappa = Zeroizing::new(check(d, &rest)?);
    let (three, sc, l, one) = (key::three_variances(d), rest.scale as i128, d.format.l(), 1i128 << WIDE);
    let g = weigh(&three, l, &rest.x, &rest.x, sc * sc, one);
    let mut real = Zeroizing::new([0i128; N]);
    for i in 0..N {
        real[i] =
            fixed::mul_shift((kappa[i] as i128) << 40, d.inverse_scale, params::INVERSE_BITS + 40 - WIDE);
    }
    let mut inverse = newton(&real, false);
    let square = Zeroizing::new(ring::mul_wide(&inverse, &inverse));
    let mut b = Zeroizing::new(ring::mul_wide(&g, &square));
    for i in 0..N {
        b[i] = -b[i];
    }
    b[0] += one;
    let mut sum = Zeroizing::new(ring::mul_wide(&b, &newton(&b, true)));
    sum[0] += one;
    let mut phi = Zeroizing::new(ring::mul_wide(&square, &newton(&sum, false)));
    let part = one / (sc >> BITS);
    for i in 0..N {
        inverse[i] = fixed::mul_shift(inverse[i], part, WIDE);
        phi[i] = fixed::mul_shift(phi[i], part, WIDE);
    }
    let (variances, wide, bound) = ([three[0], three[2]], three[1], (d.m0, d.b));
    Ok(cleared!(Box::new(Tested {
        rest,
        kappa: *kappa,
        inverse: *inverse,
        phi: *phi,
        variances,
        wide,
        row: row.number,
        bound,
        l,
    })))
}

/// The centres of the nonce's coefficients with 64 bits after the point, as glaze::nonce::centres gives them, for a
/// rest on the grid. The sums stay below 2^117, which is 64 times the bound there. The caller wipes the result and
/// the stack.
pub fn centres(t: &Tested, g0: &[i128], n0: &[Int]) -> Vec<[i128; N]> {
    const GUARD: u32 = latent::BITS - fixed::FRAC + BITS;
    const DOWN: u32 = WIDE - latent::BITS;
    let mut h = Zeroizing::new([0i128; N]);
    for i in 0..N {
        h[i] = g0[i] << DOWN;
    }
    let head = Zeroizing::new(ring::mul_wide(&t.inverse, &h));
    let three = [t.variances[0], t.wide, t.variances[1]];
    let w = weigh(&three, t.l, &t.rest.x, n0, t.rest.scale as i128, 1 << WIDE);
    let tail = Zeroizing::new(ring::mul_wide(&t.phi, &w));
    for i in 0..N {
        h[i] = (head[i] - tail[i] + (1 << (DOWN - 1))) >> DOWN;
    }
    let mut out = Vec::with_capacity(n0.len());
    for j in 0..n0.len() {
        let (xh, mut c) = (Zeroizing::new(ring::mul_int(&t.rest.x[j], &h)), [0i128; N]);
        for i in 0..N {
            c[i] = ((n0[j][i] as i128) << fixed::FRAC) + ((xh[i] + (1 << (GUARD - 1))) >> GUARD);
        }
        out.push(c);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rows;
    use glaze::draw::Draw;
    use glaze::nonce::Samplers;

    /// A rest of the row's widths on the scale, times a factor in hundredths.
    fn rest(row: &Row, scale: i64, factor: i64, seed: u8) -> Rest {
        let v = |p: usize| {
            let w = row.core.widths[p] * scale * factor / 100;
            (w * w / 1000 * rows::rest_variance(row) / 1000, 1000)
        };
        let s = Samplers::with_variances([v(0), v(1)], row.core.format.l(), row.core.format.k());
        Rest { x: s.draw(&mut Draw::new("glaze-joined/test", &[&[seed]])), scale }
    }

    fn times(r: &Rest, by: i64) -> Rest {
        Rest { x: r.x.iter().map(|p| p.map(|v| v * by)).collect(), scale: r.scale * by }
    }

    /// On 64 times an integer rest the programs give Glaze's verdict, kappa, elements and centres.
    #[test]
    fn the_programs_are_glazes() {
        let (mut passed, mut verdicts) = (0, std::collections::HashSet::new());
        for (number, scale) in [(201, 12), (211, 12), (222, 420), (221, 2520)] {
            let row = rows::row(number).unwrap();
            let d = rows::follows(&row).check;
            for factor in [30, 100, 112, 120, 200] {
                let x = rest(&row, scale, factor, number);
                let (want, got) = (key::design(&row.core, &d, &x).map(|k| k.0), check(&d, &times(&x, 64)));
                assert!(want == got, "{number} {factor}");
                verdicts.insert(format!("{:?}", got.err()));
                if factor != 100 || want.is_err() {
                    continue;
                }
                // Under a lower bound b both stop at (K3).
                let low = Derived { b: d.b * 8 / 10, ..d };
                let both = (key::design(&row.core, &low, &x).err(), check(&low, &times(&x, 64)).err());
                assert_eq!(both, (Some(KeyCheck::Pad), Some(KeyCheck::Pad)));
                let grid = test(&row.core, &d, times(&x, 64)).unwrap();
                let plain = key::test(&row.core, &d, x).unwrap();
                assert!(grid.inverse == plain.inverse && grid.phi == plain.phi && grid.wide == plain.wide);
                let mut draw = Draw::new("glaze-joined/test", &[b"centres"]);
                let (g, n0) = (glaze::normal::vector_wide(&mut draw, N), Samplers::new(&d).draw(&mut draw));
                assert!(centres(&grid, &g, &n0) == glaze::nonce::centres(&plain, &g, &n0));
                passed += 1;
            }
        }
        assert!(passed >= 3 && verdicts.len() >= 2, "{passed} {verdicts:?}");
    }

    /// The low six bits of a rest enter the check and the centre.
    #[test]
    fn fractions_count() {
        let row = rows::row(201).unwrap();
        let d = rows::follows(&row).check;
        let fine = rest(&row, 768, 100, 3);
        let cut = Rest { x: fine.x.iter().map(|p| p.map(|v| v >> BITS << BITS)).collect(), scale: 768 };
        let (a, b) = (test(&row.core, &d, fine).unwrap(), test(&row.core, &d, cut).unwrap());
        let mut draw = Draw::new("glaze-joined/test", &[b"fractions"]);
        let (g, n0) = (glaze::normal::vector_wide(&mut draw, N), Samplers::new(&d).draw(&mut draw));
        assert!(a.phi != b.phi && centres(&a, &g, &n0) != centres(&b, &g, &n0));
    }

    #[test]
    fn scales_and_long_entries_are_refused() {
        let row = rows::row(221).unwrap();
        let d = rows::follows(&row).check;
        let flat = |v: i64, scale: i64| check(&d, &Rest { x: vec![[v; N]; 15], scale }).err();
        for scale in [0, 32, 96, 64 * 2521] {
            assert_eq!(flat(0, scale), Some(KeyCheck::Length));
        }
        assert_eq!(check(&d, &Rest { x: vec![[0; N]; 14], scale: 64 }).err(), Some(KeyCheck::Length));
        for v in [(1 << 27) - 1, 1 - (1 << 27), 1 << 27, -(1 << 27), i64::MAX, i64::MIN] {
            assert_eq!((flat(v, 64), flat(v, 64 * 2520)), (Some(KeyCheck::Upper), Some(KeyCheck::Upper)));
        }
        let edge = |v: i64| long(&Rest { x: vec![[v; N]], scale: 64 });
        assert!(!edge((1 << 27) - 1) && !edge(1 - (1 << 27)) && edge(1 << 27) && edge(-(1 << 27)));
        let first = core::array::from_fn(|i| if i == 0 { 1 << 27 } else { 0 });
        assert!(long(&Rest { x: vec![first, [0; N]], scale: 64 }));
    }
}
