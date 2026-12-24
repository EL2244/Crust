//! The key check in integers (specs/glaze-centred.md, section 3): one program for each row, so that the dealer and
//! each party get one kappa and one verdict from one rest. No branch, index or division reads a secret, and only
//! the verdicts are opened. The starts of Newton's steps read the same cosines.
use crate::fixed;
use crate::fixed::ONE;
use crate::key;
use crate::key::KeyCheck;
use crate::key::Rest;
use crate::params::Derived;
use crate::quick;
use crate::ring::Int;
use crate::ring::N;
use crate::ring::Real;
use crate::ring::Wide;
use zeroize::Zeroize;

const HALF: usize = N / 2;

/// cos(pi i / 256) for i = 0..511, with 48 bits after the point.
fn cosines() -> [i128; 2 * N] {
    let mut c = [0i128; 2 * N];
    for i in 0..2 * N {
        c[i] = quick::cos_sin((i as i128) << 39).0;
    }
    c
}

/// The values at the roots of the self-adjoint element with these coefficients, times 2^48.
fn at(p: &[i128; HALF], c: &[i128; 2 * N]) -> [i128; HALF] {
    let mut out = [0i128; HALF];
    for z in 0..HALF {
        let mut sum = 0i128;
        for t in 1..HALF {
            sum += fixed::times(p[t], c[t * (2 * z + 1) % (2 * N)]);
        }
        out[z] = (p[0] << 48) + 2 * sum;
    }
    out
}

/// 1 / (1 - omega^2) in fixed point.
fn cover(d: &Derived) -> i128 {
    let (v, c) = (key::draw_variances(d), d.format.smoothing() as i128);
    let second =
        fixed::mul_div((key::SMOOTHING * key::SMOOTHING) as i128 * v[1].1 as i128, ONE, v[1].0 as i128);
    let first = fixed::mul_div(32 * c * c * v[0].1 as i128, ONE, v[0].0 as i128);
    fixed::div(ONE, ONE - first.max(second))
}

/// Whether an entry of the scaled rest reaches 2^21 in size, at which the upper check fails on every row.
fn long(rest: &Rest) -> bool {
    let mut over = 0i64;
    for j in 0..rest.x.len() {
        for i in 0..N {
            over |= (rest.x[j][i].wrapping_add((1 << 21) - 1) as u64 >= (1 << 22) - 1) as i64;
        }
    }
    over != 0
}

fn narrow(kappa: &[i128; HALF]) -> [i64; HALF] {
    let mut half = [0i64; HALF];
    for t in 0..HALF {
        half[t] = kappa[t] as i64;
    }
    half
}

/// What the steps give on the way, for the test vectors. It is wiped when it is dropped.
pub struct Steps {
    /// G_0, room and the root of step 2.
    pub upper: [i128; 3],
    /// The targets of step 3.
    pub target: [i128; HALF],
}

impl Drop for Steps {
    fn drop(&mut self) {
        self.upper.zeroize();
        self.target.zeroize();
    }
}

/// KeyCheck: kappa and Gamma, or the first test that fails.
pub(crate) fn fit(d: &Derived, rest: &Rest) -> Result<(Int, Real), KeyCheck> {
    program(d, rest, &mut Steps { upper: [0; 3], target: [0; HALF] })
}

/// The same, with its values on the way.
pub fn run(d: &Derived, rest: &Rest, steps: &mut Steps) -> Result<(Int, Real), KeyCheck> {
    ct::wiped!(1 << 17, { program(d, rest, steps) })
}

fn program(d: &Derived, rest: &Rest, steps: &mut Steps) -> Result<(Int, Real), KeyCheck> {
    if rest.x.len() != d.format.l() + d.format.k() || rest.scale < 1 || rest.scale > key::SCALE_MAX {
        return Err(KeyCheck::Length);
    }
    if ct::open(long(rest)) {
        return Err(KeyCheck::Upper);
    }
    let (tau, spread) = (d.format.tau() as i128, d.format.spread_hundredths() as i128);
    let sc = rest.scale as i128;
    let sums = key::three_sums(d.format.l(), &rest.x, &rest.x);
    let gamma = key::weigh_three(&sums, &key::three_variances(d), sc * sc, ONE);
    let mut g = [0i128; HALF];
    g.copy_from_slice(&gamma[..HALF]);
    // Entries below 2^21 keep G_0 below 2^96. Once room is not negative, each |G_t| <= G_0 + 3 < 2^56.
    let room = 2 * d.half_b2 - (1i128 << 72) / 1_000_000 - (1 << 12) - fixed::times(tau, g[0]);
    steps.upper[0] = g[0];
    steps.upper[1] = room;
    if ct::open(room < 0) {
        return Err(KeyCheck::Upper);
    }
    let mut squares = 0i128;
    for t in 1..HALF {
        squares += fixed::times(g[t], g[t]);
    }
    let sd = fixed::isqrt(2 * squares as u128) as i128;
    steps.upper[2] = sd;
    if ct::open(fixed::times(spread, sd) > fixed::times(100, room)) {
        return Err(KeyCheck::Upper);
    }
    let (c, inv) = (cosines(), cover(d));
    let values = at(&g, &c);
    for z in 0..HALF {
        let square = fixed::larger(fixed::mul(values[z] >> 48, inv), 1 << 44);
        steps.target[z] = fixed::times(d.scale >> 20, fixed::isqrt((square as u128) << 64) as i128) >> 76;
    }
    let mut kappa = [0i128; HALF];
    for t in 0..HALF {
        let mut sum = 1i128 << 86;
        for z in 0..HALF {
            sum += fixed::times(steps.target[z], c[t * (2 * z + 1) % (2 * N)]);
        }
        let (value, most) = (sum >> 87, key::KAPPA_MAX as i128);
        kappa[t] = if t == 0 { value } else { -fixed::larger(-fixed::larger(value, -most), -most) };
    }
    let values = at(&kappa, &c);
    let mut gap = i128::MIN + 1;
    for z in 0..HALF {
        gap = fixed::larger(gap, (steps.target[z] << 16) - values[z]);
    }
    kappa[0] += 1 - (-gap >> 48);
    let kappa = key::self_adjoint(&narrow(&kappa));
    if ct::open((kappa[0] > key::KAPPA_ZERO_MAX) | (kappa[0] < -key::KAPPA_ZERO_MAX)) {
        return Err(KeyCheck::Range);
    }
    if ct::open(key::over_pad(d, &kappa)) {
        return Err(KeyCheck::Pad);
    }
    Ok((kappa, gamma))
}

/// x cut to [low, high].
fn within(x: i128, low: i128, high: i128) -> i128 {
    -fixed::larger(-fixed::larger(x, low), -high)
}

/// A start for Newton's steps toward 1 / a, or toward 1 / sqrt(a): the element with these values at the roots, for the
/// real parts of the values of a, cut at 4. It is zero where they lie below 2^-20, so that the steps do not grow there.
/// The cuts keep each sum below 2^124 on all inputs.
pub(crate) fn start(a: &Wide, root: bool) -> Wide {
    let (c, most) = (cosines(), 1i128 << 58);
    // The self-adjoint part of a, with 56 bits after the point.
    let mut p = [0i128; HALF];
    p[0] = within(a[0] >> 40, -most, most);
    for t in 1..HALF {
        p[t] = within((a[t] >> 41) - (a[N - t] >> 41), -most, most);
    }
    // The values have 104 bits after the point, and their images 48.
    let mut y = at(&p, &c);
    for z in 0..HALF {
        let value = within(y[z] >> 40, 1 << 44, 1 << 66);
        let image = fixed::div(1 << 48, if root { fixed::sqrt(value) } else { value });
        y[z] = image & fixed::mask(y[z] >= 1 << 84) as i128;
    }
    for t in 0..HALF {
        let mut sum = 0i128;
        for z in 0..HALF {
            sum += fixed::times(y[z], c[t * (2 * z + 1) % (2 * N)]);
        }
        p[t] = sum >> 7;
    }
    let mut out = [0i128; N];
    out[0] = p[0];
    for t in 1..HALF {
        out[t] = p[t];
        out[N - t] = -p[t];
    }
    out
}
