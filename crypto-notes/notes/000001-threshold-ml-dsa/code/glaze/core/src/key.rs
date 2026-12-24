//! The key check on a rest: the function Gamma, the integer element kappa that pads the score, and a verdict.
//! The dealer runs it, and list::load and from_dealer repeat it. A party forms kappa^-1 and phi, which shape the nonce.
//!
//! Gamma = sum_j x_j x_j* / sigma_j^2 over the l + k polynomials of the rest, with Sigma_0 = Sigma - 16^2 I the
//! covariance of the integer draw. kappa is self-adjoint with integer coefficients on the scale of the relation, and
//! kappa(zeta) >= 2^-10 and kappa(zeta)^2 >= Gamma(zeta) / (1 - omega^2) at every root.
use crate::check;
use crate::fixed;
use crate::list;
use crate::params;
use crate::params::Derived;
use crate::params::Row;
use crate::ring;
use crate::ring::Int;
use crate::ring::N;
use crate::ring::Real;
use crate::ring::Wide;

/// The largest constant coefficient of kappa: five balanced digits in base 9.
pub const KAPPA_ZERO_MAX: i64 = (59049 - 1) / 2;
/// The largest other coefficient of kappa: three balanced digits.
pub const KAPPA_MAX: i64 = (729 - 1) / 2;
/// The largest scale of a rest: lcm(1, ..., 9).
pub const SCALE_MAX: i64 = 2520;
/// The least deviation of omega^2 Sigma_0 in the second part: 1,200, above Rime's smoothing bound c.
pub(crate) const SMOOTHING: i64 = 1200;

/// A party's rest: the part of its share that it tests, l + k integer polynomials on a scale: the rest is x / scale.
pub struct Rest {
    /// The scaled rest.
    pub x: Vec<Int>,
    /// The scale, at least 1.
    pub scale: i64,
}

/// Why a rest fails the key check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyCheck {
    /// The rest does not have the l + k polynomials of the row's format or a scale of at least 1 (at most 2,520 in the
    /// check), or it was tested under another row or version, or its row is listed and loads through list::load.
    Length,
    /// kappa does not fit its digits, or a dealt rest is zero.
    Range,
    /// tau mean(kappa^2) + spread sd(kappa^2) exceeds B^2, with the format's bound on the spread of an admissible
    /// challenge (44.76 at ML-DSA-65, 54.9 at ML-DSA-87).
    Pad,
    /// tau mean(Gamma) + spread sd(Gamma) exceeds B^2 - D_0^2.
    Upper,
    /// kappa is not shown to cover Gamma: the row's omega^2 exceeds 1/8, or the dealer's kappa is not the check's.
    Cover,
}

/// What a party keeps for its rest. The calls give it in a box, so that a move copies no secret.
pub struct Tested {
    /// The rest.
    pub rest: Rest,
    /// kappa on the scale of the relation.
    pub kappa: Int,
    /// kappa^-1 / scale as a wide element (kappa read as kappa / S), to about 2^-88.
    pub inverse: Wide,
    /// phi / scale, with phi = kappa^-2 / (1 + sqrt(1 - Gamma kappa^-2)), as a wide element.
    pub phi: Wide,
    /// The per-party variances of the integer draw, as fractions.
    pub variances: [(i64, i64); 2],
    /// The same for polynomial 0 of the second part, wider on a centred row (top0/den0: var0 less 16^2).
    pub wide: (i64, i64),
    /// The number of the listed row that tested the rest, or 0.
    pub row: u8,
    /// The multiplier m0 and the bound b of the row that tested the rest.
    pub bound: (i64, i64),
    /// Polynomials of the first part of the rest: l of the format.
    pub l: usize,
}

impl Drop for Rest {
    fn drop(&mut self) {
        zeroize::Zeroize::zeroize(&mut self.x);
    }
}

impl Drop for Tested {
    fn drop(&mut self) {
        use zeroize::Zeroize;
        self.kappa.zeroize();
        self.inverse.zeroize();
        self.phi.zeroize();
    }
}

/// The per-party variances of the integer draw, Sigma_0 = Sigma - 16^2 I, as fractions.
pub fn draw_variances(d: &Derived) -> [(i64, i64); 2] {
    let r2 = 16 * 16;
    [(d.var1.0 - r2 * d.var1.1, d.var1.1), (d.var2.0 - r2 * d.var2.1, d.var2.1)]
}

/// The variances of the first part, of polynomial 0 of the second part, and of its other polynomials.
pub fn three_variances(d: &Derived) -> [(i64, i64); 3] {
    let two = draw_variances(d);
    [two[0], (d.var0.0 - 16 * 16 * d.var0.1, d.var0.1), two[1]]
}

/// The sums of x_j* y_j over j < l, j = l and j > l, exact.
pub fn three_sums(l: usize, x: &[Int], y: &[Int]) -> [[i128; N]; 3] {
    let two = part_sums(l, &x[..l + 1], &y[..l + 1]);
    let last = part_sums(0, &x[l + 1..], &y[l + 1..]);
    [two[0], two[1], last[1]]
}

/// The sum of the three parts over their variances and div, in units of 1 / unit.
pub fn weigh_three(s: &[[i128; N]; 3], v: &[(i64, i64); 3], div: i128, unit: i128) -> [i128; N] {
    let mut out = [0i128; N];
    for i in 0..N {
        for p in 0..3 {
            out[i] += fixed::mul_div(s[p][i], v[p].1 as i128 * unit, v[p].0 as i128 * div);
        }
    }
    out
}

/// sum_j x_j* y_j / (sigma_0j^2 div) with 96 bits after the point, each term over the variance of its polynomial.
pub(crate) fn weigh_rest(
    l: usize,
    x: &[Int],
    y: &[Int],
    two: &[(i64, i64); 2],
    wide: (i64, i64),
    div: i128,
) -> Wide {
    if wide == two[1] {
        return weigh_wide(&part_sums(l, x, y), two, div);
    }
    weigh_three(&three_sums(l, x, y), &[two[0], wide, two[1]], div, 1i128 << ring::WIDE)
}

/// sum over a part of x_j* y_j, exact, for each part; the first l polynomials form the first part, and the
/// rest the second.
pub fn part_sums(l: usize, x: &[Int], y: &[Int]) -> [[i128; N]; 2] {
    let mut s = [[0i128; N]; 2];
    for j in 0..x.len() {
        let part = if j < l { 0 } else { 1 };
        let p = ring::mul_ints(&y[j], &ring::adjoint_int(&x[j]));
        for i in 0..N {
            s[part][i] += p[i];
        }
    }
    s
}

/// The real element (s_1 / sigma_0,1^2 + s_2 / sigma_0,2^2) / div from integer sums of the two parts, with 96 bits after
/// the point.
pub fn weigh_wide(s: &[[i128; N]; 2], v: &[(i64, i64); 2], div: i128) -> Wide {
    let mut out = [0i128; N];
    for i in 0..N {
        for p in 0..2 {
            out[i] += fixed::mul_div(s[p][i], v[p].1 as i128 * (1i128 << ring::WIDE), v[p].0 as i128 * div);
        }
    }
    out
}

/// Designs kappa for a rest and runs the key check; then computes kappa^-1 and phi.
pub fn test(row: &Row, d: &Derived, rest: Rest) -> Result<Box<Tested>, KeyCheck> {
    ct::wiped!(1 << 17, {
        let (kappa, _) = fit(row, d, &rest)?;
        Ok(shape(row, d, rest, kappa))
    })
}

/// What a party keeps, from what the dealer checked and handed out: the rest, the coefficients kappa_0..kappa_127, and
/// the variances and bound of the row that tested them (the fields of its Tested), and list::VERSION of the dealer's
/// build, which the host stores with the key (0 if it has none). It refuses another version, what fails sized, numbers other than d's, a listed row and a zero rest. Then it
/// runs the key check, which must give the dealer's kappa. A version names one program in integers, so a dealt rest
/// passes again.
pub fn from_dealer(
    row: &Row,
    d: &Derived,
    rest: Rest,
    half: &[i64; N / 2],
    variances: [(i64, i64); 2],
    bound: (i64, i64),
    version: u8,
) -> Result<Box<Tested>, KeyCheck> {
    ct::wiped!(1 << 17, {
        if version != list::VERSION || !named(row, d, &rest, variances, bound) {
            return Err(KeyCheck::Length);
        }
        if ct::open(blank(&rest.x)) {
            return Err(KeyCheck::Range);
        }
        let (kappa, _) = fit(row, d, &rest)?;
        if ct::open(unlike(&kappa, half)) {
            return Err(KeyCheck::Cover);
        }
        Ok(shape(row, d, rest, kappa))
    })
}

/// Whether the rest is sized and the numbers are d's. A listed row loads through list::load, which tests a digest.
fn named(row: &Row, d: &Derived, rest: &Rest, variances: [(i64, i64); 2], bound: (i64, i64)) -> bool {
    let numbers = row.number == 0 && variances == draw_variances(d) && bound == (d.m0, d.b);
    sized(row, d, rest) && numbers
}

/// Whether the coefficients of kappa below N / 2 differ from these.
fn unlike(kappa: &Int, half: &[i64; N / 2]) -> bool {
    let mut other = 0i64;
    for t in 0..N / 2 {
        other |= kappa[t] ^ half[t];
    }
    other != 0
}

/// Whether all entries are zero.
pub(crate) fn blank(x: &[Int]) -> bool {
    let mut any = 0i64;
    for j in 0..x.len() {
        for i in 0..N {
            any |= x[j][i];
        }
    }
    any == 0
}

/// The self-adjoint element with these coefficients below N / 2.
pub(crate) fn self_adjoint(half: &[i64; N / 2]) -> Int {
    let mut kappa = [0i64; N];
    kappa[0] = half[0];
    for t in 1..N / 2 {
        kappa[t] = half[t];
        kappa[N - t] = -half[t];
    }
    kappa
}

/// Whether the rest has the l + k polynomials of the row's format and a scale of at least 1.
fn sized(row: &Row, d: &Derived, rest: &Rest) -> bool {
    rest.x.len() == row.format.l() + row.format.k() && row.format == d.format && rest.scale >= 1
}

/// The key check alone: kappa for a rest, with Gamma, or why the rest fails. The caller wipes both.
pub fn design(row: &Row, d: &Derived, rest: &Rest) -> Result<(Int, Real), KeyCheck> {
    ct::wiped!(1 << 17, { fit(row, d, rest) })
}

/// The verdict alone, with nothing to wipe. The specification's dealer checks the rests of every listed set, while
/// dealer::assemble checks one set in a call.
pub fn passes(row: &Row, d: &Derived, rest: &Rest) -> Result<(), KeyCheck> {
    ct::wiped!(1 << 17, {
        fit(row, d, rest)?;
        Ok(())
    })
}

fn fit(row: &Row, d: &Derived, rest: &Rest) -> Result<(Int, Real), KeyCheck> {
    if !sized(row, d, rest) {
        return Err(KeyCheck::Length);
    }
    if !reserved(d) {
        return Err(KeyCheck::Cover);
    }
    check::fit(d, rest)
}

/// Whether omega^2 is at most 1/8. It is the larger of 1200^2 / sigma_0^2 of the second part and 32 c^2 / sigma_0^2 of
/// the first, where (32 c^2, c^2) is Rime's smoothing bound for the format (c = 1183 at ML-DSA-65, 941 at ML-DSA-87).
fn reserved(d: &Derived) -> bool {
    let (v, c) = (draw_variances(d), d.format.smoothing() as i128);
    let second = 8 * (SMOOTHING * SMOOTHING) as i128 * v[1].1 as i128 <= v[1].0 as i128;
    second && 8 * 32 * c * c * v[0].1 as i128 <= v[0].0 as i128
}

/// K3 fails. It asks tau mean(kappa^2) + spread sd(kappa^2) <= B^2 on the integer scale, exactly, with the format's tau
/// and bound on the spread of an admissible challenge.
pub(crate) fn over_pad(d: &Derived, kappa: &Int) -> bool {
    let (tau, spread) = (d.format.tau() as i64, d.format.spread_hundredths());
    // After K1, M2 and each coefficient of kappa^2 are below 2^30.
    let mut m2 = 0i64;
    for i in 0..N {
        m2 += kappa[i] * kappa[i];
    }
    let k2 = ring::mul_ints(kappa, kappa);
    let mut var = -(m2 as i128 * m2 as i128);
    for i in 0..N {
        var += k2[i] as i64 as i128 * k2[i] as i64 as i128;
    }
    let room = 100 * (d.b * d.b - tau * m2);
    let spread2 = (spread * spread) as i128;
    // spread2 < 2^25 and |var| <= 2^68.
    (room < 0) | (fixed::times(spread2, var) > room as i128 * room as i128)
}

/// A start for Newton's steps toward 1 / a, with 21 bits where the values of a at the roots lie in [2^-11, 2.5].
pub fn start_reciprocal(a: &Wide) -> Wide {
    check::start(a, false)
}

/// A start for Newton's steps toward 1 / sqrt(a), with 21 bits where the values lie in [2^-19, 2.5].
pub fn start_root(a: &Wide) -> Wide {
    check::start(a, true)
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

/// kappa^-1 and phi for a rest that passed the key check, with 96 bits after the point, by Newton's steps from
/// starts in fixed point; Gamma is formed again at that precision, since b = 1 - Gamma kappa^-2 scales its
/// error by kappa^-2: near 2^13 at 8 of 8 on ML-DSA-65, near 2^16 at 5 of 5 on ML-DSA-87, and at most 2^20.
pub(crate) fn shape(row: &Row, d: &Derived, rest: Rest, kappa: Int) -> Box<Tested> {
    let (variances, wide) = (draw_variances(d), three_variances(d)[1]);
    let sc = rest.scale as i128;
    let g = weigh_rest(d.format.l(), &rest.x, &rest.x, &variances, wide, sc * sc);
    let one = 1i128 << ring::WIDE;
    let mut kr = [0i128; N];
    for i in 0..N {
        let shift = params::INVERSE_BITS + 40 - ring::WIDE;
        kr[i] = fixed::mul_shift((kappa[i] as i128) << 40, d.inverse_scale, shift);
    }
    let mut inverse = start_reciprocal(&kr);
    for _ in 0..2 {
        inverse = ring::inverse_step_wide(&kr, &inverse);
    }
    let inv2 = ring::mul_wide(&inverse, &inverse);
    let mut b = ring::mul_wide(&g, &inv2);
    for i in 0..N {
        b[i] = -b[i];
    }
    b[0] += one;
    let mut r = start_root(&b);
    for _ in 0..2 {
        r = ring::inverse_sqrt_step_wide(&b, &r);
    }
    let mut one_s = ring::mul_wide(&b, &r);
    one_s[0] += one;
    let mut u = start_reciprocal(&one_s);
    for _ in 0..2 {
        u = ring::inverse_step_wide(&one_s, &u);
    }
    let mut phi = ring::mul_wide(&inv2, &u);
    // The nonce multiplies by the scaled rest, so both carry 1 / scale, to 2^-96 (scale * 2^-96 relative).
    if sc != 1 {
        let rec = (1i128 << ring::WIDE) / sc;
        for i in 0..N {
            inverse[i] = fixed::mul_shift(inverse[i], rec, ring::WIDE);
            phi[i] = fixed::mul_shift(phi[i], rec, ring::WIDE);
        }
    }
    let (bound, l) = ((d.m0, d.b), d.format.l());
    cleared!(Box::new(Tested { rest, kappa, inverse, phi, variances, wide, row: row.number, bound, l }))
}
