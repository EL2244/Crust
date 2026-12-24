//! The prover's ring rounds: moraine-flat.md, section 5, steps 2 and 3, over F and, with a digest, over F'.
//! It also yields the values of steps 4 and 5 at the points. Submodules hold the digest (section 4) and the
//! half form's planes.
mod digest;
mod f8;
#[cfg(not(any(feature = "gf192", feature = "gf128")))]
mod half;
mod lanes;
mod planes;
pub(crate) mod ring;

pub use digest::Digested;
#[cfg(not(feature = "gf192"))]
pub use digest::digest;
pub use digest::digest_with;
#[cfg(not(any(feature = "gf192", feature = "gf128")))]
pub use half::half_planes;

#[cfg(not(feature = "gf192"))]
use crate::SlotOracle;
use crate::writer::Primes;
use crate::writer::Writer;
use core::ops::Add;
use core::ops::Mul;
use core::ops::Sub;
#[cfg(not(feature = "gf192"))]
use flat_verify::fp;
use flat_verify::fp::Fp;
use flat_verify::fq::F;
use flat_verify::link::Point;
use flat_verify::pins::GRIND_ROUNDS;
use flat_verify::pins::Pin;
use flat_verify::primes::COEFFICIENT_BITS;
#[cfg(not(feature = "gf192"))]
use flat_verify::primes::ring_weights;
#[cfg(not(feature = "gf192"))]
use flat_verify::statement::Statement;
use rayon::prelude::*;

/// What the link's prover needs of the ring rounds: their points and the weights of the ring parts and digits.
pub struct Ends {
    /// The point over F: slot coordinates `xs`, then coefficient coordinates `xu`.
    pub ring: Point<F>,
    /// The weights `ws_m` of the segments, computed from the last values of the weight tables.
    pub ring_weights: Vec<F>,
    /// The point over F': slot coordinates `ys`, then coefficient coordinates `yu`; empty with no digest.
    pub digest: Point<Fp>,
    /// The table `eq(yg, g)` over the digits `g`.
    pub digit_weights: Vec<Fp>,
    /// Places in a digit.
    pub digit_bits: usize,
}
/// Pairs of tables whose products are summed, with rounds that bind the top bit of the index first.
pub(crate) struct Pairs<T>(
    /// The pairs of tables; both tables of a pair have one length, a power of two.
    pub Vec<[Vec<T>; 2]>,
);
impl<T> Pairs<T>
where
    T: Copy + Default + Send + Sync + Add<Output = T> + Sub<Output = T> + Mul<Output = T>,
{
    /// Entries that one job takes.
    const JOB: usize = 128;
    /// The round's message `(m0, m2)`: the sum at the top bit 0 and the coefficient of the square.
    fn message(&self) -> [T; 2] {
        let add = |a: [T; 2], b: [T; 2]| [a[0] + b[0], a[1] + b[1]];
        let pair = |[a, b]: &[Vec<T>; 2]| {
            let h = a.len() / 2;
            let term = |i: usize| [a[i] * b[i], (a[i + h] - a[i]) * (b[i + h] - b[i])];
            (0..h).into_par_iter().with_min_len(Self::JOB).map(term).reduce(Default::default, add)
        };
        self.0.par_iter().map(pair).reduce(Default::default, add)
    }
    /// Binds the top bit of each table to the challenge `x` and halves the tables.
    fn bind(&mut self, x: T) {
        self.0.as_flattened_mut().par_iter_mut().for_each(|t| {
            let h = t.len() / 2;
            let (low, top) = t.split_at_mut(h);
            let fold = |(a, b): (&mut T, &mut T)| *a = *a + x * (*b - *a);
            low.par_iter_mut().zip(top).with_min_len(Self::JOB).for_each(fold);
            t.truncate(h)
        })
    }
}
/// Writes one round's messages, F's before F''s, and draws its challenges in the same order.
/// A round with a part in F grinds `grind` bits after its messages and before its draws.
fn round(
    tr: &mut Writer,
    ring: Option<[F; 2]>,
    digest: Option<[Fp; 2]>,
    grind: u32,
) -> (Option<F>, Option<Fp>) {
    ring.into_iter().flatten().for_each(|m| tr.write_f(m));
    digest.into_iter().flatten().for_each(|m| tr.write_fp(m));
    if ring.is_some() && grind > 0 {
        tr.grind(grind)
    }
    (ring.map(|_| tr.draw_f()), digest.map(|_| tr.draw_fp()))
}
/// Writes `count` rounds over F', of which those with an index in `both` also run over F.
/// Returns the two points, lowest bit first.
#[cfg(not(feature = "gf128"))]
pub(crate) fn rounds(
    tr: &mut Writer,
    ring: &mut Pairs<F>,
    digest: &mut Pairs<Fp>,
    count: usize,
    both: core::ops::Range<usize>,
) -> (Vec<F>, Vec<Fp>) {
    rounds_with(tr, ring, Some(digest), count, both, 0)
}
/// The same, with no rounds over F' if `digest` is None, and with `grind` bits in each round over F.
fn rounds_with(
    tr: &mut Writer,
    ring: &mut Pairs<F>,
    mut digest: Option<&mut Pairs<Fp>>,
    count: usize,
    both: core::ops::Range<usize>,
    grind: u32,
) -> (Vec<F>, Vec<Fp>) {
    let (mut xs, mut ys) = (Vec::new(), Vec::new());
    for i in 0..count {
        let over_f = || both.contains(&i).then(|| ring.message());
        let over_fp = || digest.as_ref().map(|s| s.message());
        let (over_f, over_fp) = rayon::join(over_f, over_fp);
        let (x, y) = round(tr, over_f, over_fp, grind);
        let bind_digest = || {
            if let (Some(s), Some(y)) = (digest.as_mut(), y) {
                s.bind(y)
            }
        };
        rayon::join(|| x.map(|x| ring.bind(x)), bind_digest);
        xs.extend(x);
        ys.extend(y)
    }
    // The rounds bind the highest bit first, and a point lists its lowest coordinate first.
    xs.reverse();
    ys.reverse();
    (xs, ys)
}
/// What steps 2 and 3 leave.
pub struct Bound {
    /// The point over F: `xs`, then `xu`.
    pub ring: Point<F>,
    /// The point over F': `ys`, then `yu`; empty with no digest.
    pub digest: Point<Fp>,
    /// The digit point `yg`, lowest bit first; empty with no digest.
    pub digit: Vec<Fp>,
    /// The coins `rho` of step 2.
    pub transform: Vec<F>,
    /// The coin `rho'` of step 2, or zero with no digest.
    pub ring_point: Fp,
    /// The last values of the weight tables: `A_0` to `A_5`, `-Om*` and, in the registered form, `A_6`.
    pub weights: Vec<F>,
    /// In the registered form, the signers' rows at the slot point, from `ring::SlotRounds::tables`.
    pub keys: Vec<Vec<F>>,
    /// `S`, the last value of the matrix's table, or zero with no digest.
    pub matrix: Fp,
}
/// Writes steps 2 and 3 for `s` signers. A class with no digest has no rounds over F', and its point over F' is empty.
pub(crate) fn bind(
    tr: &mut Writer,
    pin: &Pin,
    s: usize,
    inputs: impl FnOnce() -> ring::Inputs + Send,
    digested: &Digested,
) -> Bound {
    let (n, with_digest, grind) = (pin.n, pin.digested(), GRIND_ROUNDS);
    let digit_bits = pin.digits().log_count();
    tr.grind(pin.grind_first);
    let batch: Vec<F> = (0..n).map(|_| tr.draw_f()).collect();
    // The whole forms at category 1 take a second nonce before rho (moraine-flat.md, section 7, step 3).
    #[cfg(feature = "gf128")]
    tr.grind(pin.grind_first);
    let transform: Vec<F> = (0..COEFFICIENT_BITS).map(|_| tr.draw_f()).collect();
    let ring_point = if with_digest { tr.draw_fp() } else { Fp::ZERO };
    let (mut ring, mut digest) = rayon::join(
        || ring::SlotRounds::new(inputs(), batch, &transform),
        || with_digest.then(|| digest::SlotRounds::new(pin, s, digested, ring_point)),
    );
    // The rounds on slot bits n - 1 to 0.
    let (mut xs, mut ys) = (Vec::new(), Vec::new());
    for _ in 0..n {
        let (x, y) = round(tr, Some(ring.message()), digest.as_ref().map(|s| s.message()), grind);
        xs.extend(x);
        ys.extend(y);
        let bind_digest = || {
            if let (Some(s), Some(y)) = (digest.as_mut(), y) {
                s.bind(y)
            }
        };
        rayon::join(|| ring.bind(xs[xs.len() - 1]), bind_digest);
    }
    xs.reverse();
    ys.reverse();
    let ((ring, keys), digest) = rayon::join(|| ring.tables(&xs), || digest.map(|s| s.tables()));
    let (mut ring, mut digest) = (Pairs(ring), digest.map(|s| Pairs(vec![s])));
    // The rounds on the bits of u, then, with a digest, those on the bits of g in F' alone.
    let count = if with_digest { COEFFICIENT_BITS + digit_bits } else { COEFFICIENT_BITS };
    let (xu, mut digit) = rounds_with(tr, &mut ring, digest.as_mut(), count, 0..COEFFICIENT_BITS, grind);
    // With no digest nothing reads S, and zero stands in for it.
    let matrix = digest.as_ref().map_or(Fp::ZERO, |s| s.0[0][0][0]);
    // Lowest bit first, the digit coordinates come before those of u.
    let digest = if with_digest {
        Point { slot: ys, coefficient: digit.split_off(digit_bits) }
    } else {
        Point { slot: Vec::new(), coefficient: Vec::new() }
    };
    Bound {
        ring: Point { slot: xs, coefficient: xu },
        digest,
        digit,
        transform,
        ring_point,
        weights: ring.0.iter().map(|[weight, _]| weight[0]).collect(),
        keys,
        matrix,
    }
}
/// Writes steps 2 and 3 and returns what the link needs.
/// `digested` must come from `digest` on the same signers and slot oracle.
#[cfg(not(feature = "gf192"))]
pub fn prove(tr: &mut Writer, st: &Statement, c1: &SlotOracle, digested: &Digested) -> Ends {
    let inputs = || ring::Inputs::flat(st, c1);
    let b = bind(tr, st.pin, st.count(), inputs, digested);
    Ends {
        ring: b.ring,
        ring_weights: ring_weights(st.pin.form, core::array::from_fn(|m| b.weights[m])),
        digest: b.digest,
        digit_weights: fp::eq_table(&b.digit),
        digit_bits: st.pin.digits().bits,
    }
}
