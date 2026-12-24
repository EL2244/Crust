//! Cheating signers and dropped rules, for tests of soundness. Nothing here runs in fixed time.
use crate::field::Fe;
use crate::latent;
use crate::latent::Fixed;
use crate::latent::Twist;
use crate::params::DIM;
use crate::params::Derived;
use crate::params::ENTRIES;
use crate::params::FOLD;
use crate::params::LEAF;
use crate::params::SHELLS;
use crate::params::at;
use crate::relation;
use crate::relation::Statement;
use crate::relation::Witness;
use crate::relation::lab::Dropped;
use crate::squares;
use glaze::latent::Latent;
use zeroize::Zeroizing;

/// A false score. The numbers are steps of the grid, unless a line says otherwise.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Lie {
    /// The signer is honest.
    #[default]
    None,
    /// It adds this to its score, and keeps all entries that it can.
    Shift(i64),
    /// The same, with a gap of zero.
    NoGap(i64),
    /// The same, with a product that fits the score.
    Product(i64),
    /// The same for an even number from 0 to 8,190, which the lowest bit of its mask takes back.
    MaskBit(i64),
    /// The same by a fault, after which it proves as an honest signer does.
    Slip(i64),
    /// It commits to this multiple of its direction.
    Stretch(i64),
    /// It claims the top shell and the radius 24.
    TopShell,
    /// It claims this radius.
    Radius(i64),
    /// It takes the pad with the other sign.
    PadSign,
    /// It moves its carry by this number, which leaves the score that it sends as it is.
    Carry(i64),
    /// It makes the last entry longer than the message allows.
    Long,
    /// It picks its direction after the toss and the challenge.
    LateDirection,
}

/// How a signer departs from the protocol.
#[derive(Clone, Default)]
pub struct Cheat {
    /// Its false score.
    pub lie: Lie,
    /// The rules of the relation that it leaves out, as prover and as checker, but not under late binding.
    pub off: Dropped,
    /// It does not test paths.
    pub no_paths: bool,
    /// It takes the rotation of this block, attempt and party as void.
    pub void: Option<(usize, usize, usize)>,
    /// It makes its masked kappa longer than the message allows.
    pub long_kappa: bool,
    /// In the bound form, the draws of Score read these bytes in place of the content.
    pub bytes: Option<[u8; 32]>,
    /// In the bound form, it does not test its own cm at Reveal.
    pub any_cm: bool,
    /// In the bound form, it does not test the gates at Score.
    pub no_gates: bool,
    /// In the bound form, it takes its salt at Answer from its own copy.
    pub own_salt: bool,
    /// Under late binding, it puts the radius that it claims among the radii of its leaf, and does not test this leaf.
    pub relist: bool,
    /// For each attempt with a pick, the sent score less the true one. Only the plain form's Score clears it.
    pub gains: Vec<i64>,
}

/// (kappa c, pad) with the pad's sign.
fn padded(d: &Derived, kappa: &[i64; 256], c: &[i64; 256], sign: i64) -> Vec<i64> {
    let mut k = glaze::ring::mul_sparse(c, kappa).to_vec();
    k.push(sign * (d.b * d.b - k.iter().map(|v| v * v).sum::<i64>()).isqrt());
    k
}

fn product(k: &[i64], matrix: &[i32], a: &[i64]) -> i128 {
    let row = |i: usize| (0..DIM).map(|j| matrix[i * DIM + j] as i128 * a[j] as i128).sum::<i128>();
    (0..DIM).map(|i| k[i] as i128 * row(i)).sum()
}

/// The direction that gives the highest score, at length 2^13 and rounded, for k of norm from 1 to 2^32.
pub fn best(k: &[i64], matrix: &[i32]) -> [i64; DIM] {
    let turned: Vec<i128> =
        (0..DIM).map(|j| (0..DIM).map(|i| k[i] as i128 * matrix[i * DIM + j] as i128).sum()).collect();
    let norm = turned.iter().map(|x| x * x).sum::<i128>().isqrt();
    core::array::from_fn(|j| (norm - 16384 * turned[j]).div_euclid(2 * norm) as i64)
}

fn regap(d: &Derived, score: i64, x: &mut [i128]) {
    x[at::GAP] = ((score as i128) << 63) + d.half + x[at::RADIUS] * x[at::PRODUCT];
    let (below, above) = (d.tolerance - x[at::GAP], d.tolerance + x[at::GAP]);
    x[at::SQUARES + 16..].copy_from_slice(&squares::rest(below as u128, above as u128));
}

fn lift<T: Copy + Into<i128>>(v: &[T]) -> Vec<Fe> {
    v.iter().map(|&x| Fe::signed(x.into())).collect()
}

impl Cheat {
    pub(crate) fn before_toss(&self, mut all: Vec<Fixed>) -> Vec<Fixed> {
        if let Lie::Stretch(times) = self.lie {
            all.iter_mut().flat_map(|f| &mut f.a).for_each(|x| *x *= times);
        }
        all
    }

    pub(crate) fn twist(&self, mut t: Twist, b: usize, k: usize, party: usize) -> Twist {
        if self.void == Some((b, k, party)) {
            t.rotation.lengthen();
        }
        t
    }

    pub(crate) fn lengthen(&self, masked: &mut [i128]) {
        masked[0] += (self.long_kappa as i128) << 90;
    }

    fn claimed(&self, shell: usize, radius: i64) -> (usize, i64) {
        match self.lie {
            Lie::TopShell => (15, 24 << 12),
            Lie::Radius(r) => (shell, r << 12),
            _ => (shell, radius),
        }
    }

    /// The score that it sends in place of n. It may change the direction.
    pub(crate) fn score(
        &mut self,
        d: &Derived,
        kappa: &[i64; 256],
        c: &[i64; 256],
        twist: &dyn Fn() -> Twist,
        f: &mut Fixed,
        l: &Latent,
        n: i64,
    ) -> i64 {
        let sent = match self.lie {
            Lie::None | Lie::Long | Lie::Carry(_) => n,
            Lie::Shift(s) | Lie::NoGap(s) | Lie::Product(s) | Lie::MaskBit(s) => n + s,
            Lie::Slip(s) => n + s,
            _ => {
                let matrix = twist().matrix();
                let k = padded(d, kappa, c, if self.lie == Lie::PadSign { -1 } else { 1 });
                if self.lie == Lie::LateDirection {
                    f.a = best(&k, &matrix);
                }
                let radius = self.claimed(l.shell, latent::radius(l)).1 as i128;
                ((-d.half - radius * product(&k, &matrix, &f.a) + (1 << 62)) >> 63) as i64
            }
        };
        self.gains.push(sent - n);
        sent
    }

    /// The entries that it proves, or None if it is honest.
    pub(crate) fn entries(
        &self,
        d: &Derived,
        st: &Statement,
        w: &Witness,
        kappa: &[i64; 256],
    ) -> Option<Vec<i128>> {
        if let Lie::None | Lie::Slip(_) = self.lie {
            return None;
        }
        let (shell, radius) = self.claimed(w.shell, w.radius);
        let score = if let Lie::MaskBit(s) = self.lie { w.score - s } else { w.score };
        let mut x = relation::entries(d, *st, Witness { shell, radius, score, ..*w }).0;
        match self.lie {
            Lie::NoGap(_) => {
                x[at::GAP] = 0;
                x[at::SQUARES + 16..]
                    .copy_from_slice(&squares::rest(d.tolerance as u128, d.tolerance as u128));
            }
            Lie::Product(_) => {
                x[at::PRODUCT] = -(((score as i128) << 63) + d.half) / radius as i128;
                regap(d, score, &mut x);
            }
            Lie::Carry(j) => x[at::CARRY] += j as i128,
            Lie::Long => x[at::SQUARES + 18] = -1 << 100,
            Lie::MaskBit(s) => x[at::HALVES] += s as i128 / 2,
            Lie::PadSign => {
                let k = padded(d, kappa, st.c, -1);
                (x[at::PAD], x[at::PRODUCT]) = (k[256] as i128, product(&k, st.rotation, w.a));
                regap(d, score, &mut x);
            }
            _ => {}
        }
        Some(x)
    }

    /// The entries that it proves under late binding, and whether it takes them as good.
    pub(crate) fn late(
        &self,
        d: &Derived,
        st: &Statement,
        w: &Witness,
        kappa: &[i64; 256],
        mut x: Zeroizing<Vec<i128>>,
        good: bool,
    ) -> (Zeroizing<Vec<i128>>, bool) {
        let Some(other) = self.entries(d, st, w, kappa) else { return (x, good) };
        let roots = at::SQUARES + 3..at::SQUARES + 7;
        for i in (LEAF..ENTRIES).filter(|i| !roots.contains(i)) {
            x[i + SHELLS] = other[i];
        }
        if self.relist {
            x[LEAF + w.shell] = other[at::RADIUS];
        }
        (x, true)
    }

    fn drops(&self) -> bool {
        self.off.equations != 0 || self.off.late
    }

    /// The folding with rules left out, or None if all rules hold.
    pub(crate) fn prove(
        &self,
        d: &Derived,
        st: &Statement,
        entries: &[i128],
        w: &Witness,
        masked: &[i128],
        fold: &[Fe],
    ) -> Option<[Fe; FOLD]> {
        if !self.drops() {
            return None;
        }
        let (kappa, sums) = (lift(w.kappa), lift(w.sums));
        Some(relation::lab::prove(d, st, &lift(entries), &kappa, &sums, &lift(masked), fold, self.off))
    }

    /// The point of a check value with rules left out, or None if all rules hold.
    pub(crate) fn point(
        &self,
        d: &Derived,
        st: &Statement,
        masked: &[i128],
        folding: &[Fe; FOLD],
        masks: &[Fe],
        fold: &[Fe],
        kappa: &[Fe],
        sums: &[Fe],
    ) -> Option<Fe> {
        self.drops()
            .then(|| relation::lab::point(d, st, &lift(masked), folding, masks, fold, kappa, sums, self.off))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn best_is_the_rounded_unit_direction() {
        let (matrix, mut d) =
            (latent::twist(&[4; 64], 0, 0, 0).matrix(), glaze::draw::Draw::new("pingo/test", &[]));
        for bits in [12, 16, 27] {
            let k: Vec<i64> = (0..DIM).map(|_| d.below(2 << bits) as i64 - (1 << bits)).collect();
            let turned = |j: usize| (0..DIM).map(|i| k[i] as f64 * matrix[i * DIM + j] as f64).sum::<f64>();
            let (a, norm) = (best(&k, &matrix), (0..DIM).map(|j| turned(j).powi(2)).sum::<f64>().sqrt());
            assert!((0..DIM).all(|j| (a[j] as f64 + 8192.0 * turned(j) / norm).abs() < 0.500_001));
        }
    }
}
