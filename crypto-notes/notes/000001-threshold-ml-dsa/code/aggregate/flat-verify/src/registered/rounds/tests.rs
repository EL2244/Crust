//! Tests of the registered form's weights, and of its kernels on tree 0 against their plain forms.
use super::*;
use core::array::from_fn;

/// A linear congruential source of test values, or of the largest value below each bound when `top` is set.
struct Draws {
    state: u64,
    top: bool,
}
impl Draws {
    fn below(&mut self, m: u64) -> u64 {
        self.state = self.state.wrapping_mul(0x5851_f42d_4c95_7f2d).wrapping_add(1);
        if self.top { m - 1 } else { (self.state >> 11) % m }
    }
    fn f(&mut self, count: usize) -> Vec<F> {
        let one = |_| F(from_fn(|_| self.below(fq::Q.into()) as u32));
        (0..count).map(one).collect()
    }
    fn fp(&mut self, count: usize) -> Vec<Fp> {
        let one = |_| Fp(from_fn(|_| self.below(fp::P)));
        (0..count).map(one).collect()
    }
}
/// Leaves, weights and points for the kernels.
type Inputs = (Vec<Leaf>, Vec<F>, Vec<F>, Vec<Fp>, Vec<Fp>);
fn inputs(top: bool) -> Inputs {
    let mut d = Draws { state: 7, top };
    let leaf =
        |_| Leaf { ring: from_fn(|_| d.below(fq::Q.into()) as u32), digest: from_fn(|_| d.below(fp::P)) };
    ((0..60).map(leaf).collect(), d.f(RING_COLUMNS), d.f(20), d.fp(64), d.fp(20))
}
#[test]
fn the_plain_forms_follow_the_text() {
    let (leaves, weights, z, halves, y) = inputs(false);
    let (leaf, x, w) = (&leaves[3], leaves[3].ring[5], leaves[3].digest[5]);
    let fold: F = weights.iter().zip(leaf.ring).map(|(w, x)| *w * F::base(x)).sum();
    assert_eq!(plain::ring_leaves(&leaves, &weights)[3], fold);
    let half = |x: &[u64]| -> Fp { halves.iter().zip(x).map(|(w, x)| *w * Fp::base(*x)).sum() };
    let fold = half(&leaf.digest[..64]) + half(&leaf.digest[64..]).times_x();
    assert_eq!(plain::digest_leaves(&leaves, &halves)[3], fold);
    let factor = |(b, z): (usize, &F)| F::ONE - *z + z.scale(fq::powq(x, 1 << b));
    assert_eq!(plain::ring_powers(&[x], &z), [z.iter().enumerate().map(factor).fold(F::ONE, |a, b| a * b)]);
    let step = |(a, x): (Fp, Fp), z: &Fp| (a * (Fp::ONE - *z + *z * x), x * x);
    assert_eq!(plain::digest_powers(&[w], &y), [y.iter().fold((Fp::ONE, Fp::base(w)), step).0]);
}
#[cfg(feature = "vector")]
fn forms_agree<W: crate::words::Words>(top: bool) {
    use crate::fields8::{F8, Fp8};
    let (leaves, weights, z, halves, y) = inputs(top);
    let at: Vec<u32> = leaves.iter().map(|l| l.ring[5]).collect();
    assert_eq!(quick::ring_leaves_in::<W>(&leaves, &weights), plain::ring_leaves(&leaves, &weights));
    assert_eq!(quick::ring_powers_in::<W>(&at, &z), plain::ring_powers(&at, &z));
    let at: Vec<u64> = leaves.iter().map(|l| l.digest[5]).collect();
    assert_eq!(quick::digest_leaves_in::<W>(&leaves, &halves), plain::digest_leaves(&leaves, &halves));
    assert_eq!(quick::digest_powers_in::<W>(&at, &y), plain::digest_powers(&at, &y));
    let slots = Draws { state: 8, top }.f(256);
    let more = F8([W::splat(2 * fq::Q as u64); fq::DEGREE]);
    let entry = |s: usize| F8::new(|l| slots[32 * l + s]).plus(more);
    let om: Vec<F8<W>> = (0..32).map(entry).collect();
    let want = slots.iter().zip(fq::eq_table(&z[..8]));
    assert_eq!(quick::transform_at(&om, &z[..8]), want.map(|(a, b)| *a * b).sum());
    let most = (1 << 44) - 1;
    let x = Fp8([W::splat(most); fp::DEGREE]);
    let want = Fp([most % fp::P; fp::DEGREE]);
    assert_eq!(x.mul(&x).reduced().elements(), [want * want; 8]);
}
#[cfg(feature = "vector")]
#[test]
fn the_two_forms_agree() {
    for top in [false, true] {
        forms_agree::<crate::words::Plain>(top);
        forms_agree::<crate::words::Best>(top);
        let z = inputs(top).2;
        let (rho, xu) = (from_fn(|k| z[k]), from_fn(|k| z[8 + k]));
        let (a, b) = (quick::Transform::new(&rho, &xu), plain::Transform::new(&rho, &xu));
        assert_eq!((a.total(), a.at(&z[12..])), (b.total(), b.at(&z[12..])))
    }
}
/// Checks the column weights `fw` of step 5 of the registered appendix and the batch by powers of a step.
#[test]
fn the_weights_follow_the_text() {
    let mut d = Draws { state: 9, top: false };
    let (batch, point) = (d.f(KEY_VALUES), d.f(2));
    let mut rows = vec![batch[6]; ROWS];
    for k in 0..6 {
        for m in 0..5 {
            rows[5 * k + m] = batch[m] * F::power_of_x(k)
        }
        rows[30 + k] = batch[5] * F::power_of_x(k)
    }
    let weights = column_weights(&from_fn(|m| batch[m]), &point);
    for (c, w) in weights.iter().enumerate() {
        assert_eq!(*w, rows[c / 4] * fq::eq_table(&point)[c % 4])
    }
    let [step, a, b] = from_fn(|m| batch[m]);
    assert_eq!(by_powers(F::ZERO, step, &[a, b]), step * a + step * step * b);
}
