//! The binding sample and the ring switch from the field of the Keccak layers (variants, section 2, steps 2,
//! 4 and 7).

use crate::E;
use crate::Error;
use crate::field::eq;
use crate::field::eq_at;
use crate::field::pow_point;
use crate::forms::level3::rounds::Rounds;
use crate::subfield::Fe;
use alloc::vec::Vec;

/// The coordinates of delta.
const ND: usize = 8;
const D: usize = 4;
/// The field of the Keccak layers.
pub(crate) type Small = E<3>;

/// Step 2.
pub(crate) fn binding_sample(tr: &mut Rounds) -> Result<(E<D>, E<D>), Error> {
    let z = tr.chale();
    Ok((z, tr.read_e()?))
}

/// The weight of the sample at the final point.
pub(crate) fn sample_term(z: E<D>, p: &[E<D>]) -> E<D> {
    eq(&pow_point(z, p.len()), p)
}

/// delta and the point rp.
#[derive(Clone, Debug)]
pub struct SwitchWeight {
    pub delta: Vec<E<D>>,
    pub rho: Vec<Small>,
}

/// Step 4.
pub(crate) fn t_rs(tr: &mut Rounds, rho: &[Small], slices: &[Small]) -> Result<(E<D>, SwitchWeight), Error> {
    if slices.len() != 64 {
        return Err(Error::Encoding);
    }
    let delta: Vec<E<D>> = (0..ND).map(|_| tr.chale()).collect();
    let ed = <Small as Fe>::ED;
    let mut s: Vec<Small> = slices.to_vec();
    let mut trs = E::<D>::ZERO;
    for i in 0..64 {
        let mut u = <Small as Fe>::ZERO;
        for (z, sz) in s.iter().enumerate() {
            u += sz.mul_k(1u64 << z)
        }
        for t in 0..ed {
            trs += eq_at(&delta, i + 64 * t).mul_k(u.coord(t))
        }
        for sz in s.iter_mut() {
            *sz = sz.sq()
        }
    }
    Ok((trs, SwitchWeight { delta, rho: rho.to_vec() }))
}

impl SwitchWeight {
    /// The weight of T_bits at the final point.
    pub(crate) fn a_at(&self, p: &[E<D>]) -> E<D> {
        debug_assert_eq!(p.len(), self.rho.len());
        let ed = <Small as Fe>::ED;
        let mut rho: Vec<Small> = self.rho.clone();
        let mut out = E::<D>::ZERO;
        for i in 0..64 {
            let mut acc: Vec<E<D>> = alloc::vec![E::ZERO; ed];
            acc[0] = E::ONE;
            for (r, &pk) in rho.iter().zip(p) {
                let mut fac: Vec<E<D>> = (0..ed).map(|t| E::from_k(r.coord(t))).collect();
                fac[0] += E::ONE + pk;
                acc = tensor_mul(&acc, &fac);
            }
            for t in 0..ed {
                out += eq_at(&self.delta, i + 64 * t) * acc[t]
            }
            for r in rho.iter_mut() {
                *r = r.sq()
            }
        }
        out
    }
}

/// The product modulo Z^3 + Z + 1.
fn tensor_mul(a: &[E<D>], b: &[E<D>]) -> Vec<E<D>> {
    let n = a.len();
    let mut c = alloc::vec![E::<D>::ZERO; 2 * n - 1];
    for i in 0..n {
        for j in 0..n {
            c[i + j] += a[i] * b[j]
        }
    }
    let (h4, h3) = (c[4], c[3]);
    let (c0, c1, c2) = (c[0] + h3, c[1] + h3 + h4, c[2] + h4);
    alloc::vec![c0, c1, c2]
}
