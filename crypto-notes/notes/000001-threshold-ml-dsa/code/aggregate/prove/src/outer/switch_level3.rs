//! The ring switch of the form near category 3 (two-layer-variants.md, section 2, steps 3, 4 and 7).
//!
//! Its Keccak layers run over E' = `K[Z]`/(Z^3 + Z + 1) and end with a point rho and the 64 slices s_z = sum_y eq(rho, y)
//! bit_z(W_y) in E'. With sigma the Frobenius of E', u_i = sum_z X^z sigma^i(s_z) = sum_y eq(sigma^i(rho), y) W_y,
//! since the bits are fixed by sigma. Each u_i has three limbs in K, which are claims on W, linear over K. delta
//! batches them: T_bits = sum_(i<64, l<3) eq(delta, i + 64 l) limb_l(u_i), whose weight Phi(eq(rho, y)) is the image of
//! a map Phi from E' to E that is linear over GF(2).
use super::transcript::Prover;
use crate::outer::bit_linear::bit_t_rev;
use crate::outer::bit_linear::byte_t;
use crate::outer::field::*;
use crate::outer::simd::*;
use aggregate_simd::isa::*;
use rayon::prelude::*;

/// E'.
pub type E2 = gf192::outer::field::E;
/// Eight elements of E'.
pub type E28 = gf192::outer::simd::E8;
/// Words of an element of E'.
pub const ED2: usize = gf192::outer::field::ED;
// E' has one word fewer than E, and the two builds share their digests.
const _: () = assert!(ED2 + 1 == ED && gf192::outer::keccak::HW == crate::outer::keccak::HW);
/// Coordinates of delta: 64 claims a limb, padded to a power of two.
pub const ND: usize = (64 * ED2).next_power_of_two().trailing_zeros() as usize;
/// The index of the claim on limb t of u_i.
#[inline(always)]
pub const fn claim_index(i: usize, t: usize) -> usize {
    i + 64 * t
}
/// Z^3 in E' as limbs: Z + 1.
fn modulus() -> [u64; ED2] {
    let mut y = E2::basis(ED2 - 1).mul_y();
    crate::outer::arr::from_fn(|i| core::mem::take(&mut y.0[i]))
}

/// Phi, applied to eight elements at once by affine byte maps.
pub struct Phi {
    m: Vec<[__m512i; ED]>,
}
impl Phi {
    /// The map e -> sum eq(delta, i + 64 t) limb_t(sigma^i(e)).
    pub fn new(delta: &[E]) -> Phi {
        assert_eq!(delta.len(), ND);
        let eqd = eq_table(delta);
        let f = |e: E2| -> E {
            let mut x = e;
            let mut o = E::ZERO;
            for i in 0..64 {
                for t in 0..ED2 {
                    o += eqd[claim_index(i, t)].mul_k(x.0[t])
                }
                x = x.sq()
            }
            o
        };
        let m = (0..8 * ED2)
            .map(|k| {
                let img: [E; 8] = crate::outer::arr::from_fn(|lane| {
                    let b = 7 - lane;
                    let mut e = E2::ZERO;
                    e.0[k / 8] = 1u64 << (8 * (k % 8) + b);
                    f(e)
                });
                E8::from_slice(&img).0.map(|x| bit_t_rev(byte_t(x.0)))
            })
            .collect();
        Phi { m }
    }
    /// Phi of eight elements.
    #[inline]
    pub fn apply(&self, x: &E28) -> E8 {
        // SAFETY: the transmute turns limbs of E' into words of one size, and every bit pattern is a value of both; the
        // intrinsics are safe wrappers.
        unsafe {
            let t: [u64; 8 * ED2] = core::mem::transmute(x.0.map(|k| byte_t(k.0)));
            let mut acc = [_mm512_setzero_si512(); ED];
            for k in 0..8 * ED2 {
                let a = _mm512_set1_epi64(t[k] as i64);
                for l in 0..ED {
                    acc[l] = _mm512_xor_si512(acc[l], _mm512_gf2p8affine_epi64_epi8::<0>(a, self.m[k][l]))
                }
            }
            E8(acc.map(|v| K8(byte_t(v))))
        }
    }
}
/// Adds Phi(eq(rho, y)) to entry y of out, for each y.
pub fn weights(rho: &[E2], delta: &[E], out: &mut [E8]) {
    assert_eq!(out.len() << 3, 1 << rho.len());
    let phi = Phi::new(delta);
    let eq = gf192::outer::simd::eq_table8(rho, E2::ONE);
    out.par_chunks_mut(64).zip(eq.par_chunks(64)).for_each(|(o, e)| {
        for (o, e) in o.iter_mut().zip(e) {
            *o += phi.apply(e)
        }
    });
}
/// Phi(eq(rho, .)) at a point p of E^mu: the 64 conjugates of rho, eight at a time, with the products taken in `E[Z]`
/// modulo Z^3 + Z + 1.
pub fn weight_at(rho: &[E2], delta: &[E], p: &[E]) -> E {
    assert_eq!(rho.len(), p.len());
    let (mu, q) = (rho.len(), modulus());
    let eqd = eq_table(delta);
    let mut ct = vec![[[0u64; 64]; ED2]; mu];
    for k0 in (0..mu).step_by(8) {
        let mut v = E28::from_slice(
            &(0..8).map(|j| if k0 + j < mu { rho[k0 + j] } else { E2::ZERO }).collect::<Vec<_>>(),
        );
        for i in 0..64 {
            for t in 0..ED2 {
                let a = v.0[t].to_array();
                for j in 0..8.min(mu - k0) {
                    ct[k0 + j][t][i] = a[j]
                }
            }
            v = v.sq();
        }
    }
    let (one, q8) = (E8::splat(E::ONE), q.map(K8::splat));
    let p1: Vec<E8> = p.iter().map(|&x| E8::splat(E::ONE + x)).collect();
    let mut total = E8W::zero();
    for i0 in (0..64).step_by(8) {
        let mut x: [E8; ED2] = crate::outer::arr::from_fn(|t| if t == 0 { one } else { E8::zero() });
        for k in 0..mu {
            let a: [K8; ED2] = crate::outer::arr::from_fn(|t| K8::load(&ct[k][t][i0..]));
            let f0 = p1[k] + E8::from_k8(a[0]);
            let mut w = [E8W::zero(); 5];
            for t in 0..ED2 {
                w[t] += x[t].mul_wide(f0);
                for u in 1..ED2 {
                    w[t + u] += x[t].mul_k_wide(a[u])
                }
            }
            let mut r = [E8::zero(); 5];
            for d in 0..2 * ED2 - 1 {
                r[d] = w[d].reduce()
            }
            for d in (ED2..2 * ED2 - 1).rev() {
                let h = r[d];
                for t in 0..ED2 {
                    if q[t] != 0 {
                        r[d - ED2 + t] += h.mul_k(q8[t])
                    }
                }
            }
            x = crate::outer::arr::from_fn(|t| r[t]);
        }
        for t in 0..ED2 {
            total += x[t].mul_wide(E8::from_slice(&eqd[claim_index(i0, t)..claim_index(i0, t) + 8]))
        }
    }
    total.reduce().hsum()
}

/// The point (z, z^2, z^4, ...) of mu coordinates.
pub fn sample_point(z: E, mu: usize) -> Vec<E> {
    (0..mu).map(|k| z.frob(k)).collect()
}
/// The sample that fixes one codeword of level 0's list (step 2), as the prover holds it.
pub struct Sample {
    /// The point.
    pub zs: Vec<E>,
    /// eq(point, .), for the weight.
    pub eq: Vec<E8>,
}
/// Draws z after the root and sends W~ at the point.
pub fn sample(w: &[u64], tr: &mut Prover) -> Sample {
    let mu = w.len().trailing_zeros() as usize;
    let zs = sample_point(tr.chal(), mu);
    let eq = eq_table8(&zs, E::ONE);
    let v = eq
        .par_chunks(64)
        .zip(w.par_chunks(512))
        .map(|(e, w)| {
            let mut s = E8W::zero();
            for (e, w) in e.iter().zip(w.as_chunks::<8>().0.iter()) {
                s += e.mul_k_wide(K8::load(w))
            }
            s
        })
        .reduce(E8W::zero, |a, b| a + b)
        .reduce()
        .hsum();
    tr.send_e(&[v]);
    Sample { zs, eq }
}
impl Sample {
    /// Adds m eq(point, y) to a dense weight.
    pub fn add_weight(&self, m: E, out: &mut [E8]) {
        let m = E8::splat(m);
        out.par_chunks_mut(64).zip(self.eq.par_chunks(64)).for_each(|(o, e)| {
            for (o, e) in o.iter_mut().zip(e) {
                *o += *e * m
            }
        });
    }
}

// The circuits' ledger counts delta's coordinates as this does.
const _: () = assert!(ND == super::ledger::SWITCH_ND);
