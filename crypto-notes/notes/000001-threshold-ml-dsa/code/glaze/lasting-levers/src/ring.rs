//! The ring Z[X]/(X^256 + 1) modulo Q and modulo P. A list of 256 c values is c elements in a row.
use crate::class::Class;
use crate::lanes;
use crate::params::DEGREE as N;
use crate::zq::four::{self, Four, LANES};
use crate::zq::many::{self, Start};
use crate::zq::{Q, Zq};
use core::hint::black_box;
use moulin_core::field::{Fp, P};
use moulin_core::ntt;
use moulin_core::secret::Secret;
use moulin_mpc::ring::I192;

/// psi = 5^((Q - 1)/512), a root of order 512 modulo Q.
const PSI: I192 = I192([0x96b7_48fe_1bce_99e2, 0x7834_d25b_63e3_6f53, 3]);
/// The inverses of psi and of 256 modulo Q.
const OVER_PSI: I192 = I192([0xd7e7_c42e_aee0_715a, 0xd23f_726a_797f_0b39, 5]);
const OVER_N: I192 = I192([0xffff_ffff_ffff_d829, 0xefff_ffff_ffff_ffff, 15]);
/// The most products that one lazy sum holds.
const RUN: usize = 64;
/// -Q modulo P.
const MINUS_Q: Fp = Fp::residue(7_137_273_400_308);

/// first, first x, first x^2 and so on, each in all lanes.
fn powers(first: Zq, x: Zq) -> Vec<Four> {
    let (mut out, mut power) = (Vec::with_capacity(N), first);
    for _ in 0..N {
        out.push(Four::of(&[power; LANES]));
        power = power * x;
    }
    out
}

/// The butterflies on the values at j and j + len. Eight layers leave limbs below 2^32.
#[inline(always)]
fn butterfly(x: &mut [Four], j: usize, len: usize, root: &Four) {
    (x[j], x[j + len]) = x[j].both(&x[j + len].times(root));
}

/// Coefficients to values at the roots modulo Q, element by element. Value i is that at psi^(2 rev(i) + 1). Four
/// elements go side by side.
pub fn forward(x: &mut [Zq]) {
    let (roots, mut four) = (powers(Zq::ONE, Zq::from_big(PSI)), Secret::new(vec![Four::ZERO; N]));
    for g in 0..x.len().div_ceil(LANES * N) {
        for i in 0..N {
            four[i] = Four::gather(x, LANES * N * g + i, N);
        }
        let (mut len, mut k) = (N / 2, 1u8);
        while len >= 1 {
            for block in 0..N / (2 * len) {
                for j in 2 * len * block..2 * len * block + len {
                    butterfly(&mut four, j, len, &roots[k.reverse_bits() as usize]);
                }
                k = k.wrapping_add(1);
            }
            len /= 2;
        }
        for i in 0..N {
            four[i].scatter(x, LANES * N * g + i, N);
        }
    }
}

/// The inverse: the cyclic transform on psi^-2, which takes its input in the order of rev, and then psi^-i / 256.
pub fn backward(x: &mut [Zq]) {
    let (back, mut four) = (Zq::from_big(OVER_PSI), Secret::new(vec![Four::ZERO; N]));
    let (roots, scales) = (powers(Zq::ONE, back), powers(Zq::from_big(OVER_N), back));
    for g in 0..x.len().div_ceil(LANES * N) {
        for i in 0..N {
            four[i] = Four::gather(x, LANES * N * g + i, N);
        }
        let mut len = 1;
        while len < N {
            for block in 0..N / (2 * len) {
                for j in 0..len {
                    butterfly(&mut four, 2 * len * block + j, len, &roots[j * (N / len)]);
                }
            }
            len *= 2;
        }
        for i in 0..N {
            four[i].times(&scales[i]).scatter(x, LANES * N * g + i, N);
        }
    }
}

/// The slots of elements with integer coefficients.
pub fn slots(x: &[i64]) -> Secret<Vec<Fp>> {
    let mut out = Secret::new(vec![Fp::ZERO; x.len()]);
    for i in 0..x.len() {
        // 2^20 P lies above 2^63.
        out[i] = Fp::reduce_wide((x[i] as i128).wrapping_add((P as i128) << 20) as u128);
    }
    ntt::forward_each(&mut out);
    out
}

/// The elements modulo P with these slots.
pub fn from_slots(w: &[Fp]) -> Secret<Vec<Fp>> {
    let mut out = Secret::new(w.to_vec());
    ntt::inverse_each(&mut out);
    out
}

/// For public weights w on slots, the centred integers phi with <phi, v> = <w, slots(v)> modulo P for each integer
/// vector v. They are Unslot(w) with X turned into 1/X.
pub fn functional(w: &[Fp]) -> Vec<i64> {
    let (u, n, mut out) = (from_slots(w), Fp::residue(N as u64), vec![0; w.len()]);
    for i in 0..w.len() {
        let value = if i % N == 0 { u[i] } else { -u[i + N - 2 * (i % N)] };
        out[i] = (value * n).centred();
    }
    out
}

/// Each element with X turned into 1/X.
fn flip(x: &[Zq]) -> Vec<Zq> {
    let mut out = vec![Zq::ZERO; x.len()];
    for i in 0..x.len() {
        out[i] = if i % N == 0 { x[i] } else { -x[i + N - 2 * (i % N)] };
    }
    out
}

/// The public vectors a_j of a session, as values at the roots.
pub struct Vectors {
    samples: usize,
    rank: usize,
    /// The values 4 g to 4 g + 3 of entry u of a_j stand at (g samples + j) rank + u.
    hat: Vec<Four>,
}

impl Vectors {
    /// The vectors of a rank up to 64, from the store's name, the class and sid.
    pub fn new(store: &[u8; 64], class: Class, sid: &[u8; 64], samples: usize, rank: usize) -> Vectors {
        let (mut hat, size) = (vec![Four::ZERO; N / LANES * samples * rank], N * rank);
        let mut drawn = vec![Zq::ZERO; lanes::LANES * size];
        for run in 0..samples.div_ceil(lanes::LANES) {
            let (first, mut starts) = (lanes::LANES * run, Vec::with_capacity(lanes::LANES));
            for j in first..first + lanes::LANES {
                if j < samples {
                    starts.push(Start::new(
                        None,
                        "glaze-levers/vector",
                        store,
                        &[&[class.number()], sid, &(j as u16).to_le_bytes()],
                    ));
                }
            }
            many::fill(&starts, size, &mut drawn);
            for l in 0..starts.len() {
                for g in 0..N / LANES {
                    for u in 0..rank {
                        let from = l * size + LANES * rank * g + u;
                        hat[(g * samples + first + l) * rank + u] = Four::gather(&drawn, from, rank);
                    }
                }
            }
        }
        Vectors { samples, rank, hat }
    }

    /// Group g of all entries of a_j.
    fn at(&self, g: usize, j: usize) -> &[Four] {
        let from = (g * self.samples + j) * self.rank;
        &self.hat[from..from + self.rank]
    }

    /// The values at the roots of <a_j, x> for all j, from those of x.
    pub fn inner(&self, x: &[Zq]) -> Secret<Vec<Zq>> {
        let mut out = Secret::new(vec![Zq::ZERO; N * self.samples]);
        let mut here = Secret::new(vec![Four::ZERO; self.rank]);
        for g in 0..N / LANES {
            for u in 0..self.rank {
                here[u] = Four::at(x, N * u + LANES * g);
            }
            for j in 0..self.samples {
                four::products(self.at(g, j), &here).scatter(&mut out, N * j + LANES * g, 1);
            }
        }
        out
    }

    /// The same of a_j^T t a_k for each product [j, k], where t is symmetric and given by its upper triangle by rows.
    pub fn bilinear(&self, t: &[Zq], products: &[[usize; 2]]) -> Secret<Vec<Zq>> {
        let (k, mut out) = (self.rank, Secret::new(vec![Zq::ZERO; N * products.len()]));
        // A sample that leads a cross takes all of t a_j. A square alone takes the triangle, at half the work.
        let mut leads = vec![false; self.samples];
        for p in 0..products.len() {
            leads[products[p][0]] |= products[p][0] != products[p][1];
        }
        let (mut whole, mut half) =
            (Secret::new(vec![Four::ZERO; k * k]), Secret::new(vec![Four::ZERO; k * k]));
        let mut rows = Secret::new(vec![Four::ZERO; k * self.samples]);
        for g in 0..N / LANES {
            let mut at = 0;
            for u in 0..k {
                for v in u..k {
                    let value = Four::at(t, N * at + LANES * g);
                    (whole[k * u + v], whole[k * v + u]) = (value, value);
                    half[k * u + v] = if v == u { value } else { value.twice() };
                    at += 1;
                }
            }
            for j in 0..self.samples {
                let a = self.at(g, j);
                for u in 0..k {
                    rows[k * j + u] = if leads[j] {
                        four::products(a, &whole[k * u..])
                    } else {
                        four::products(&a[u..], &half[k * u + u..])
                    };
                }
            }
            for p in 0..products.len() {
                let value = four::products(self.at(g, products[p][1]), &rows[k * products[p][0]..]);
                value.scatter(&mut out, N * p + LANES * g, 1);
            }
        }
        out
    }

    /// For public weights g on the coefficients of all samples, the weights on the coefficients of x of the sum over
    /// j of <g_j, <a_j, x>>.
    pub fn adjoint(&self, weights: &[Zq]) -> Vec<Zq> {
        let (mut turned, mut out) = (flip(weights), vec![Zq::ZERO; N * self.rank]);
        let mut here = vec![Four::ZERO; self.samples];
        forward(&mut turned);
        for g in 0..N / LANES {
            for j in 0..self.samples {
                here[j] = Four::at(&turned, N * j + LANES * g);
            }
            for u in 0..self.rank {
                for run in 0..self.samples.div_ceil(RUN) {
                    let mut sums = four::Sums::ZERO;
                    for j in RUN * run..RUN * (run + 1) {
                        if j < self.samples {
                            sums.add_product(&here[j], &self.at(g, j)[u]);
                        }
                    }
                    let part = sums.reduce().residues();
                    for l in 0..LANES {
                        out[N * u + LANES * g + l] += part[l];
                    }
                }
            }
        }
        backward(&mut out);
        flip(&out)
    }
}

/// floor(2^bits x / Q), in fixed time, for bits up to 52.
pub fn top(x: Zq, bits: u32) -> u64 {
    // The quotient by 2^132 is the result or one less.
    let whole = x.value().shl(bits);
    let more = whole.shr(132).0[0].wrapping_add(1);
    more.wrapping_add(black_box(whole.sub(Q.mul_u64(more)).sign()))
}

/// The slots of Q times these carries, element by element.
pub fn carried(carries: &[u64]) -> Vec<Fp> {
    let mut out = Vec::with_capacity(carries.len());
    for i in 0..carries.len() {
        out.push(-(Fp::reduce(carries[i]) * MINUS_Q));
    }
    ntt::forward_each(&mut out);
    out
}
