//! The insiders: they read messages, average, round, solve a linear system and sign.
use crate::signer::{Challenge, Public, inverse};
use crate::{K, L, Pair, SET, TAU, VecK, VecL};
use mldsa::encode::{SecretParts, sk_encode};
use mldsa::params::{MAX_K, MAX_L};
use mldsa::ring::{
    Q, SignedPoly, add_product, centred, challenge_times, intt, lifted, mul, ntt, sub, sub_assign,
    sub_product, vector_intt, vector_norm, vector_ntt,
};
use mldsa::round::power2rounds;

/// From the honest party's two messages w and z, the vector y + c s over the integers, with y the honest nonce piece.
/// The first part x1 is z plus c times the insiders' weighted shares. The second is w - (A x1 - c t).
pub fn unmask(
    public: &Public,
    t_hat: &VecK,
    own_hat: &VecL,
    challenge: &Challenge,
    w: &VecK,
    z: &VecL,
) -> Pair {
    let mut z_hat = *z;
    vector_ntt(&mut z_hat, L);
    for s in 0..L {
        add_product(&mut z_hat[s], &challenge.c_hat, &own_hat[s]);
    }
    let mut estimate = [[0; 256]; K];
    public.a.times_ntt(&z_hat, &mut estimate);
    let mut x = Pair { one: [[0; 256]; L], two: [[0; 256]; K] };
    for r in 0..K {
        sub_product(&mut estimate[r], &challenge.c_hat, &t_hat[r]);
        intt(&mut estimate[r]);
        let mut gap = w[r];
        sub_assign(&mut gap, &estimate[r]);
        x.two[r] = centred(&gap);
    }
    vector_intt(&mut z_hat, L);
    x.one = z_hat.map(|p| centred(&p));
    x
}

/// The sums of c* x over the responses seen.
#[derive(Clone)]
pub struct Sums {
    /// The number of responses.
    pub count: u64,
    /// The L sums that face s1, then the K sums that face s2.
    pub sum: [[i64; 256]; L + K],
}

impl Default for Sums {
    fn default() -> Sums {
        Sums { count: 0, sum: [[0; 256]; L + K] }
    }
}

impl Sums {
    /// Adds c* x, where c*(X) = c(1/X).
    pub fn absorb(&mut self, challenge: &Challenge, x: &Pair) {
        let mut conjugate = [0; 256];
        conjugate[0] = challenge.c[0];
        for e in 1..256 {
            conjugate[256 - e] = sub(0, challenge.c[e]);
        }
        for (sum, part) in self.sum.iter_mut().zip(x.one.iter().chain(&x.two)) {
            let product = challenge_times(&conjugate, part);
            for j in 0..256 {
                sum[j] += product[j] as i64;
            }
        }
        self.count += 1;
    }

    /// Adds the sums of another run.
    pub fn merge(&mut self, other: &Sums) {
        self.count += other.count;
        for i in 0..L + K {
            for j in 0..256 {
                self.sum[i][j] += other.sum[i][j];
            }
        }
    }

    /// The estimate of coefficient j of element i of the key.
    pub fn mean(&self, i: usize, j: usize) -> f64 {
        self.sum[i][j] as f64 / (TAU as f64 * self.count as f64)
    }

    /// The estimate of s2, rounded.
    pub fn rounded(&self) -> [SignedPoly; K] {
        std::array::from_fn(|r| std::array::from_fn(|j| self.mean(L + r, j).round() as i32))
    }
}

/// Solves L equations in L unknowns modulo q, given as rows with the right side last.
fn eliminate(m: &mut [[u32; L + 1]; L]) -> Option<[u32; L]> {
    for column in 0..L {
        let pivot = (column..L).find(|&r| m[r][column] != 0)?;
        m.swap(column, pivot);
        let factor = inverse(m[column][column]);
        m[column] = m[column].map(|x| mul(x, factor));
        for r in (0..L).filter(|&r| r != column) {
            let (times, row) = (m[r][column], m[column]);
            for s in 0..L + 1 {
                m[r][s] = sub(m[r][s], mul(times, row[s]));
            }
        }
    }
    Some(m.map(|row| row[L]))
}

/// Solves A s1 = t - s2 on all rows but one, root by root. It gives the stock secret key if s1 and t - A s1 are short.
/// Five right elements of the guess at s2 suffice.
pub fn solve(public: &Public, guess: &[SignedPoly; K]) -> Option<Vec<u8>> {
    let mut right = public.t;
    for r in 0..K {
        sub_assign(&mut right[r], &lifted(&guess[r].map(|x| x.clamp(-4, 4))));
        ntt(&mut right[r]);
    }
    for left_out in 0..K {
        let mut s1 = [[0; 256]; MAX_L];
        let solved = (0..256).all(|j| {
            let mut m = [[0; L + 1]; L];
            for (row, r) in m.iter_mut().zip((0..K).filter(|&r| r != left_out)) {
                *row = std::array::from_fn(|s| if s < L { public.a.rows[r][s][j] } else { right[r][j] });
            }
            eliminate(&mut m).map(|x| (0..L).for_each(|s| s1[s][j] = x[s])).is_some()
        });
        vector_intt(&mut s1, L);
        if !solved || vector_norm(&s1, L) > 4 {
            continue;
        }
        let (mut s2, mut t0, mut image) = ([[0; 256]; MAX_K], [[0; 256]; MAX_K], [[0; 256]; K]);
        public.a.times(&s1, &mut image);
        for r in 0..K {
            s2[r] = public.t[r];
            sub_assign(&mut s2[r], &image[r]);
            t0[r] = lifted(&power2rounds(&public.t[r]).1);
        }
        if vector_norm(&s2, K) <= 4 {
            let mut sk = vec![0; SET.sk_len()];
            sk_encode(
                SET,
                &SecretParts { rho: public.rho, key: [0; 32], tr: public.tr, s1, s2, t0 },
                &mut sk,
            );
            return Some(sk);
        }
    }
    None
}

/// A signature on any message under the recovered key, by the stock signer.
pub fn forge(sk: &[u8], message: &[u8], rnd: &[u8; 32]) -> Vec<u8> {
    let mut sig = vec![0; SET.sig_len()];
    assert!(mldsa::sign::sign(SET, sk, b"", message, rnd, &mut sig));
    sig
}

const _: () = assert!(Q == 8380417);
