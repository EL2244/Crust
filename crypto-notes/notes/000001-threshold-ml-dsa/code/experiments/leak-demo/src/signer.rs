//! The strawman: a dealt key in Shamir shares modulo q, local nonce pieces, an open commitment and no rejection.
use crate::{K, L, Pair, SET, VecK, VecL};
use mldsa::encode::sk_decode;
use mldsa::hash;
use mldsa::keccak::Xof;
use mldsa::ring::{
    Matrix, Poly, Q, add, add_assign, centred, lifted, mul, multiply_out, ntt, scale, sub, vector_ntt,
};
use mldsa::round::high_bits;
use mldsa::sample::{challenge, expand_a, uniform};
use mldsa::sign::keygen;
use mldsa::verify::PublicKey;

/// What all parties know.
pub struct Public {
    /// The stock public key.
    pub pk: Vec<u8>,
    /// The same key, expanded.
    pub key: PublicKey,
    /// The seed of the matrix.
    pub rho: [u8; 32],
    /// The matrix A.
    pub a: Matrix,
    /// The vector t = A s1 + s2 with its low bits, which the group publishes.
    pub t: VecK,
    /// The hash of the public key.
    pub tr: [u8; 64],
}

/// x to the power q - 2, which is the inverse of a nonzero x modulo q.
pub fn inverse(x: u32) -> u32 {
    let (mut result, mut base, mut e) = (1, x, Q - 2);
    while e > 0 {
        if e & 1 == 1 {
            result = mul(result, base);
        }
        base = mul(base, base);
        e >>= 1;
    }
    result
}

/// Makes a stock key and deals s1 in T-of-N Shamir shares, party i at the point i + 1. It also gives the key, against
/// which an experiment measures its error.
pub fn deal(t: usize, n: usize, seed: &[u8; 32]) -> (Public, Vec<VecL>, Pair) {
    let (mut pk, mut sk) = (vec![0; SET.pk_len()], vec![0; SET.sk_len()]);
    assert!(keygen(SET, seed, &mut pk, &mut sk));
    let parts = sk_decode(SET, &sk);
    let a = expand_a(SET, &parts.rho);
    let mut vector = [[0; 256]; K];
    a.times(&parts.s1, &mut vector);
    let mut key = Pair { one: [[0; 256]; L], two: [[0; 256]; K] };
    for r in 0..K {
        add_assign(&mut vector[r], &parts.s2[r]);
        key.two[r] = centred(&parts.s2[r]);
    }
    let mut stream = Xof::labelled(b"leak-demo/deal").with(seed).finish();
    let mut shares = vec![[[0; 256]; L]; n];
    for s in 0..L {
        key.one[s] = centred(&parts.s1[s]);
        // Horner's rule, from the highest coefficient of the sharing polynomial down to the secret.
        for degree in (0..t).rev() {
            let coefficient = if degree == 0 { parts.s1[s] } else { uniform(&mut stream) };
            for i in 0..n {
                scale(&mut shares[i][s], i as u32 + 1);
                add_assign(&mut shares[i][s], &coefficient);
            }
        }
    }
    let expanded = PublicKey::expand(SET, &pk).expect("the key has the right length");
    (Public { key: expanded, rho: parts.rho, a, t: vector, tr: parts.tr, pk }, shares, key)
}

/// The sum, over these parties, of each share times its Lagrange coefficient for the signers 0 to T - 1, as transforms.
pub fn weighted(shares: &[VecL], parties: std::ops::Range<usize>, t: usize) -> VecL {
    let mut sum = [[0; 256]; L];
    for i in parties {
        let (mut above, mut below) = (1, 1);
        for j in (0..t).filter(|&j| j != i) {
            above = mul(above, j as u32 + 1);
            below = mul(below, sub(j as u32 + 1, i as u32 + 1));
        }
        let lagrange = mul(above, inverse(below));
        for s in 0..L {
            for j in 0..256 {
                sum[s][j] = add(sum[s][j], mul(lagrange, shares[i][s][j]));
            }
        }
    }
    vector_ntt(&mut sum, L);
    sum
}

/// Round one: the commitment A y + y' to a nonce piece.
pub fn commit(public: &Public, y: &Pair) -> VecK {
    let mut w = [[0; 256]; K];
    public.a.times(&y.one.map(|p| lifted(&p)), &mut w);
    for r in 0..K {
        add_assign(&mut w[r], &lifted(&y.two[r]));
    }
    w
}

/// What the coordinator derives from the sum of the commitments.
pub struct Challenge {
    /// The high bits of the commitment.
    pub w1: VecK,
    /// The commitment hash.
    pub hash: [u8; 64],
    /// The challenge.
    pub c: Poly,
    /// Its transform.
    pub c_hat: Poly,
}

/// The challenge for a message and two commitments.
pub fn derive(public: &Public, message: &[u8], w: &VecK, other: &VecK) -> Challenge {
    let mut w1 = *w;
    for r in 0..K {
        add_assign(&mut w1[r], &other[r]);
        w1[r] = high_bits(SET, &w1[r]);
    }
    let mu = hash::mu(&public.tr, b"", message).expect("the context is short");
    let hash = hash::commitment_hash(SET, &mu, &w1);
    let c = challenge(SET, &hash);
    let mut c_hat = c;
    ntt(&mut c_hat);
    Challenge { w1, hash, c, c_hat }
}

/// Round two: the response y + c times the weighted share, modulo q. There is no test.
pub fn respond(y: &Pair, share_hat: &VecL, challenge: &Challenge) -> VecL {
    let mut z = [[0; 256]; L];
    for s in 0..L {
        z[s] = multiply_out(&challenge.c_hat, &share_hat[s]);
        add_assign(&mut z[s], &lifted(&y.one[s]));
    }
    z
}

/// The signature from two responses, if the verifier's bounds on z and on the hint hold.
pub fn assemble(public: &Public, challenge: &Challenge, z: &VecL, other: &VecL) -> Option<Vec<u8>> {
    let mut sum = *z;
    for s in 0..L {
        add_assign(&mut sum[s], &other[s]);
    }
    let mut sig = vec![0; SET.sig_len()];
    public.key.assemble(&challenge.hash, &sum, &challenge.w1, &mut sig).then_some(sig)
}
