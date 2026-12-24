//! The parts of FIPS 204 that Glaze uses, at ML-DSA-65 or ML-DSA-87: the public key of a summed key, images, the
//! commitment hash, challenges, and the signature with its hint.
use crate::params::Format;
use mldsa::encode;
use mldsa::hash;
use mldsa::keccak::Xof;
use mldsa::ring;
use mldsa::ring::Matrix;
use mldsa::ring::Poly;
use mldsa::round;
use mldsa::round::Hint;
use mldsa::sample;

/// gamma1, the same in both formats.
pub const GAMMA1: i64 = 1 << 19;
/// gamma2, the same in both formats.
pub const GAMMA2: i64 = (crate::params::Q - 1) / 32;

/// An integer polynomial as an element of R_q.
pub fn reduce(x: &[i64; 256]) -> Poly {
    let mut out = [0u32; 256];
    for i in 0..256 {
        out[i] = ring::reduce_signed(x[i]);
    }
    out
}

/// Whether each coefficient of the first l polynomials is below the bound in size.
fn short(z: &[[i64; 256]], l: usize, bound: i64) -> bool {
    let mut ok = true;
    for i in 0..l {
        for j in 0..256 {
            ok &= -bound < z[i][j] && z[i][j] < bound;
        }
    }
    ok
}

/// The public part of a key.
pub struct Public {
    /// The verifier's format.
    pub format: Format,
    /// The seed of A.
    pub rho: [u8; 32],
    /// A, as transforms.
    pub a: Matrix,
    /// t1.
    pub t1: Vec<Poly>,
    /// t0, published with the key so that steering can read it.
    pub t0: Vec<[i64; 256]>,
    /// The encoded public key.
    pub pk: Vec<u8>,
    /// tr = H(pk).
    pub tr: [u8; 64],
}

impl Public {
    /// The public key of the summed key s = (s1, s2), given as l + k integer polynomials.
    pub fn of_key(format: Format, rho: [u8; 32], s: &[[i64; 256]]) -> Public {
        let (k, l) = (format.k(), format.l());
        let a = sample::expand_a(format.set(), &rho);
        let mut s1 = Vec::with_capacity(l);
        for i in 0..l {
            s1.push(reduce(&s[i]));
        }
        let mut t = vec![[0u32; 256]; k];
        a.times(&s1, &mut t);
        zeroize::Zeroize::zeroize(&mut s1);
        for r in 0..k {
            let s2 = reduce(&s[l + r]);
            ring::add_assign(&mut t[r], &s2);
        }
        // The whole of t is public.
        ct::open_slice(&t);
        let mut t1 = Vec::with_capacity(k);
        let mut t0 = Vec::with_capacity(k);
        for r in 0..k {
            let (hi, lo) = round::power2rounds(&t[r]);
            t1.push(hi);
            let mut x = [0i64; 256];
            for i in 0..256 {
                x[i] = lo[i] as i64;
            }
            t0.push(x);
        }
        let mut pk = vec![0u8; format.set().pk_len()];
        encode::pk_encode(format.set(), &rho, &t1, &mut pk);
        let tr = hash::tr(&pk);
        Public { format, rho, a, t1, t0, pk, tr }
    }

    /// The public part of a key given as rho, t1 and t0, with t = 2^13 t1 + t0.
    /// The caller must give entries of t1 from 0 to 1023. Neither this call nor a dealer tests them.
    pub fn from_parts(format: Format, rho: [u8; 32], t1: &[[i64; 256]], t0: &[[i64; 256]]) -> Public {
        let k = format.k();
        let a = sample::expand_a(format.set(), &rho);
        let mut high = Vec::with_capacity(k);
        for r in 0..k {
            let mut p = [0u32; 256];
            for i in 0..256 {
                p[i] = t1[r][i] as u32;
            }
            high.push(p);
        }
        let mut pk = vec![0u8; format.set().pk_len()];
        encode::pk_encode(format.set(), &rho, &high, &mut pk);
        let tr = hash::tr(&pk);
        Public { format, rho, a, t1: high, t0: t0.to_vec(), pk, tr }
    }

    /// The image A y1 + y2 mod q of a nonce of l + k integer polynomials.
    pub fn image(&self, y: &[[i64; 256]]) -> Vec<Poly> {
        let (k, l) = (self.format.k(), self.format.l());
        let mut y1 = Vec::with_capacity(l);
        for i in 0..l {
            y1.push(reduce(&y[i]));
        }
        let mut w = vec![[0u32; 256]; k];
        self.a.times(&y1, &mut w);
        zeroize::Zeroize::zeroize(&mut y1);
        for r in 0..k {
            let y2 = reduce(&y[l + r]);
            ring::add_assign(&mut w[r], &y2);
        }
        w
    }

    /// The signature on the commitment hash c_tilde for the summed response z (l integer polynomials), with the hint
    /// that turns A z - c t1 2^d into w1; None if z is too large or the hint cannot give w1 or has too many ones.
    pub fn finish(&self, c_tilde: &[u8], z: &[[i64; 256]], w1: &[Poly]) -> Option<Vec<u8>> {
        let set = self.format.set();
        let (k, l) = (self.format.k(), self.format.l());
        if !short(z, l, GAMMA1 - self.format.beta()) {
            return None;
        }
        let c = sample::challenge(set, c_tilde);
        let mut zq = Vec::with_capacity(l);
        for i in 0..l {
            zq.push(reduce(&z[i]));
        }
        let mut v = vec![[0u32; 256]; k];
        self.a.times(&zq, &mut v);
        let mut h: Vec<Hint> = Vec::with_capacity(k);
        let mut ones = 0;
        let mut gives = true;
        for r in 0..k {
            let mut ct1 = ring::multiply(&c, &self.t1[r]);
            ring::scale(&mut ct1, 1 << 13);
            ring::sub_assign(&mut v[r], &ct1);
            let row = round::differences(&round::high_bits(set, &v[r]), &w1[r]);
            gives &= round::use_hints(set, &row, &v[r]) == w1[r];
            ones += round::weight(&row) as usize;
            h.push(row);
        }
        if !gives || ones > self.format.omega() {
            return None;
        }
        let mut sig = vec![0u8; set.sig_len()];
        if !encode::sig_encode(set, c_tilde, &zq, &h, &mut sig) {
            return None;
        }
        Some(sig)
    }
}

/// mu = H(tr || 0 || 0 || M) for a message under the empty context.
pub fn mu(p: &Public, message: &[u8]) -> [u8; 64] {
    Xof::shake256().with(&p.tr).with(&[0, 0]).with(message).digest64()
}

/// The commitment hash of mu and w1, and its challenge as integers in {-1, 0, 1}.
pub fn challenge(format: Format, mu: &[u8; 64], w1: &[Poly]) -> ([u8; 64], [i64; 256]) {
    let c_tilde = hash::commitment_hash(format.set(), mu, w1);
    let c = sample::challenge(format.set(), &c_tilde);
    let mut out = [0i64; 256];
    for i in 0..256 {
        out[i] = ring::centre(c[i]) as i64;
    }
    (c_tilde, out)
}

/// The high and low bits of an element of R_q.
pub fn decompose(format: Format, w: &Poly) -> (Poly, [i32; 256]) {
    let mut hi = [0u32; 256];
    let mut lo = [0i32; 256];
    for j in 0..256 {
        let (a, b) = round::decompose(format.set(), w[j]);
        hi[j] = a;
        lo[j] = b;
    }
    (hi, lo)
}
