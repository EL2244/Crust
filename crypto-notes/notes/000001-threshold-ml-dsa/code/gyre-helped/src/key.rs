//! The key as signing sees it: what all parties know, what a holder keeps and what a helper keeps, and the vector V in
//! F^284 that the locks read.
//!
//! In each NTT slot p the 11 values of (psi, psi') form one element of F = F_{q^11}, and E, five digits to an element,
//! forms 28 more. So V(c) = (E, psi(c), psi'(c)) = V0 + NTT(c) * Sigma + P(c), where V0 = (E, xi, x), Sigma comes from
//! (8 s1, 16 A s1), and P(c) = (0, 0, -16 c t) is public. Holder i knows a uniform K_i in F^284. Holders keep Shamir
//! shares of degree T - 1 of s1 and of each sigma_i = K_i * Sigma. Helpers keep points of K_i + Z(x) r_i(x), where Z
//! vanishes on the first level lanes and r_i has degree below h, so that h helpers learn nothing of K_i.
use crate::extension::Ext;
use crate::extension::F11;
use crate::field::{Q, mul, neg};
use crate::hash::Digest;
use alloc::boxed::Box;
use alloc::vec::Vec;
use mldsa::ring::{Poly, centre, intt, lifted, ntt, product};
use mldsa::round::power2rounds;
use mldsa::{PublicKey, Set};
use zeroize::Zeroize;

/// The parameter set.
pub const SET: Set = Set::MlDsa65;
/// Coefficients of xi, s1, psi, m and z.
pub const N1: usize = 1280;
/// Coefficients of x, t, psi', E and w1.
pub const N2: usize = 1536;
/// Field elements of E, five digits of base 16 to an element.
pub const E_VALUES: usize = 308;
/// Field elements of m, two values of base 1024 to an element.
pub const M_VALUES: usize = 640;
/// Field elements of one lane's outputs in a hand-off, before the tags: xi, x, E and m.
pub const OUTPUTS: usize = N1 + N2 + E_VALUES + M_VALUES;
/// Elements of F in V: 28 for E and one for each of the 256 NTT slots.
pub const V_LEN: usize = 284;
/// The place in V of the first NTT slot.
pub const V_E: usize = 28;
/// The most helpers that a key may have: the range for which the batch check's error is printed.
pub const MOST_HELPERS: usize = 128;
/// The most holders of a key, and the cap on the level and on each list when a request is read.
pub const MOST: usize = 1024;

/// Polynomial i of a flat vector.
pub fn poly_of(v: &[u32], i: usize) -> Poly {
    let mut out = [0; 256];
    for j in 0..256 {
        out[j] = v[256 * i + j];
    }
    out
}

/// Whether all values lie below q, with no branch on them.
fn below_q(v: &[u32]) -> bool {
    let mut ok = true;
    for i in 0..v.len() {
        ok &= v[i] < Q;
    }
    ok
}

/// What all parties know of a key: the stock public key with all of t, kid, and the shape of the committees.
pub struct Public {
    /// The seed of the matrix A.
    pub(crate) rho: [u8; 32],
    /// t = A s1 + s2, 1,536 coefficients.
    pub(crate) t: Vec<u32>,
    /// The high part of t.
    pub(crate) t1: [Poly; 6],
    /// The key as FIPS 204 encodes it.
    pub(crate) pk: Vec<u8>,
    /// The same with A expanded and tr.
    pub(crate) stock: Box<PublicKey>,
    /// The digest of key generation, the parties, the lanes and the public key.
    pub(crate) kid: Digest,
    /// Holders N.
    pub(crate) holders: usize,
    /// Signers T.
    pub(crate) threshold: usize,
    /// Helpers m.
    pub(crate) helpers: usize,
    /// Corrupt helpers borne, h.
    pub(crate) corrupt: usize,
    /// Lanes k of a group.
    pub(crate) lanes: usize,
    /// The level k' of the helpers' points of each K_i.
    pub(crate) level: usize,
    pub(crate) t_hat: [Poly; 6],
    t0_hat: [Poly; 6],
}

impl Public {
    /// The public data, or None unless t has 1,536 values below q, 1 <= T <= N <= 1024, 1 <= k <= h + 1, k <= k' and
    /// 2 h + k + k' - 2 < m <= 128. So 2 d < m, and all m helpers meet the rule of a hand-off, m > d + h + k' - 1.
    pub fn new(rho: &[u8; 32], t: &[u32], kid: &Digest, shape: [usize; 6]) -> Option<Public> {
        let [holders, threshold, helpers, corrupt, lanes, level] = shape;
        if t.len() != N2 || !below_q(t) {
            return None;
        }
        if threshold == 0 || threshold > holders || holders > MOST || helpers > MOST_HELPERS || level > MOST {
            return None;
        }
        if corrupt > MOST || lanes > MOST {
            return None;
        }
        if lanes == 0 || lanes > corrupt + 1 || level < lanes {
            return None;
        }
        if 2 * corrupt + lanes + level - 2 >= helpers {
            return None;
        }
        let mut t1 = [[0; 256]; 6];
        let mut t_hat = [[0; 256]; 6];
        let mut t0_hat = [[0; 256]; 6];
        for i in 0..6 {
            let whole = poly_of(t, i);
            let (high, low) = power2rounds(&whole);
            t1[i] = high;
            t0_hat[i] = lifted(&low);
            ntt(&mut t0_hat[i]);
            t_hat[i] = whole;
            ntt(&mut t_hat[i]);
        }
        let mut pk = alloc::vec![0; SET.pk_len()];
        mldsa::encode::pk_encode(SET, rho, &t1, &mut pk);
        let stock = Box::new(PublicKey::expand(SET, &pk)?);
        Some(Public {
            rho: *rho,
            t: t.to_vec(),
            t1,
            pk,
            stock,
            kid: *kid,
            holders,
            threshold,
            helpers,
            corrupt,
            lanes,
            level,
            t_hat,
            t0_hat,
        })
    }

    /// The seed of the matrix A.
    pub fn rho(&self) -> &[u8; 32] {
        &self.rho
    }

    /// t = A s1 + s2, 1,536 coefficients.
    pub fn t(&self) -> &[u32] {
        &self.t
    }

    /// The high part of t.
    pub fn t1(&self) -> &[Poly; 6] {
        &self.t1
    }

    /// The key as FIPS 204 encodes it.
    pub fn pk(&self) -> &Vec<u8> {
        &self.pk
    }

    /// The stock public key, with A expanded and tr.
    pub fn stock(&self) -> &PublicKey {
        &self.stock
    }

    /// The digest of key generation, the parties, the lanes and the public key.
    pub fn kid(&self) -> Digest {
        self.kid
    }

    /// Holders N.
    pub fn holders(&self) -> usize {
        self.holders
    }

    /// Signers T.
    pub fn threshold(&self) -> usize {
        self.threshold
    }

    /// Helpers m.
    pub fn helpers(&self) -> usize {
        self.helpers
    }

    /// Corrupt helpers borne, h.
    pub fn corrupt(&self) -> usize {
        self.corrupt
    }

    /// Lanes k of a group.
    pub fn lanes(&self) -> usize {
        self.lanes
    }

    /// The level k' of the helpers' points of each K_i.
    pub fn level(&self) -> usize {
        self.level
    }

    /// N, T, m, h, k and k', in the order that new takes.
    pub fn shape(&self) -> [usize; 6] {
        [self.holders, self.threshold, self.helpers, self.corrupt, self.lanes, self.level]
    }

    /// The degree d = h + k - 1 of a sharing.
    pub fn degree(&self) -> usize {
        self.corrupt + self.lanes - 1
    }

    /// mu for a message under a context, or None for a context above 255 bytes.
    pub fn mu(&self, context: &[u8], message: &[u8]) -> Option<[u8; 64]> {
        mldsa::hash::mu(&self.stock.tr, context, message)
    }

    /// c t0 with centred coefficients, for the transform of the challenge.
    pub fn ct0(&self, c_hat: &Poly) -> Vec<i32> {
        let mut out = Vec::with_capacity(N2);
        for i in 0..6 {
            let mut p = product(c_hat, &self.t0_hat[i]);
            intt(&mut p);
            for j in 0..256 {
                out.push(centre(p[j]));
            }
        }
        out
    }

    /// c t, for the transform of the challenge.
    pub fn ct(&self, c_hat: &Poly) -> Vec<u32> {
        let mut out = Vec::with_capacity(N2);
        for i in 0..6 {
            let mut p = product(c_hat, &self.t_hat[i]);
            intt(&mut p);
            out.extend_from_slice(&p);
        }
        out
    }

    /// P(c) = (0, 0, -16 c t) in F^284, for the transform of the challenge.
    pub fn public_part(&self, c_hat: &Poly) -> Vec<F11> {
        let mut out = alloc::vec![F11::ZERO; V_LEN];
        for p in 0..256 {
            let mut slot = [0u32; 11];
            for r in 0..6 {
                slot[5 + r] = neg(mul(16, mul(c_hat[p], self.t_hat[r][p])));
            }
            out[V_E + p] = Ext(slot);
        }
        out
    }
}

/// V = (E, first, second) in F^284, from E as 308 values and two flat vectors of 1,280 and 1,536 coefficients, whose
/// transforms fill the NTT slots. V0 takes (E, xi, x), and a claim V* takes (E*, psi*, psi'*). Callers pass full
/// lengths.
pub fn vector(e: &[u32], first: &[u32], second: &[u32]) -> Vec<F11> {
    let mut out = Vec::with_capacity(V_LEN);
    for i in 0..V_E {
        out.push(F11::at(e, 11 * i));
    }
    let mut hat = [[0u32; 256]; 11];
    for i in 0..5 {
        hat[i] = poly_of(first, i);
        ntt(&mut hat[i]);
    }
    for i in 0..6 {
        hat[5 + i] = poly_of(second, i);
        ntt(&mut hat[5 + i]);
    }
    for p in 0..256 {
        let mut slot = [0u32; 11];
        for i in 0..11 {
            slot[i] = hat[i][p];
        }
        out.push(Ext(slot));
    }
    hat.zeroize();
    out
}

/// Sigma in F^256 from s1: in NTT slot p, the 5 values of 8 s1 and the 6 of 16 A s1.
pub fn sigma(public: &Public, s1: &[u32]) -> Vec<F11> {
    let mut hat = [[0u32; 256]; 5];
    for i in 0..5 {
        hat[i] = poly_of(s1, i);
        ntt(&mut hat[i]);
    }
    let mut a_s = [[0u32; 256]; 6];
    public.stock.a.times_ntt(&hat, &mut a_s);
    let mut out = Vec::with_capacity(256);
    for p in 0..256 {
        let mut slot = [0u32; 11];
        for i in 0..5 {
            slot[i] = mul(8, hat[i][p]);
        }
        for r in 0..6 {
            slot[5 + r] = mul(16, a_s[r][p]);
        }
        out.push(Ext(slot));
    }
    hat.zeroize();
    a_s.zeroize();
    out
}

/// The sum of c_p sigma_p over the NTT slots, for 256 elements sigma_p and a transform c.
pub(crate) fn against(sigma: &[F11], c_hat: &Poly) -> F11 {
    let mut sum = F11::ZERO;
    for p in 0..256 {
        sum = sum.plus_scaled(sigma[p], c_hat[p]);
    }
    sum
}

/// The inner product sum_p K_p V_p in F, over the shorter of the two lists.
pub fn inner(k: &[F11], v: &[F11]) -> F11 {
    let mut n = k.len();
    if v.len() < n {
        n = v.len();
    }
    let mut sum = F11::ZERO;
    for p in 0..n {
        sum = sum.plus_product(k[p], v[p]);
    }
    sum
}

/// Whether a list of elements of F has n entries, each with values below q.
fn elements_fit(v: &[F11], n: usize) -> bool {
    let mut ok = v.len() == n;
    for p in 0..v.len() {
        ok &= below_q(&v[p].0);
    }
    ok
}

/// The public data beside kid that a key was made under. A false t or shape under the true kid gives the key away.
pub(crate) struct Pin {
    rho: [u8; 32],
    t: Vec<u32>,
    shape: [usize; 6],
}

impl Pin {
    fn of(public: &Public) -> Pin {
        Pin { rho: public.rho, t: public.t.clone(), shape: public.shape() }
    }

    fn copy(&self) -> Pin {
        Pin { rho: self.rho, t: self.t.clone(), shape: self.shape }
    }

    fn matches(&self, public: &Public) -> bool {
        self.rho[..] == public.rho[..] && self.t[..] == public.t[..] && self.shape == public.shape()
    }
}

/// What holder i keeps between signatures. With the feature testing off, only keygen and load make one:
///
/// ~~~compile_fail,E0624
/// let _ = gyre_helped::key::HolderKey::new;
/// ~~~
pub struct HolderKey {
    pub(crate) me: usize,
    /// The key that it serves: each call refuses public data under another kid.
    pub(crate) kid: Digest,
    /// Its Shamir share of s1, 1,280 coefficients, at the point me + 1.
    pub(crate) s1: Vec<u32>,
    /// For each holder i, its share of sigma_i = K_i * Sigma, 256 elements of F.
    pub(crate) sigma: Vec<Vec<F11>>,
    /// Its own lasting K in F^284.
    pub(crate) k: Vec<F11>,
    /// Pair keys with each holder, and a private seed at its own place.
    pub(crate) holders: Vec<[u8; 32]>,
    /// Pair keys with each helper; a helper that is this party holds the private seed.
    pub(crate) helpers: Vec<[u8; 32]>,
    /// The rest of the key's public data, which each call compares beside kid.
    pub(crate) pin: Pin,
}

impl HolderKey {
    /// The key of holder me, or None if a length or a value is out of its range.
    pub(crate) fn new(
        public: &Public,
        me: usize,
        s1: Vec<u32>,
        sigma: Vec<Vec<F11>>,
        k: Vec<F11>,
        holders: Vec<[u8; 32]>,
        helpers: Vec<[u8; 32]>,
    ) -> Option<HolderKey> {
        let mut lengths = me < public.holders && s1.len() == N1 && sigma.len() == public.holders;
        lengths = lengths && holders.len() == public.holders && helpers.len() == public.helpers;
        // The shares are read in full, and only the verdict on their range becomes public.
        let mut values = below_q(&s1) & elements_fit(&k, V_LEN);
        for i in 0..sigma.len() {
            values &= elements_fit(&sigma[i], 256);
        }
        let key = HolderKey { me, kid: public.kid, s1, sigma, k, holders, helpers, pin: Pin::of(public) };
        if lengths && ct::open(values) { Some(key) } else { None }
    }

    /// Whether this is the public data under which the key was made.
    pub fn serves(&self, public: &Public) -> bool {
        self.kid == public.kid && self.pin.matches(public)
    }

    /// The holder's number.
    pub fn me(&self) -> usize {
        self.me
    }

    /// Its share of s1.
    pub fn s1(&self) -> &[u32] {
        &self.s1
    }

    /// Its shares of each sigma_i.
    pub fn sigma(&self) -> &[Vec<F11>] {
        &self.sigma
    }

    /// Its own K.
    pub fn k(&self) -> &[F11] {
        &self.k
    }

    /// Its pair keys with each holder.
    pub fn holders(&self) -> &[[u8; 32]] {
        &self.holders
    }

    /// Its pair keys with each helper.
    pub fn helpers(&self) -> &[[u8; 32]] {
        &self.helpers
    }
}

impl Drop for HolderKey {
    fn drop(&mut self) {
        self.s1.zeroize();
        for i in 0..self.sigma.len() {
            self.sigma[i].zeroize();
        }
        self.k.zeroize();
        for i in 0..self.holders.len() {
            self.holders[i].zeroize();
        }
        for i in 0..self.helpers.len() {
            self.helpers[i].zeroize();
        }
    }
}

/// What helper a keeps between batches: its point of K_i + Z r_i for each holder i, and pair keys with each holder.
/// With the feature testing off, other crates get it from key generation, load or copy alone:
///
/// ~~~compile_fail,E0624
/// let _ = gyre_helped::key::HelperKey::new;
/// ~~~
pub struct HelperKey {
    pub(crate) me: usize,
    /// The key that it serves: a sender refuses public data under another kid.
    pub(crate) kid: Digest,
    /// For each holder, 284 elements of F.
    pub(crate) k: Vec<Vec<F11>>,
    /// Pair keys with each holder; a holder that is this party holds the private seed.
    pub(crate) holders: Vec<[u8; 32]>,
    /// Pair keys with each helper, for the batches, and the private seed at its own place, which keys its nonces.
    pub(crate) peers: Vec<[u8; 32]>,
    /// The rest of the key's public data, which each call compares beside kid.
    pub(crate) pin: Pin,
}

impl HelperKey {
    /// The key of helper me, or None if a length or a value is out of its range.
    pub(crate) fn new(
        public: &Public,
        me: usize,
        k: Vec<Vec<F11>>,
        holders: Vec<[u8; 32]>,
        peers: Vec<[u8; 32]>,
    ) -> Option<HelperKey> {
        let lengths = me < public.helpers && k.len() == public.holders && holders.len() == public.holders;
        let lengths = lengths && peers.len() == public.helpers;
        // The points are read in full, and only the verdict on their range becomes public.
        let mut values = true;
        for i in 0..k.len() {
            values &= elements_fit(&k[i], V_LEN);
        }
        let key = HelperKey { me, kid: public.kid, k, holders, peers, pin: Pin::of(public) };
        if lengths && ct::open(values) { Some(key) } else { None }
    }

    /// Whether this is the public data under which the key was made.
    pub fn serves(&self, public: &Public) -> bool {
        self.kid == public.kid && self.pin.matches(public)
    }

    /// Pair keys with each helper, for the batches, and the private seed at its own place.
    pub fn peers(&self) -> &[[u8; 32]] {
        &self.peers
    }

    /// A second copy, for a helper that hands one to the sender of each batch and keeps its own.
    pub fn copy(&self) -> HelperKey {
        let mut k = Vec::with_capacity(self.k.len());
        for i in 0..self.k.len() {
            k.push(self.k[i].clone());
        }
        let (holders, peers) = (self.holders.clone(), self.peers.clone());
        HelperKey { me: self.me, kid: self.kid, k, holders, peers, pin: self.pin.copy() }
    }

    /// The helper's number.
    pub fn me(&self) -> usize {
        self.me
    }

    /// Its points of each holder's K_i + Z r_i.
    pub fn k(&self) -> &[Vec<F11>] {
        &self.k
    }

    /// Its pair keys with each holder.
    pub fn holders(&self) -> &[[u8; 32]] {
        &self.holders
    }
}

impl Drop for HelperKey {
    fn drop(&mut self) {
        for i in 0..self.k.len() {
            self.k[i].zeroize();
        }
        for i in 0..self.holders.len() {
            self.holders[i].zeroize();
        }
        for i in 0..self.peers.len() {
            self.peers[i].zeroize();
        }
    }
}

#[cfg(feature = "testing")]
impl Public {
    /// The same public data as a build holds it that expands rho to this matrix.
    pub fn on_matrix(mut self, a: &mldsa::ring::Matrix) -> Public {
        self.stock.a = a.clone();
        self
    }
}

#[cfg(feature = "testing")]
impl HolderKey {
    /// A key on parts that a test chooses.
    pub fn from_parts(
        public: &Public,
        me: usize,
        s1: Vec<u32>,
        sigma: Vec<Vec<F11>>,
        k: Vec<F11>,
        holders: Vec<[u8; 32]>,
        helpers: Vec<[u8; 32]>,
    ) -> Option<HolderKey> {
        HolderKey::new(public, me, s1, sigma, k, holders, helpers)
    }
}

#[cfg(feature = "testing")]
impl HelperKey {
    /// A key on parts that a test chooses.
    pub fn from_parts(
        public: &Public,
        me: usize,
        k: Vec<Vec<F11>>,
        holders: Vec<[u8; 32]>,
        peers: Vec<[u8; 32]>,
    ) -> Option<HelperKey> {
        HelperKey::new(public, me, k, holders, peers)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use mldsa::ring::multiply;

    fn uniform_vector(seed: u8, n: usize) -> Vec<u32> {
        let mut s = crate::hash::stream(b"gyre-helped/test", &[&[seed]]);
        crate::hash::uniforms(&mut s, n)
    }

    // V(c) = V0 + NTT(c) * Sigma + P(c), computed both ways for uniform s1, xi, x and t, and a challenge.
    #[test]
    fn the_vector_is_affine_in_the_challenge() {
        let t = uniform_vector(1, N2);
        let public = Public::new(&[7; 32], &t, &[0; 64], [3, 2, 3, 1, 1, 1]).unwrap();
        let (s1, xi, x, e) =
            (uniform_vector(2, N1), uniform_vector(3, N1), uniform_vector(4, N2), uniform_vector(5, 308));
        let mut c = [0u32; 256];
        c[3] = 1;
        c[200] = Q - 1;
        let mut c_hat = c;
        ntt(&mut c_hat);
        let (mut psi, mut psi2) = (xi.clone(), x.clone());
        let mut s1_hat = [[0u32; 256]; 5];
        for i in 0..5 {
            s1_hat[i] = poly_of(&s1, i);
            let cs = multiply(&c, &s1_hat[i]);
            for j in 0..256 {
                psi[256 * i + j] = crate::field::add(psi[256 * i + j], mul(8, cs[j]));
            }
            ntt(&mut s1_hat[i]);
        }
        let mut a_s = [[0u32; 256]; 6];
        public.stock.a.times_ntt(&s1_hat, &mut a_s);
        let ct = public.ct(&c_hat);
        for r in 0..6 {
            intt(&mut a_s[r]);
            let s2 = multiply(&c, &a_s[r]);
            for j in 0..256 {
                // psi' = x - 16 c s2 with s2 = t - A s1.
                let cs2 = crate::field::sub(ct[256 * r + j], s2[j]);
                psi2[256 * r + j] = crate::field::sub(psi2[256 * r + j], mul(16, cs2));
            }
        }
        let whole = vector(&e, &psi, &psi2);
        let v0 = vector(&e, &xi, &x);
        let sig = sigma(&public, &s1);
        let p = public.public_part(&c_hat);
        for slot in 0..V_LEN {
            let mut expect = v0[slot].plus(p[slot]);
            if slot >= V_E {
                expect = expect.plus(sig[slot - V_E].scale(c_hat[slot - V_E]));
            }
            assert_eq!(whole[slot], expect);
        }
        // A control: another challenge gives another vector.
        let mut other = c_hat;
        other[0] = crate::field::add(other[0], 1);
        assert_ne!(public.public_part(&other)[V_E], p[V_E]);
    }

    // The edge of the rule 2 (h + k - 1) < m: products of two sharings need one helper more than 2 (h + k - 1).
    #[test]
    fn a_key_needs_more_helpers_than_twice_the_degree() {
        let t = uniform_vector(1, N2);
        for (corrupt, lanes) in [(1, 1), (2, 1), (2, 2), (3, 4)] {
            let edge = 2 * (corrupt + lanes - 1);
            let with = |helpers| Public::new(&[7; 32], &t, &[0; 64], [3, 2, helpers, corrupt, lanes, lanes]);
            assert!(with(edge).is_none(), "h = {corrupt}, k = {lanes}, m = {edge}");
            // The twin: one helper more.
            assert!(with(edge + 1).is_some(), "h = {corrupt}, k = {lanes}, m = {edge} + 1");
        }
    }
}
