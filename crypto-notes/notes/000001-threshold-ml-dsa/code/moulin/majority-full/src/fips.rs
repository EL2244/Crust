//! The parts of FIPS 204 for ML-DSA-65 that the protocol uses: the NTT, ExpandA, SampleInBall, the public
//! key, and signature encoding and verification. Algorithm numbers are those of the standard.
//!
//! A vector of ring elements is held flat: coefficient k of element i stands at place 256 i + k. `Vector`
//! packs bits as Algorithms 16 and 17 do, so its vectors serve the encodings.
use crate::field::{Fq, Q};
use crate::hash::{Stream, shake};
use crate::secret::Secret;
use crate::wire::Vector;

const N: usize = 256;
const K: usize = 6;
const L: usize = 5;
const TAU: usize = 49;
pub const OMEGA: usize = 55;
const GAMMA1: i64 = 1 << 19;
pub const GAMMA2: i64 = (Q as i64 - 1) / 32;
pub const BETA: i64 = 196;
/// Coordinates of s1, y and z.
pub const LEN_L: usize = L * N;
/// Coordinates of s2, t and w1.
pub const LEN_K: usize = K * N;
/// Bytes of an encoded public key.
pub const PK_BYTES: usize = 1_952;
pub const SIGNATURE_BYTES: usize = 3_309;

/// zeta^BitRev8(k) at place k, for zeta = 1,753 (Appendix B).
#[rustfmt::skip]
const ZETAS: [u32; N] = [
    1, 4808194, 3765607, 3761513, 5178923, 5496691, 5234739, 5178987, 7778734, 3542485, 2682288, 2129892,
    3764867, 7375178, 557458, 7159240, 5010068, 4317364, 2663378, 6705802, 4855975, 7946292, 676590, 7044481,
    5152541, 1714295, 2453983, 1460718, 7737789, 4795319, 2815639, 2283733, 3602218, 3182878, 2740543, 4793971,
    5269599, 2101410, 3704823, 1159875, 394148, 928749, 1095468, 4874037, 2071829, 4361428, 3241972, 2156050,
    3415069, 1759347, 7562881, 4805951, 3756790, 6444618, 6663429, 4430364, 5483103, 3192354, 556856, 3870317,
    2917338, 1853806, 3345963, 1858416, 3073009, 1277625, 5744944, 3852015, 4183372, 5157610, 5258977, 8106357,
    2508980, 2028118, 1937570, 4564692, 2811291, 5396636, 7270901, 4158088, 1528066, 482649, 1148858, 5418153,
    7814814, 169688, 2462444, 5046034, 4213992, 4892034, 1987814, 5183169, 1736313, 235407, 5130263, 3258457,
    5801164, 1787943, 5989328, 6125690, 3482206, 4197502, 7080401, 6018354, 7062739, 2461387, 3035980, 621164,
    3901472, 7153756, 2925816, 3374250, 1356448, 5604662, 2683270, 5601629, 4912752, 2312838, 7727142, 7921254,
    348812, 8052569, 1011223, 6026202, 4561790, 6458164, 6143691, 1744507, 1753, 6444997, 5720892, 6924527,
    2660408, 6600190, 8321269, 2772600, 1182243, 87208, 636927, 4415111, 4423672, 6084020, 5095502, 4663471,
    8352605, 822541, 1009365, 5926272, 6400920, 1596822, 4423473, 4620952, 6695264, 4969849, 2678278, 4611469,
    4829411, 635956, 8129971, 5925040, 4234153, 6607829, 2192938, 6653329, 2387513, 4768667, 8111961, 5199961,
    3747250, 2296099, 1239911, 4541938, 3195676, 2642980, 1254190, 8368000, 2998219, 141835, 8291116, 2513018,
    7025525, 613238, 7070156, 6161950, 7921677, 6458423, 4040196, 4908348, 2039144, 6500539, 7561656, 6201452,
    6757063, 2105286, 6006015, 6346610, 586241, 7200804, 527981, 5637006, 6903432, 1994046, 2491325, 6987258,
    507927, 7192532, 7655613, 6545891, 5346675, 8041997, 2647994, 3009748, 5767564, 4148469, 749577, 4357667,
    3980599, 2569011, 6764887, 1723229, 1665318, 2028038, 1163598, 5011144, 3994671, 8368538, 7009900, 3020393,
    3363542, 214880, 545376, 7609976, 3105558, 7277073, 508145, 7826699, 860144, 3430436, 140244, 6866265,
    6195333, 3123762, 2358373, 6187330, 5365997, 6663603, 2926054, 7987710, 8077412, 3531229, 4405932, 4606686,
    1900052, 7598542, 1054478, 7648983,
];

fn zeta(k: usize) -> Fq {
    Fq::reduce(ZETAS[k] as u64)
}

/// The NTT of each ring element of `w` (Algorithm 41).
pub fn ntt(w: &mut [Fq]) {
    let mut len = N / 2;
    while len > 0 {
        forward_layer(w, len);
        len /= 2;
    }
}

fn forward_layer(w: &mut [Fq], len: usize) {
    for block in 0..w.len() / (2 * len) {
        forward_block(w, 2 * len * block, len, zeta(N / (2 * len) + block % (N / (2 * len))));
    }
}

fn forward_block(w: &mut [Fq], start: usize, len: usize, zeta: Fq) {
    for j in start..start + len {
        let (a, turned) = (w[j], w[j + len] * zeta);
        w[j] = a + turned;
        w[j + len] = a - turned;
    }
}

/// The inverse NTT of each ring element of `w` (Algorithm 42).
pub fn inverse_ntt(w: &mut [Fq]) {
    let mut len = 1;
    while len < N {
        inverse_layer(w, len);
        len *= 2;
    }
    // 8,347,681 is the inverse of 256 modulo q.
    scale(w, Fq::reduce(8_347_681));
}

fn inverse_layer(w: &mut [Fq], len: usize) {
    for block in 0..w.len() / (2 * len) {
        inverse_block(w, 2 * len * block, len, zeta(N / len - 1 - block % (N / (2 * len))));
    }
}

fn inverse_block(w: &mut [Fq], start: usize, len: usize, zeta: Fq) {
    for j in start..start + len {
        let (a, b) = (w[j], w[j + len]);
        w[j] = a + b;
        w[j + len] = (b - a) * zeta;
    }
}

fn scale(w: &mut [Fq], factor: Fq) {
    for k in 0..w.len() {
        w[k] = w[k] * factor;
    }
}

/// The hash H of FIPS 204, which is SHAKE256, on the concatenation of parts.
fn hash(parts: &[&[u8]]) -> Stream {
    shake(136, parts)
}

/// (r - r0)/m and r0, for r0 the centred residue of r modulo m (section 2.3 of FIPS 204).
fn split(r: Fq, m: i64) -> (i64, i64) {
    let r = r.value() as i64;
    let low = if r % m > m / 2 { r % m - m } else { r % m };
    ((r - low) / m, low)
}

/// UseHint (Algorithm 40) on Decompose (Algorithm 36). With no hint it is HighBits (Algorithm 37).
fn use_hint(hint: bool, r: Fq) -> i64 {
    let (high, low) = split(r, 2 * GAMMA2);
    // Decompose maps a high part of 16 to 0 and lowers the low part by 1. That low part is never above 0, so
    // its sign is unchanged and reducing modulo 16 gives the same result.
    let step = if low > 0 { 1 } else { -1 };
    (high + step * hint as i64).rem_euclid(16)
}

/// The matrix A of 6 by 5 ring elements, held in the NTT domain.
#[derive(Clone)]
pub struct Matrix {
    rho: [u8; 32],
    entries: Vec<Fq>,
}

impl Matrix {
    /// ExpandA (Algorithm 32).
    pub fn expand(rho: &[u8; 32]) -> Self {
        let mut entries = Vec::with_capacity(K * L * N);
        for e in 0..K * L {
            Self::element(rho, e, &mut entries);
        }
        Self { rho: *rho, entries }
    }

    /// Appends the element in row e / 5 and column e mod 5 (Algorithm 30).
    fn element(rho: &[u8; 32], e: usize, entries: &mut Vec<Fq>) {
        let mut stream = shake(168, &[rho, &[(e % L) as u8, (e / L) as u8]]);
        for _ in 0..N {
            entries.push(stream.value());
        }
    }

    pub fn rho(&self) -> &[u8; 32] {
        &self.rho
    }

    /// The entry of NTT(A) that meets element j of a vector at place c of NTT(A v).
    pub fn entry(&self, c: usize, j: usize) -> Fq {
        self.entries[N * (L * (c / N) + j) + c % N]
    }

    /// A v, for a vector of 1,280 coordinates.
    pub fn apply(&self, v: &[Fq]) -> Secret<Vec<Fq>> {
        let mut v = Secret::new(v.to_vec());
        ntt(&mut v);
        let mut product = Secret::new(vec![Fq::ZERO; LEN_K]);
        self.rows(&v, &mut product);
        inverse_ntt(&mut product);
        product
    }

    /// A v in a protocol run. The commitments of a batch and the image of the key both go through this one
    /// function, so that an implementation that applies A otherwise than the writer of a stored share refuses
    /// that stored share.
    pub fn times(&self, v: &[Fq]) -> Secret<Vec<Fq>> {
        let product = self.apply(v);
        product
    }

    /// NTT(A v) from NTT(v).
    fn rows(&self, v: &[Fq], product: &mut [Fq]) {
        for c in 0..LEN_K {
            product[c] = self.row(v, c);
        }
    }

    fn row(&self, v: &[Fq], c: usize) -> Fq {
        let mut sum = Fq::ZERO;
        for j in 0..L {
            sum = sum + v[N * j + c % N] * self.entry(c, j);
        }
        sum
    }
}

/// A challenge c, held in the NTT domain.
pub struct Challenge(pub [Fq; N]);

impl Challenge {
    /// The challenge of c tilde, in the NTT domain.
    pub fn sample(ctilde: &[u8; 48]) -> Self {
        Self::of(&ball(ctilde))
    }

    /// The challenge with these coefficients, in the NTT domain.
    pub fn of(c: &[i64; N]) -> Self {
        let mut values = [Fq::ZERO; N];
        for i in 0..N {
            values[i] = Fq::from_i64(c[i]);
        }
        ntt(&mut values);
        Self(values)
    }

    /// c times each ring element of `v`.
    pub fn times(&self, v: &[Fq]) -> Vec<Fq> {
        let mut v = v.to_vec();
        ntt(&mut v);
        self.by_entries(&mut v);
        inverse_ntt(&mut v);
        v
    }

    fn by_entries(&self, v: &mut [Fq]) {
        for k in 0..v.len() {
            v[k] = v[k] * self.0[k % N];
        }
    }
}

/// SampleInBall (Algorithm 29), by coefficient.
pub fn ball(ctilde: &[u8; 48]) -> [i64; N] {
    let mut xof = shake(136, &[ctilde]);
    let (signs, mut c) = (u64::from_le_bytes(xof.bytes()), [0; N]);
    for i in N - TAU..N {
        let j = place(&mut xof, i);
        c[i] = c[j];
        c[j] = if signs >> (i + TAU - N) & 1 == 1 { -1 } else { 1 };
    }
    c
}

/// The next byte of the stream that is at most i.
fn place(xof: &mut Stream, i: usize) -> usize {
    let mut j = xof.bytes::<1>()[0] as usize;
    while j > i {
        j = xof.bytes::<1>()[0] as usize;
    }
    j
}

/// c tilde = H(mu || w1Encode(w1), 48) (Algorithms 7 and 28).
pub fn ctilde(mu: &[u8; 64], w1: &[i64]) -> [u8; 48] {
    let (mut values, mut encoded) = (Vec::with_capacity(w1.len()), Vec::new());
    for k in 0..w1.len() {
        values.push(w1[k] as u64);
    }
    Vector::integers(LEN_K, 4).write_words(&mut encoded, &values);
    hash(&[mu, &encoded]).bytes()
}

/// A public key that keeps the whole of t = A s1 + s2. A stock verifier takes its bytes, which hold only the
/// high part t1.
#[derive(Clone)]
pub struct PublicKey {
    matrix: Matrix,
    t: Vec<Fq>,
    bytes: [u8; PK_BYTES],
}

impl PublicKey {
    /// The key of A and a t of 1,536 coordinates, by Power2Round (Algorithm 35) and pkEncode (Algorithm 22).
    pub fn new(matrix: Matrix, t: Vec<Fq>) -> Self {
        let (mut written, mut bytes) = (matrix.rho.to_vec(), [0; PK_BYTES]);
        Vector::integers(LEN_K, 10).write_words(&mut written, &high_parts(&t));
        // The 32 bytes of rho and the 1,536 high parts of t, of 10 bits each, fill 1,952 bytes.
        bytes.copy_from_slice(&written);
        Self { matrix, t, bytes }
    }

    pub fn matrix(&self) -> &Matrix {
        &self.matrix
    }

    pub fn t(&self) -> &[Fq] {
        &self.t
    }

    /// The bytes that a stock verifier takes.
    pub fn bytes(&self) -> &[u8; PK_BYTES] {
        &self.bytes
    }

    /// tr = H(pk, 64) (Algorithm 6).
    pub fn tr(&self) -> [u8; 64] {
        hash(&[&self.bytes]).bytes()
    }

    /// mu = H(tr || M', 64) (Algorithm 7).
    pub fn mu(&self, message: &[u8]) -> [u8; 64] {
        hash(&[&self.tr(), message]).bytes()
    }

    /// A z - c t1 2^13, with t1 read from the key's bytes (Algorithms 8 and 23).
    fn near(&self, c: &[u8; 48], z: &[i64]) -> Vec<Fq> {
        let az = self.matrix.apply(&residues(z));
        let t1 = raised(&Vector::integers(LEN_K, 10).read_words(&self.bytes[32..]));
        let mut near = Challenge::sample(c).times(&t1);
        take_from(&az, &mut near);
        near
    }

    /// sigEncode(c tilde, z, h) (Algorithms 20 and 26), where h marks each coordinate at which HighBits of A
    /// z - c t1 2^13 differs from w1. None if there are more than 55 hints, a coefficient of z has size
    /// gamma1 or more, or Verify_internal refuses the bytes.
    pub fn signature(&self, mu: &[u8; 64], c: &[u8; 48], z: &[i64], w1: &[i64]) -> Option<Vec<u8>> {
        let places = differing(&self.near(c, z), w1);
        if places.len() > OMEGA || !within(z, GAMMA1) {
            return None;
        }
        let mut signature = c.to_vec();
        Vector::integers(LEN_L, 20).write_words(&mut signature, &packed(z));
        write_places(&mut signature, &places);
        write_counts(&mut signature, &places);
        if self.verified(mu, &signature) { Some(signature) } else { None }
    }

    /// Verify_internal (Algorithm 8) on the 3,309 bytes of a signature, with sigDecode (Algorithms 21 and
    /// 27).
    fn verified(&self, mu: &[u8; 64], signature: &[u8]) -> bool {
        let (mut c, h) = ([0; 48], &signature[48 + LEN_L * 20 / 8..]);
        c.copy_from_slice(&signature[..48]);
        let z = centred(&Vector::integers(LEN_L, 20).read_words(&signature[48..48 + LEN_L * 20 / 8]));
        let Some((hints, count)) = hints(h) else { return false };
        let w1 = hinted(&self.near(&c, &z), &hints);
        zero(h, count, OMEGA) && within(&z, GAMMA1 - BETA) && ctilde(mu, &w1) == c
    }

    /// Verify_internal on a message and signature bytes from any source. A signature of the wrong length
    /// fails.
    pub fn verifies(&self, message: &[u8], signature: &[u8]) -> bool {
        signature.len() == SIGNATURE_BYTES && self.verified(&self.mu(message), signature)
    }
}

/// The high parts that Power2Round gives.
fn high_parts(t: &[Fq]) -> Vec<u64> {
    let mut high = Vec::with_capacity(t.len());
    for k in 0..t.len() {
        high.push(split(t[k], 1 << 13).0 as u64);
    }
    high
}

fn residues(z: &[i64]) -> Vec<Fq> {
    let mut residues = Vec::with_capacity(z.len());
    for k in 0..z.len() {
        residues.push(Fq::from_i64(z[k]));
    }
    residues
}

/// t1 2^13.
fn raised(t1: &[u64]) -> Vec<Fq> {
    let mut raised = Vec::with_capacity(t1.len());
    for k in 0..t1.len() {
        raised.push(Fq::reduce(t1[k] << 13));
    }
    raised
}

/// Puts a - b in the place of b.
fn take_from(a: &[Fq], b: &mut [Fq]) {
    for k in 0..b.len() {
        b[k] = a[k] - b[k];
    }
}

/// z from its packed form gamma1 - z (Algorithm 19).
fn centred(packed: &[u64]) -> Vec<i64> {
    let mut z = Vec::with_capacity(packed.len());
    for k in 0..packed.len() {
        z.push(GAMMA1 - packed[k] as i64);
    }
    z
}

/// The hints and the count of used places, if the counts and places rise as Algorithm 21 asks. The caller
/// tests that the places after the count are zero.
fn hints(h: &[u8]) -> Option<(Vec<bool>, usize)> {
    let (mut hints, mut from) = (vec![false; LEN_K], 0);
    for i in 0..K {
        let end = h[OMEGA + i] as usize;
        if end < from || end > OMEGA || !rising(h, from, end) {
            return None;
        }
        mark(&mut hints, N * i, h, from, end);
        from = end;
    }
    Some((hints, from))
}

fn rising(places: &[u8], from: usize, end: usize) -> bool {
    let mut rises = true;
    for k in from + 1..end {
        rises = rises && places[k - 1] < places[k];
    }
    rises
}

fn mark(hints: &mut [bool], start: usize, places: &[u8], from: usize, end: usize) {
    for k in from..end {
        hints[start + places[k] as usize] = true;
    }
}

fn zero(places: &[u8], from: usize, end: usize) -> bool {
    let mut zero = true;
    for k in from..end {
        zero = zero && places[k] == 0;
    }
    zero
}

/// UseHint on each coordinate.
fn hinted(w: &[Fq], hints: &[bool]) -> Vec<i64> {
    let mut w1 = Vec::with_capacity(w.len());
    for k in 0..w.len() {
        w1.push(use_hint(hints[k], w[k]));
    }
    w1
}

/// Whether each coordinate of z has a size below the bound.
fn within(z: &[i64], bound: i64) -> bool {
    let mut within = true;
    for k in 0..z.len() {
        within = within && -bound < z[k] && z[k] < bound;
    }
    within
}

/// The coordinates at which HighBits of w differs from w1, in rising order.
fn differing(w: &[Fq], w1: &[i64]) -> Vec<usize> {
    let mut places = Vec::new();
    for k in 0..w.len() {
        if use_hint(false, w[k]) != w1[k] {
            places.push(k);
        }
    }
    places
}

/// The packed form gamma1 - z (Algorithm 17).
fn packed(z: &[i64]) -> Vec<u64> {
    let mut packed = Vec::with_capacity(z.len());
    for k in 0..z.len() {
        packed.push((GAMMA1 - z[k]) as u64);
    }
    packed
}

/// Appends the place of each hint within its ring element, padded with zeros to 55 bytes.
fn write_places(out: &mut Vec<u8>, places: &[usize]) {
    for i in 0..OMEGA {
        out.push(if i < places.len() { (places[i] % N) as u8 } else { 0 });
    }
}

/// Appends for each ring element the count of hints up to its end.
fn write_counts(out: &mut Vec<u8>, places: &[usize]) {
    for i in 0..K {
        out.push(below(places, N * (i + 1)) as u8);
    }
}

fn below(places: &[usize], end: usize) -> usize {
    let mut count = 0;
    for i in 0..places.len() {
        if places[i] < end {
            count += 1;
        }
    }
    count
}
