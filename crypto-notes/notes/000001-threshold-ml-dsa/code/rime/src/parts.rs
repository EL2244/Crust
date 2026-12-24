//! The hashes, the draws, the rejection test, the key check and steering, for sibling crates that keep their own sets,
//! sessions and key generation. Each call passes its arguments on to the code that this crate's signers run, and
//! message_hash first tests the length of the context. A set is 65 or 87.
use crate::Digest;
use crate::Key;
use crate::accept;
use crate::arith;
use crate::arith::Pair;
use crate::ext;
use crate::fips;
use crate::frame;
use crate::hash;
use crate::keycheck;
use crate::pack;
use crate::params::Level;
use crate::params::Row;
use crate::params::Suite;
use crate::sample;
use crate::steer;
use crate::wipe::Wiped;
use gauss::Block;
use gauss::Poly;
use gauss::Shape;

/// A vector over the integers in two parts of l and k polynomials, wiped on drop.
pub struct Vector(Wiped<Pair>);

fn level(set: u8) -> Level {
    let suite = if set == 65 { Suite::Masked65 } else { Suite::Masked87 };
    Row::find(suite, 2, 2).expect("both suites have a row for 2 of 2").level
}

impl Vector {
    /// The zero vector of a set.
    pub fn zero(set: u8) -> Self {
        Self(arith::zero(&level(set)))
    }
    /// The first part.
    pub fn one(&self) -> &[Poly] {
        &self.0.0.one
    }
    /// The second part.
    pub fn two(&self) -> &[Poly] {
        &self.0.0.two
    }
    /// Both parts, to write.
    pub fn parts(&mut self) -> (&mut [Poly], &mut [Poly]) {
        let x = &mut *self.0.0;
        (&mut x.one, &mut x.two)
    }
}

/// A Gaussian vector under F's key, purpose and label, and whether the draw is good. The shape has the set's l and k.
pub fn gaussian(set: u8, shape: &Shape, key: &Key, purpose: u8, label: &Digest) -> (Vector, bool) {
    let (x, good) = sample::gaussian(&level(set), shape, key, purpose, label);
    (Vector(x), good)
}
/// c times a share over the integers, for a public challenge c with coefficients -1, 0 and 1.
pub fn times(set: u8, c: &Poly, share: &Vector) -> Vector {
    Vector(arith::times(&level(set), c, &share.0.0))
}
/// The thresholds of the rejection test for Z.
pub fn trials(z: u64) -> [u64; 64] {
    accept::trials(z)
}
/// <w1, w1> + 2 <w2, w2>.
pub fn energy(w: &Vector) -> i64 {
    accept::energy(&w.0.0)
}
/// The exponent e of the test, for the denominator L of shares, lnMZ, a nonce, w = c times the share and its energy.
pub fn exponent(den: u64, ln_mz: u64, nonce: &Vector, w: &Vector, energy: i64) -> i64 {
    accept::exponent(den, ln_mz, &nonce.0.0, &w.0.0, energy)
}
/// Accepts with probability about min(1, exp(-e / Z)), on 64 uniform words.
pub fn accept(trials: &[u64; 64], e: i64, words: &[u64; 64]) -> bool {
    accept::accept(trials, e, words)
}
/// The key check on a scaled share, with the integers nb, nom, tilt and off of a row.
pub fn key_check(set: u8, nb: u32, nom: u64, tilt: i64, off: i64, share: &Vector) -> bool {
    keycheck::key_check(&level(set), nb, nom, tilt, off, &share.0.0)
}

/// SHAKE256 of the input, read to the length of out.
pub fn shake256(input: &[u8], out: &mut [u8]) {
    hash::shake256(input, out)
}
/// Sets out[m] to F(key, purpose, first + m, label).
pub fn f(key: &Key, purpose: u8, first: u32, label: &Digest, out: &mut [Block]) {
    out.copy_from_slice(&hash::f(key, purpose, first, out.len(), label).0)
}
/// Sets out to the 64 coins of the rejection test under F's key and label.
pub fn coins(key: &Key, label: &Digest, out: &mut [u64; 64]) {
    out.copy_from_slice(&frame::coins(key, label, 64).0)
}
/// tr of FIPS 204.
pub fn key_hash(pk: &[u8]) -> Digest {
    frame::key_hash(pk)
}
/// mu of FIPS 204 in the pure mode, unless the context has over 255 bytes.
pub fn message_hash(tr: &Digest, ctx: &[u8], msg: &[u8]) -> Option<Digest> {
    if ctx.len() <= 255 { Some(frame::message_hash(tr, ctx, msg)) } else { None }
}
/// A vector with the coefficients of a secret key of FIPS 204 under F's key and label, and whether the draw is good.
pub fn bounded(set: u8, key: &Key, label: &Digest) -> (Vector, bool) {
    let (x, good) = sample::bounded(&level(set), key, label);
    (Vector(x), good)
}
/// Scale(x) = (x1, 4 x2), for values below 2^29.
pub fn scaled(set: u8, x: &Vector) -> Vector {
    let level = level(set);
    let mut out = Pair { one: arith::zeros(level.l), two: arith::zeros(level.k) };
    arith::add_scaled(1, &x.0.0, &mut out);
    Vector(Wiped::new(out))
}
/// Appends the low bits bits of each value. While the values are secret, out must have the room already.
pub fn put(out: &mut Vec<u8>, v: &[Poly], bits: u32) {
    pack::put(out, v, bits)
}
/// The count polynomials with which b starts, at bits bits a value, at most 25.
pub fn take(b: &[u8], bits: u32, count: usize) -> Vec<Poly> {
    pack::take(b, bits, count)
}
/// Adds x to acc mod 2^bits.
pub fn add_wrapped(x: &[Poly], bits: u32, acc: &mut [Poly]) {
    pack::add_wrapped(1, x, bits, acc)
}
/// Adds the first part of x to acc mod 2^bits.
pub fn add_first(x: &Vector, bits: u32, acc: &mut [Poly]) {
    pack::add_wrapped(1, &x.0.0.one, bits, acc)
}

/// The matrix A.
pub struct Matrix(fips::Matrix);
/// The tables of steering for one key.
pub struct Steering(steer::Table);
/// What steering picks for one attempt.
pub struct Pick {
    /// The number of the offset, below 4,096.
    pub shift: u32,
    /// The buckets, with values in 0..15.
    pub w1: Vec<Poly>,
    /// The commitment hash.
    pub ctilde: Vec<u8>,
    /// The challenge.
    pub c: Poly,
}

/// ExpandA.
pub fn expand_a(set: u8, rho: &[u8; 32]) -> Matrix {
    Matrix(fips::expand_a(&level(set), rho))
}
/// Sets out to the image A x1 + x2 mod q.
pub fn image(a: &Matrix, x: &Vector, out: &mut [Poly]) {
    out.copy_from_slice(&arith::image(&a.0, &x.0.0).0)
}
/// The tables for A and t0, the signed low part of the key t.
pub fn steering(a: &Matrix, t0: &[Poly]) -> Steering {
    Steering(steer::table(&a.0, t0))
}
/// Steer on the message hash mu and an opened sum w in 0..q-1, for hid below 2^16, with eight choices.
pub fn steer(set: u8, t: &Steering, hid: u64, mu: &Digest, w: &[Poly]) -> Option<Pick> {
    let level = level(set);
    match steer::steer(&level, &t.0, hid, level.filter, 8, mu, w) {
        Some(p) => Some(Pick { shift: p.shift, w1: p.w1, ctilde: p.ctilde, c: p.c }),
        None => None,
    }
}
/// The offset u of a pick's shift.
pub fn offset(set: u8, shift: u32) -> Vec<Poly> {
    steer::offset(&level(set), shift)
}

/// The key pk on the matrix a and the hash tr, for the assembly of signatures.
pub fn public_key(set: mldsa::Set, pk: &[u8], a: &Matrix, tr: &Digest) -> Option<mldsa::PublicKey> {
    mldsa::PublicKey::with_matrix(set, pk, &a.0, tr)
}
/// ML-DSA.Verify at the set of a group's key.
pub fn verify_stock(set: mldsa::Set, pk: &[u8], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    ext::verify_stock(set, pk, ctx, msg, sig)
}

/// The ML-DSA-87 public key of a seed.
pub fn identity(seed: &Key) -> Vec<u8> {
    ext::identity(seed)
}
/// The ML-DSA-87 signature under the key of a seed, unless no attempt passes.
pub fn sign(seed: &Key, ctx: &[u8], msg: &[u8], rnd: &Key) -> Option<Vec<u8>> {
    ext::sign(seed, ctx, msg, rnd)
}
/// ML-DSA-87.Verify.
pub fn verify(vk: &[u8], ctx: &[u8], msg: &[u8], sig: &[u8]) -> bool {
    ext::verify(vk, ctx, msg, sig)
}
/// The ML-KEM-1024 encapsulation key of a seed d || z.
pub fn kem_public(dz: &Digest) -> Vec<u8> {
    ext::kem_public(dz)
}
/// The check of FIPS 203 on an encapsulation key, and the test for blank keys.
pub fn kem_valid(ek: &[u8]) -> bool {
    ext::kem_valid(ek)
}
/// Gives the ciphertext and sets key to the shared key, for an encapsulation key that passed its check.
pub fn encaps(ek: &[u8], coins: &Key, key: &mut Key) -> Vec<u8> {
    let (ct, shared) = ext::encaps(ek, coins);
    *key = *shared.0;
    ct
}
/// Sets key to the shared key, for a ciphertext of its length.
pub fn decaps(dz: &Digest, ct: &[u8], key: &mut Key) {
    *key = *ext::decaps(dz, ct).0;
}
