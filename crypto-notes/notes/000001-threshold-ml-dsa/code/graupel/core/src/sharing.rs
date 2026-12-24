//! Shamir shares of the opening key modulo Q, and additive shares of a ciphertext's phase.
//!
//! A vector modulo Q is six limbs of one even length, which hold its residues modulo each prime in turn.
use crate::Abort;
use core::hint::black_box;
use graupel_fhe::opening::{Ciphertext, DEGREE, LIMBS, PRIMES, Ring, Words};
use mldsa::Stream;
use zeroize::{Zeroize, Zeroizing};

/// Each prime has 28 bits, so two residues fill seven bytes.
const BITS: u32 = 28;
const LOW: u64 = (1 << BITS) - 1;

/// The bytes of count values modulo Q.
pub const fn length(count: usize) -> usize {
    LIMBS * count / 2 * 7
}

/// The bytes of a vector: limb after limb, 28 bits a residue.
pub fn write(x: &[u32]) -> Zeroizing<Vec<u8>> {
    let mut out = Zeroizing::new(Vec::with_capacity(x.len() / 2 * 7));
    for k in 0..x.len() / 2 {
        out.extend_from_slice(&(x[2 * k] as u64 | (x[2 * k + 1] as u64) << BITS).to_le_bytes()[..7]);
    }
    out
}

/// A word whose top bit is set if a value of 28 bits is not below the prime.
fn over(limb: &[u32], p: u64) -> u32 {
    let mut over = 0;
    for k in 0..limb.len() {
        over |= (p as u32 - 1).wrapping_sub(limb[k]);
    }
    over
}

/// Reads count values. They may be secret, so one test follows them all.
pub fn read(bytes: &[u8], count: usize) -> Result<Words, Abort> {
    if bytes.len() != length(count) {
        return Err(Abort::Malformed);
    }
    let (mut out, mut any) = (Zeroizing::new(Vec::with_capacity(LIMBS * count)), 0);
    for k in 0..LIMBS * count / 2 {
        let mut word = [0; 8];
        word[..7].copy_from_slice(&bytes[7 * k..7 * k + 7]);
        let both = u64::from_le_bytes(word);
        out.push((both & LOW) as u32);
        out.push((both >> BITS) as u32);
    }
    for i in 0..LIMBS {
        any |= over(&out[i * count..(i + 1) * count], PRIMES[i]);
    }
    // Whether all values are in range is public.
    if ct::open(black_box(any) >> 31 == 0) { Ok(out) } else { Err(Abort::Malformed) }
}

fn draw_limb(out: &mut Vec<u32>, count: usize, p: u64, stream: &mut Stream) {
    for _ in 0..count {
        let mut x = p;
        // How many tries are refused is public, and says nothing of the value that is kept.
        while ct::open(x >= p) {
            let mut word = [0; 4];
            stream.squeeze(&mut word);
            x = (u32::from_le_bytes(word) & 0x0fff_ffff) as u64;
        }
        out.push(x as u32);
    }
}

/// A uniform vector modulo Q, prime after prime.
pub fn draw(count: usize, stream: &mut Stream) -> Words {
    let mut out = Zeroizing::new(Vec::with_capacity(LIMBS * count));
    for i in 0..LIMBS {
        draw_limb(&mut out, count, PRIMES[i], stream);
    }
    out
}

/// The inverse of a public value modulo a prime of Q, as its power p - 2.
fn inverse(x: u64, p: u64) -> u64 {
    let mut y = 1;
    for k in 0..BITS {
        y = y * y % p * if (p - 2) >> (BITS - 1 - k) & 1 == 1 { x } else { 1 } % p;
    }
    y
}

fn less(u: u8, v: u8, p: u64) -> u64 {
    (p + u as u64 - v as u64) % p
}

fn weight(points: &[u8], x: u8, a: u8, p: u64) -> u64 {
    let (mut over, mut under) = (1, 1);
    for k in 0..points.len() {
        if points[k] != a {
            over = over * less(x, points[k], p) % p;
            under = under * less(a, points[k], p) % p;
        }
    }
    over * inverse(under, p) % p
}

/// The Lagrange weight of the point a, modulo each prime, in the value at x of the polynomial through distinct points.
pub fn lagrange(points: &[u8], x: u8, a: u8) -> [u64; LIMBS] {
    let mut out = [0; LIMBS];
    for i in 0..LIMBS {
        out[i] = weight(points, x, a, PRIMES[i]);
    }
    out
}

/// The powers 1, x, x^2 and so on modulo each prime.
fn powers(x: u64, count: usize) -> Vec<[u64; LIMBS]> {
    let (mut out, mut power) = (Vec::with_capacity(count), [1; LIMBS]);
    for _ in 0..count {
        out.push(power);
        for i in 0..LIMBS {
            power[i] = power[i] * x % PRIMES[i];
        }
    }
    out
}

/// The value at x of the polynomial with these coefficients, from degree 0 up.
pub fn evaluate(ring: &Ring, coefficients: &[Words], x: u8) -> Words {
    ring.combine(coefficients, &powers(x as u64, coefficients.len()))
}

/// A party's share times its Lagrange weight for one set of signers. These values sum to the opening key.
pub struct Weighted {
    slots: Words,
    first: bool,
}

impl Weighted {
    /// From the residues of a share. The signers rise and hold the party.
    pub fn new(ring: &Ring, share: &[u32], signers: &[u8], party: u8) -> Self {
        let mut residues = Zeroizing::new(share.to_vec());
        ring.scale(&mut residues, &lagrange(signers, 0, party));
        Self { slots: ring.from_residues(&residues), first: signers[0] == party }
    }

    /// Erases the share. No call of phase may follow.
    pub fn erase(&mut self) {
        (*self.slots).zeroize();
    }

    /// The weighted share in evaluation form.
    pub fn slots(&self) -> &[u32] {
        &self.slots
    }

    /// Whether the party is the least signer, which adds the half c0 of each ciphertext.
    pub fn first(&self) -> bool {
        self.first
    }

    /// The party's additive share of the phase c0 + c1 ok, in evaluation form.
    pub fn phase(&self, ring: &Ring, ciphertext: &Ciphertext) -> Words {
        let mut share = ring.mul(&ciphertext.c1, &self.slots);
        if self.first {
            ring.add(&mut share, &ciphertext.c0);
        }
        share
    }
}

/// The bytes of a share of the opening key.
pub const SHARE_BYTES: usize = length(DEGREE);
