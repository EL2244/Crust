//! The common reference string: public elements that G expands, most of them constants and some under a key's CRS
//! seed. The caller keeps one Crs, fills it before a session starts, and lends it to each call.
use crate::channel::Wiped;
use crate::engine::params::{ESCROWED, RANK};
use crate::hash::{Digest, Four, Stream, Words, g};
use crate::labels;
use crate::layout::Layout;
use crate::ring::{ESCROW, Modulus, N, PRIMES, Prime, Residues, TRIES};

/// The matrix V of one signer's escrow under one seed.
struct Keys {
    seed: Option<Digest>,
    number: u16,
    escrow: Residues,
}

/// The parts of the common reference string that have been expanded.
pub struct Crs {
    /// The element A of each ciphertext.
    a: Vec<Residues>,
    /// The elements of the joint key and of the commitment to masks, and the escrow's matrix U, row by row.
    pub(crate) ka: Residues,
    pub(crate) ca: Residues,
    pub(crate) cb: Residues,
    pub(crate) cm: Residues,
    pub(crate) ae: Residues,
    keys: Vec<Wiped<Keys>>,
}

impl Crs {
    /// The elements that all sessions read.
    pub fn new() -> Self {
        Self {
            a: Vec::new(),
            ka: expand(Modulus::Q2, N, "ka", None, 0, 1, 1),
            ca: expand(Modulus::Q3, N, "ca", None, 0, 1, 1),
            cb: expand(Modulus::Q3, N, "cb", None, 0, 1, 1),
            cm: expand(Modulus::Q1, N, "cm", None, 0, 1, 1),
            ae: expand(Modulus::Q3, ESCROW, "ae", None, 0, RANK, RANK),
            keys: Vec::new(),
        }
    }

    /// Expands what a session on this seed, these signers and this layout reads.
    pub fn expand_for(&mut self, seed: Option<Digest>, signers: &[u8], layout: &Layout) {
        self.expand_ciphertexts(layout);
        for i in 0..signers.len() {
            self.expand_keys(seed, signers[i] as u16);
        }
    }

    fn expand_ciphertexts(&mut self, layout: &Layout) {
        for k in self.a.len()..layout.ciphertexts() {
            self.a.push(expand(Modulus::Q1, N, "ct", None, k, 1, 1));
        }
    }

    fn expand_keys(&mut self, seed: Option<Digest>, number: u16) {
        if self.find(seed, number) == self.keys.len() {
            let escrow =
                expand(Modulus::Q3, ESCROW, "w", seed, ESCROWED * (number as usize - 1), ESCROWED, RANK);
            self.keys.push(Wiped::new(Keys { seed, number, escrow }));
        }
    }

    /// Drops the elements of all parties, and keeps the constants. A session that still runs needs them, so a design
    /// tests holds at each step.
    pub fn forget_parties(&mut self) {
        self.keys = Vec::new();
    }

    /// Whether all that a session reads has been expanded.
    pub fn holds(&self, seed: Option<Digest>, signers: &[u8], layout: &Layout) -> bool {
        let mut holds = self.a.len() >= layout.ciphertexts();
        for i in 0..signers.len() {
            holds &= self.find(seed, signers[i] as u16) < self.keys.len();
        }
        holds
    }

    /// The position of a party's elements, or the count of positions if they are missing.
    fn find(&self, seed: Option<Digest>, number: u16) -> usize {
        let mut found = self.keys.len();
        for k in 0..self.keys.len() {
            if self.keys[k].number == number && self.keys[k].seed == seed {
                found = k;
            }
        }
        found
    }

    /// The public element of ciphertext k.
    pub fn a(&self, k: usize) -> &Residues {
        &self.a[k]
    }

    /// The matrix V of a signer, row by row.
    pub fn escrow(&self, seed: Option<Digest>, index: u8) -> &Residues {
        &self.keys[self.find(seed, index as u16)].escrow
    }
}

impl Default for Crs {
    fn default() -> Self {
        Self::new()
    }
}

/// The stream of the element with this name at row i and column j, mod prime number prime.
pub fn stream(name: &str, seed: Option<Digest>, i: usize, j: usize, prime: usize) -> Stream {
    assert!(i < 1 << 16 && j < 1 << 16, "the numbers have two bytes");
    let (i, j, prime) = ((i as u16).to_le_bytes(), (j as u16).to_le_bytes(), (prime as u16).to_le_bytes());
    match seed {
        Some(seed) => g(labels::CRS, &[name.as_bytes(), &seed, &i, &j, &prime]),
        None => g(labels::CRS, &[name.as_bytes(), &i, &j, &prime]),
    }
}

/// A matrix of uniform elements, row by row from row first on. Four streams run side by side, and a last
/// group of fewer elements leaves some unread.
fn expand(
    modulus: Modulus,
    degree: usize,
    name: &str,
    seed: Option<Digest>,
    first: usize,
    rows: usize,
    columns: usize,
) -> Residues {
    let (count, mut out) = (rows * columns, Residues::zero(modulus, degree * rows * columns));
    for group in 0..(count * modulus.count() + 3) / 4 {
        let (mut streams, mut primes, mut values) = (Vec::new(), [0; 4], vec![0; 4 * degree]);
        for l in 0..4 {
            let (prime, e) = (modulus.first() + (4 * group + l) / count, (4 * group + l) % count);
            streams.push(stream(name, seed, first + e / columns, e % columns, prime));
            primes[l] = if prime < modulus.end() { prime } else { 4 };
        }
        fill(Four::of(streams), primes, &mut values);
        for l in 0..4 {
            if primes[l] < 4 {
                let at = degree * ((4 * group + l) % count);
                out.row_mut(primes[l])[at..at + degree]
                    .copy_from_slice(&values[degree * l..degree * (l + 1)]);
            }
        }
    }
    out
}

/// Takes candidates from the held bits while whole ones remain and the lane has room. It gives what is left of the
/// bits, their count, and the count of values kept.
fn drain(
    prime: Prime,
    lane: &mut [u64],
    mut held: u128,
    mut bits: u32,
    mut filled: usize,
) -> (u128, u32, usize) {
    let width = (prime.bits + 7) / 8 * 8;
    while bits >= width && filled < lane.len() {
        let x = held as u64 & u64::MAX >> (64 - prime.bits);
        lane[filled] = x;
        filled += (x < prime.value) as usize;
        held >>= width;
        bits -= width;
    }
    (held, bits, filled)
}

/// Fills each quarter of values with residues of its prime, as Prime::draw reads them from its stream. The
/// number 4 names no prime. Places that are still empty after 2 degree + TRIES words are 0.
fn fill(mut streams: Four, primes: [usize; 4], values: &mut [u64]) {
    let (degree, mut filled, mut held, mut bits) = (values.len() / 4, [0; 4], [0u128; 4], [0; 4]);
    let (mut missing, mut room) = (true, 2 * degree + TRIES);
    while missing && room > 0 {
        let words = streams.four();
        missing = false;
        for l in 0..4 {
            if primes[l] < 4 && filled[l] < degree {
                let lane = &mut values[degree * l..degree * (l + 1)];
                let all = held[l] | (words[l] as u128) << bits[l];
                (held[l], bits[l], filled[l]) = drain(PRIMES[primes[l]], lane, all, bits[l] + 64, filled[l]);
                missing |= filled[l] < degree;
            }
        }
        room -= 1;
    }
    for l in 0..4 {
        if primes[l] < 4 {
            for i in filled[l]..degree {
                values[degree * l + i] = 0;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::Stream;

    /// One lane of eight places on a stream that starts with this many words of ones and goes on with bytes of 1.
    fn filled(refused: usize) -> Vec<u64> {
        let mut bytes = vec![0xff; 8 * refused];
        bytes.resize(bytes.len() + 128, 1);
        let idle = || Stream::given(Vec::new());
        let mut values = vec![7; 32];
        fill(Four::new([Stream::given(bytes), idle(), idle(), idle()]), [0, 4, 4, 4], &mut values);
        values
    }

    #[test]
    fn a_fill_stops_after_its_words() {
        let (inside, spent) = (filled(TRIES), filled(16 + TRIES));
        assert!(inside[..8].iter().all(|&x| x != 0 && x != 7));
        assert_eq!(spent[..8], [0; 8]);
        assert!(inside[8..].iter().chain(&spent[8..]).all(|&x| x == 7));
    }
}
