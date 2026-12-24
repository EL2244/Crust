//! The SHAKE functions of FIPS 202.

use crate::keccak::keccak_f_times8;
pub use crate::keccak::{ROTATIONS, ROUND_CONSTANTS, keccak_f};

/// A SHAKE sponge with a rate of `RATE` bytes, in its absorbing phase.
#[derive(Clone, Default)]
pub struct Shake<const RATE: usize> {
    state: [u64; 25],
    position: usize,
}

/// SHAKE128, the hash of FAEST at the 128-bit level.
pub type Shake128 = Shake<168>;
/// SHAKE256.
pub type Shake256 = Shake<136>;

/// A SHAKE sponge in its squeezing phase.
pub struct Xof<const RATE: usize>(Shake<RATE>);

impl<const RATE: usize> Shake<RATE> {
    /// An empty sponge.
    pub fn new() -> Self {
        Self::default()
    }

    /// Appends `data` to the input.
    pub fn absorb(&mut self, mut data: &[u8]) -> &mut Self {
        while !data.is_empty() {
            let (now, later) = data.split_at(data.len().min(RATE - self.position));
            for (byte, input) in crate::bits::bytes_mut(&mut self.state)[self.position..].iter_mut().zip(now)
            {
                *byte ^= input;
            }
            self.position += now.len();
            if self.position == RATE {
                keccak_f(&mut self.state);
                self.position = 0;
            }
            data = later;
        }
        self
    }

    /// Eight copies of this sponge, to be continued in parallel.
    #[inline]
    pub fn times8(&self) -> ShakeTimes8<RATE> {
        ShakeTimes8 { states: self.state.map(|word| [word; 8]), position: self.position }
    }

    /// The output stream for the input so far.
    pub fn finish(&self) -> Xof<RATE> {
        let mut sponge = self.clone();
        let bytes = crate::bits::bytes_mut(&mut sponge.state);
        bytes[self.position] ^= 0x1f;
        bytes[RATE - 1] ^= 0x80;
        sponge.position = RATE;
        Xof(sponge)
    }
}

impl<const RATE: usize> Drop for Shake<RATE> {
    fn drop(&mut self) {
        crate::ct::wipe(&mut self.state);
    }
}

impl<const RATE: usize> Xof<RATE> {
    /// Overwrites `out` with the next output bytes.
    pub fn fill(&mut self, mut out: &mut [u8]) {
        let sponge = &mut self.0;
        while !out.is_empty() {
            if sponge.position == RATE {
                keccak_f(&mut sponge.state);
                sponge.position = 0;
            }
            let (now, later) = out.split_at_mut(out.len().min(RATE - sponge.position));
            now.copy_from_slice(&crate::bits::bytes(&sponge.state)[sponge.position..][..now.len()]);
            sponge.position += now.len();
            out = later;
        }
    }

    /// The next `N` output bytes.
    pub fn bytes<const N: usize>(&mut self) -> [u8; N] {
        let mut out = [0; N];
        self.fill(&mut out);
        out
    }
}

/// Eight SHAKE sponges that absorb inputs of equal length. With AVX-512 they cost little more than one;
/// otherwise they run one after another.
#[repr(C, align(64))]
pub struct ShakeTimes8<const RATE: usize> {
    states: [[u64; 8]; 25],
    position: usize,
}

impl<const RATE: usize> ShakeTimes8<RATE> {
    /// Appends `data[i]` to the input of sponge `i`.
    #[inline]
    pub fn absorb(&mut self, data: [&[u8]; 8]) -> &mut Self {
        let (length, mut done) = (data[0].len(), 0);
        assert!(data.iter().all(|input| input.len() == length));
        while done < length {
            let (words, offset) = (&mut self.states[self.position / 8], self.position % 8);
            let count = (length - done).min(8 - offset);
            for (word, input) in words.iter_mut().zip(data) {
                *word ^= word_at(input, done) << (8 * offset);
            }
            (done, self.position) = (done + count, self.position + count);
            if self.position == RATE {
                keccak_f_times8(&mut self.states);
                self.position = 0;
            }
        }
        self
    }

    /// The first `N` output bytes of each sponge, at most `RATE`.
    #[inline]
    pub fn finish<const N: usize>(mut self) -> [[u8; N]; 8] {
        const { assert!(N <= RATE) };
        self.states[self.position / 8].iter_mut().for_each(|word| *word ^= 0x1f << (8 * (self.position % 8)));
        self.states[RATE / 8 - 1].iter_mut().for_each(|word| *word ^= 1 << 63);
        keccak_f_times8(&mut self.states);
        let mut outputs = [[0; N]; 8];
        for (instance, output) in outputs.iter_mut().enumerate() {
            for (bytes, words) in output.chunks_mut(8).zip(&self.states) {
                bytes.copy_from_slice(&words[instance].to_le_bytes()[..bytes.len()]);
            }
        }
        outputs
    }
}

impl<const RATE: usize> Drop for ShakeTimes8<RATE> {
    fn drop(&mut self) {
        crate::ct::wipe(&mut self.states);
    }
}

/// The eight bytes of `input` from `start` on, padded with zeros.
#[inline]
fn word_at(input: &[u8], start: usize) -> u64 {
    if let Some(word) = input[start..].first_chunk() {
        u64::from_le_bytes(*word)
    } else if let Some(word) = input.last_chunk() {
        u64::from_le_bytes(*word) >> (8 * (start + 8 - input.len()))
    } else {
        input.iter().rev().fold(0, |word, &byte| word << 8 | u64::from(byte)) >> (8 * start)
    }
}

/// The general-purpose hash of our protocols: SHAKE256 of a domain name and a list of fields,
/// each prefixed with its length so that the encoding is injective.
pub fn tagged_hash(domain: &str, fields: &[&[u8]]) -> Xof<136> {
    tagged_sponge(domain, fields).finish()
}

/// The sponge of [`tagged_hash`], for a caller that appends a further input of fixed length.
pub fn tagged_sponge(domain: &str, fields: &[&[u8]]) -> Shake256 {
    let mut sponge = Shake256::new();
    for field in std::iter::once(&domain.as_bytes()).chain(fields) {
        sponge.absorb(&(field.len() as u64).to_le_bytes()).absorb(field);
    }
    sponge
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parallel_sponges_match_single_ones() {
        let data: [u8; 400] = crate::Prg::new([4; 32]).bytes();
        for (prefix, length) in
            (0..170).flat_map(|prefix| [0, 1, 5, 8, 21, 168, 341].map(|length| (prefix, length)))
        {
            let mut sponge = Shake128::new();
            let mut sponges = sponge.absorb(&data[..prefix]).times8();
            let inputs = std::array::from_fn(|i| &data[i..][..length]);
            sponges.absorb(inputs);
            assert_eq!(
                sponges.finish::<35>(),
                inputs.map(|input| sponge.clone().absorb(input).finish().bytes())
            );
        }
    }

    #[test]
    fn fips_202_vectors() {
        assert_eq!(Shake128::new().finish().bytes(), 0x7f9c2ba4e88f827d_u64.to_be_bytes());
        assert_eq!(Shake256::new().finish().bytes(), 0x46b9dd2b0ba88d13_u64.to_be_bytes());
        assert_eq!(
            Shake128::new().absorb(&[0xa3; 200]).finish().bytes(),
            0x131ab8d2b594946b_u64.to_be_bytes()
        );
    }

    #[test]
    fn output_does_not_depend_on_how_it_is_cut() {
        let whole: [u8; 400] = Shake128::new().finish().bytes();
        for first in 0..400 {
            let (mut xof, mut parts) = (Shake128::new().finish(), [0; 400]);
            let (head, tail) = parts.split_at_mut(first);
            xof.fill(head);
            xof.fill(tail);
            assert_eq!(parts, whole);
        }
    }
}
