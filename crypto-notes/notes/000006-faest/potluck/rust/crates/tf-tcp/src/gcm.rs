//! AES-128-GCM (NIST SP 800-38D) with 96-bit nonces.
//!
//! GHASH is computed through POLYVAL, as in Appendix A of RFC 8452, which avoids reflecting bits.

use std::arch::x86_64::*;
use tf_core::aes::{Aes128, last_round, ordered_round};
use tf_core::{Gf128, ct, unroll};

/// The length of an authentication tag.
pub(crate) const TAG: usize = 16;

/// The number of blocks that are encrypted together and share one reduction.
const WIDTH: usize = 8;
type Group = [u8; 16 * WIDTH];

/// An expanded key.
pub(crate) struct Gcm {
    aes: Aes128,
    /// The hash key to the powers `WIDTH`, ..., 1.
    powers: [Gf128; WIDTH],
}

tf_core::spare!(Gcm { aes, powers });

impl Gcm {
    pub(crate) fn new(key: [u8; 16]) -> Self {
        let aes = Aes128::new(Gf128::from_bytes(key));
        let h = reverse(aes.encrypt([Gf128::ZERO])[0]).to_u128();
        let h_times_x = Gf128::new(h << 1) ^ MODULUS.times_bit(h >> 127 == 1);
        let mut powers = [h_times_x; WIDTH];
        for i in (1..WIDTH).rev() {
            powers[i - 1] = Sum::default().add(powers[i], h_times_x).reduce();
        }
        Self { aes, powers }
    }

    /// Encrypts `plain` into `cipher`, which has the same length, and returns the tag.
    pub(crate) fn seal(
        &self,
        nonce: [u8; 12],
        associated: &[u8],
        plain: &[u8],
        cipher: &mut [u8],
    ) -> [u8; TAG] {
        assert_eq!(plain.len(), cipher.len());
        let mut pass = Pass::new(self, nonce, associated, plain.len());
        let ((plain_groups, plain_rest), (cipher_groups, cipher_rest)) =
            (plain.as_chunks(), cipher.as_chunks_mut());
        // Hashing lags one group behind encryption, so that the two can overlap.
        let mut unhashed = None;
        for (plain, cipher) in plain_groups.iter().zip(cipher_groups) {
            pass.crypt_and_hash(plain, cipher, unhashed);
            unhashed = Some(&*cipher);
        }
        if let Some(group) = unhashed {
            pass.hash(group);
        }
        pass.crypt(plain_rest, cipher_rest);
        pass.hash(cipher_rest);
        pass.tag()
    }

    /// Decrypts `cipher` into `plain`. If `tag` is wrong, zeroes `plain` and returns false.
    #[must_use]
    pub(crate) fn open(
        &self,
        nonce: [u8; 12],
        associated: &[u8],
        cipher: &[u8],
        tag: &[u8],
        plain: &mut [u8],
    ) -> bool {
        assert_eq!(plain.len(), cipher.len());
        let mut pass = Pass::new(self, nonce, associated, plain.len());
        let ((cipher_groups, cipher_rest), (plain_groups, plain_rest)) =
            (cipher.as_chunks(), plain.as_chunks_mut());
        for (cipher, plain) in cipher_groups.iter().zip(plain_groups) {
            pass.crypt_and_hash(cipher, plain, Some(cipher));
        }
        pass.crypt(cipher_rest, plain_rest);
        pass.hash(cipher_rest);
        let authentic = ct::eq(&pass.tag(), tag);
        if !authentic {
            ct::wipe(plain);
        }
        authentic
    }
}

impl Drop for Gcm {
    fn drop(&mut self) {
        ct::wipe(&mut self.powers);
    }
}

/// One encryption or decryption in progress.
struct Pass<'a> {
    key: &'a Gcm,
    /// The last counter block used, byte-reversed.
    counter: Gf128,
    digest: Gf128,
    lengths: u128,
    tag_mask: Gf128,
}

impl<'a> Pass<'a> {
    #[inline(always)]
    fn new(key: &'a Gcm, nonce: [u8; 12], associated: &[u8], length: usize) -> Self {
        assert!(length / 16 < u32::MAX as usize - 1, "the block counter would wrap");
        let mut block = [0; 16];
        block[..12].copy_from_slice(&nonce);
        let counter = reverse(Gf128::from_bytes(block));
        let lengths = (8 * associated.len() as u128) << 64 | (8 * length as u128);
        let mut pass = Self { key, counter, digest: Gf128::ZERO, lengths, tag_mask: Gf128::ZERO };
        [pass.tag_mask] = key.aes.encrypt([pass.next_counter()]);
        pass.hash(associated);
        pass
    }

    #[inline(always)]
    fn next_counter(&mut self) -> Gf128 {
        // SAFETY: SSE2 is part of x86-64.
        self.counter.0 = unsafe { _mm_add_epi32(self.counter.0, Gf128::ONE.0) };
        reverse(self.counter)
    }

    /// Applies the key stream one block at a time.
    #[inline(always)]
    fn crypt(&mut self, input: &[u8], output: &mut [u8]) {
        for (input, output) in input.chunks(16).zip(output.chunks_mut(16)) {
            let [stream] = self.key.aes.encrypt([self.next_counter()]);
            output.copy_from_slice(&(padded(input) ^ stream).to_bytes()[..input.len()]);
        }
    }

    /// Hashes `data`, padded with zeros, one block at a time.
    #[inline(always)]
    fn hash(&mut self, data: &[u8]) {
        for block in data.chunks(16) {
            let term = self.digest ^ reverse(padded(block));
            self.digest = Sum::default().add(term, self.key.powers[WIDTH - 1]).reduce();
        }
    }

    /// Applies the key stream to one group while hashing another, one block per AES round, because
    /// AES and carry-less multiplication run on different execution ports.
    #[inline(always)]
    fn crypt_and_hash(&mut self, input: &Group, output: &mut Group, to_hash: Option<&Group>) {
        let round_keys = self.key.aes.round_keys();
        let mut blocks: [Gf128; WIDTH] = std::array::from_fn(|_| self.next_counter() ^ round_keys[0]);
        let mut sum = Sum::default();
        unroll!(i in [0, 1, 2, 3, 4, 5, 6, 7] {
            for block in &mut blocks {
                *block = ordered_round(*block, round_keys[1 + i]);
            }
            // The first block comes last, because it has to wait for the previous group's digest.
            if let Some(group) = to_hash {
                let at = WIDTH - 1 - i;
                let carried = if at == 0 { self.digest } else { Gf128::ZERO };
                let term = carried ^ reverse(padded(&group[16 * at..][..16]));
                sum = sum.add(term, self.key.powers[at]).computed_now();
            }
        });
        for block in &mut blocks {
            *block = ordered_round(*block, round_keys[9]);
        }
        if to_hash.is_some() {
            self.digest = sum.reduce();
        }
        for (i, block) in blocks.into_iter().enumerate() {
            let key_and_text = round_keys[10] ^ padded(&input[16 * i..][..16]);
            output[16 * i..][..16].copy_from_slice(&last_round(block, key_and_text).to_bytes());
        }
    }

    #[inline(always)]
    fn tag(mut self) -> [u8; TAG] {
        self.hash(&self.lengths.to_be_bytes());
        (reverse(self.digest) ^ self.tag_mask).to_bytes()
    }
}

/// POLYVAL's modulus x^128 + x^127 + x^126 + x^121 + 1, without its leading term.
const MODULUS: Gf128 = Gf128::new(0xc2 << 120 | 1);

/// An unreduced sum of products, as the coefficients of 1, x^64 and x^128.
#[derive(Clone, Copy, Default)]
struct Sum([Gf128; 3]);

impl Sum {
    #[inline(always)]
    fn add(self, Gf128(a): Gf128, Gf128(b): Gf128) -> Self {
        let [low, middle, high] = self.0;
        // SAFETY: tf-core only compiles with PCLMULQDQ enabled.
        Self(unsafe {
            [
                low ^ Gf128(_mm_clmulepi64_si128::<0x00>(a, b)),
                middle
                    ^ Gf128(_mm_clmulepi64_si128::<0x01>(a, b))
                    ^ Gf128(_mm_clmulepi64_si128::<0x10>(a, b)),
                high ^ Gf128(_mm_clmulepi64_si128::<0x11>(a, b)),
            ]
        })
    }

    /// Stops the compiler from postponing the multiplications until after the AES rounds.
    #[inline(always)]
    fn computed_now(mut self) -> Self {
        if cfg!(taint) {
            return self;
        }
        for Gf128(part) in &mut self.0 {
            // SAFETY: the block is empty.
            unsafe {
                std::arch::asm!("/* {} */", inout(xmm_reg) * part, options(nomem, nostack, preserves_flags))
            };
        }
        self
    }

    /// The sum divided by x^128 in POLYVAL's field.
    #[inline(always)]
    fn reduce(self) -> Gf128 {
        // SAFETY: tf-core only compiles with PCLMULQDQ enabled.
        let divide_by_x64 = |Gf128(x)| unsafe {
            Gf128(_mm_shuffle_epi32::<0x4e>(x)) ^ Gf128(_mm_clmulepi64_si128::<0x10>(x, MODULUS.0))
        };
        let [low, middle, high] = self.0;
        high ^ divide_by_x64(middle ^ divide_by_x64(low))
    }
}

#[inline(always)]
fn padded(data: &[u8]) -> Gf128 {
    let mut block = [0; 16];
    block[..data.len()].copy_from_slice(data);
    Gf128::from_bytes(block)
}

#[inline(always)]
fn reverse(block: Gf128) -> Gf128 {
    // SAFETY: tf-core only compiles with AVX2, hence SSSE3, enabled.
    Gf128(unsafe { _mm_shuffle_epi8(block.0, Gf128::new(0x0001_0203_0405_0607_0809_0a0b_0c0d_0e0f).0) })
}

#[cfg(test)]
#[path = "../tests/support/gcm.rs"]
mod published;

#[cfg(test)]
mod tests {
    use super::*;
    use tf_core::shake::Shake128;

    /// The vectors come from `tests/data/gcm_vectors.py`.
    #[test]
    fn matches_openssl() {
        for line in include_str!("../tests/data/gcm_vectors.txt").lines() {
            let fields: Vec<_> = line.split(' ').collect();
            let expected = |i: usize| u128::from_str_radix(fields[i], 16).unwrap().to_be_bytes();
            let mut stream = Shake128::new().absorb(fields[..2].join(" ").as_bytes()).finish();
            let (gcm, nonce) = (Gcm::new(stream.bytes()), stream.bytes());
            let [associated, plain] = [0, 1].map(|i| {
                let mut bytes = vec![0; fields[i].parse().unwrap()];
                stream.fill(&mut bytes);
                bytes
            });
            let (mut cipher, mut opened) = (vec![0; plain.len()], vec![0; plain.len()]);
            let tag = gcm.seal(nonce, &associated, &plain, &mut cipher);
            assert_eq!(tag, expected(2), "{line}");
            assert_eq!(Shake128::new().absorb(&cipher).finish().bytes(), expected(3), "{line}");
            assert!(gcm.open(nonce, &associated, &cipher, &tag, &mut opened));
            assert_eq!(opened, plain);
        }
    }

    #[test]
    fn any_flipped_bit_is_rejected_and_releases_nothing() {
        const LENGTH: usize = 300;
        let gcm = Gcm::new([1; 16]);
        let mut cipher = [0; LENGTH];
        let tag = gcm.seal([2; 12], &[3; 12], &[4; LENGTH], &mut cipher);
        let genuine = [&[2; 12][..], &[3; 12], &tag, &cipher].concat();
        for bit in 0..8 * genuine.len() {
            let (mut bad, mut plain) = (genuine.clone(), [9; LENGTH]);
            bad[bit / 8] ^= 1 << (bit % 8);
            assert!(!gcm.open(
                bad[..12].try_into().unwrap(),
                &bad[12..24],
                &bad[40..],
                &bad[24..40],
                &mut plain
            ));
            assert_eq!(plain, [0; LENGTH]);
        }
    }

    #[test]
    fn a_key_is_wiped() {
        assert!(crate::remains::remains(Gcm::new([1; 16])).iter().all(|&byte| byte == 0));
    }
}
