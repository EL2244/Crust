//! SHAKE256 (FIPS 202), the constants of Keccak, and the digests of the inner hash.
/// The round constants.
pub const RC: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808a,
    0x8000000080008000,
    0x000000000000808b,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008a,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000a,
    0x000000008000808b,
    0x800000000000008b,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800a,
    0x800000008000000a,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];
/// The offsets of rho, by lane.
pub const RHO: [u32; 25] =
    [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
/// Words of a block of SHAKE256.
pub const RATE: usize = 17;

/// The last n rounds of Keccak-f.
#[inline]
pub fn keccak_p(s: &mut [u64; 25], n: usize) {
    crate::keccak::permute(s, n)
}
#[inline]
pub fn keccak12(s: &mut [u64; 25]) {
    keccak_p(s, 12)
}

/// Words of a digest: 7 for the field of four words.
pub const fn hw<const D: usize>() -> usize {
    if D == 3 { 4 } else { 7 }
}
/// A digest. The words past its length are zero.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Digest<const D: usize>([u64; 8]);
impl<const D: usize> Digest<D> {
    #[inline]
    pub fn new(w: &[u64]) -> Self {
        Self(core::array::from_fn(|i| if i < hw::<D>() { w[i] } else { 0 }))
    }
    #[inline]
    pub fn words(&self) -> &[u64] {
        &self.0[..hw::<D>()]
    }
}

/// Adds bytes to a state from byte at of the block on, and permutes after each full block.
pub(crate) fn absorb_bytes(s: &mut [u64; 25], at: &mut usize, b: &[u8]) {
    let mut i = 0;
    while i < b.len() {
        if (*at).is_multiple_of(8) && b.len() - i >= 8 {
            let c = &b[i..i + 8];
            s[*at / 8] ^= u64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]);
            *at += 8;
            i += 8;
        } else {
            s[*at / 8] ^= (b[i] as u64) << (8 * (*at % 8));
            *at += 1;
            i += 1;
        }
        if *at == 8 * RATE {
            keccak_p(s, 24);
            *at = 0
        }
    }
}
/// SHAKE256 of the input, as words.
pub(crate) fn shake256_of(input: &[u8], out: &mut [u64]) {
    let (mut s, mut at) = ([0u64; 25], 0usize);
    absorb_bytes(&mut s, &mut at, input);
    squeeze(s, at, out)
}
/// Ends the input at byte at of the block and fills out.
fn squeeze(mut s: [u64; 25], at: usize, out: &mut [u64]) {
    s[at / 8] ^= 0x1f << (8 * (at % 8));
    s[RATE - 1] ^= 0x80 << 56;
    keccak_p(&mut s, 24);
    let mut i = 0;
    while i < out.len() {
        let n = (out.len() - i).min(RATE);
        out[i..i + n].copy_from_slice(&s[..n]);
        i += n;
        if i < out.len() {
            keccak_p(&mut s, 24);
        }
    }
}

/// SHAKE256 of n inputs, several at once. Input i is the two strings that parts(i) gives, and out takes at
/// most 17 words of each output.
pub(crate) fn shake256_many<'a>(
    n: usize,
    words: usize,
    mut parts: impl FnMut(usize) -> [&'a [u8]; 2],
    out: &mut [u64],
) {
    crate::keccak::sponges::<RATE, _>(
        n,
        24,
        words,
        |i| {
            let p = parts(i);
            (ShakeFeed { len: p[0].len() + p[1].len(), parts: p, block: 0 }, [0; 25])
        },
        out,
    )
}
/// The blocks of an input in two parts, with the padding of SHAKE256.
struct ShakeFeed<'a> {
    parts: [&'a [u8]; 2],
    len: usize,
    block: usize,
}
impl crate::keccak::Feed<RATE> for ShakeFeed<'_> {
    #[inline]
    fn next(&mut self, blk: &mut [u64; RATE]) -> bool {
        const B: usize = 8 * RATE;
        let last = self.len / B;
        if self.block > last {
            return false;
        }
        let ([p0, p1], len) = (self.parts, self.len);
        let (n0, from) = (p0.len(), B * self.block);
        // A full block that lies in one part.
        if self.block < last && (from >= n0 || from + B <= n0) {
            let src = if from >= n0 { &p1[from - n0..from - n0 + B] } else { &p0[from..from + B] };
            for i in 0..RATE {
                blk[i] = le8(&src[8 * i..8 * i + 8])
            }
            self.block += 1;
            return true;
        }
        let end = (from + B).min(len);
        let mut w = 0;
        // Whole words of the first part.
        if from < n0 {
            let src = &p0[from..end.min(n0)];
            w = src.len() / 8;
            for i in 0..w {
                blk[i] = le8(&src[8 * i..8 * i + 8])
            }
        }
        let mut g = from + 8 * w;
        // The word across the two parts, or the last part of a word.
        if g < end && (g < n0 || g + 8 > end) {
            blk[w] = (g..(g + 8).min(end))
                .fold(0, |x, q| x | ((if q < n0 { p0[q] } else { p1[q - n0] }) as u64) << (8 * (q - g)));
            (w, g) = (w + 1, g + 8);
        }
        // Whole words of the second part, then the last part of a word.
        if g < end {
            let src = &p1[g - n0..end - n0];
            let count = src.len() / 8;
            for i in 0..count {
                blk[w + i] = le8(&src[8 * i..8 * i + 8])
            }
            w += count;
            let r = &src[8 * count..];
            if !r.is_empty() {
                blk[w] = r.iter().rev().fold(0, |x, &c| x << 8 | c as u64);
                w += 1
            }
        }
        for x in &mut blk[w..] {
            *x = 0
        }
        if self.block == last {
            let at = len - from;
            blk[at / 8] ^= 0x1f << (8 * (at % 8));
            blk[RATE - 1] ^= 0x80 << 56;
        }
        self.block += 1;
        true
    }
}
/// The little-endian word of eight bytes.
#[inline(always)]
pub(crate) fn le8(c: &[u8]) -> u64 {
    u64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]])
}

#[cfg(test)]
mod tests {
    #[test]
    fn shake256_is_that_of_the_signature_crate() {
        let input: alloc::vec::Vec<u8> = (0..400u32).map(|i| (7 * i + 1) as u8).collect();
        for n in [0, 1, 8, 135, 136, 137, 272, 400] {
            let (mut words, mut bytes) = ([0; 40], [0; 320]);
            super::shake256_of(&input[..n], &mut words);
            mldsa::keccak::Xof::shake256().with(&input[..n]).finish().squeeze(&mut bytes);
            assert_eq!(words[..], crate::whole_words(&bytes))
        }
    }
}
