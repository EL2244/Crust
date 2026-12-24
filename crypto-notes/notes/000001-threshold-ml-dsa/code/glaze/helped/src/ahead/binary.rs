//! The second field L, which is the field F of the engine: K[W] / (W^32 + W^3 + z W + z^2) over the bytes K. An
//! element has eight planes, and bit a of plane c is the coefficient of z^c W^a. These 256 bits, in the order of the
//! 32 bytes, are the basis. Place p is the element p + 1 of K. No branch or index depends on an element of L.
use pingo::params::SCORE_BITS;
use pingo::seeds::Seeds;
use pingo::stream::Four;
use pingo::stream::LANES;
use pingo::stream::Label;
use pingo::stream::WORDS;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// An element of L.
#[derive(Clone, Copy, Default)]
#[cfg_attr(test, derive(Debug, PartialEq))]
pub struct Big([u32; 8]);

impl Zeroize for Big {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

/// Every fourth bit. A product of two parts has at most eight terms at a place, so no carry reaches the next place.
const HOLES: u64 = 0x1111_1111_1111_1111;

/// The carry-less product of two planes.
fn clmul(x: u32, y: u32) -> u64 {
    let mut out = 0;
    for r in 0..4 {
        let mut sum = 0u64;
        for i in 0..4 {
            let (a, b) = (x as u64 & (HOLES << i), y as u64 & (HOLES << ((r + 4 - i) % 4)));
            sum ^= a.wrapping_mul(b);
        }
        out |= sum & (HOLES << r);
    }
    out
}

/// Takes the terms from z^8 on down, by z^8 = z^4 + z^3 + z + 1.
fn lower(p: &mut [u64; 15]) {
    for i in 0..7 {
        let c = 14 - i;
        p[c - 8] ^= p[c];
        p[c - 7] ^= p[c];
        p[c - 5] ^= p[c];
        p[c - 4] ^= p[c];
    }
}

impl Big {
    /// Zero.
    pub const ZERO: Big = Big([0; 8]);

    /// The element of the first 32 bytes.
    pub fn decode(b: &[u8]) -> Big {
        let mut out = [0; 8];
        for i in 0..32 {
            out[i / 4] |= (b[i] as u32) << (8 * (i % 4));
        }
        Big(out)
    }

    /// The element of the first four words.
    fn of_words(w: &[u64]) -> Big {
        let mut out = [0; 8];
        for c in 0..8 {
            out[c] = (w[c / 2] >> (32 * (c % 2))) as u32;
        }
        Big(out)
    }

    /// The 32 bytes.
    pub fn encode(&self) -> [u8; 32] {
        let mut out = [0; 32];
        for c in 0..8 {
            out[4 * c..4 * c + 4].copy_from_slice(&self.0[c].to_le_bytes());
        }
        out
    }

    /// The sum.
    pub fn plus(&self, b: &Big) -> Big {
        let mut out = self.0;
        for c in 0..8 {
            out[c] ^= b.0[c];
        }
        Big(out)
    }

    /// z times the element.
    fn double(&self) -> Big {
        let p = &self.0;
        Big([p[7], p[0] ^ p[7], p[1], p[2] ^ p[7], p[3] ^ p[7], p[4], p[5], p[6]])
    }

    /// The product with a public element of K.
    pub fn scale(&self, a: u8) -> Big {
        let (mut out, mut x) = (Big::ZERO, *self);
        for c in 0..8 {
            if (a >> c) & 1 == 1 {
                out = out.plus(&x);
            }
            x = x.double();
        }
        out
    }

    /// The product.
    pub fn times(&self, b: &Big) -> Big {
        let mut all = [0u64; 15];
        for i in 0..8 {
            for j in 0..8 {
                all[i + j] ^= clmul(self.0[i], b.0[j]);
            }
        }
        lower(&mut all);
        // W^32 = W^3 + z W + z^2, twice, since the first pass reaches W^33.
        for _ in 0..2 {
            let mut next = [0u64; 15];
            for c in 0..8 {
                let high = all[c] >> 32;
                next[c] ^= (all[c] & 0xffff_ffff) ^ (high << 3);
                next[c + 1] ^= high << 1;
                next[c + 2] ^= high;
            }
            lower(&mut next);
            all = next;
        }
        let mut out = [0u32; 8];
        for c in 0..8 {
            out[c] = all[c] as u32;
        }
        Big(out)
    }

    /// The element whose bits 13 a to 13 a + 12 are the low bits of value a.
    pub fn of_bits(values: &[u16]) -> Big {
        let mut out = [0u32; 8];
        for a in 0..values.len() {
            let at = SCORE_BITS * a;
            let x = ((values[a] & ((1 << SCORE_BITS) - 1)) as u64) << (at % 32);
            out[at / 32] |= x as u32;
            out[at / 32 + 1] |= (x >> 32) as u32;
        }
        Big(out)
    }
}

/// a b, for public bytes.
fn mul(a: u8, b: u8) -> u8 {
    let (mut out, mut a) = (0, a);
    for c in 0..8 {
        if (b >> c) & 1 == 1 {
            out ^= a;
        }
        a = (a << 1) ^ (0x1b & (a >> 7).wrapping_neg());
    }
    out
}

/// 1 / a, as a^254.
fn inverse(a: u8) -> u8 {
    let (mut out, mut square) = (1, a);
    for _ in 1..8 {
        square = mul(square, square);
        out = mul(out, square);
    }
    out
}

/// The weight of the place j in interpolation at 0 from the places 0 to t - 1.
pub fn lagrange(t: usize, j: usize) -> u8 {
    let mut out = 1;
    for l in 0..t {
        if l != j {
            out = mul(out, mul(l as u8 + 1, inverse((l as u8 + 1) ^ (j as u8 + 1))));
        }
    }
    out
}

/// The weight phi_U(j) over K of each held set at this holder's place.
pub fn weights(s: &Seeds) -> Vec<u8> {
    let mut ratio = vec![0u8; s.t];
    for u in 0..s.t {
        ratio[u] = mul((s.me as u8 + 1) ^ (u as u8 + 1), inverse(u as u8 + 1));
    }
    let mut out = Vec::with_capacity(s.sets.len());
    for i in 0..s.sets.len() {
        let mut phi = 1;
        for u in 0..s.t {
            if (s.sets[i] >> u) & 1 == 1 {
                phi = mul(phi, ratio[u]);
            }
        }
        out.push(phi);
    }
    out
}

/// The sets of the four lanes from a number on. Lanes past the last set repeat the first lane, and weigh nothing.
pub fn lanes(s: &Seeds, from: usize) -> [usize; LANES] {
    let mut out = [from; LANES];
    for l in 0..LANES {
        if from + l < s.sets.len() {
            out[l] = from + l;
        }
    }
    out
}

/// Turns to the streams of these sets.
pub fn turn(s: &Seeds, i: &[usize; LANES], on: &pingo::stream::Start, four: &mut Four) {
    let seeds = [&s.seeds[i[0]], &s.seeds[i[1]], &s.seeds[i[2]], &s.seeds[i[3]]];
    four.start(on, seeds, [s.groups[i[0]], s.groups[i[1]], s.groups[i[2]], s.groups[i[3]]]);
}

/// The bits of word w that a set gives: all, or with signers above zero the 16 bits of each slot whose signer it lacks.
fn kept(set: u32, w: usize, signers: usize) -> u64 {
    if signers == 0 {
        return u64::MAX;
    }
    let mut out = 0;
    for x in 0..4 {
        out |= ((!set >> ((4 * w + x) % signers)) as u64 & 1) * (0xffff << (16 * x));
    }
    out
}

/// Eight planes of the first words of the streams: plane c adds the pieces whose weight has bit c.
fn planes(
    s: &Seeds,
    phi: &[u8],
    label: &str,
    input: &[u8],
    words: usize,
    signers: usize,
) -> Zeroizing<Vec<u64>> {
    let (on, mut four) = (Label::new(label).on(input), Four::idle());
    let mut out = Zeroizing::new(vec![0u64; 8 * words]);
    for step in 0..s.sets.len().div_ceil(LANES) {
        let i = lanes(s, LANES * step);
        turn(s, &i, &on, &mut four);
        for part in 0..words.div_ceil(WORDS) {
            let (block, from) = (four.block(), WORDS * part);
            let count = if words - from < WORDS { words - from } else { WORDS };
            for l in 0..LANES {
                let weight = if LANES * step + l < s.sets.len() { phi[i[l]] } else { 0 };
                for w in 0..count {
                    let x = block[w][l] & kept(s.sets[i[l]], from + w, signers);
                    for c in 0..8 {
                        if (weight >> c) & 1 == 1 {
                            out[c * words + from + w] ^= x;
                        }
                    }
                }
            }
        }
    }
    out
}

/// This holder's points of count values of L that are drawn over all sets, 32 bytes each.
pub fn common(s: &Seeds, phi: &[u8], label: &str, input: &[u8], count: usize) -> Zeroizing<Vec<Big>> {
    stacked(&planes(s, phi, label, input, 4 * count, 0), count)
}

/// The values of L in eight planes of four words for each.
fn stacked(p: &[u64], count: usize) -> Zeroizing<Vec<Big>> {
    let mut out = Zeroizing::new(vec![Big::ZERO; count]);
    for e in 0..count {
        for i in 0..8 {
            out[e] = out[e].double().plus(&Big::of_words(&p[(7 - i) * 4 * count + 4 * e..]));
        }
    }
    out
}

/// Its points of Y for each attempt of a stream of bits, which has two bytes for each attempt and signer.
pub fn bits(
    s: &Seeds,
    phi: &[u8],
    label: &str,
    input: &[u8],
    signers: usize,
    attempts: usize,
) -> Zeroizing<Vec<Big>> {
    let words = (signers * attempts).div_ceil(4);
    slotted(&planes(s, phi, label, input, words, signers), words, signers, attempts)
}

/// The same from eight planes of these words.
fn slotted(p: &[u64], words: usize, signers: usize, attempts: usize) -> Zeroizing<Vec<Big>> {
    let mut out = Zeroizing::new(vec![Big::ZERO; attempts]);
    let mut values = Zeroizing::new(vec![0u16; signers]);
    for k in 0..attempts {
        for i in 0..8 {
            for a in 0..signers {
                let slot = k * signers + a;
                values[a] = (p[(7 - i) * words + slot / 4] >> (16 * (slot % 4))) as u16;
            }
            out[k] = out[k].double().plus(&Big::of_bits(&values));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use pingo::engine::ext::Ext;

    #[test]
    fn the_field_is_that_of_the_engine() {
        let mut s = pingo::hash::xof("pingo/test", &[b"field"]);
        for _ in 0..200 {
            let mut b = [0u8; 65];
            s.squeeze(&mut b);
            let (mut want, mut scaled) = (Vec::new(), Vec::new());
            Ext::decode(&b).times(&Ext::decode(&b[32..])).encode(&mut want);
            Ext::decode(&b).scale(b[64]).encode(&mut scaled);
            assert_eq!(Big::decode(&b).times(&Big::decode(&b[32..])).encode()[..], want[..]);
            assert_eq!(Big::decode(&b).scale(b[64]).encode()[..], scaled[..]);
        }
        let x = Big::of_bits(&[0xe001, 0x1fff, 0, 2]).encode();
        assert_eq!(x[..6], [1, 0xe0, 0xff, 3, 0, 1]);
    }
}
