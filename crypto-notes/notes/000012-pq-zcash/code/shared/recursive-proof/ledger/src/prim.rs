//! Thin forms of the primitives under the ledger's hashes, and the two standard functions that only keys use.

use crate::W;
use prover::hash;
pub use prover::hash::IVW as IV;

/// One BLAKE3 compression: chaining value, message block, counter, length in bytes and flags. Gives all 64 bytes.
#[inline]
pub fn compress64(cv: &W, m: &[u64; 8], t: u64, len: u32, flags: u32) -> [u64; 8] {
    let [a, b] = hash::compress64(cv, m, t, hash::lf(len as u64, flags as u64));
    [a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]]
}

/// The digest half of a compression on two words.
#[inline]
pub fn compress(cv: &W, p: &W, q: &W, t: u64, len: u32, flags: u32) -> W {
    hash::compress(cv, &[p[0], p[1], p[2], p[3], q[0], q[1], q[2], q[3]], t, hash::lf(len as u64, flags as u64))
}

/// SHA-256.
pub fn sha256(m: &[u8]) -> [u8; 32] {
    // The constants are the fractional parts of the square and cube roots of the first primes.
    static CONSTANTS: std::sync::OnceLock<(Vec<u32>, [u32; 8])> = std::sync::OnceLock::new();
    let (k, h) = CONSTANTS.get_or_init(|| {
        let primes: Vec<u128> = (2u128..).filter(|n| (2..*n).all(|d| n % d != 0)).take(64).collect();
        let root = |p: u128, k: u32| {
            (0..36).rev().fold(0u128, |r, b| if (r | 1 << b).pow(k) <= p << (32 * k) { r | 1 << b } else { r }) as u32
        };
        (primes.iter().map(|p| root(*p, 3)).collect(), std::array::from_fn(|i| root(primes[i], 2)))
    });
    let mut h = *h;
    let mut x = [m, &[0x80]].concat();
    x.resize((m.len() + 9).div_ceil(64) * 64 - 8, 0);
    x.extend((8 * m.len() as u64).to_be_bytes());
    for block in x.chunks(64) {
        let mut w: Vec<u32> = block.chunks(4).map(|b| u32::from_be_bytes(b.try_into().unwrap())).collect();
        for i in 16..64 {
            let (a, b) = (w[i - 15], w[i - 2]);
            let (s0, s1) = (a.rotate_right(7) ^ a.rotate_right(18) ^ a >> 3, b.rotate_right(17) ^ b.rotate_right(19) ^ b >> 10);
            w.push(w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1));
        }
        let mut v = h;
        for i in 0..64 {
            let [a, b, c, d, e, f, g, z] = v;
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let t1 = z.wrapping_add(s1).wrapping_add(e & f ^ !e & g).wrapping_add(k[i]).wrapping_add(w[i]);
            let t2 = (a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22)).wrapping_add(a & b ^ a & c ^ b & c);
            v = [t1.wrapping_add(t2), a, b, c, d.wrapping_add(t1), e, f, g];
        }
        h = std::array::from_fn(|i| h[i].wrapping_add(v[i]));
    }
    std::array::from_fn(|i| h[i / 4].to_be_bytes()[i % 4])
}

fn left_encode(x: usize) -> Vec<u8> {
    let b: Vec<u8> = x.to_be_bytes().into_iter().skip_while(|&b| b == 0).collect();
    let b = if b.is_empty() { vec![0] } else { b };
    [vec![b.len() as u8], b].concat()
}
fn bytepad(strings: &[&[u8]]) -> Vec<u8> {
    let mut v = left_encode(136);
    for s in strings {
        v.extend(left_encode(8 * s.len()));
        v.extend(*s);
    }
    v.resize(v.len().div_ceil(136) * 136, 0);
    v
}

/// cSHAKE256 of NIST SP 800-185, with function name `name` and customization `custom`.
fn cshake256(name: &[u8], custom: &[u8], m: &[u8], n: usize) -> Vec<u8> {
    hash::sponge(136, 24, 0x04, &[&bytepad(&[name, custom]), m].concat(), n)
}

/// KMAC256 of NIST SP 800-185.
pub fn kmac256(key: &[u8], custom: &[u8], m: &[u8], n: usize) -> Vec<u8> {
    let mut len = left_encode(8 * n);
    len.rotate_left(1);
    cshake256(b"KMAC", custom, &[&bytepad(&[key]), m, &len].concat(), n)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn hex(b: &[u8]) -> String {
        b.iter().map(|x| format!("{x:02x}")).collect()
    }
    #[test]
    fn vectors() {
        assert!(hex(&sha256(b"abc")).starts_with("ba7816bf8f01cfea414140de5dae2223b00361a3"));
        // BLAKE3 of the empty string; samples 3 of cSHAKE and 4 of KMAC from NIST
        assert_eq!(compress(&IV, &[0; 4], &[0; 4], 0, 0, 11)[0], 0xa6a1f9f5b94913af);
        assert!(hex(&cshake256(b"", b"Email Signature", &[0, 1, 2, 3], 64)).starts_with("d008828e2b80ac9d2218ffee1d070c48"));
        let key: Vec<u8> = (0x40..0x60).collect();
        assert!(hex(&kmac256(&key, b"My Tagged Application", &[0, 1, 2, 3], 64)).starts_with("20c570c31346f703c9ac36c61c03cb64"));
    }
}
