//! SHAKE128, cSHAKE256 and KMAC256 (FIPS 202, SP 800-185).
use std::array::from_fn;

#[rustfmt::skip]
const RHO: [u32; 25] = [
     0,  1, 62, 28, 27,
    36, 44,  6, 55, 20,
     3, 10, 43, 25, 39,
    41, 45, 15, 21,  8,
    18,  2, 61, 56, 14,
];

#[rustfmt::skip]
const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

/// Keccak-f[1600]. Lane (x, y) is a[x + 5 y].
fn permute(a: &mut [u64; 25]) {
    for rc in &RC {
        let c: [u64; 5] = from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]);
        let d: [u64; 5] = from_fn(|x| c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1));
        let b: [u64; 25] = from_fn(|i| {
            let (x, y) = (i % 5, i / 5); // theta, rho, pi
            let u = (x + 3 * y) % 5;
            (a[u + 5 * x] ^ d[u]).rotate_left(RHO[u + 5 * x])
        });
        *a = from_fn(|i| b[i] ^ (!b[i - i % 5 + (i + 1) % 5] & b[i - i % 5 + (i + 2) % 5])); // chi
        a[0] ^= rc; // iota
    }
}

fn sponge(rate: usize, m: &[u8], suffix: u8, out: usize) -> Vec<u8> {
    assert!(out <= rate);
    let mut p = m.to_vec();
    p.push(suffix);
    p.resize(p.len().div_ceil(rate) * rate, 0);
    *p.last_mut().unwrap() |= 0x80;
    let mut s = [0; 25];
    for b in p.chunks(rate) {
        for (x, w) in s.iter_mut().zip(crate::hash::words(b)) {
            *x ^= w;
        }
        permute(&mut s);
    }
    crate::hash::bytes(&s)[..out].to_vec()
}

pub fn shake128(m: &[u8], out: usize) -> Vec<u8> {
    sponge(168, m, 0x1f, out)
}

fn digits(n: usize) -> Vec<u8> {
    let b = n.to_be_bytes();
    b[b.iter().position(|&x| x != 0).unwrap_or(7)..].to_vec()
}

fn string(s: &[u8]) -> Vec<u8> {
    let d = digits(8 * s.len());
    [&[d.len() as u8], &d[..], s].concat()
}

fn padded(s: &[u8]) -> Vec<u8> {
    let mut v = [&[1, 136], s].concat();
    v.resize(v.len().div_ceil(136) * 136, 0);
    v
}

pub fn cshake256(name: &[u8], custom: &[u8], m: &[u8], out: usize) -> Vec<u8> {
    sponge(136, &[&padded(&[string(name), string(custom)].concat()), m].concat(), 0x04, out)
}

pub fn kmac256(key: &[u8], custom: &[u8], m: &[u8], out: usize) -> Vec<u8> {
    let d = digits(8 * out);
    cshake256(b"KMAC", custom, &[&padded(&string(key)), m, &d, &[d.len() as u8]].concat(), out)
}
