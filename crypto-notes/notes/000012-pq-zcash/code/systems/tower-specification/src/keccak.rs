//! Keccak-p[1600]: twelve rounds for the epoch trees (TurboSHAKE128), 24 for cSHAKE256.
use crate::word::*;

const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000, 0x000000000000808B,
    0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008A, 0x0000000000000088,
    0x0000000080008009, 0x000000008000000A, 0x000000008000808B, 0x800000000000008B, 0x8000000000008089,
    0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];
const ROT: [u32; 25] = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];

/// The last `rounds` rounds of the permutation.
#[inline]
pub fn permute(a: &mut [u64; 25], rounds: usize) {
    for rc in &RC[24 - rounds..] {
        let c: [u64; 5] = std::array::from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]);
        let d: [u64; 5] = std::array::from_fn(|x| c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1));
        let b: [u64; 25] = std::array::from_fn(|j| {
            let i = (j % 5 + 3 * (j / 5)) % 5 + 5 * (j % 5);
            (a[i] ^ d[i % 5]).rotate_left(ROT[i])
        });
        for i in 0..25 {
            a[i] = b[i] ^ (!b[i / 5 * 5 + (i + 1) % 5] & b[i / 5 * 5 + (i + 2) % 5]);
        }
        a[0] ^= rc;
    }
}

/// G of Section 13: TurboSHAKE128 on a word, four words and a last lane that holds p, the domain byte and the pad.
#[inline]
pub fn turbo_block(k: &W, q: &[W; 4], last: u64) -> W {
    let mut a = [0u64; 25];
    a[..4].copy_from_slice(k);
    for (i, w) in q.iter().enumerate() {
        a[4 + 4 * i..8 + 4 * i].copy_from_slice(w);
    }
    a[20] = last;
    permute(&mut a, 12);
    [a[0], a[1], a[2], a[3]]
}

fn sponge(rate: usize, domain: u8, rounds: usize, data: &[u8]) -> W {
    let mut padded = data.to_vec();
    padded.push(domain);
    padded.resize(padded.len().div_ceil(rate) * rate, 0);
    *padded.last_mut().unwrap() ^= 0x80;
    let mut a = [0u64; 25];
    for block in padded.chunks(rate) {
        for (i, lane) in block.chunks(8).enumerate() {
            a[i] ^= u64::from_le_bytes(lane.try_into().unwrap());
        }
        permute(&mut a, rounds);
    }
    [a[0], a[1], a[2], a[3]]
}

/// 32 bytes of TurboSHAKE128.
pub fn turboshake128(data: &[u8], domain: u8) -> W {
    sponge(168, domain, 12, data)
}

/// 32 bytes of cSHAKE256 with an empty function name and a customization string shorter than 32 bytes.
pub fn cshake256(custom: &[u8], data: &[u8]) -> W {
    assert!(!custom.is_empty() && custom.len() < 32);
    let mut x = vec![1, 136, 1, 0, 1, 8 * custom.len() as u8];
    x.extend_from_slice(custom);
    x.resize(136, 0);
    x.extend_from_slice(data);
    sponge(136, 0x04, 24, &x)
}
