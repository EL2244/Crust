//! SHA-512, for the leaves of the sorted tree, whose hash needs a chaining state of 512 bits.
use crate::sha2::{feed, step, unrolled, word};
use std::arch::x86_64::*;

type Z = __m512i;
const IV: [u64; 8] = [
    0x6a09e667f3bcc908,
    0xbb67ae8584caa73b,
    0x3c6ef372fe94f82b,
    0xa54ff53a5f1d36f1,
    0x510e527fade682d1,
    0x9b05688c2b3e6c1f,
    0x1f83d9abfb41bd6b,
    0x5be0cd19137e2179,
];
#[rustfmt::skip]
const K: [u64; 80] = [
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc, 0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2, 0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65, 0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4, 0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df, 0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30, 0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8, 0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec, 0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178, 0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c, 0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
];
word!(W64: _mm512_add_epi64 _mm512_ror_epi64 _mm512_srli_epi64, |t| _mm512_set1_epi64(K[t] as i64),
      big [28 34 39] [14 18 41], small [1 8 7] [19 61 6]);

/// eight compressions; 'block' holds the message's bytes, eight to a lane, in memory order
#[inline(always)]
pub unsafe fn compress8(h: &mut [Z; 8], block: &[Z; 16]) {
    let swap = _mm512_set4_epi32(0x08090a0b, 0x0c0d0e0f, 0x00010203, 0x04050607);
    let (mut v, mut w) = (*h, *block);
    unrolled!(for t in 0..80 {
        if t < 16 {
            w[t % 16] = _mm512_shuffle_epi8(w[t % 16], swap);
        }
        step::<W64>(&mut v, &mut w, t);
    });
    feed::<W64>(h, &v);
}
/// the padding that follows a message of this many bytes
pub fn padding(len: usize) -> Vec<u8> {
    let mut p = vec![0x80];
    p.resize((239 - len % 128) % 128 + 1, 0);
    p.extend((8 * len as u128).to_be_bytes());
    p
}
/// the chaining value after these whole blocks, from h or from the start
pub fn absorb(h: Option<[u64; 8]>, blocks: &[u8]) -> [u64; 8] {
    unsafe {
        let mut s = h.unwrap_or(IV).map(|x| _mm512_set1_epi64(x as i64));
        for b in blocks.chunks_exact(128) {
            compress8(&mut s, &std::array::from_fn(|i| _mm512_set1_epi64(i64::from_le_bytes(b[8 * i..][..8].try_into().unwrap()))));
        }
        s.map(|x| _mm_cvtsi128_si64(_mm512_castsi512_si128(x)) as u64)
    }
}

#[test]
fn fips_180_examples() {
    let hex = |m: &[u8]| absorb(None, &[m, &padding(m.len())].concat()).map(|x| format!("{x:016x}")).concat();
    assert_eq!(
        hex(b"abc"),
        "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
    );
    assert_eq!(
        hex(&[b'a'; 300]),
        "a6a77010dd9696c23831e6549de51724df332c2075039b75fcfe6c2e6de42fbd3c80ed4073267e00c8c320712c3cdd9d65a96f90a3fe4a58a6b70a103be08e83"
    );
}
