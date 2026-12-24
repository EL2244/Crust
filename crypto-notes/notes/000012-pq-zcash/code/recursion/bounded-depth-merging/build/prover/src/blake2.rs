// F(key; tag) stream: block i = BLAKE2b-512(key 64 B, salt = i || len, person), empty message; 8 blocks a call
use rayon::prelude::*;
use std::arch::x86_64::*;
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
const S: [[usize; 16]; 10] = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [14, 10, 4, 8, 9, 15, 13, 6, 1, 12, 0, 2, 11, 7, 5, 3],
    [11, 8, 12, 0, 5, 2, 15, 13, 10, 14, 3, 6, 7, 1, 9, 4],
    [7, 9, 3, 1, 13, 12, 11, 14, 2, 6, 5, 10, 4, 0, 15, 8],
    [9, 0, 5, 7, 2, 4, 10, 15, 14, 1, 11, 12, 6, 8, 3, 13],
    [2, 12, 6, 10, 0, 11, 8, 3, 4, 13, 7, 5, 15, 14, 1, 9],
    [12, 5, 1, 15, 14, 13, 4, 10, 0, 7, 6, 3, 9, 2, 8, 11],
    [13, 11, 7, 14, 12, 1, 3, 9, 5, 0, 15, 4, 8, 6, 2, 10],
    [6, 15, 14, 9, 11, 3, 0, 8, 12, 2, 13, 7, 1, 4, 10, 5],
    [10, 2, 8, 4, 7, 6, 1, 5, 15, 11, 9, 14, 3, 12, 13, 0],
];
/// out[w][l] = word w of block i0 + l
#[inline(always)]
pub unsafe fn x8(k: &[u64; 8], i0: u64, len: u64, per: [u64; 2]) -> [[u64; 8]; 8] {
    let b = |x: u64| _mm512_set1_epi64(x as i64);
    let m: [__m512i; 16] = std::array::from_fn(|i| b(if i < 8 { k[i] } else { 0 }));
    let mut h: [__m512i; 8] =
        [b(IV[0] ^ 0x0101_4040), b(IV[1]), b(IV[2]), b(IV[3]), b(IV[4]), b(IV[5] ^ len), b(IV[6] ^ per[0]), b(IV[7] ^ per[1])];
    h[4] = _mm512_xor_si512(h[4], _mm512_add_epi64(b(i0), _mm512_set_epi64(7, 6, 5, 4, 3, 2, 1, 0)));
    let mut v: [__m512i; 16] =
        std::array::from_fn(|i| if i < 8 { h[i] } else { b(IV[i - 8] ^ [0, 0, 0, 0, 128, 0, !0, 0][i - 8]) });
    macro_rules! g {
        ($a:expr,$b:expr,$c:expr,$d:expr,$x:expr,$y:expr) => {
            v[$a] = _mm512_add_epi64(_mm512_add_epi64(v[$a], v[$b]), m[$x]);
            v[$d] = _mm512_ror_epi64::<32>(_mm512_xor_si512(v[$d], v[$a]));
            v[$c] = _mm512_add_epi64(v[$c], v[$d]);
            v[$b] = _mm512_ror_epi64::<24>(_mm512_xor_si512(v[$b], v[$c]));
            v[$a] = _mm512_add_epi64(_mm512_add_epi64(v[$a], v[$b]), m[$y]);
            v[$d] = _mm512_ror_epi64::<16>(_mm512_xor_si512(v[$d], v[$a]));
            v[$c] = _mm512_add_epi64(v[$c], v[$d]);
            v[$b] = _mm512_ror_epi64::<63>(_mm512_xor_si512(v[$b], v[$c]));
        };
    }
    macro_rules! r { ($($r:expr),*) => { $( { const T: [usize; 16] = S[$r]; g!(0,4,8,12,T[0],T[1]); g!(1,5,9,13,T[2],T[3]); g!(2,6,10,14,T[4],T[5]); g!(3,7,11,15,T[6],T[7]); g!(0,5,10,15,T[8],T[9]); g!(1,6,11,12,T[10],T[11]); g!(2,7,8,13,T[12],T[13]); g!(3,4,9,14,T[14],T[15]); } )* } }
    r!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1);
    for i in 0..8 {
        h[i] = _mm512_ternarylogic_epi64::<0x96>(h[i], v[i], v[i + 8]);
    }
    std::mem::transmute(h)
}
fn per(tag: &str) -> [u64; 2] {
    let mut p = [0u8; 16];
    p[0] = b'F';
    p[1..1 + tag.len()].copy_from_slice(tag.as_bytes());
    [0, 8].map(|i| u64::from_le_bytes(p[i..i + 8].try_into().unwrap()))
}
/// blocks i0.. of F(k; tag) at n words in all, eight a group, word-major
pub fn groups(k: &[u64], tag: &str, n: usize, i0: u64, o: &mut [[[u64; 8]; 8]]) {
    let (k, p) = (k[..8].try_into().unwrap(), per(tag));
    for (i, x) in o.iter_mut().enumerate() {
        *x = unsafe { x8(k, i0 + 8 * i as u64, 8 * n as u64, p) }
    }
}
pub fn block(k: &[u64], tag: &str, n: usize, i: u64) -> [u64; 8] {
    let mut o = [[[0; 8]; 8]];
    groups(k, tag, n, i, &mut o);
    o[0].map(|w| w[0])
}
/// n words of F(k; tag)
pub fn stream(k: &[u64], tag: &str, n: usize) -> Vec<u64> {
    let mut v = vec![0; n.div_ceil(64) * 64];
    v.par_chunks_mut(64).with_min_len(64).enumerate().for_each(|(i, c)| {
        let mut o = [[[0; 8]; 8]];
        groups(k, tag, n, 8 * i as u64, &mut o);
        for j in 0..64 {
            c[j] = o[0][j % 8][j / 8]
        }
    });
    v.truncate(n);
    v
}
