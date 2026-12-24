//! Knowledge of a preimage of whole blocks under BLAKE2s-256, as binary R1CS: the base of the proxy towers.
//!
//! A block commits to its 16 message words and to the 480 sums of its 32-bit additions. Every other value is an XOR of these.
//! For s = x + y the carries are c = x + y + s, and the 32 wires c_0 and (y_i + s_i)(x_i + s_i) + c_i + c_{i+1} must vanish.
//! The last 256 wires are the digest.
use crate::field::{El, Gf, LinMap};
use crate::relation::Layered;
use crate::weights::{mask4, select, Run};
use rayon::prelude::*;
use std::arch::x86_64::*;

type Z = __m512i;
const ADDS: usize = 480;
const WORDS: usize = 16 + ADDS;
pub const BLOCK_BITS: usize = 32 * WORDS;
const WIRES: usize = 32 * ADDS;
const OPERANDS: usize = 31 * ADDS;
const IV: [u32; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
const SIGMA: [[usize; 16]; 10] = [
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
const MIX: [[usize; 4]; 8] =
    [[0, 4, 8, 12], [1, 5, 9, 13], [2, 6, 10, 14], [3, 7, 11, 15], [0, 5, 10, 15], [1, 6, 11, 12], [2, 7, 8, 13], [3, 4, 9, 14]];

/// Half number h of the 160 halves of G: the words a, b, c, d, the message word, and the rotations of d and b.
/// It makes the additions a + b, a + m and c + d, numbered 3h, 3h + 1 and 3h + 2.
fn half(h: usize) -> ([usize; 4], usize, usize, usize) {
    let (m, r) = (SIGMA[h / 16][h % 16], [(16, 12), (8, 7)][h % 2]);
    (MIX[h / 2 % 8], m, r.0, r.1)
}
fn start() -> [u32; 8] {
    let mut h = IV;
    h[0] ^= 0x01010020;
    h
}
/// words 8..16 of the working state, after t bytes
fn lower(t: u64, last: bool) -> [u32; 8] {
    let mut v = IV;
    v[4] ^= t as u32;
    v[5] ^= (t >> 32) as u32;
    if last {
        v[6] = !v[6];
    }
    v
}
/// One compression, in which add(n, x, y) supplies the sum of addition n.
fn compress(h: &mut [u32; 8], m: &[u32], t: u64, last: bool, mut add: impl FnMut(usize, u32, u32) -> u32) {
    let mut v = [0; 16];
    v[..8].copy_from_slice(h);
    v[8..].copy_from_slice(&lower(t, last));
    for n in 0..160 {
        let ([a, b, c, d], w, rd, rb) = half(n);
        v[a] = add(3 * n, v[a], v[b]);
        v[a] = add(3 * n + 1, v[a], m[w]);
        v[d] = (v[d] ^ v[a]).rotate_right(rd as u32);
        v[c] = add(3 * n + 2, v[c], v[d]);
        v[b] = (v[b] ^ v[c]).rotate_right(rb as u32);
    }
    for i in 0..8 {
        h[i] ^= v[i] ^ v[i + 8];
    }
}
fn bytes(h: &[u32; 8]) -> [u8; 32] {
    std::array::from_fn(|i| (h[i / 4] >> (8 * (i % 4))) as u8)
}
/// BLAKE2s-256 of any message
pub fn blake2s(msg: &[u8]) -> [u8; 32] {
    let (mut h, n) = (start(), msg.len().div_ceil(64).max(1));
    for i in 0..n {
        let m: Vec<u32> =
            (0..16).map(|w| u32::from_le_bytes(std::array::from_fn(|b| *msg.get(64 * i + 4 * w + b).unwrap_or(&0)))).collect();
        compress(&mut h, &m, msg.len().min(64 * (i + 1)) as u64, i + 1 == n, |_, x, y| x.wrapping_add(y));
    }
    bytes(&h)
}

pub struct Blake2s {
    pub blocks: usize,
    pub digest: [u8; 32],
}
pub struct Wires {
    bits: Vec<u64>,
    /// y + s and x + s for every addition
    left: Vec<u32>,
    right: Vec<u32>,
}

/// coefficients on the 32 bits of a word
type Word = [Z; 8];
#[inline(always)]
unsafe fn load(p: *const El) -> Word {
    std::array::from_fn(|k| _mm512_loadu_si512(p.add(4 * k) as *const _))
}
#[inline(always)]
unsafe fn store(p: *mut El, w: &Word) {
    for k in 0..8 {
        _mm512_storeu_si512(p.add(4 * k) as *mut _, w[k]);
    }
}
#[inline(always)]
unsafe fn xor(a: &mut Word, b: &Word) {
    for k in 0..8 {
        a[k] = _mm512_xor_si512(a[k], b[k]);
    }
}
/// from coefficients on x.rotate_right(r) to coefficients on x, for r = 7 or a multiple of 4
#[inline(always)]
unsafe fn unrotate(w: &Word, r: usize) -> Word {
    if r == 7 {
        std::array::from_fn(|k| _mm512_alignr_epi64::<2>(w[(k + 7) % 8], w[(k + 6) % 8]))
    } else {
        std::array::from_fn(|k| w[(k + 8 - r / 4) % 8])
    }
}
fn select_word(w: &Word, x: u32) -> El {
    select(unsafe { &std::mem::transmute::<Word, [El; 32]>(*w) }, x as u64)
}

/// The coefficients of one block's wires, their images under phi, and the weights of its operands.
struct Gates<'a> {
    e: &'a Gf,
    a: &'a [El],
    mapped: &'a [El],
    wr: &'a [El],
    wl: &'a [El],
}
impl Gates<'_> {
    /// Addition n, s = x + y. On entry x holds the coefficients on s from later steps. They and the addition's own go to 'sum';
    /// x gets the coefficients on the old x, and those on y are added to y.
    #[inline(always)]
    unsafe fn add(&self, n: usize, x: &mut Word, y: &mut Word, sum: *mut El) {
        let ld = |a: &[El], i: usize, m: u8| _mm512_maskz_loadu_epi64(m, a.as_ptr().add(i) as *const i64);
        for k in 0..8 {
            let (m, w, p) = (if k < 7 { 255 } else { 63 }, 32 * n + 4 * k, 31 * n + 4 * k);
            let carry = _mm512_xor_si512(ld(self.a, w, 255), ld(self.a, w + 1, m));
            let (gate, left) = (self.e.mul4(self.e.up4(ld(self.wr, p, m)), ld(self.mapped, w + 1, m)), ld(self.wl, p, m));
            let new = _mm512_xor_si512(carry, gate);
            _mm512_storeu_si512(sum.add(4 * k) as *mut _, _mm512_ternarylogic_epi64::<0x96>(x[k], new, left));
            x[k] = new;
            y[k] = _mm512_ternarylogic_epi64::<0x96>(y[k], carry, left);
        }
    }
}

impl Blake2s {
    pub fn new(blocks: usize, digest: [u8; 32]) -> Blake2s {
        Blake2s { blocks, digest }
    }
    /// the honest witness for a message of 64 * blocks bytes
    pub fn wires(&self, msg: &[u8]) -> Wires {
        assert_eq!(msg.len(), 64 * self.blocks);
        let (mut h, mut words) = (start(), Vec::with_capacity(WORDS * self.blocks));
        for (i, b) in msg.chunks(64).enumerate() {
            let m: Vec<u32> = b.chunks(4).map(|w| u32::from_le_bytes(w.try_into().unwrap())).collect();
            words.extend(&m);
            compress(&mut h, &m, 64 * (i as u64 + 1), i + 1 == self.blocks, |_, x, y| {
                words.push(x.wrapping_add(y));
                x.wrapping_add(y)
            });
        }
        self.wires_of(words.chunks(2).map(|w| w[0] as u64 | (w[1] as u64) << 32).collect())
    }
    /// the wires of any committed bits
    pub fn wires_of(&self, bits: Vec<u64>) -> Wires {
        let (mut h, mut left, mut right) = (start(), Vec::with_capacity(ADDS * self.blocks), Vec::with_capacity(ADDS * self.blocks));
        for (i, b) in bits.chunks(WORDS / 2).enumerate() {
            let w: Vec<u32> = b.iter().flat_map(|x| [*x as u32, (*x >> 32) as u32]).collect();
            compress(&mut h, &w, 64 * (i as u64 + 1), i + 1 == self.blocks, |n, x, y| {
                let s = w[16 + n];
                left.push(y ^ s);
                right.push(x ^ s);
                s
            });
        }
        Wires { bits, left, right }
    }
    /// M
    pub fn equations(&self) -> usize {
        WIRES * self.blocks + 256
    }
    /// The claim of Lemma 1, for ceil(M / s) elements tau. The coefficients tau_u b_i are not written out: right and pull read
    /// them from the returned vector, which holds tau and then the field's degree.
    pub fn claim(&self, e: &Gf, tau: &[El], v: &mut El) -> Vec<El> {
        assert_eq!(tau.len(), self.equations().div_ceil(e.s as usize));
        let mut run = Run::default();
        for (a, d) in run.basis(e, tau, WIRES * self.blocks, 256).chunks(8).zip(self.digest) {
            *v ^= select(a, d as u64);
        }
        tau.iter().copied().chain([e.s as El]).collect()
    }
    /// One block backward. g holds the coefficients on the state after the last round. Without gates, only XORs are followed,
    /// and the results are added to 'out'.
    unsafe fn back(gates: Option<&Gates>, g: &mut [Word; 16], out: *mut El) {
        let mut m = [[_mm512_setzero_si512(); 8]; 16];
        for n in (0..160).rev() {
            let ([a, b, c, d], w, rd, rb) = half(n);
            let (mut ga, mut gb, mut gc, mut gd) = (g[a], unrotate(&g[b], rb), g[c], g[d]);
            let sum = |k: usize| out.add(32 * (16 + 3 * n + k));
            let settle = |x: &mut Word, k: usize| {
                xor(x, &load(sum(k)));
                store(sum(k), x);
                *x = [_mm512_setzero_si512(); 8];
            };
            xor(&mut gc, &gb);
            match gates {
                Some(t) => t.add(3 * n + 2, &mut gc, &mut gd, sum(2)),
                None => settle(&mut gc, 2),
            }
            gd = unrotate(&gd, rd);
            xor(&mut ga, &gd);
            match gates {
                Some(t) => {
                    t.add(3 * n + 1, &mut ga, &mut m[w], sum(1));
                    t.add(3 * n, &mut ga, &mut gb, sum(0));
                }
                None => settle(&mut ga, 1),
            }
            (g[a], g[b], g[c], g[d]) = (ga, gb, gc, gd);
        }
        if gates.is_some() {
            for w in 0..16 {
                store(out.add(32 * w), &m[w]);
            }
        }
    }
    fn constants(&self, block: usize, g: &[Word; 16]) -> El {
        lower(64 * (block as u64 + 1), block + 1 == self.blocks).iter().zip(&g[8..]).fold(0, |s, (x, w)| s ^ select_word(w, *x))
    }
}

impl Layered for Blake2s {
    type Wires = Wires;
    fn depth(&self) -> usize {
        1
    }
    fn witness_bits(&self) -> usize {
        BLOCK_BITS * self.blocks
    }
    fn operands(&self, _: usize) -> usize {
        OPERANDS * self.blocks
    }
    fn witness<'a>(&self, w: &'a Wires) -> &'a [u64] {
        &w.bits
    }
    fn left(&self, w: &Wires, _: usize) -> Vec<u64> {
        let mut o = vec![0u64; self.operands(1).div_ceil(64) + 1];
        for (n, x) in w.left.iter().enumerate() {
            let x = ((*x & 0x7fff_ffff) as u128) << (31 * n % 64);
            o[31 * n / 64] |= x as u64;
            o[31 * n / 64 + 1] |= (x >> 64) as u64;
        }
        o.pop();
        o
    }
    fn right(&self, w: &Wires, _: usize, a: &[El]) -> Vec<El> {
        let (s, tau) = a.split_last().unwrap();
        let e = Gf::new(*s as u32);
        let mut out = vec![0; self.operands(1)];
        out.par_chunks_mut(OPERANDS).zip(w.right.par_chunks(ADDS)).enumerate().for_each_init(Run::default, |run, (b, (o, x))| {
            let a = run.basis(&e, tau, WIRES * b, WIRES);
            for n in 0..ADDS {
                for k in 0..8 {
                    let m = if k < 7 { 255 } else { 63 };
                    unsafe {
                        let y =
                            _mm512_maskz_loadu_epi64(m & mask4(x[n] as u64 >> (4 * k)), a.as_ptr().add(32 * n + 4 * k + 1) as *const i64);
                        _mm512_mask_storeu_epi64(o.as_mut_ptr().add(31 * n + 4 * k) as *mut i64, m, y);
                    }
                }
            }
        });
        out
    }
    fn pull(&self, e: &Gf, _: usize, tau: Vec<El>, phi: &LinMap, wu: &[El], wy: &[El], v: &mut El) -> Vec<El> {
        let mut out = vec![0; self.witness_bits()];
        let zero = unsafe { [_mm512_setzero_si512(); 8] };
        // first the gates, as if nothing read a block's output
        let scratch = || (Run::default(), Run::default(), Run::default(), vec![0; WIRES]);
        let own: Vec<[Word; 16]> = out
            .par_chunks_mut(BLOCK_BITS)
            .enumerate()
            .map_init(scratch, |(ra, ru, ry, mapped), (b, o)| {
                let a = ra.basis(e, &tau, WIRES * b, WIRES);
                mapped.copy_from_slice(a);
                phi.ap_slice(mapped);
                let gates = Gates { e, a, mapped, wr: ru.dual(e, wu, OPERANDS * b, OPERANDS), wl: ry.basis(e, wy, OPERANDS * b, OPERANDS) };
                let mut g = [zero; 16];
                unsafe { Self::back(Some(&gates), &mut g, o.as_mut_ptr()) };
                g
            })
            .collect();
        // then the coefficients on the chaining values, from the digest down; words 4..8 also pass through twenty rotations by 19
        let mut run = Run::default();
        let digest = run.basis(e, &tau, WIRES * self.blocks, 256);
        let mut h: [Word; 8] = std::array::from_fn(|i| unsafe { load(digest.as_ptr().add(32 * i)) });
        let mut after = vec![h; self.blocks];
        for b in (0..self.blocks).rev() {
            after[b] = h;
            for i in 0..8 {
                unsafe {
                    if i >= 4 {
                        let t = unrotate(&after[b][i], 28);
                        xor(&mut h[i], &t);
                    }
                    xor(&mut h[i], &own[b][i]);
                }
            }
            *v ^= self.constants(b, &own[b]);
        }
        *v ^= start().iter().zip(&h).fold(0, |s, (x, w)| s ^ select_word(w, *x));
        // last, what these put on the sums
        *v ^= out
            .par_chunks_mut(BLOCK_BITS)
            .enumerate()
            .map(|(b, o)| {
                let mut g: [Word; 16] = std::array::from_fn(|i| after[b][i % 8]);
                unsafe { Self::back(None, &mut g, o.as_mut_ptr()) };
                self.constants(b, &g)
            })
            .reduce(|| 0, |x, y| x ^ y);
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{trace::tests::descend, weights::tests::random};
    fn hex(d: &[u8]) -> String {
        d.iter().map(|x| format!("{x:02x}")).collect()
    }
    #[test]
    fn vectors() {
        // RFC 7693, Appendix B; and hashlib.blake2s(bytes(range(192)))
        assert_eq!(hex(&blake2s(b"abc")), "508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982");
        assert_eq!(
            hex(&blake2s(&(0..192).map(|i| i as u8).collect::<Vec<_>>())),
            "58d212ad6f58aef0f80116b441e57f6195bfef26b61463edec1183cdb04fe76d"
        );
    }
    #[test]
    fn claims() {
        let (e, msg): (_, Vec<u8>) = (Gf::new(120), (0..192).map(|i| i as u8).collect());
        let r = Blake2s::new(3, blake2s(&msg));
        let tau = random(r.equations().div_ceil(120), &e, 1);
        let run = |r: &Blake2s, w: &Wires| {
            let mut v = 0;
            let a = r.claim(&e, &tau, &mut v);
            descend(r, w, &e, a, v)
        };
        let w = r.wires(&msg);
        assert_eq!(run(&r, &w), 0);
        for bit in [0, 511, 512, 543, 20000, r.witness_bits() - 1] {
            let mut b = w.bits.clone();
            b[bit / 64] ^= 1 << (bit % 64);
            assert_ne!(run(&r, &r.wires_of(b)), 0);
        }
        let mut d = r.digest;
        d[31] ^= 128;
        assert_ne!(run(&Blake2s::new(3, d), &w), 0);
    }
}
