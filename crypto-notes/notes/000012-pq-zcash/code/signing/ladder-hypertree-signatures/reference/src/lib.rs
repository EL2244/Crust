//! Stateless hypertree signatures: one-time ladders over a few-time walk.
pub mod hash; pub mod signer; pub mod profile; pub mod forge;
use hash::*;
pub type Label = [u64; 2];
/// 136 bits: two words and one byte. Public rows hold a counter or zero.
pub type Sec = [u64; 3];
pub fn bits(d: &Dg, at: u32, n: u32) -> u128 { (0..n).map(|i| ((d[((at + i) / 64) as usize] >> ((at + i) % 64) & 1) as u128) << i).sum() }
pub fn slot(b: &Blk, s: usize) -> Label { [b[2 * s], b[2 * s + 1]] }
pub fn blk(l: &[Label]) -> Blk { core::array::from_fn(|i| l[i / 2][i % 2]) }
pub fn kmul(mut a: u64, mut b: u64) -> u64 { let mut r = 0; while b != 0 { if b & 1 == 1 { r ^= a; } a = a << 1 ^ (a >> 63) * 27; b >>= 1; } r }
pub fn kinv(a: u64) -> u64 { let (mut r, mut s) = (1, a); for _ in 1..64 { s = kmul(s, s); r = kmul(r, s); } r }
/// f of degree < b with f(16+p) = block p, in the basis 1, z, s, zs with z = a+16, s = (z^2+z)/6; with no labels (b = 0) every block is the fixed block.
pub struct Code { c: [Blk; 4], b: usize }
const INV6: u64 = 0x7ffffffffffffffb;
impl Code {
    pub fn new(l: &[Label]) -> Code { let b = l.len() / 4; let mut c = [[0; 8]; 4]; for p in 0..b { c[p] = blk(&l[4 * p..4 * p + 4]); }
        for i in 0..8 { if b >= 2 { c[1][i] ^= c[0][i]; }
            if b == 4 { c[3][i] ^= c[2][i] ^ c[1][i]; c[2][i] ^= c[0][i] ^ kmul(c[1][i] ^ c[3][i], 2); c[2][i] = kmul(INV6, c[2][i]); c[3][i] = kmul(INV6, c[3][i]); } }
        Code { c, b } }
    pub fn at(&self, a: usize) -> Blk { let z = a as u64 ^ 16; let s = kmul(z, z) ^ z; let c = &self.c;
        core::array::from_fn(|i| match self.b { 0 => signer::C[i], 1 => c[0][i], 2 => c[0][i] ^ kmul(c[1][i], z), _ => c[0][i] ^ kmul(c[1][i], z) ^ kmul(c[2][i] ^ kmul(c[3][i], z), s) }) } }
