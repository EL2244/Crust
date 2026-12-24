//! Native hashes: cSHAKE256 with one customization string per (family, tag), under the fixed prefix "pq shielded test". Fields have fixed widths per tag; only the last may vary.
use std::{cell::RefCell, collections::HashMap};
thread_local!(static PRE: RefCell<HashMap<(u8, &'static str), [u64; 25]>> = RefCell::new(HashMap::new()));
/// Sponge from state s.
pub fn sponge(mut s: [u64; 25], rate: usize, dom: u8, x: &[&[u8]], o: &mut [u8]) { let (mut b, mut p) = ([0u8; 168], 0); let eat = |s: &mut [u64; 25], b: &[u8; 168]| { for i in 0..rate / 8 { s[i] ^= u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()) } f1600(s) };
    for mut y in x.iter().copied() { while !y.is_empty() { let t = y.len().min(rate - p); b[p..p + t].copy_from_slice(&y[..t]); p += t; y = &y[t..]; if p == rate { eat(&mut s, &b); p = 0 } } }
    b[p..].fill(0); b[p] = dom; b[rate - 1] |= 128; for c in o.chunks_mut(rate) { eat(&mut s, &b); for i in 0..rate / 8 { b[8 * i..8 * i + 8].copy_from_slice(&s[i].to_le_bytes()) } c.copy_from_slice(&b[..c.len()]); b = [0; 168] } }
fn xof(fam: u8, tag: &'static str, x: &[&[u8]], o: &mut [u8]) { sponge(pre(fam, tag), 136, 4, x, o) }
pub fn pre(fam: u8, tag: &'static str) -> [u64; 25] { PRE.with_borrow_mut(|m| *m.entry((fam, tag)).or_insert_with(|| { let c = format!("pq shielded test/{}/{tag}", fam as char); assert!(c.len() < 32); let mut s = [0; 25];
        for (i, w) in words(&[&[1, 136, 1, 0, 1, 8 * c.len() as u8][..], c.as_bytes()].concat()).iter().enumerate() { s[i] = *w } f1600(&mut s); s })) }
pub fn by(d: &Dg) -> [u8; 32] { let mut o = [0; 32]; for i in 0..4 { o[8 * i..8 * i + 8].copy_from_slice(&d[i].to_le_bytes()) } o }
pub fn dg(b: &[u8]) -> Dg { std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap())) }
pub fn fo(k: &Dg, tag: &'static str, x: &[&[u8]], o: &mut [u8]) { let k = by(k); let mut a: [&[u8]; 8] = [&[]; 8]; a[0] = &k; a[1..=x.len()].copy_from_slice(x); xof(b'F', tag, &a, o) }
pub fn fa<const L: usize>(k: &Dg, tag: &'static str, x: &[&[u8]]) -> [u8; L] { let mut o = [0; L]; fo(k, tag, x, &mut o); o }
pub fn f(k: &Dg, tag: &'static str, x: &[&[u8]]) -> Dg { dg(&fa::<32>(k, tag, x)) }
pub fn ga<const L: usize>(tag: &'static str, x: &[&[u8]]) -> [u8; L] { let mut o = [0; L]; xof(b'G', tag, x, &mut o); o }
pub fn hh(tag: &'static str, x: &[&[u8]]) -> Dg { let mut o = [0; 32]; xof(b'H', tag, x, &mut o); dg(&o) }
pub fn xor<const L: usize>(a: &[u8], b: &[u8]) -> [u8; L] { std::array::from_fn(|i| a[i] ^ b[i]) }
pub fn eq(a: &[u8], b: &[u8]) -> bool { a.len() == b.len() && a.iter().zip(b).fold(0, |t, (x, y)| t | x ^ y) == 0 }
pub type Dg = [u64; 4];
/// little-endian words, zero padded
pub fn words(b: &[u8]) -> Vec<u64> { b.chunks(8).map(|c| { let mut w = [0; 8]; w[..c.len()].copy_from_slice(c); u64::from_le_bytes(w) }).collect() }
pub const RC: [u64; 24] = [1, 0x8082, 0x800000000000808a, 0x8000000080008000, 0x808b, 0x80000001, 0x8000000080008081, 0x8000000000008009, 0x8a, 0x88, 0x80008009, 0x8000000a, 0x8000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x800a, 0x800000008000000a, 0x8000000080008081, 0x8000000000008080, 0x80000001, 0x8000000080008008];
pub fn f1600(a: &mut [u64; 25]) { const R: [u32; 25] = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];
    for rc in RC { let c: [u64; 5] = std::array::from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]); let mut b = [0; 25];
        for x in 0..5 { let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1); for y in 0..5 { b[y + 5 * ((2 * x + 3 * y) % 5)] = (a[x + 5 * y] ^ d).rotate_left(R[x + 5 * y]) } }
        for y in 0..5 { for x in 0..5 { a[x + 5 * y] = b[x + 5 * y] ^ (!b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]) } } a[0] ^= rc } }
