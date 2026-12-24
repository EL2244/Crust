//! The block: one hash call, a 1-of-AR child selector, a 64-bit adder and a 64-bit AND.
use crate::field::*; use crate::hash::*;
use std::sync::OnceLock;
/// public words (1, x..): NP = 2^PB
pub const PB: usize = if DW > 4 { 4 } else { 3 }; pub const NP: usize = 1 << PB;
pub const J_IO: usize = CW; pub const J_IN: usize = (CW + NP - 1) / NP * NP; pub const J_CUR: usize = J_IN + NI; pub const J_OUT: usize = J_CUR + DW;
pub const J_T: usize = J_OUT + DW; pub const J_CTL: usize = J_T + 1; pub const J_CIN: usize = J_T + 2;
pub const J_X: usize = J_T + 3; pub const J_Y: usize = J_T + 4; pub const J_C: usize = J_T + 5; pub const J_CO: usize = J_T + 6; pub const J_AND: usize = J_T + 7; pub const J_AUX: usize = J_T + 8;
const R_OUT: usize = CW + AR * DW; pub const R_ALU: usize = R_OUT + DW; pub const RW: usize = (R_ALU + 3 + 63) / 64 * 64;
pub const BW: usize = J_AUX.next_power_of_two(); pub const LW: usize = BW.trailing_zeros() as usize; pub const NQ: usize = RW / 64; pub const QB: usize = LW - 6; pub const LB: usize = LW + 6;
/// log of the number of masking positions
pub const ZP: usize = if LW > 8 || D > 3 { 9 } else { 8 };
struct Tc { z: *mut U, a: *mut U, b: *mut U, q: usize, one: U }
impl Tc { #[inline(always)] fn put(&mut self, z: U, a: U, b: U) -> U { unsafe { *self.z.add(self.q) = z; *self.a.add(self.q) = a; *self.b.add(self.q) = b; } self.q += 1; z } }
impl M for Tc { type W = U; #[inline(always)] fn k(&self, c: u64) -> U { c as U & self.one } #[inline(always)] fn xor(&self, a: &U, b: &U) -> U { a ^ b } #[inline(always)] fn ror(&self, a: &U, n: u32) -> U { a.rotate_right(n) }
    #[inline(always)] fn shr(&self, a: &U, n: u32) -> U { a >> n } #[inline(always)] fn shl(&self, a: &U, n: u32) -> U { a << n } #[inline(always)] fn andx(&mut self, a: &U, b: &U, c: &U) -> U { self.put(a & b ^ c, *a, *b) }
    #[inline(always)] fn add(&mut self, s: &U, y: &U) -> U { let o = s.wrapping_add(*y); self.put(o, (o ^ y) & U::MAX >> 1, (o ^ s) & U::MAX >> 1) } }
/// Fill the derived words of z from its inputs and write the columns Az, Bz.
pub fn trace(z: &mut [u64], a: &mut [u64; RW], b: &mut [u64; RW]) {
    let inp: [u64; NI] = z[J_IN..J_CUR].try_into().unwrap(); let t = z[J_T];
    let mut m = Tc { one: 0u64.wrapping_sub(z[J_CTL] & 1) as U, z: z.as_mut_ptr() as _, a: a.as_mut_ptr() as _, b: b.as_mut_ptr() as _, q: 0 };
    let o: Dg = unsafe { std::mem::transmute(core(&mut m, &std::mem::transmute(inp), &std::mem::transmute(t))) }; z[J_OUT..J_T].copy_from_slice(&o);
    for j in CW..RW { a[j] = 0; b[j] = 0; }
    for j in 0..AR * DW { a[CW + j] = 0u64.wrapping_sub(z[J_CTL] >> (1 + j / DW) & 1); b[CW + j] = z[J_CUR + j % DW] ^ z[J_IN + j]; }
    let (x, y) = (z[J_X], z[J_Y]); let s = x as u128 + y as u128 + (z[J_CIN] & 1) as u128;
    let c = s as u64 ^ x ^ y; z[J_C] = c; z[J_CO] = (s >> 64) as u64; z[J_AND] = x & y;
    a[R_ALU] = x ^ c; b[R_ALU] = y ^ c; a[R_ALU + 2] = x; b[R_ALU + 2] = y;
}

type Bit = Vec<u16>; type S = Vec<Bit>;
fn bx(a: &Bit, b: &Bit) -> Bit { let mut v = [a.clone(), b.clone()].concat(); v.sort(); let mut o: Bit = vec![];
    for e in v { if o.last() == Some(&e) { o.pop(); } else { o.push(e); } } o }
fn xor(a: &S, b: &S) -> S { a.iter().zip(b).map(|(x, y)| bx(x, y)).collect() }
/// column / row index of bit i of word j
pub fn ix(j: usize, i: usize) -> usize { i * BW + j }
fn wu(q: usize) -> S { (0..WB).map(|i| vec![ix(q / PW, WB * (q % PW) + i) as u16]).collect() }
fn w64(j: usize) -> S { (0..64).map(|i| vec![ix(j, i) as u16]).collect() }
struct Sy { rows: [Vec<Bit>; 3], q: usize }
impl Sy { fn put(&mut self, w: usize, off: usize, t: [&S; 3]) { for k in 0..3 { for (i, e) in t[k].iter().enumerate() { self.rows[k][ix(w, off + i)] = e.clone(); } } } }
impl M for Sy { type W = S; fn k(&self, c: u64) -> S { (0..WB).map(|b| if c >> b & 1 == 1 { vec![ix(J_CTL, 0) as u16] } else { vec![] }).collect() } fn xor(&self, a: &S, b: &S) -> S { xor(a, b) }
    fn ror(&self, a: &S, n: u32) -> S { (0..WB).map(|i| a[(i + n as usize) % WB].clone()).collect() } fn shr(&self, a: &S, n: u32) -> S { (0..WB).map(|i| a.get(i + n as usize).cloned().unwrap_or_default()).collect() }
    fn shl(&self, a: &S, n: u32) -> S { (0..WB).map(|i| if i < n as usize { vec![] } else { a[i - n as usize].clone() }).collect() }
    #[inline(never)] fn andx(&mut self, a: &S, b: &S, c: &S) -> S { let q = self.q; let o = wu(q); self.put(q / PW, WB * (q % PW), [a, b, &xor(&o, c)]); self.q += 1; o }
    #[inline(never)] fn add(&mut self, s: &S, y: &S) -> S { let q = self.q; let o = wu(q); let c = xor(&xor(s, y), &o); let mut a = xor(&o, y); let mut b = xor(&o, s); a[WB - 1].clear(); b[WB - 1].clear();
        let cc: S = (0..WB).map(|i| if i + 1 < WB { bx(&c[i], &c[i + 1]) } else { c[0].clone() }).collect(); self.put(q / PW, WB * (q % PW), [&a, &b, &cc]); self.q += 1; o } }
/// The matrices A, B, C over F2 in CSR form; row and column index = bit*BW + word.
pub struct Mats { pub ptr: [Vec<u32>; 3], pub col: [Vec<u16>; 3] }
pub fn mats() -> &'static Mats {
    static M: OnceLock<Mats> = OnceLock::new();
    M.get_or_init(|| {
        let mut y0 = Sy { rows: std::array::from_fn(|_| vec![vec![]; 1 << LB]), q: 0 }; let sy = &mut y0;
        let o = core(sy, &std::array::from_fn(|i| wu(PW * J_IN + i)), &std::array::from_fn(|i| wu(PW * J_T + i))); assert!(sy.q == CW * PW && RW <= BW);
        let z64: S = vec![];
        for j in 0..AR * DW { sy.put(CW + j, 0, [&vec![vec![ix(J_CTL, 1 + j / DW) as u16]; 64], &xor(&w64(J_CUR + j % DW), &w64(J_IN + j)), &z64]); }
        for i in 0..DW * PW { sy.put(R_OUT + i / PW, WB * (i % PW), [&z64, &z64, &xor(&wu(PW * J_OUT + i), &o[i])]); }
        let (x, y, c, co) = (w64(J_X), w64(J_Y), w64(J_C), w64(J_CO));
        let cc: S = (0..64).map(|i| bx(&c[i], if i < 63 { &c[i + 1] } else { &co[0] })).collect();
        sy.put(R_ALU, 0, [&xor(&x, &c), &xor(&y, &c), &cc]);
        let l: S = (0..64).map(|i| if i == 0 { bx(&c[0], &w64(J_CIN)[0]) } else { co[i].clone() }).collect();
        sy.put(R_ALU + 1, 0, [&z64, &z64, &l]); sy.put(R_ALU + 2, 0, [&x, &y, &w64(J_AND)]);
        let mut m = Mats { ptr: Default::default(), col: Default::default() };
        for k in 0..3 { m.ptr[k].push(0); for r in &sy.rows[k] { m.col[k].extend(r); m.ptr[k].push(m.col[k].len() as u32); } }
        m })
}
/// Lagrange basis of D = span(b_0..b_5) at z: s_6(z)/(z + d_i).
pub fn lagrange(z: F) -> Vec<F> {
    let d: Vec<F> = (0..64).map(|i| z + F::k(omega(i))).collect();
    let mut pre = vec![F::ONE; 65]; for i in 0..64 { pre[i + 1] = pre[i] * d[i]; }
    let mut o = vec![F::ZERO; 64]; let mut suf = F::ONE; for i in (0..64).rev() { o[i] = pre[i] * suf; suf = suf * d[i]; } o
}
/// u^T (c0 A + c1 B + c2 C) with u = lo(bit) x ew(word).
pub fn left_mul(c: [F; 3], lo: &[F], ew: &[F]) -> Vec<F> {
    let m = mats(); let mut o = vec![F::ZERO; 1 << LB];
    for k in 0..3 { for i in 0..64 { let ci = c[k] * lo[i]; for j in 0..RW { let r = ix(j, i); let (s, e) = (m.ptr[k][r] as usize, m.ptr[k][r + 1] as usize);
        if s < e { let u = ci * ew[j]; for &y in &m.col[k][s..e] { unsafe { *o.get_unchecked_mut(y as usize) += u; } } } } } }
    o
}
/// Does z satisfy Az o Bz = Cz (slow reference check)?
pub fn check(z: &[u64]) -> bool { let m = mats();
    let ev = |k: usize, r: usize| m.col[k][m.ptr[k][r] as usize..m.ptr[k][r + 1] as usize].iter().fold(0, |s, &y| s ^ (z[y as usize % BW] >> (y >> LW) & 1));
    (0..1 << LB).all(|r| ev(0, r) & ev(1, r) == ev(2, r)) }
