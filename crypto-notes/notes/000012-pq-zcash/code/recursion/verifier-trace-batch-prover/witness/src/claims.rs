//! The two matrix claims of a wallet proof. Each is sum_row u(row) n(row), where n is a matrix times the claim's column weights, and u is a
//! table over the high bits of the row times eq over its low eight bits.
use crate::circuit::{Circuit, Fv, NS};
use crate::verify::{cmul, vals};
use base::block::*; use base::field::*; use base::hash::{GI, IV, SCHED};
use std::arch::x86_64::*;
use wide::f8::{eq8, pack, Sum, F8, W8};
/// `n` holds eight bits of a word in a vector for the block's matrices, at 8 word + (bit >> 3), and eight rows in a vector for the wiring.
/// `low` is n summed over the high bits.
pub struct Claim { pub block: bool, pub n: Vec<F8>, pub high: Vec<F>, pub low: Vec<F>, pub x: Vec<F> }
impl Claim {
    /// n summed over the low bits, with the weights e
    pub fn bind(&self, e: &[F]) -> Vec<F> {
        if self.block { let mut a = [W8::zero(); 8]; for (w, x) in self.n.chunks(8).zip(e) { let x = F8::splat(*x); for k in 0..8 { a[k].acc(&w[k].wide(&x)); } } return wide::f8::unpack(&a.map(|x| x.red())); }
        let e = pack(e); self.n.chunks(32).map(|w| { let mut s = Sum::zero(); for (a, b) in w.iter().zip(&e) { s.acc(&a.wide(b)); } s.get() }).collect() }
}
type W32 = [F8; 4];
#[inline(always)] fn xor(a: &W32, b: &W32) -> W32 { std::array::from_fn(|k| a[k].add(&b[k])) }
/// lanes S.. of lo, then the first lanes of hi
#[inline(always)] fn join<const S: i32>(hi: &F8, lo: &F8) -> F8 { unsafe { F8(std::array::from_fn(|l| _mm512_alignr_epi64(hi.0[l], lo.0[l], S))) } }
#[inline(always)] fn mask(m: u8, a: &F8) -> F8 { unsafe { F8(a.0.map(|x| _mm512_maskz_mov_epi64(m, x))) } }
#[inline(always)] fn ror(a: &W32, n: usize) -> W32 { std::array::from_fn(|k| match n { 12 => join::<4>(&a[(k + 2) & 3], &a[(k + 1) & 3]), 7 => join::<7>(&a[(k + 1) & 3], &a[k]), _ => a[(k + n / 8) & 3] }) }
/// (alpha_0 A + alpha_1 B + C) col for the base system's block, by running its linear part as block::apply does.
fn block_rows(alpha: [F; 2], col: &[F8]) -> Vec<F8> { let (z, al) = (F8::zero(), alpha.map(F8::splat)); let mut n = vec![z; 8 * RW];
    let w32 = |q: usize| -> W32 { col[4 * q..4 * q + 4].try_into().unwrap() }; let bit = |j: usize, i: usize| F8::splat(col[8 * j + i / 8].get(i & 7));
    let mut put = |q: usize, a: &W32, b: &W32, c: &W32| for k in 0..4 { let mut s = a[k].wide(&al[0]); s.acc(&b[k].wide(&al[1])); n[4 * q + k] = s.red().add(&c[k]); };
    let add = |s: &W32, y: &W32, o: &W32| -> [W32; 3] { let (mut c, mut a, mut b) = (xor(&xor(s, y), o), xor(o, y), xor(o, s)); let d: W32 = std::array::from_fn(|k| join::<1>(&c[(k + 1) & 3], &c[k]));
        (a[3], b[3], c[3]) = (mask(127, &a[3]), mask(127, &b[3]), mask(127, &c[3])); [a, b, xor(&c, &d)] };
    let zq = |q: usize| if q < 312 { q } else { q - (q - 312) / 6 }; let one = bit(J_LF, CTL);
    let mut v: [W32; 16] = std::array::from_fn(|i| if i < 8 { w32(2 * J_K + i) } else if i < 12 { std::array::from_fn(|k| mask((IV[i - 8] >> (8 * k)) as u8, &one)) } else if i < 14 { w32(2 * J_T + i - 12) } else { [w32(2 * J_T + i - 12)[0], z, z, z] });
    let mut q = 0;
    for r in 0..7 { for g in 0..8 { let [ia, ib, ic, id] = GI[g]; for hf in 0..2 {
        let (m, mj) = (w32(2 * J_M + SCHED[r][2 * g + hf]), w32(zq(q))); let (a, b) = (xor(&v[ia], &m), xor(&v[ib], &m)); put(q, &a, &b, &xor(&mj, &m));
        let (s, y): (W32, W32) = (xor(&a, &v[ib]), std::array::from_fn(|k| join::<7>(&mj[k], if k > 0 { &mj[k - 1] } else { &z })));
        let o = w32(zq(q + 1)); let t = add(&s, &y, &o); put(q + 1, &t[0], &t[1], &t[2]); v[id] = ror(&xor(&v[id], &o), [16, 8][hf]); v[ia] = o;
        let o = if q + 2 >= 312 && (q + 2) % 6 == 5 { xor(&w32(2 * J_OUT + ic - 8), &w32(zq(312 + 6 * (ic - 8) + 4))) } else { w32(zq(q + 2)) };
        let t = add(&v[ic], &v[id], &o); put(q + 2, &t[0], &t[1], &t[2]); v[ib] = ror(&xor(&v[ib], &o), [12, 7][hf]); v[ic] = o; q += 3; } } }
    let z4 = [z; 4];
    for j in 0..3 { for w in 0..8 { put(336 + 8 * j + w, &[bit(J_LF, CTL + 1 + 2 * j + w / 4); 4], &xor(&w32(2 * J_CUR + w), &w32(2 * [J_K, J_M, J_M + 4][j] + w)), &z4); } }
    for h in 0..2 { let [x, y, c] = [J_X, J_Y, J_C].map(|j| w32(2 * j + h)); let nx = [w32(2 * J_C + 1)[0], w32(2 * J_CO)[0]][h];
        put(368 + h, &xor(&x, &c), &xor(&y, &c), &std::array::from_fn(|k| c[k].add(&join::<1>(if k < 3 { &c[k + 1] } else { &nx }, &c[k])))); put(372 + h, &x, &y, &w32(2 * J_AND + h)); }
    for i in 0..8 { n[4 * (360 + i)..][..4].copy_from_slice(&xor(&w32(2 * J_OUT + i), &xor(&v[i], &v[i + 8]))); }
    n[8 * 185..8 * 186].copy_from_slice(&col[8 * J_CO..8 * J_CO + 8]); n[8 * 185] = mask(254, &n[8 * 185]).add(&mask(2, &bit(J_C, 0))); n }
/// The wallet circuit's wiring, prepared once: for each slot in use, its row count and its entries as (row, CW block + word - J_IO, coefficient).
pub struct Leaf { pub slots: Vec<(usize, usize, Vec<(u32, u32, F)>)>, pub rows: usize, pub blocks: usize }
const CW: usize = 32;
impl Leaf {
    pub fn new(c: &Circuit) -> Leaf { assert!(c.kb == 0 && c.alt.is_empty() && c.reg.is_none() && c.sh.words() - J_IO <= CW);
        let slots: Vec<_> = (0..NS).filter(|&s| !c.top[s].ent.is_empty()).map(|s| { let m = &c.top[s]; (s, m.ptr.len(), (0..m.ptr.len()).flat_map(|r| m.row(r).iter().map(move |e| (r as u32, (e.0 >> 8) * CW as u32 + (e.0 & 255) - J_IO as u32, e.1))).collect::<Vec<_>>()) }).collect();
        Leaf { rows: slots.iter().map(|s| s.1).max().unwrap().next_multiple_of(256), blocks: slots.iter().flat_map(|s| &s.2).map(|e| e.1 as usize / CW + 1).max().unwrap(), slots } }
    pub fn block(&self, alpha: [F; 2], z: F, xw: &[Fv], rl: &[Fv]) -> (Claim, F) { let (ej, eb) = (eq_table(&vals(&rl[..8]), F::ONE), eq8(&vals(&rl[8..]), F::ONE, 8));
        let mut col = Vec::with_capacity(8 * J_AUX); for e in &ej[..J_AUX] { let e = F8::splat(*e); col.extend(eb.iter().map(|b| b.mul(&e))); }
        let (n, high) = (block_rows(alpha, &col), lagrange(z)); let l = pack(&high);
        let mut low: Vec<F> = n.chunks(8).map(|w| { let mut s = Sum::zero(); for k in 0..8 { s.acc(&w[k].wide(&l[k])); } s.get() }).collect(); low.resize(256, F::ZERO);
        Self::claim(true, n, high, low, vals(xw)) }
    pub fn glue(&self, coef: &[Fv], xg: &[Fv], rw: &[Fv]) -> (Claim, F) { let (ej, eb) = (pack(&eq_table(&vals(&rw[..8]), F::ONE)[J_IO..J_IO + CW]), eq_table(&vals(&rw[8..]), F::ONE));
        let mut col = Vec::with_capacity(4 * self.blocks); for b in &eb[..self.blocks] { let b = F8::splat(*b); col.extend(ej.iter().map(|j| j.mul(&b))); }
        let (mut n, mut t) = (vec![F8::zero(); self.rows / 8], vec![]);
        for (s, rows, ent) in &self.slots { t.clear(); t.resize(rows.div_ceil(8), F8::zero()); for &(r, v, a) in ent { t[r as usize >> 3].add_at(r as usize & 7, cmul(&a, &col[v as usize >> 3].get(v as usize & 7))); }
            let c = F8::splat(coef[*s].v); for (x, y) in n.iter_mut().zip(&t) { *x = x.add(&y.mul(&c)); } }
        let high = eq_table(&vals(&xg[8..]), F::ONE); let mut a = [W8::zero(); 32];
        for (w, h) in n.chunks(32).zip(&high) { let h = F8::splat(*h); for k in 0..32 { a[k].acc(&w[k].wide(&h)); } }
        Self::claim(false, n, high, wide::f8::unpack(&a.map(|x| x.red())), vals(&xg[..8])) }
    fn claim(block: bool, n: Vec<F8>, high: Vec<F>, low: Vec<F>, x: Vec<F>) -> (Claim, F) { let mut s = Sum::zero(); for (a, b) in eq8(&x, F::ONE, 32).iter().zip(pack(&low)) { s.acc(&a.wide(&b)); } (Claim { block, n, high, low, x }, s.get()) }
}
