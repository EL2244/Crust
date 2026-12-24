//! Steps 8 and 9 on the prover's side.
use crate::{bases::*, bitmap::*, buf::Buf, commit::*, f8::*, layer, prove::Out, shape::*, sumcheck::*, transcript::*, *};
use std::arch::x86_64::*;
pub struct Open { /** the message f_l and the weights Omega_l */ pub f: Buf<F8>, pub w: Buf<F8>, code: Vec<Buf<V>>, rows: Buf<V>, pub grinding: f64 }
/// Values at x0, x0 + 1, ... below lim of the 2^m coefficients in a, each a run of w vectors, in place.
unsafe fn ntt(a: *mut V, w: usize, m: usize, x0: usize, lim: usize) { if m == 0 || x0 >= lim { return; } let tw = |s: usize, p: usize| bc(omega(((x0 >> s) + p) as u64));
    let k = if m % 3 == 0 { 3 } else { 1 }; let q = w << (m - k);
    if k == 1 { let t = tw(m - 1, 0); for i in 0..q { let (l, h) = (a.add(i), a.add(i + q)); if x0 > 0 { *l = x2(*l, kmul8(*h, t)); } *h = x2(*h, *l); } }
    else { let t = [tw(m - 1, 0), tw(m - 2, 0), tw(m - 2, 2), tw(m - 3, 0), tw(m - 3, 2), tw(m - 3, 4), tw(m - 3, 6)];
        for i in 0..q { let mut r: [V; 8] = std::array::from_fn(|j| *a.add(i + j * q)); let mut f = |l: usize, h: usize, t: V| { r[l] = x2(r[l], kmul8(r[h], t)); r[h] = x2(r[h], r[l]); };
            layer!(|a, b, _| f(a, b, t[0]), 4, [0]); layer!(|a, b, p: usize| f(a, b, t[1 + p / 4]), 2, [0, 4]); layer!(|a, b, p: usize| f(a, b, t[3 + p / 2]), 1, [0, 2, 4, 6]);
            for j in 0..8 { *a.add(i + j * q) = r[j]; } } }
    for j in 0..1 << k { ntt(a.add(j * q), w, m - k, x0 + (j << (m - k)), lim); } }
/// The transpose of the layers of an encoding that act on the high part of the index: a has rows of w vectors, one for each value of the high part
/// of the position, and its first 2^m rows receive the result.
unsafe fn transposed(a: &mut [V], w: usize, m: usize, mul: impl Fn(V, usize) -> V) { let n = a.len() / w;
    for x0 in (0..n).step_by(1 << m) { for s in 0..m { for p in (x0..x0 + (1 << m)).step_by(2 << s) { for i in w * p..w * (p + (1 << s)) { let h = i + (w << s);
            a[i] = x2(a[i], a[h]); a[h] = x2(a[h], mul(a[i], p >> s)); } } }
        if x0 > 0 { for i in 0..w << m { a[i] = x2(a[i], a[w * x0 + i]); } } } }
fn h_mul(a: u16, b: u16) -> u16 { let (a0, a1, b0, b1) = (a as u8, (a >> 8) as u8, b as u8, (b >> 8) as u8); let (z, u) = (gmul(a0, b0), gmul(a1, b1));
    (z ^ gmul(u, omega_h(128) as u8)) as u16 | ((z ^ gmul(a0 ^ a1, b0 ^ b1)) as u16) << 8 }
impl Open {
    pub fn new(sh: &Shape) -> Open { Open { f: Buf::new(sh.len(0) / 8), w: Buf::new(1 << (sh.m(0) - 3)), rows: Buf::new(256 * 96), grinding: 0.,
        code: (1..sh.lv.len()).map(|l| Buf::new(sh.n(l).next_multiple_of(1 << sh.m(l)) * sh.leaf(l) / 8)).collect() } }
    /// Adds the weights wt_{x, b} of the level-0 queries. They are the transposed encoding, applied to each of the 192 bits of the coefficients.
    #[inline(never)] unsafe fn add_columns(&mut self, sh: &Shape, g: F, xs: &[usize]) { let b = bases(); let m = sh.m(0) - 12; let n = (sh.n(0) / 256).next_multiple_of(1 << m);
        let tr = |u: &[u64; 16], v: &[u64; 16]| -> [u16; 16] { std::array::from_fn(|i| (0..16).fold(0, |s, j| s | (trace(kmul(u[i], v[j]), 16) as u16) << j)) };
        let (dd, bb, gp) = (tr(&b.delta, &b.delta), tr(&b.beta, &b.beta), powers(g, 2 + 16 * xs.len())); // delta_i in the basis beta; Tr(beta_i beta_j)
        // sym[j][limb] = the low and high bytes of 64 symbols; bit i of the limb is at byte i xor 7
        let sym: Vec<[[V; 2]; 3]> = (0..xs.len()).map(|j| { let c: [F; 16] = std::array::from_fn(|k| (0..16).fold(F::ZERO, |s, i| if dd[i] >> k & 1 == 1 { s + gp[2 + 16 * j + i] } else { s }));
            std::array::from_fn(|l| std::array::from_fn(|h| bytes(|i| (0..8).fold(0, |s, k| s | ((c[8 * h + k].0[l] >> (i ^ 7) & 1) as usize) << k)))) }).collect();
        let out: [[u64; 2]; 2] = std::array::from_fn(|o| std::array::from_fn(|h| mat(std::array::from_fn(|k| (bb[8 * h + k] >> (8 * o)) as u8))));
        let (c, t, tp) = (omega_h(128) as u8, g_twiddles(), bytes(|i| 8 * (i % 8) + i / 8)); let rep = |x: u8| _mm512_set1_epi8(x as i8);
        let times = |x: [V; 2], t: u16| { let (a, b) = (t as u8, (t >> 8) as u8); [x2(gm(x[0], rep(a)), gm(x[1], rep(gmul(b, c)))), x2(gm(x[0], rep(b)), gm(x[1], rep(a ^ b)))] };
        let low: Vec<[u16; 256]> = xs.iter().map(|x| { let mut o = [1; 256]; for s in 0..8 { for i in 0..1 << s { o[(1 << s) + i] = h_mul(o[i], omega_h(x >> s)); } } o }).collect();
        let a = &mut self.rows[..32 * n];
        for l in 0..3 { for p0 in (0..256).step_by(16) { a.fill(zero());
            for (j, x) in xs.iter().enumerate() { let r = &mut a[32 * (x >> 8)..][..32]; let u = times(sym[j][l], low[j][p0]); r[..2].copy_from_slice(&u);
                for s in 0..4 { for i in 0..1 << s { let u = times([r[2 * i], r[2 * i + 1]], low[j][1 << s]); r[2 * ((1 << s) + i)..][..2].copy_from_slice(&u); } } }
            transposed(a, 32, m, |v, p| gm(v, bc(t[p])));
            for ph in 0..1 << m { for i in 0..16 { let (lo, hi) = (a[32 * ph + 2 * i], a[32 * ph + 2 * i + 1]); for o in 0..2 {
                let y = x2(_mm512_gf2p8affine_epi64_epi8(lo, bc(out[o][0]), 0), _mm512_gf2p8affine_epi64_epi8(hi, bc(out[o][1]), 0));
                let w = &mut self.w[2 * (256 * ph + p0 + i) + o].0[l]; *w = x2(*w, _mm512_permutexvar_epi8(tp, bit_transpose(y))); } } } } } }
    /// Adds the weights ten(omega_x) of the queries on a level above 0, over m variables.
    #[inline(never)] unsafe fn add_points(&mut self, m: usize, n: usize, g: F, xs: &[usize]) { let lo = m.min(8); let w = 3 << (lo - 3); let a = &mut self.rows[..w * n.div_ceil(256).next_multiple_of(1 << (m - lo))];
        a.fill(zero()); let mut c = g;
        for x in xs { c = c * g; let k: [u64; 8] = std::array::from_fn(|i| (0..3).fold(1, |s, b| if i >> b & 1 == 1 { kmul(s, omega((x >> b) as u64)) } else { s }));
            let mut t = vec![F8::splat(c).mulk(std::mem::transmute(k))]; for s in 3..lo { let o = bc(omega((x >> s) as u64)); for i in 0..t.len() { t.push(t[i].mulk(o)); } }
            for (r, v) in a[w * (x >> 8)..].iter_mut().zip(t.iter().flat_map(|t| t.0)) { *r = x2(*r, v); } }
        transposed(a, w, m - lo, |v, p| kmul8(v, bc(omega(p as u64))));
        for (i, o) in self.w[..1 << (m - 3)].iter_mut().enumerate() { *o = o.add(&F8(a[3 * i..3 * i + 3].try_into().unwrap())); } }
    pub fn run(&mut self, sh: &Shape, o: &mut Out, level0: &Level0, mut trees: Trees, lazy: bool) -> Option<()> { unsafe { let tw = o.tr.tw; self.grinding = 0.;
        for l in 0..sh.lv.len() { let (m, nf) = (sh.m(l), sh.len(l) / 8); let (mut next, mut zeta) = (None, None); let mut msg: Vec<u64>;
            if l + 1 < sh.lv.len() { let (u, code) = (l + 1, &mut self.code[l]); let (w, mu, n) = (sh.leaf(u) / 8, sh.m(u), sh.n(u)); let src = std::slice::from_raw_parts(self.f.as_ptr() as *const V, 3 * nf);
                for (i, c) in code.chunks_mut(w << mu).enumerate() { c[..3 * nf].copy_from_slice(src); c[3 * nf..].fill(zero()); ntt(c.as_mut_ptr(), w, mu, i << mu, n); }
                let words = std::slice::from_raw_parts(code.as_ptr() as *const u64, 8 * w * n);
                let t = Trees::new(tw, u, sh.lv[u].d, leaves(tw, u, &words.chunks(8 * w).collect::<Vec<_>>(), &(0..n).collect::<Vec<_>>())); o.words.extend(t.root); o.tr.absorb(&t.root); next = Some(t);
                let (a, b) = ten(o.tr.chal(), m, m.min(10)); let y = self.f[..nf].chunks(a.len()).zip(&b).fold(F::ZERO, |y, (f, h)| { let mut s = Sum::zero(); for (f, a) in f.iter().zip(&a) { s.acc(&f.wide(a)); } y + s.get() * *h });
                msg = y.0.to_vec(); zeta = Some((a, b)); }
            else { msg = unpack(&self.f[..nf]).iter().flat_map(|x| x.0).collect(); }
            let t0 = std::time::Instant::now(); msg.push(o.tr.grind(&msg, if lazy { 0 } else { sh.lv[l].g })?); self.grinding += t0.elapsed().as_secs_f64(); o.words.extend(&msg); o.tr.absorb(&msg); let (_, g, xs) = o.tr.queries(sh, l);
            for &x in &xs { if l == 0 { level0.column(x, &mut o.words); } else { let w = sh.leaf(l) / 8; for v in &self.code[l - 1][w * x..][..w] { o.words.extend(std::mem::transmute::<V, [u64; 8]>(*v)); } } trees.path(x, &mut o.words); }
            if let Some((a, b)) = zeta { for (w, h) in self.w.chunks_mut(a.len()).zip(&b) { let h = F8::splat(*h * g); for (w, a) in w.iter_mut().zip(&a) { *w = w.add(&a.mul(&h)); } } }
            if l == 0 { self.add_columns(sh, g, &xs); } else { self.add_points(m, sh.n(l), g, &xs); }
            let (mut nf, mut nw) = (nf, 1 << (m - 3));
            for _ in 0..sh.lv.get(l + 1).map_or(m - 3, |u| u.k) { let x = o.round(&msg_low(&self.f[..nf], &self.w[..nw])); if x.is_zero() { return None; } nf = fold_low(&mut self.f[..nf], x); nw = fold_low(&mut self.w[..nw], x); }
            if let Some(t) = next { trees = t; } }
        let (mut u, mut v) = (unpack(&self.f[..1]), unpack(&self.w[..1]));
        for _ in 0..3 { let x = o.round(&msg_scalar(&u, &v)); if x.is_zero() { return None; } u = fold_scalar(&u, x); v = fold_scalar(&v, x); } Some(()) } }
}
