//! The prover's tables for the sumchecks over F. Each has a round, which gives the true message, and bind, which fixes a variable.
use crate::field::*;
use crate::relation::{moved, Relation, State, Weights};

fn fold_with<L: Lanes>(a: &mut Vec<F>, x: F) {
    let (h, x) = (a.len() / 2, L::splat(x));
    for i in (0..h).step_by(L::N) { let (p, q) = L::pairs(a, 2 * i); (p + x * (p + q)).store(a, i); }
    a.truncate(h);
}
/// Fixes the lowest variable of a table.
pub fn fold(a: &mut Vec<F>, x: F) { if a.len() >= 8 { fold_with::<F4>(a, x) } else { fold_with::<F>(a, x) } }
/// From eq(r, .) to the same table without the lowest variable.
fn halve(w: &mut Vec<F>) { let h = w.len() / 2; if h > 0 { for i in 0..h { w[i] = w[2 * i] + w[2 * i + 1]; } w.truncate(h); } }
/// Pads a table of rows to an even number of rows.
fn even(t: &mut Vec<F>, width: usize) { t.resize(t.len().next_multiple_of(2 * width), F::ZERO); }
/// Fixes the lowest variable of the row index.
pub fn fold_pairs(t: &mut Vec<F>, width: usize, x: F) {
    even(t, width);
    let (h, x) = (t.len() / width / 2, F4::splat(x));
    for r in 0..h { for i in (0..width).step_by(4) { let (p, q) = (F4::load(t, 2 * r * width + i), F4::load(t, (2 * r + 1) * width + i)); (p + x * (p + q)).store(t, r * width + i); } }
    t.truncate(h * width);
}
/// A bilinear form on pairs of indices, with the lowest variable of both fixed.
fn fold_form(form: &mut Vec<Vec<F>>, x: F) {
    for row in form.iter_mut() { fold(row, x); }
    *form = form.chunks(2).map(|p| p[0].iter().zip(&p[1]).map(|(&a, &b)| a + x * (a + b)).collect()).collect();
}
fn linear_round(w: &[F], c: &[F]) -> F { dot(w, &c.chunks(2).map(|p| p[0] + p[1]).collect::<Vec<_>>()) }

/// Eq rounds on a b, or on a b + c.
pub struct EqProduct { w: Vec<F>, pub a: Vec<F>, pub b: Vec<F>, pub c: Option<Vec<F>> }
impl EqProduct {
    pub fn new(r: &[F], a: Vec<F>, b: Vec<F>, c: Option<Vec<F>>) -> Self { EqProduct { w: eq_table(&r[1..]), a, b, c } }
    fn products<L: Lanes>(&self) -> [F; 2] {
        let (mut ends, mut top) = (L::zero(), L::zero());
        for i in (0..self.w.len()).step_by(L::N) {
            let ((a0, a1), (b0, b1), w) = (L::pairs(&self.a, 2 * i), L::pairs(&self.b, 2 * i), L::load(&self.w, i));
            let mut s = L::zero(); L::mac(&mut s, a0, b0); L::mac(&mut s, a1, b1);
            L::mac(&mut ends, w, L::reduce(s)); L::mac(&mut top, w, (a0 + a1) * (b0 + b1));
        }
        let (ends, top) = (L::reduce(ends).sum(), L::reduce(top).sum());
        [ends + top, top]
    }
    pub fn round(&self) -> Vec<F> {
        let [g1, g2] = if self.w.len() >= 4 { self.products::<F4>() } else { self.products::<F>() };
        vec![g1 + self.c.as_ref().map_or(F::ZERO, |c| linear_round(&self.w, c)), g2]
    }
    pub fn bind(&mut self, x: F) { fold(&mut self.a, x); fold(&mut self.b, x); if let Some(c) = &mut self.c { fold(c, x); } halve(&mut self.w); }
}

/// Step 2 for one round of Keccak: m (b1 b2 + b3), over the segments and then over the coordinates.
pub struct Layer<'a> {
    bits: &'a [State], m: Vec<F>, r: Vec<F>, x: Vec<F>,
    /// eq weights of the segments' remaining variables, and <m, b3> for each segment
    w: Vec<F>, linear: Vec<F>,
    /// For three rounds the tables are bits. Entry (a, a') of this form sums m b1 b2 over segments whose numbers end in a and a'.
    form: Vec<Vec<F>>,
    /// Then come rows of 1,600 entries for b and for m b1, and after eight rounds b1, b2 and b3.
    b: Vec<F>, mb1: Vec<F>, pub beta: [Vec<F>; 3],
}
impl<'a> Layer<'a> {
    pub fn new(bits: &'a [State], r: &[F], m: &[F]) -> Self {
        let (t, groups) = (ByteTables::new(&m[..1600]), bits.len().div_ceil(8));
        let (mut linear, mut sums) = (vec![F::ZERO; 256], vec![[[F::ZERO; 8]; 8]; groups]);
        for i in 0..25 {
            for (l, b) in linear.iter_mut().zip(bits) { *l += t.word(i, b[i] ^ b[moved(i, 2)]); }
            for (s, g) in sums.iter_mut().zip(bits.chunks(8)) { for a in 0..g.len() {
                let (u, v) = (g[a][moved(i, 1)], g[a][moved(i, 2)]);
                s[a][a] += t.word(i, u & v);
                for c in a + 1..g.len() { s[a][c] += t.word(i, u & g[c][moved(i, 2)] ^ v & g[c][moved(i, 1)]); } // only the symmetric part matters
            } }
        }
        let e = eq_table(&r[3..]);
        let form = (0..8).map(|a| (0..8).map(|c| sums.iter().zip(&e).map(|(s, &e)| s[a][c] * e).sum()).collect()).collect();
        let mut m = m[..1600].to_vec(); m.resize(2048, F::ZERO);
        Layer { bits, m, r: r.to_vec(), x: vec![], w: eq_table(&r[1..]), linear, form, b: vec![], mb1: vec![], beta: Default::default() }
    }
    pub fn round(&mut self) -> Vec<F> {
        let i = self.x.len();
        if i >= 8 { return self.coordinate_round(); }
        let (mut g1, mut g2) = (linear_round(&self.w, &self.linear), F::ZERO);
        if i < 3 {
            for (h, &e) in eq_table(&self.r[i + 1..3]).iter().enumerate() { let (f, a, c) = (&self.form, 2 * h, 2 * h + 1);
                g1 += e * (f[a][c] + f[c][a]); g2 += e * (f[a][a] + f[a][c] + f[c][a] + f[c][c]); }
        } else {
            even(&mut self.b, 1600); even(&mut self.mb1, 1600);
            for (h, (p, b)) in self.mb1.chunks(3200).zip(self.b.chunks(3200)).enumerate() {
                let (mut ends, mut top) = (F4::zero(), F4::zero());
                for lane in 0..25 { for z in (0..64).step_by(4) {
                    let (c, d) = (64 * lane + z, 64 * moved(lane, 2) + z);
                    let (p0, p1, b0, b1) = (F4::load(p, c), F4::load(p, 1600 + c), F4::load(b, d), F4::load(b, 1600 + d));
                    F4::mac(&mut ends, p0, b0); F4::mac(&mut ends, p1, b1); F4::mac(&mut top, p0 + p1, b0 + b1);
                } }
                let (ends, top) = (F4::reduce(ends).sum(), F4::reduce(top).sum());
                g1 += self.w[h] * (ends + top); g2 += self.w[h] * top;
            }
        }
        vec![g1, g2]
    }
    fn coordinate_round(&self) -> Vec<F> {
        let ([b1, b2, b3], m, mut g) = (&self.beta, &self.m, vec![F::ZERO; 3]);
        for i in (0..m.len()).step_by(2) {
            let (q0, q2) = (b1[i] * b2[i] + b3[i], (b1[i] + b1[i + 1]) * (b2[i] + b2[i + 1]));
            let (q1, dm) = (b1[i + 1] * b2[i + 1] + b3[i + 1] + q0 + q2, m[i] + m[i + 1]);
            g[0] += m[i] * q0; g[1] += m[i] * q2 + dm * q1; g[2] += dm * q2;
        }
        g
    }
    pub fn bind(&mut self, x: F) {
        self.x.push(x);
        let i = self.x.len();
        if i > 8 { fold(&mut self.m, x); for b in &mut self.beta { fold(b, x); } return; }
        fold(&mut self.linear, x); halve(&mut self.w);
        if i < 3 { fold_form(&mut self.form, x); } else if i == 3 {
            let t = ByteTables::new(&eq_table(&self.x));
            for g in self.bits.chunks(8) { for lane in 0..25 { self.b.extend(transpose(std::array::from_fn(|a| g.get(a).map_or(0, |s| s[lane]))).map(|v| t.byte(v))); } }
            self.mb1 = vec![F::ZERO; self.b.len()];
            for (p, b) in self.mb1.chunks_mut(1600).zip(self.b.chunks(1600)) { for lane in 0..25 { for z in (0..64).step_by(4) {
                (F4::load(&self.m, 64 * lane + z) * F4::load(b, 64 * moved(lane, 1) + z)).store(p, 64 * lane + z);
            } } }
        } else { fold_pairs(&mut self.b, 1600, x); if i < 8 { fold_pairs(&mut self.mb1, 1600, x); } }
        if i == 8 {
            let at = |by: usize| (0..2048).map(|c| if c < 1600 { self.b[64 * moved(c / 64, by) + c % 64] } else { F::ZERO }).collect::<Vec<_>>();
            self.beta = [at(1), at(2), at(0).iter().zip(at(2)).map(|(&a, b)| a + b).collect()];
        }
    }
}

/// Step 5: V_0, ..., V_16. The index of a leaf is theta + 2 i + 64 w, and each level is halved along its highest variable.
pub fn product_trees(t: &[Vec<F>; 2], b: &[u64]) -> Vec<Vec<F>> {
    let (mut leaves, one) = (vec![F::ONE; 1 << 17], F4::splat(F::ONE));
    for (w, out) in leaves.chunks_mut(64).take(t[0].len() / 64).enumerate() { for i in (0..32).step_by(4) {
        let leaf = |t: &[F]| { let mut v = [F::ZERO; 4];
            ((one + F4::load(t, 64 * w + i).select(b[w] >> i)) * (one + F4::load(t, 64 * w + i + 32).select(b[w] >> (i + 32)))).store(&mut v, 0); v };
        let (v0, v1) = (leaf(&t[0]), leaf(&t[1]));
        for k in 0..4 { out[2 * (i + k)] = v0[k]; out[2 * (i + k) + 1] = v1[k]; }
    } }
    let mut v = vec![leaves];
    while v[0].len() > 2 {
        let (l, r) = v[0].split_at(v[0].len() / 2);
        let mut up = l.to_vec();
        if l.len() >= 4 { for i in (0..l.len()).step_by(4) { (F4::load(l, i) * F4::load(r, i)).store(&mut up, i); } } else { for i in 0..l.len() { up[i] *= r[i]; } }
        v.insert(0, up);
    }
    v
}

/// Step 6: plain rounds of degree 5 over the word indices, on tables with rows of 64 entries.
pub struct Words<'a> {
    rel: &'a Relation, weights: &'a Weights, beta: F, bits: &'a [u64], x: Vec<F>,
    /// Byte i of group g holds bit i of the words 8g to 8g + 7.
    bytes: Vec<[u8; 64]>,
    /// For three rounds, entry (a, a') of this form sums <wt, b> over words whose numbers end in a and a', and s covers only the linear words.
    form: Vec<Vec<F>>, pub s: Vec<F>, wt: Vec<F>,
    /// T_0 and T_1, with the lower half of each row multiplied by its weight eq(r1, (theta, i))
    t: [Vec<F>; 2], weight: [Vec<F>; 2],
    r: Vec<F>, prefix: F, e: Vec<F>,
}
impl<'a> Words<'a> {
    pub fn new(rel: &'a Relation, weights: &'a Weights, bits: &'a [u64], mut t: [Vec<F>; 2], point: &[F], beta: F) -> Self {
        let bytes: Vec<_> = bits.chunks(8).map(|g| transpose(g.try_into().unwrap())).collect();
        let e1 = eq_table(&point[..6]);
        let weight = [0, 1].map(|th| (0..32).map(|i| e1[th + 2 * i]).collect::<Vec<_>>());
        for th in 0..2 { for row in t[th].chunks_mut(64) { for i in (0..32).step_by(4) { (F4::load(row, i) * F4::load(&weight[th], i)).store(row, i); } } }
        let r = [&point[6..], &[F::ZERO; 2]].concat();
        Words { rel, weights, beta, bits, x: vec![], form: rel.weight_form(weights, bits, &bytes), bytes, s: vec![], wt: vec![], t, weight, e: eq_table(&r[1..]), r, prefix: F::ONE }
    }
    /// The coefficients of (t0 + (t0 + t1) Y)(s0 + (s0 + s1) Y), at entries i to i + 3 of the rows 2h and 2h + 1.
    #[inline(always)]
    fn times_s<const BITS: bool>(&self, t: &[F], h: usize, i: usize) -> [F4; 3] {
        let (t0, t1) = (F4::load(t, 128 * h + i), F4::load(t, 128 * h + 64 + i));
        let [p0, p1, p2] = if BITS { let (s0, s1) = (self.bits[2 * h] >> i, self.bits[2 * h + 1] >> i); [t0.select(s0), t1.select(s1), (t0 + t1).select(s0 ^ s1)] }
            else { let (s0, s1) = (F4::load(&self.s, 128 * h + i), F4::load(&self.s, 128 * h + 64 + i)); [t0 * s0, t1 * s1, (t0 + t1) * (s0 + s1)] };
        [p0, p0 + p1 + p2, p2]
    }
    fn products<const BITS: bool>(&self) -> [F; 5] {
        let (mut total, one, active) = ([F4::zero(); 6], F4::splat(F::ONE), self.t[0].len() / 128);
        for h in 0..active {
            let mut d = [F4::zero(); 6];
            for th in 0..2 { for i in (0..32).step_by(4) {
                let (mut a, mut b) = (self.times_s::<BITS>(&self.t[th], h, i), self.times_s::<BITS>(&self.t[th], h, i + 32));
                a[0] = a[0] + F4::load(&self.weight[th], i); b[0] = b[0] + one;
                for k in 0..3 { F4::mac(&mut d[k], a[k], b[k]); F4::mac(&mut d[3 + k], a[k] + a[(k + 1) % 3], b[k] + b[(k + 1) % 3]); }
            } }
            for k in 0..6 { F4::mac(&mut total[k], F4::splat(self.e[h]), F4::reduce(d[k])); }
        }
        let [d0, d1, d2, d01, d12, d20] = total.map(|w| F4::reduce(w).sum());
        let rest = self.e[active..].iter().copied().sum(); // where T is zero the weights add to one
        [d0 + rest, d01 + d0 + d1, d20 + d0 + d2 + d1, d12 + d1 + d2, d2]
    }
    fn linear(&self) -> [F; 2] {
        let (f, mut l0, mut l2) = (&self.form, F4::zero(), F4::zero());
        if self.x.len() < 3 { return (0..f.len()).step_by(2).fold([F::ZERO; 2], |l, a| [l[0] + f[a][a], l[1] + f[a][a] + f[a][a + 1] + f[a + 1][a] + f[a + 1][a + 1]]); }
        for (w, s) in self.wt.chunks(128).zip(self.s.chunks(128)) { for i in (0..64).step_by(4) {
            let (w0, w1, s0, s1) = (F4::load(w, i), F4::load(w, 64 + i), F4::load(s, i), F4::load(s, 64 + i));
            F4::mac(&mut l0, w0, s0); F4::mac(&mut l2, w0 + w1, s0 + s1);
        } }
        [F4::reduce(l0).sum(), F4::reduce(l2).sum()]
    }
    pub fn round(&mut self) -> Vec<F> {
        for t in [&mut self.s, &mut self.wt].into_iter().chain(&mut self.t) { even(t, 64); }
        let (h, l, r) = (if self.x.is_empty() { self.products::<true>() } else { self.products::<false>() }, self.linear(), self.r[self.x.len()]);
        let g = |k: usize| self.prefix * ((F::ONE + r) * *h.get(k).unwrap_or(&F::ZERO) + if k > 0 { h[k - 1] } else { F::ZERO });
        vec![g(0) + self.beta * l[0], g(2) + self.beta * l[1], g(3), g(4), g(5)]
    }
    pub fn bind(&mut self, x: F) {
        self.prefix *= F::ONE + self.r[self.x.len()] + x;
        self.x.push(x);
        halve(&mut self.e);
        for t in &mut self.t { fold_pairs(t, 64, x); }
        match self.x.len() {
            1 => { self.s = vec![F::ZERO; self.t[0].len().next_multiple_of(256)];
                for (row, b) in self.s.chunks_mut(64).zip(self.bits.chunks(2)) { for i in (0..64).step_by(4) { (F4::splat(F::ONE).select(b[0] >> i) + F4::splat(x).select((b[0] ^ b[1]) >> i)).store(row, i); } } }
            3 => { let e = eq_table(&self.x); let t = ByteTables::new(&e);
                self.s = self.bytes.iter().flatten().map(|&v| t.byte(v)).collect();
                self.wt = self.rel.weight_table(self.weights, &e); }
            _ => { fold_pairs(&mut self.s, 64, x); fold_pairs(&mut self.wt, 64, x); }
        }
        if self.x.len() < 3 { fold_form(&mut self.form, x); }
    }
}
