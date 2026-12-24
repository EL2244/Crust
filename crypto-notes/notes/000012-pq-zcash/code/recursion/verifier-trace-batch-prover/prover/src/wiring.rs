//! Steps 1 to 3: from the constraints to one value of the table of wired words.
use crate::{buf::Buf, circuit::*, f8::*, prove::Out, shape::*, sumcheck::*, weights::*, *};
use std::arch::x86_64::*;
pub struct Wiring { t: [Buf<F8>; 3], xi: Buf<F8>, w: Buf<F8>, slot: Vec<u32> }
#[inline(always)] unsafe fn load(w: &[u64], i: usize) -> V { _mm512_loadu_si512(w.as_ptr().add(i) as _) }
impl Wiring {
    pub fn new(c: &Circuit) -> Wiring { let (n, l) = (c.groups() + 1, 5 * c.shape.blocks() >> c.kb); Wiring { t: [Buf::new(n / 2 + 1), Buf::new(n / 2 + 1), Buf::new(n / 2 + 1)], xi: Buf::new(l), w: Buf::new(l), slot: vec![0; 8 * l] } }
    /// Steps 1 and 2. Returns xi and alpha_1.
    pub fn rows(&mut self, c: &Circuit, tb: &Table, r: &[F], o: &mut Out, true_c: bool) -> (Vec<F>, F) { let nw = c.shape.nw; let lanes = F8::from(&eq_table(&r[..3], F::ONE));
        let inv = F8::from(&eq_table(&r[..3], F::ONE).iter().map(|x| x.inv()).collect::<Vec<_>>()); let (z, mut t, mut xs) = (F8::zero(), F::ZERO, vec![]);
        let send = |o: &mut Out, t: &mut F, rb: F, p0: F, p2: F| { let p1 = (*t + p0) * rb.inv() + p2; let x = o.round(&[p1, p2]); *t += (rb + x) * p1 + (rb + x.sq()) * p2; x };
        let a1 = |g: usize| if g >= tb.a.len() { z } else if c.is_dot(g) { tb.a[g].mul(&inv) } else { tb.a[g] }; let b1 = |g: usize| tb.b.get(g).unwrap_or(&z);
        let c1 = |g: usize, a: &F8| { let p = a.mul(b1(g)); if g < tb.a.len() && c.is_dot(g) { let mut s = z; s.set(0, p.mul(&lanes).sum() * inv.get(0)); s } else { p } };
        let mut n = tb.a.len().div_ceil(2);
        if nw > 3 { let mut e = eq_table(&r[4..], F::ONE); // weights of the pairs; summing neighbours drops a variable
            // the first round has p(0) = 0, since every group of the witness holds
            let mut p2 = W8::zero(); for q in 0..n { p2.acc(&a1(2 * q).add(&a1(2 * q + 1)).mul(&b1(2 * q).add(b1(2 * q + 1))).wide(&F8::splat(e[q]))); }
            xs.push(send(o, &mut t, r[3], F::ZERO, p2.red().mul(&lanes).sum())); let x = F8::splat(xs[0]); let [a, b, cc] = &mut self.t;
            for q in 0..n { let (u, v) = (a1(2 * q), a1(2 * q + 1)); a[q] = u.fold(&v, &x); b[q] = b1(2 * q).fold(b1(2 * q + 1), &x); cc[q] = c1(2 * q, &u).fold(&c1(2 * q + 1, &v), &x); }
            for k in 4..nw { e = e.chunks(2).map(|p| p[0] + p[1]).collect(); if n % 2 == 1 { a[n] = z; b[n] = z; cc[n] = z; n += 1; } let (mut p0, mut p2) = (W8::zero(), W8::zero());
                for q in 0..n / 2 { let w = F8::splat(e[q]); p0.acc(&a[2 * q].mul(&b[2 * q]).add(&cc[2 * q]).wide(&w)); p2.acc(&a[2 * q].add(&a[2 * q + 1]).mul(&b[2 * q].add(&b[2 * q + 1])).wide(&w)); }
                let x = send(o, &mut t, r[k], p0.red().mul(&lanes).sum(), p2.red().mul(&lanes).sum()); xs.push(x);
                for u in [&mut *a, &mut *b, &mut *cc] { fold_runs(&mut u[..n], 2, x); } n /= 2; } }
        else { let u = a1(0); (self.t[0][0], self.t[1][0], self.t[2][0]) = (u, *b1(0), c1(0, &u)); }
        let mut s = [0, 1, 2].map(|k| unpack(&self.t[k][..1]));
        for k in 0..3 { let e = eq_table(&r[k + 1..3], F::ONE); let (mut p0, mut p2) = (F::ZERO, F::ZERO);
            for (q, w) in e.iter().enumerate() { p0 += *w * (s[0][2 * q] * s[1][2 * q] + s[2][2 * q]); p2 += *w * (s[0][2 * q] + s[0][2 * q + 1]) * (s[1][2 * q] + s[1][2 * q + 1]); }
            let x = send(o, &mut t, r[k], p0, p2); xs.push(x); s = s.map(|u| fold_scalar(&u, x)); }
        let xi = scatter(&order1(nw), &xs);
        if true_c { let e = eq_table(&xi, F::ONE); s[2][0] = F::ZERO; c.expand(|t, n, w, co| if t == 2 { s[2][0] += e[n] * co.mulk(tb.w[(w >> 6) * WORDS + (w & 63)]) * if c.is_dot(n >> 3) { inv.get(0) } else { F::ONE } }); }
        (xi, o.round(&[s[0][0], s[1][0], s[2][0]])) }

    /// Step 3. Xi is eq(xi_copy, copy) times a table over one copy, plus a sparse part. Returns s and w.
    pub fn words(&mut self, c: &Circuit, w: &[u64], r: &[F], xi: &[F], al: F, o: &mut Out) -> (Vec<F>, F) { let (kb, nu) = (c.kb, c.shape.nu()); let k = 1usize << kb;
        let fac = row_factors(r, xi, al); let (eh, el) = (eq_table(&xi[3 + kb..], F::ONE), eq_table(&xi[3..3 + kb], F::ONE));
        let (loc, slot) = (&mut self.xi[..], &mut self.slot); loc.fill(F8::zero());
        // runs of k entries, one for each place that the sparse part touches; run 0 is for the product part
        let (mut places, mut su) = (vec![0usize], el.clone()); let place = |v: u32| (v as usize >> 6 >> kb) * WORDS + (v as usize & 63);
        let mut sparse = |v: u32, x: F| { let l = place(v); if slot[l] == 0 { slot[l] = places.len() as u32; places.push(l); su.resize(su.len() + k, F::ZERO); } su[slot[l] as usize * k + (v as usize >> 6 & (k - 1))] += x; };
        for t in 0..4 {
            for row in c.rep.ent[t].chunk_by(|a, b| a.row == b.row) { let (q, i) = (row[0].row as usize >> 3, row[0].row as usize & 7); let u = eh[q] * fac[t][c.rep.dots.contains(&q) as usize][i];
                for e in row { let x = cmul(&e.coef, &u); if e.word as usize >> 6 >= c.tb { let l = place(e.word); loc[l >> 3].add_at(l & 7, x); } else { sparse(e.word, x); } } }
            for row in c.top.ent[t].chunk_by(|a, b| a.row == b.row) { let (q, i) = (row[0].row as usize >> 3, row[0].row as usize & 7); let g = (c.rep.groups << kb) + q;
                let u = eh[g >> kb] * el[g & (k - 1)] * fac[t][c.top.dots.contains(&q) as usize][i]; for e in row { sparse(e.word, cmul(&e.coef, &u)); } } }
        for (j, e) in eq_table(&xi[..3], al.sq().sq()).iter().enumerate() { sparse(c.public[j], *e); }
        let mut acc = vec![Sum::zero(); k];
        for (s, x) in loc.chunks(5).enumerate() { for (cp, a) in acc.iter_mut().enumerate() { for j in 0..5 { a.acc(&x[j].widek(unsafe { load(w, WORDS * (s * k + cp) + 8 * j) })); } } }
        let mut sv: Vec<F> = acc.iter().map(|a| a.get()).collect(); for &l in &places[1..] { sv.extend((0..k).map(|cp| F::k(w[WORDS * (l / WORDS * k + cp) + l % WORDS]))); }
        let (mut u, mut v) = (pack(&su), pack(&sv)); let mut s = vec![];
        for _ in 0..kb { if v.len() % 2 == 1 { u.push(F8::zero()); v.push(F8::zero()); } let x = o.round(&msg_low(&u, &v)); s.push(x); let n = fold_low(&mut u, x); fold_low(&mut v, x); u.truncate(n); v.truncate(n); }
        let (same, ec) = (F8::splat(u[0].get(0)), eq_table(&s, F::ONE).iter().map(|x| F8::splat(*x)).collect::<Vec<_>>()); let wf = &mut self.w[..];
        for (i, x) in loc.iter_mut().enumerate() { *x = x.mul(&same); let mut a = W8::zero(); for (cp, e) in ec.iter().enumerate() { a.acc(&e.widek(unsafe { load(w, WORDS * (i / 5 * k + cp) + 8 * (i % 5)) })); } wf[i] = a.red(); }
        for (j, &l) in places.iter().enumerate().skip(1) { loc[l >> 3].add_at(l & 7, u[j >> 3].get(j & 7)); slot[l] = 0; }
        let mut n = loc.len();
        for g in [5, 3, 2].into_iter().chain(std::iter::repeat(2).take(nu - kb)) { let x = o.round(&msg_runs(&loc[..n], &wf[..n], g)); s.push(x); fold_runs(&mut wf[..n], g, x); n = fold_runs(&mut loc[..n], g, x); }
        let (mut u, mut v) = (unpack(&loc[..1]), unpack(&wf[..1]));
        for _ in 0..3 { let x = o.round(&msg_scalar(&u, &v)); s.push(x); u = fold_scalar(&u, x); v = fold_scalar(&v, x); }
        (scatter(&order3(nu, kb), &s), v[0]) }
}
/// For each (i, d), the extension of the wired words over (e, word) at the second part of s.
pub fn by_place(w: &[u64], s: &[F]) -> Vec<F> { let ew = pack(&eq_table(&s[..6], F::ONE)[..WORDS]); let mut acc = vec![Sum::zero(); 1024];
    for (e, x) in eq_table(&s[16..], F::ONE).iter().enumerate() { let k: [F8; 5] = std::array::from_fn(|j| ew[j].mul(&F8::splat(*x)));
        for (b, a) in acc.iter_mut().enumerate() { let mut t = *a; for j in 0..5 { t.acc(&k[j].widek(unsafe { load(w, WORDS * (1024 * e + b) + 8 * j) })); } *a = t; } }
    acc.iter().map(|a| a.get()).collect() }
