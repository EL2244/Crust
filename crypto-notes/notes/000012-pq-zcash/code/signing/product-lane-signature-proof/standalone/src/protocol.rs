//! Steps 0 to 9 of Section E. The prover, the verifier and the simulator all run this code.
//! Only the prover has tables: it offers the messages, the verifier reads them from the proof, and the simulator draws them.
use crate::code::*;
use crate::field::*;
use crate::oracle::*;
use crate::prover::Prover;
use crate::relation::*;
use crate::ring::{E, Q};
use crate::setup::{grind::*, Setup, PADS};
use crate::sumcheck::*;
use std::ops::{Add, Mul};

/// An affine expression in numbered pads.
#[derive(Clone, Default)]
struct Affine { c: F, pads: Vec<(usize, F)> }
impl Add for Affine { type Output = Affine; fn add(mut self, o: Affine) -> Affine { self.c += o.c; self.pads.extend(o.pads); self } }
impl Add<F> for Affine { type Output = Affine; fn add(mut self, o: F) -> Affine { self.c += o; self } }
impl Mul<F> for Affine { type Output = Affine; fn mul(mut self, o: F) -> Affine { self.c *= o; for p in &mut self.pads { p.1 *= o; } self } }
fn eq_round(claim: Affine, g: Vec<Affine>, r: F, x: F) -> Affine { g.into_iter().fold((claim, F::ONE), |(c, p), gk| (c + gk * (r + p * x), p * x)).0 }
fn plain_round(claim: Affine, g: Vec<Affine>, x: F) -> Affine {
    let mut g = g.into_iter();
    let start = claim * x + g.next().unwrap();
    g.fold((start, x), |(c, p), gk| (c + gk * (p * x + x), p * x)).0
}

/// Challenges and messages that the tests read.
#[derive(Clone, Default)]
pub struct View {
    pub r_e: E, pub s_e: E, pub x_e: Vec<E>, pub scale_e: E, pub tau_plus: E,
    pub x: Vec<F>, pub s: Vec<F>, pub fold: Vec<F>, pub omega: Vec<F>, pub lambda: F, pub phi: F, pub f: Vec<F>, pub seed: Vec<(u64, u64)>, pub pin: Vec<u64>,
    pub points: Vec<u64>, pub symbols: Vec<Vec<u64>>,
    /// The number of nonces, and their bytes.
    pub nonces: (usize, usize),
    /// The entries of H that the simulator overwrites.
    pub programmed: Vec<((u64, Dg, [u64; 8]), Dg)>,
}

struct Run<'a, 'b> { st: &'a Setup, ch: &'a mut Channel<'b>, p: Option<&'a mut Prover>, next_pad: usize, zero: Vec<Affine>, good: bool }
impl Run<'_, '_> {
    fn adapting(&mut self) -> Option<&mut Prover> { self.p.as_deref_mut().filter(|p| p.faults.adapt) }
    fn lie(&self) -> Option<usize> { self.p.as_ref()?.faults.lie }
    fn value(&self, a: &Affine) -> F { a.c + a.pads.iter().map(|&(k, c)| c * self.p.as_ref().unwrap().pad(self.st, k)).sum() }
    /// The factors a, b, or for a lying prover a pair with the given product.
    fn factors(&self, [a, b]: [F; 2], product: impl Fn() -> F) -> [F; 2] { match self.lie() { Some(0) => [product() * b.inv(), b], Some(1) => [a, product() * a.inv()], _ => [a, b] } }
    /// Sends value + scale pad for each value, with the next pads, and returns the values as affine expressions.
    fn masked(&mut self, n: usize, scale: F, values: Option<Vec<F>>) -> Result<Vec<Affine>, Reject> {
        let (st, k) = (self.st, self.next_pad);
        self.next_pad += n;
        let offer = self.p.as_ref().zip(values.as_ref()).map(|(p, v)| (0..n).map(|i| v[i] + scale * p.pad(st, k + i) + F::k((p.faults.message == Some(k + i)) as u64)).collect());
        let sent = self.ch.send_f(n, offer)?;
        if let Some(p) = self.adapting() { for i in 0..n { p.set_pad(st, k + i, (sent[i] + values.as_ref().unwrap()[i]) * scale.inv()); } }
        Ok((0..n).map(|i| Affine { c: sent[i], pads: vec![(k + i, scale)] }).collect())
    }
    fn padded(&mut self, n: usize, values: Option<Vec<F>>) -> Result<Vec<Affine>, Reject> { self.masked(n, F::ONE, values) }
    /// Multiplies two hidden values at a scale, with the next triple. Returns a, a' and [a a'].
    fn multiply(&mut self, scale: F, values: Option<[F; 2]>) -> Result<[Affine; 3], Reject> {
        let k = self.next_pad;
        assert!(self.st.triples.contains(&k));
        let [a, b]: [Affine; 2] = self.masked(2, scale, values.map(|v| v.to_vec()))?.try_into().ok().unwrap();
        self.next_pad += 1;
        self.good &= scale != F::ZERO;
        let product = Affine { c: a.c * b.c, pads: vec![(k, scale * b.c), (k + 1, scale * a.c), (k + 2, scale.sq())] };
        Ok([a, b, product])
    }
    /// Eq rounds of degree 2 on a product, at the point r. If scale_grind is set, the last challenge also contains a scale.
    fn eq_rounds(&mut self, claim: &mut Affine, r: &[F], t: &mut Option<EqProduct>, scale_grind: Option<u32>) -> Result<(Vec<F>, F), Reject> {
        let (mut x, mut scale) = (vec![], F::ZERO);
        for (i, &ri) in r.iter().enumerate() {
            let g = self.padded(2, t.as_ref().map(|t| t.round()))?;
            let with_scale = scale_grind.filter(|_| i + 1 == r.len());
            let mut c = self.ch.challenge(with_scale.unwrap_or(DEGREE_2))?;
            x.push(c.f());
            if with_scale.is_some() { scale = c.f(); }
            *claim = eq_round(std::mem::take(claim), g, ri, x[i]);
            if let Some(t) = t { t.bind(x[i]); }
        }
        Ok((x, scale))
    }
    /// Two values in E, masked by the pads k and k + 1.
    fn masked_e(&mut self, k: usize, scale: E, values: Option<[E; 2]>) -> Result<[E; 2], Reject> {
        let st = self.st;
        let offer = self.p.as_ref().zip(values).map(|(p, v)| [0, 1].map(|i| v[i] + scale * p.pad_e(st, k + i) + E::ONE.scale((p.faults.message_e == Some(k + i)) as u32)));
        let sent = self.ch.send_e(offer)?;
        if let Some(p) = self.adapting() { for i in 0..2 { p.set_pad_e(st, k + i, (sent[i] - values.unwrap()[i]) * scale.inv()); } }
        Ok(sent)
    }
}

pub fn run(st: &Setup, mu: &Statement, ch: &mut Channel, p: Option<&mut Prover>) -> Result<View, Reject> {
    let (rel, dom, rows, kappa, widths) = (&st.instance.relation, st.domain(), st.rows, st.kappa, st.widths());
    let (oracle, reading, mut view) = (ch.oracle, matches!(ch.source, Source::Proof(_)), View::default());
    let mut z = Run { st, ch, p, next_pad: 0, zero: vec![], good: true };

    // 0. Commit and pin.
    let trees = if let Source::Simulator(c) = &mut z.ch.source {
        Some(Trees::new(oracle, dom, 0, c.words(4 * dom.t << dom.d).chunks(4).map(|d| d.try_into().unwrap()).collect()))
    } else { z.p.as_ref().filter(|_| !reading).map(|p| {
        let mut nodes = coset_roots(&p.rows, &widths, dom);
        if let Some(i) = p.faults.node { nodes[i][0] ^= 1; }
        Trees::new(oracle, dom, 8, nodes)
    }) };
    z.ch.absorb(mu);
    let root = z.ch.send(4, trees.as_ref().map(|t| t.root.to_vec()))?;
    let mut c = z.ch.challenge(0)?;
    let pin = Pin((0..st.shape.rho).map(|_| (c.word(), c.word())).collect());
    let answer = |p: &Prover| { let g = pin.combine(&p.rows[..rows + 2]); (0..widths[rows + 2]).map(|i| g[i] ^ p.rows[rows + 2][i] ^ p.faults.pin as u64).collect() };
    let g0 = z.ch.send(widths[rows + 2], z.p.as_deref().map(answer))?;

    // 1. Random points.
    let mut c = z.ch.challenge(POINTS)?;
    let (r_out, m_out, r_rows) = (c.fs(8), eq_table(&c.fs(11)), c.fs(15));
    let e_out = eq_table(&r_out);
    let on_witness = |p: &Prover| vec![rel.segments.iter().zip(&e_out).map(|(s, &e)| { let t = |i: usize| s.output[i].words.iter().map(|&w| select(&m_out[64 * i..], p.b[w])).sum(); e * (0..25).map(t).sum() }).sum()];
    let (states, public) = (z.p.as_ref().map(|p| rel.layers(&p.b, mu).0), rel.public_part(true, &e_out, &m_out, mu));
    let mut offer = z.p.as_deref().map(on_witness);
    if z.lie() == Some(3) { offer = Some(vec![public + (0..rel.segments.len()).map(|j| { let a = quadratic(&states.as_ref().unwrap()[3][j], rel.segments[j].rc[3]); e_out[j] * (0..25).map(|i| select(&m_out[64 * i..], a[i])).sum() }).sum()]); }
    let v_out = z.padded(1, offer)?.remove(0);
    let mut claim = v_out.clone() + public;

    // 2. Back through the rounds.
    let (mut r, mut m) = (r_out, m_out[..1600].to_vec());
    for n in (0..4).rev() {
        claim = claim + rel.segments.iter().zip(eq_table(&r)).map(|(s, e)| e * select(&m, s.rc[n])).sum::<F>();
        let mut t = states.as_ref().map(|s| Layer::new(&s[n], &r, &m));
        let (mut x, mut scale) = (vec![], F::ZERO);
        for i in 0..19 {
            let g = z.padded(if i < 8 { 2 } else { 3 }, t.as_mut().map(|t| t.round()))?;
            let mut c = z.ch.challenge(match i { 0..8 => DEGREE_2, 18 => LAYER_SCALE, _ => DEGREE_3 })?;
            x.push(c.f());
            if i == 18 { scale = c.f(); }
            claim = if i < 8 { eq_round(claim, g, r[i], x[i]) } else { plain_round(claim, g, x[i]) };
            if let Some(t) = &mut t { t.bind(x[i]); }
        }
        let e = eq_table(&x[8..]);
        let m_end = dot(&m, &e);
        let [b1, b2, b12] = z.multiply(scale, t.as_ref().map(|t| z.factors([t.beta[0][0], t.beta[1][0]], || z.value(&claim) * m_end.inv() + t.beta[2][0])))?;
        let b3 = z.padded(1, t.map(|t| vec![if z.lie() == Some(2) { z.value(&claim) * m_end.inv() + z.value(&b12) } else { t.beta[2][0] }]))?.remove(0);
        z.zero.push(claim + (b12 + b3.clone()) * m_end);
        let gamma = z.ch.challenge(DEGREE_2)?.f();
        (claim, m) = (b1 + b2 * gamma + b3 * gamma.sq(), pull_back(&e, gamma));
        r = x[..8].to_vec();
    }

    // 3. The quadratic constraints.
    let mut t = z.p.as_ref().map(|p| { let [a, b, c] = [0, 1, 2].map(|i| rel.rows[i].values(&p.b)); EqProduct::new(&r_rows, a, b, Some(c)) });
    let mut rows_claim = Affine::default();
    let (x, scale) = z.eq_rounds(&mut rows_claim, &r_rows, &mut t, Some(ROW_SCALE))?;
    let [a, b, ab] = z.multiply(scale, t.map(|t| z.factors([t.a[0], t.b[0]], || z.value(&rows_claim) + t.c.as_ref().unwrap()[0])))?;
    let gamma = z.ch.challenge(FIVE_EQUATIONS)?.f();
    let e_in = eq_table(&r);
    let (wt, constant) = rel.weights((&e_in, &m), (&e_out, &m_out[..1600]), &x, gamma);
    let five = [claim + rel.public_part(false, &e_in, &m, mu), v_out, a + constant[0], b + constant[1], rows_claim + ab + constant[2]];
    let bits_claim = five.into_iter().rev().fold(Affine::default(), |s, e| s * gamma + e);

    // 4. Compress the ring equation. The claim is scale times the sum of s^i l_i(r), plus known, plus the pads under their coefficients.
    let mut c = z.ch.challenge(RING)?;
    let (r_e, s_e) = (c.e64(), c.e64());
    let mut t = z.p.as_ref().map(|p| (rel.ring.c.values(&p.b).iter().map(|&c| E::ONE.scale(c)).collect::<Vec<_>>(), rel.tau(&p.b, r_e, s_e)));
    let (mut scale, mut known, mut pads, mut x_e, mut eps) = (E::ONE, E::ZERO, [E::ZERO; 19], vec![], E::ZERO);
    for i in 0..8 {
        let round = |(c, tau): &(Vec<E>, Vec<E>)| [c.chunks(2).zip(tau.chunks(2)).map(|(c, t)| c[0] * t[0]).sum(), c.chunks(2).zip(tau.chunks(2)).map(|(c, t)| (c[1] - c[0]) * (t[1] - t[0])).sum()];
        let g = z.masked_e(2 * i, E::ONE, t.as_ref().map(round))?;
        let mut c = z.ch.challenge(0)?;
        let x = c.e42();
        if i == 7 { eps = c.e42(); }
        let (k0, k2) = (E::ONE - x - x, x * x - x);
        (scale, known, pads) = (scale * x, known * x + k0 * g[0] + k2 * g[1], pads.map(|p| p * x));
        (pads[2 * i], pads[2 * i + 1]) = (-k0, -k2);
        if let Some((c, tau)) = &mut t { for v in [c, tau] { *v = v.chunks(2).map(|p| p[0] + x * (p[1] - p[0])).collect(); } }
        x_e.push(x);
    }
    if let (Some(k @ 0..2), Some((c, tau)), Some(p)) = (z.lie(), &mut t, &z.p) {
        let q = rel.compress(r_e, s_e, &x_e, scale, E::ZERO);
        let value = (0..q.a.len()).filter(|x| p.b[x / 64] >> (x % 64) & 1 == 1).map(|x| q.a[x]).sum::<E>() - q.v + known + (0..16).map(|k| pads[k] * p.pad_e(st, k)).sum();
        if k == 0 { c[0] = value * tau[0].inv() } else { tau[0] = value * c[0].inv() }
    }
    let [c_plus, tau_plus] = z.masked_e(16, eps, t.map(|(c, tau)| [c[0], tau[0]]))?;
    z.good &= eps != E::ZERO;
    let beta = z.ch.challenge(0)?.e42();
    let mut q = rel.compress(r_e, s_e, &x_e, scale, beta);
    (pads[16], pads[17], pads[18]) = (eps * (tau_plus + beta), eps * (c_plus + beta * beta), -(eps * eps));
    q.v = q.v - known + c_plus * tau_plus + beta * c_plus + beta * beta * tau_plus;
    q.add(&rel.pads, pads.iter().flat_map(|&p| (0..6).map(move |j| { let mut x = E::ZERO; x.0[j] = 1; p * x })));
    (view.r_e, view.s_e, view.x_e, view.scale_e, view.tau_plus) = (r_e, s_e, x_e, eps, tau_plus);

    // 5. Into the exponent.
    const TOP: u64 = (1 << 17) - 1;
    if let Some(p) = z.adapting() { p.products(st); }
    let late = z.p.as_mut().map(|p| {
        let mut sum = [0u64; 6];
        for (x, a) in q.a.iter().enumerate() { let bit = p.b[x / 64] >> (x % 64) & 1; for j in 0..6 { sum[j] += a.0[j] as u64 * bit; } }
        let k = sum.map(|s| TOP - s / Q as u64);
        for th in 0..2 { p.b[rel.late + th] = (k[3 * th] | k[3 * th + 1] << 17 | k[3 * th + 2] << 34) ^ p.faults.late[th]; }
        (0..2).map(|th| { let w = rel.late + th; p.b[w] ^ p.rows[w / 128][w % 128] }).collect()
    });
    let d = z.ch.send(2, late)?;
    if let Some(p) = z.adapting() { for th in 0..2 { let w = rel.late + th; p.rows[w / 128][w % 128] = p.b[w] ^ d[th]; } }
    let tables = st.exponent_tables(&q);
    let y = [0, 1].map(|th| st.g.pow((0..3).map(|j| ((q.v.0[3 * th + j] as u64 + Q as u64 * TOP) as u128) << (42 * j)).sum()));
    let mut trees_v = z.p.as_ref().map(|p| product_trees(&tables, &p.b));
    let mut point = vec![z.ch.challenge(DEGREE_2)?.f()];
    let (mut claim, mut beta) = (Affine::default() + (y[0] + point[0] * (y[0] + y[1])), F::ZERO);
    for n in 1..=16 {
        let mut t = trees_v.as_mut().map(|v| { let mut l = std::mem::take(&mut v[n]); let r = l.split_off(1 << n); EqProduct::new(&point, l, r, None) });
        let (x, _) = z.eq_rounds(&mut claim, &point, &mut t, None)?;
        let [l, r, lr] = z.multiply(point[n - 1], t.map(|t| z.factors([t.a[0], t.b[0]], || z.value(&claim))))?;
        z.zero.push(claim + lr);
        let mut c = z.ch.challenge(DEGREE_2)?;
        let mu_n = c.f();
        if n == 16 { beta = c.f(); }
        claim = l * (F::ONE + mu_n) + r * mu_n;
        point = [&x[..], &[mu_n]].concat();
    }

    // 6. Sum over words.
    let bits = z.p.as_ref().map(|p| p.b.clone());
    let mut t = bits.as_ref().map(|b| Words::new(rel, &wt, b, tables.clone(), &point, beta));
    let mut x = vec![];
    claim = claim + bits_claim * beta;
    for i in 0..13 {
        let mut offer = t.as_mut().map(|t| t.round());
        if let (12, Some(g), true) = (i, &mut offer, z.p.as_ref().is_some_and(|p| p.faults.cancel)) { g[0] += z.zero.iter().map(|a| z.value(a)).sum(); }
        let g = z.padded(5, offer)?;
        x.push(z.ch.challenge(DEGREE_5)?.f());
        claim = plain_round(claim, g, x[i]);
        if let Some(t) = &mut t { t.bind(x[i]); }
    }
    let (e, e1) = (eq_table(&x), eq_table(&point[..6]));
    let (t_end, wt_end) = ([0, 1].map(|th| fold_rows(&e, &tables[th])), rel.weights_at(&wt, &e));
    let leaves = |th: usize, s: &[F]| (0..32).map(|i| e1[th + 2 * i] * (F::ONE + t_end[th][i] * s[i]) * (F::ONE + t_end[th][i + 32] * s[i + 32])).sum::<F>();
    let upsilon = |s: &[F]| eq(&[&point[6..], &[F::ZERO; 2]].concat(), &x) * (leaves(0, s) + leaves(1, s)) + beta * dot(&wt_end, s);
    let mut offer = t.map(|t| t.s);
    if let (Some(_), Some(s)) = (z.lie(), &mut offer) { let u = upsilon(s); s[0] += F::ONE; let slope = u + upsilon(s); s[0] += F::ONE + (u + z.value(&claim)) * slope.inv(); }
    let s = z.ch.send_f(64, offer)?;
    z.zero.push(claim + upsilon(&s));
    assert_eq!((z.next_pad, z.zero.len()), (PADS, 21));

    // 7. The ring switch.
    let mut c = z.ch.challenge(SWITCH)?;
    let (alpha, sigma) = (c.f(), c.fs(8));
    let switch = |v: F| sigma.iter().rev().fold(F::ZERO, |a, &s| { let (a, v) = ((0..8).fold(a, |a, _| a.sq()), s * v); a + (0..7).fold(v, |t, _| t.sq() + v) });
    let table = ByteTables::new(&(0..128).map(|i| { let mut v = F::ZERO; v.0[i / 64] = 1 << (i % 64); switch(v) }).collect::<Vec<_>>());
    let switch = |v: F| table.word(0, v.0[0]) + table.word(1, v.0[1]);
    let width = kappa.next_multiple_of(4);
    let mut omega_t = vec![F::ZERO; rows * width];
    for w in 0..128 * rows { omega_t[w / 128 * width + w % 128] = switch(e[w]); }
    let mut theta = (0..64).map(|i| switch(s[i]).mulk(1 << i)).sum::<F>() + (0..2).map(|th| switch(e[rel.late + th]).mulk(d[th])).sum();
    let mut power = F::ONE;
    for claim in &z.zero {
        power *= alpha; theta += power * claim.c;
        for &(k, c) in &claim.pads { for (i, c) in [(0, power * c), (1, power * c * F::Y)] { let (r, col) = st.zone_entry(2 * k + i); omega_t[r * width + col] += c; } }
    }

    // 8. Fold and mask. The pads are now the entries of G on I_p.
    if let Some(p) = z.adapting() { p.products(st); }
    let mut w = z.p.as_ref().map(|p| p.rows[..rows].iter().flat_map(|r| r[..width].iter().map(|&x| F::k(x))).collect::<Vec<_>>());
    let (mut claim, mut fold) = (Affine::default() + theta, vec![]);
    for i in 0..6 {
        omega_t.resize(omega_t.len().next_multiple_of(2 * width), F::ZERO);
        let values = w.as_mut().map(|w| { w.resize(omega_t.len(), F::ZERO);
            let diff = |t: &[F]| (0..width).map(|j| t[j] + t[j + width]).collect::<Vec<_>>();
            w.chunks(2 * width).zip(omega_t.chunks(2 * width)).fold([F::ZERO; 2], |g, (w, o)| [g[0] + dot(&w[..width], o), g[1] + dot(&diff(w), &diff(o))]) });
        let at = st.ip + 2 * i;
        let g = z.ch.send_f(2, z.p.as_ref().zip(values).map(|(p, v)| vec![v[0] + p.g(st, at), v[1] + p.g(st, at + 1)]))?;
        if let Some(p) = z.adapting() { for k in 0..2 { p.set_g(st, at + k, g[k] + values.unwrap()[k]); } }
        fold.push(z.ch.challenge(DEGREE_2)?.f());
        claim = plain_round(claim, (0..2).map(|k| Affine { c: g[k], pads: vec![(at + k, F::ONE)] }).collect(), fold[i]);
        fold_pairs(&mut omega_t, width, fold[i]);
        if let Some(w) = &mut w { fold_pairs(w, width, fold[i]); }
    }
    let mut xi = vec![F::ZERO; kappa];
    for (p, c) in claim.pads { xi[p] += c; }
    let g = z.p.as_ref().map(|p| (0..kappa).map(|i| p.g(st, i)).collect::<Vec<_>>());
    let ends = z.ch.send_f(2, w.as_ref().zip(g.as_ref()).zip(z.p.as_ref()).map(|((w, g), p)| vec![dot(w, &xi) + F::k(p.faults.e0 as u64), dot(g, &omega_t)]))?;
    let lambda = z.ch.challenge(DEGREE_2)?.f();
    let e_fold = eq_table(&fold);
    if !reading {
        let ratio = e_fold[rows - 2] * e_fold[rows - 1].inv();
        z.good &= lambda != F::ZERO && omega_t[kappa - 1] != F::ZERO && rank_f2(&e[rel.words..128 * rows]) == 128 && ratio.0[1] != 0;
        if !z.good { return Err(Reject::NotGood); }
    }
    let (weight, target) = ((0..kappa).map(|i| lambda * omega_t[i] + xi[i]).collect::<Vec<_>>(), ends[0] + lambda * claim.c + lambda.sq() * ends[1]);
    let mut offer = w.zip(g).map(|(w, g)| (0..kappa).map(|i| w[i] + lambda * g[i]).collect::<Vec<_>>());
    let passing = |mut f: Vec<F>| { let error = dot(&f, &weight) + target; f[kappa - 1] += error * weight[kappa - 1].inv(); f };
    if let Source::Simulator(c) = &mut z.ch.source { offer = Some(passing(c.words(2 * kappa).chunks(2).map(|w| F([w[0], w[1]])).collect())); }
    if z.p.as_ref().is_some_and(|p| p.faults.fold) { offer = offer.map(passing); }
    let f = z.ch.send_f(kappa, offer)?;
    if reading && dot(&f, &weight) != target { return Err(Reject::InnerProduct); }

    // 9. Open.
    let points: Vec<u64> = z.ch.challenge(st.shape.grind)?.strings(dom.t, dom.d).iter().enumerate().map(|(i, x)| (i as u64 + 1) << dom.d | x).collect();
    let low = z.p.as_ref().filter(|_| !reading).map(|p| low_paths(&p.rows, &widths, dom.shape, &points));
    let (mut roots, mut passes) = (vec![], Ok(()));
    for (i, &x) in points.iter().enumerate() {
        let chi = chi(x);
        let (pinned, folded) = (eval(&g0, &chi), f.iter().zip(&chi).map(|(f, &c)| f.mulk(c)).sum::<F>());
        let of_rows = |u: &[u64]| u[..rows].iter().zip(&e_fold).map(|(&u, e)| e.mulk(u)).sum::<F>();
        let mut offer = z.p.as_ref().map(|p| p.rows.iter().zip(&widths).map(|(r, &n)| eval(&r[..n], &chi)).collect());
        if let Source::Simulator(c) = &mut z.ch.source {
            let mut u = c.words(rows);
            u.extend(((folded + of_rows(&u)) * lambda.inv()).0);
            u.push(pinned ^ pin.at(omega(x), &u));
            let (calls, mut n) = ((rows - 1).div_ceil(8), 0);
            leaf(dom.shape, x, &u, |t, k, m| { n += 1; let o = if n == calls { trees.as_ref().unwrap().bottom(x) } else { c.words(4).try_into().unwrap() }; view.programmed.push(((t, *k, *m), o)); o });
            offer = Some(u);
        }
        let u = z.ch.opened(rows + 3, offer)?;
        let path = z.ch.opened(4 * dom.d, trees.as_ref().map(|t| [low.as_ref().map_or(&[][..], |l| &l[i]), &t.path(x)].concat()))?;
        if reading {
            roots.push(climb(oracle, dom.shape, x, leaf(dom.shape, x, &u, |t, k, m| oracle.h(t, k, m)), &path));
            if pinned != u[rows + 2] ^ pin.at(omega(x), &u[..rows + 2]) { passes = passes.and(Err(Reject::Pin)); }
            if folded != of_rows(&u) + lambda * F([u[rows], u[rows + 1]]) { passes = passes.and(Err(Reject::Fold)); }
        }
        view.symbols.push(u);
    }
    z.ch.finish()?;
    if reading && chain_roots(oracle, dom.shape, &roots)[..] != root { return Err(Reject::Root); }
    passes?;
    view.phi = dot(&f, &omega_t) + lambda * ends[1];
    (view.x, view.s, view.fold, view.omega, view.lambda, view.f, view.seed, view.pin, view.points) = (x, s, fold, omega_t, lambda, f, pin.0, g0, points);
    view.nonces = z.ch.nonces;
    Ok(view)
}
