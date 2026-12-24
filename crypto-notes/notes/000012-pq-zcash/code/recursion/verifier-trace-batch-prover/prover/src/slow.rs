//! A second verifier, written from Section B with full tables in place of the shortcuts of Lemma 12. It shares with the first the field, the hash,
//! the constants in `bases`, the parser, the forward run of the block's maps, and the conventions that Section B leaves open (byte layouts, order of rounds).
use crate::{bases::*, block, circuit::*, shape::*, verify::check as need, weights::{order1, order3, order6, scatter}, *};
use base::hash::h;
struct Run<'a> { p: &'a [u64], at: usize, top: u64, st: Dg, last: (Dg, [u64; 8]), step: u64, calls: usize }
impl<'a> Run<'a> {
    fn take(&mut self, n: usize) -> &'a [u64] { self.at += n; &self.p[self.at - n..self.at] }
    fn hash(&mut self, kind: u64, level: usize, step: usize, index: u64, k: &Dg, m: &[u64]) -> Dg { self.calls += 1; let mut b = [0; 8]; b[..m.len()].copy_from_slice(m); h(self.top | kind << 56 | (level as u64) << 52 | (step as u64) << 32 | index, k, &b) }
    fn absorb(&mut self, w: &[u64]) { for c in w.chunks(8) { self.step += 1; let mut b = [0; 8]; b[..c.len()].copy_from_slice(c); self.last = (self.st, b); self.st = self.squeeze(0); } }
    fn squeeze(&mut self, s: u64) -> Dg { let (k, m) = self.last; self.hash(3, 0, 0, self.step << 8 | s, &k, &m) }
    /// a message of n elements and its challenge
    fn msg(&mut self, n: usize) -> (Vec<F>, F) { let w = self.take(3 * n); self.absorb(w); (elems(w), elems(&self.st[..3])[0]) }
}
fn elems(w: &[u64]) -> Vec<F> { w.chunks(3).map(|c| F([c[0], c[1], c[2]])).collect() }
fn plain(t: F, p: &[F], r: F) -> F { p[0] + r * (t + p[1]) + r.sq() * p[1] }
fn fold(t: &[F], r: F) -> Vec<F> { t.chunks(2).map(|p| (F::ONE + r) * p[0] + r * p[1]).collect() }
fn ext(t: &[F], r: &[F]) -> F { assert_eq!(t.len(), 1 << r.len()); dot(t, &eq_table(r, F::ONE)) }
fn ten(z: F, m: usize) -> Vec<F> { let (mut t, mut s) = (vec![F::ONE], z); for _ in 0..m { let u: Vec<F> = t.iter().map(|x| *x * s).collect(); t.extend(u); s = s.sq() + s; } t }

/// Returns the number of hash calls.
pub fn verify(d: &Description, x: &[u64; 8], proof: &[u64]) -> Result<usize, &'static str> {
    let c = d.find(x[5]).ok_or("circuit number")?; let sh = &c.shape; need(x[6] >= 1 && x[6] <= 62, "tier")?; need(proof.len() == sh.cost().1, "length")?; need(x[0] == 1, "x0")?;
    let (nu, tau, nw, kap, ups, bs) = (sh.nu(), sh.tau(), sh.nw, sh.kap, sh.ups, bases());
    let run = &mut Run { p: proof, at: 0, top: x[6] << 58 | sh.id << 44, st: d.digest, last: Default::default(), step: 0, calls: 0 };
    // step 0
    let mut root = run.take(4); run.absorb(&[root, x].concat()); let rho = elems(&run.st[..3])[0]; need(rho != F::ZERO && rho != F::ONE, "rho")?; let r: Vec<F> = (0..nw).map(|b| rho.frob(b)).collect();
    // steps 1 and 2
    let (mut t, mut xi) = (F::ZERO, vec![]); for b in order1(nw) { let (p, z) = run.msg(2); t += (r[b] + z) * p[0] + (r[b] + z.sq()) * p[1]; xi.push(z); } let xi = scatter(&order1(nw), &xi);
    let (v, a1) = run.msg(3); need(t == v[0] * v[1] + v[2], "step 2")?; let (e3, a14) = (eq_table(&xi[..3], F::ONE), a1.frob(2));
    t = v[2] + a1 * v[0] + a1.sq() * v[1] + a14 * dot(&e3, &x.map(F::k));
    let (er, dv) = (eq_table(&xi, F::ONE), eq_table(&r[..3], F::ONE).iter().map(|e| e.inv()).collect::<Vec<_>>()); let mut big = vec![F::ZERO; 64 << nu];
    c.expand(|tb, n, w, co| big[w] += co * er[n] * [a1, a1.sq(), F::ONE, a1 * a1.sq()][tb] * if c.is_dot(n >> 3) && (tb == 0 || tb == 2) { dv[n & 7] } else { F::ONE });
    for j in 0..8 { big[c.public[j] as usize] += a14 * e3[j]; }
    // step 3
    let mut s = vec![]; for _ in 0..nu + 6 { let (p, z) = run.msg(2); t = plain(t, &p, z); s.push(z); } let s = scatter(&order3(nu, c.kb), &s);
    let (w, eta) = run.msg(1); need(t == w[0] * ext(&big, &s), "step 3")?; drop(big);
    let theta = elems(&run.squeeze(1)[..3])[0]; let keys = [run.squeeze(2), run.squeeze(3)].concat(); let th: Vec<F> = (0..13).map(|b| theta.frob(b)).collect();
    let mu = eq_table(&th[..3], F::ONE); let k: Vec<Vec<F>> = keys.iter().map(|&k| eq_table(&(0..tau + 7).map(|b| F::k(ksq(k, b))).collect::<Vec<_>>(), F::ONE)).collect();
    let pi = [eq_table(&th[3..], F::ONE), eq_table(&s[6..16], eta)];
    // steps 4 and 5
    let (mut y, g0) = run.msg(7); y.push((0..7).fold((eta * w[0]).frob(7), |a, j| a + y[j].frob(7 - j)));
    let (mut hc, z) = run.msg(765); hc.insert(255, dot(&y, &powers(g0, 8))); need(z.frob(8) != z, "z")?; t = dot(&hc, &ten(z, 10));
    let lz: Vec<F> = (0..256).map(|d| (z.frob(8) + z) * (z + F::k(omega(d))).inv()).collect();
    let gz = pi.map(|p| (0..8).map(|j| powers(g0, 8)[j] * (0..1024).fold(F::ZERO, |a, i| a + lz[i / 4] * p[i].frob(j).mulk(bs.lambda[i % 4]))).collect::<Vec<F>>());
    let conj = |g: &[F], mut w: F| { let mut a = F::ZERO; if w != F::ZERO { for j in 0..8 { a += g[j] * w; w = w.sq(); } } a };
    // Omega over (tile, gate, e_in) and Omega' over (tile, bit, e_in), with the tile lowest
    let mut om: Vec<F> = (0..1usize << (tau + 16)).map(|n| { let (tile, p, i, g, e) = (n & ((1 << tau) - 1), n >> tau & 127, n >> (tau + 7) & 7, n >> (tau + 10) & 15, n >> (tau + 14));
        if !(i < 6 && g < 15 || i < 2) { return F::ZERO; } let pos = p / 64 + 2 * e + 8 * g + 128 * tile;
        conj(&gz[0], (mu[i] * k[i][pos] + mu[6] * k[6][pos] + (mu[7] * k[7][pos]).mulk(1 << (5 - i))).mulk(1 << (p % 64))) }).collect();
    let (ew, ee) = (eq_table(&s[..6], F::ONE), eq_table(&s[16..], F::ONE));
    let mut op: Vec<F> = (0..1usize << (tau + 16)).map(|n| { let (tile, p, sl, e) = (n & ((1 << tau) - 1), n >> tau & 127, n >> (tau + 7) & 127, n >> (tau + 14));
        if sl < WIRED || sl >= SLOTS { F::ZERO } else { conj(&gz[1], (ee[tile + (e << tau)] * ew[2 * (sl - WIRED) + p / 64]).mulk(1 << (p % 64))) } }).collect();
    // steps 6 and 7
    let cubic = |t: F, p: &[F], r: F| p[0] + r * (t + p[1] + p[2]) + r.sq() * p[1] + r * r.sq() * p[2]; let (mut t2, mut et, mut g) = (F::ZERO, vec![], vec![]);
    for i in 0..tau { let (mut p, z) = run.msg(if i == 0 { 6 } else { 5 }); if i == 0 { t2 = p.remove(0); t += t2; } t2 = plain(t2, &p[..2], z); t = cubic(t, &p[2..], z); om = fold(&om, z); op = fold(&op, z); et.push(z); }
    for _ in 0..16 { let (p, z) = run.msg(3); t = cubic(t, &p, z); g.push(z); } let g = scatter(&order6(), &g);
    let (v, a2) = run.msg(3); need(t == ext(&om, &g) * (v[0] * v[1] + v[2]), "step 7")?;
    let eg = eq_table(&g[..14], F::ONE); let mix = |m: [Vec<F>; 3]| dot(&eg, &m[2]) + a2 * dot(&eg, &m[0]) + a2.sq() * dot(&eg, &m[1]); let a23 = a2 * a2.sq();
    t = v[2] + a2 * v[0] + a2.sq() * v[1] + mix(block::forward(&vec![F::ZERO; block::BITS], F::ONE)) + a23 * t2;
    // Omega_1, less its term in M, which is added at the end by running the block's maps on the final point
    let eh = eq_table(&et[kap..], a23); let mut wt: Vec<F> = (0..1usize << sh.m(0)).map(|n| eh[n >> 9 & ((1 << ups) - 1)] * op[(n & 127) + 128 * (n >> (9 + ups)) + ((n >> 7 & 3) << 14)]).collect();
    let el = eq_table(&et[..kap], F::ONE); let mut comb: Vec<F> = (0..sh.rows()).map(|i| (lz[i / 4 % 256] * el[i / 1024]).mulk(bs.v[i % 4])).collect();
    // steps 8 and 9
    let (mut r, mut fin) = (vec![], vec![]);
    for (l, lv) in sh.lv.iter().enumerate() { let (last, m, mut next, mut zeta) = (l + 1 == sh.lv.len(), sh.m(l), root, F::ZERO);
        if !last { next = run.take(4); run.absorb(next); zeta = elems(&run.st[..3])[0]; }
        let w = run.take(if last { 3 * sh.len(l) } else { 3 } + 1); run.absorb(w); need(run.st[0].trailing_zeros() >= lv.g, "grinding")?; let gam = elems(&run.st[1..])[0];
        if last { fin = elems(&w[..w.len() - 1]); fin.resize(1 << m, F::ZERO); } else { t += gam * elems(&w[..3])[0]; for (a, b) in wt.iter_mut().zip(ten(zeta, m)) { *a += gam * b; } }
        let per = 64 / lv.d; let bits: Vec<u64> = (0..lv.t.div_ceil(4 * per)).flat_map(|s| run.squeeze(1 + s as u64)).collect(); let (mut co, mut roots) = (gam, vec![]);
        for j in 0..lv.t { let mut i = (bits[j / per] >> (j % per * lv.d)) as usize % (1 << lv.d); let x = (j << lv.d) + i;
            let leaf = run.take(sh.leaf(l)); let mut cur = [0; 4]; for (s, b) in leaf.chunks(8).enumerate() { cur = run.hash(0, l, s, x as u64, &cur, b); }
            for ht in 1..=height(lv.d) { let mut cells = run.take(8).to_vec(); cells.splice(4 * (i % 3)..4 * (i % 3), cur); i /= 3; cur = run.hash(1, l, ht, ((j << lv.d) + i) as u64, cells[..4].try_into().unwrap(), &cells[4..]); }
            roots.extend(cur);
            if l == 0 { let cs: Vec<F> = (0..16).map(|_| { co = co * gam; co }).collect();
                for (row, k) in comb.iter().enumerate() { let sym = leaf[row / 4] >> (16 * (row % 4)); let mut a = F::ZERO; for b in 0..16 { if sym >> b & 1 == 1 { a += cs[b]; } } t += a * *k; }
                // the sum over b of cs[b] [u]_b is linear in u over F2, so it is tabulated on the bits of u
                let on: Vec<F> = (0..64).map(|i| (0..16).fold(F::ZERO, |a, b| if trace(kmul(project(1 << i), bs.delta[b]), 16) == 1 { a + cs[b] } else { a })).collect(); let map = base::field::LinMap::new(&on);
                for (p, chi) in ten(F::k(omega(x as u64)), m - 4).iter().enumerate() { for b in 0..16 { wt[b + 16 * p] += map.word(0, kmul(bs.beta[b], chi.0[0])); } } }
            else { co = co * gam; t += co * (0..1 << lv.k).fold(F::ZERO, |a, i| { let o = 24 * (i / 8) + i % 8; a + comb[i] * F([leaf[o], leaf[o + 8], leaf[o + 16]]) });
                for (a, b) in wt.iter_mut().zip(ten(F::k(omega(x as u64)), m)) { *a += co * b; } } }
        let mut cur = [0; 4]; for (j, b) in roots.chunks(8).enumerate() { cur = run.hash(2, l, j, 0, &cur, b); } need(cur == root, "root")?; root = next;
        let k = if last { m } else { sh.lv[l + 1].k }; for _ in 0..k { let (p, z) = run.msg(2); need(z != F::ZERO, "zero challenge")?; t = plain(t, &p, z); wt = fold(&wt, z); if last { fin = fold(&fin, z); } r.push(z); }
        comb = eq_table(&r[r.len() - k..], F::ONE); }
    let ey = eq_table(&[&r[..7], &r[9 + ups..]].concat(), F::ONE);
    let mterm = eq_pt(&et[kap..], &r[9..9 + ups]) * eq_pt(&g[14..], &r[7..9]) * mix(block::forward(&ey[..block::BITS], F::ZERO));
    need(fin[0] * (wt[0] + mterm) == t, "step 9")?; Ok(run.calls) }
/// A map from K onto H that is linear over H and fixes H: u times an element of relative trace 1, summed over the four conjugates.
fn project(u: u64) -> u64 { let tr = |a: u64| a ^ ksq(a, 16) ^ ksq(a, 32) ^ ksq(a, 48); static C: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    tr(kmul(u, *C.get_or_init(|| { let a = (0..64).map(|i| 1u64 << i).find(|&a| tr(a) != 0).unwrap(); kmul(a, kinv(tr(a))) }))) }
