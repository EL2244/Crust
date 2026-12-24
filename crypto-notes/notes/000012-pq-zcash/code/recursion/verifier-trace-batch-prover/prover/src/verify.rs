//! The verifier V of Section B, with the shortcuts of Lemma 12.
use crate::{bases::*, bitmap, block, circuit::*, shape::*, transcript::*, weights::*, *};
pub struct Report { pub calls: usize, pub products: usize }
pub struct Reader<'a>(pub &'a [u64]);
impl<'a> Reader<'a> {
    pub fn words(&mut self, n: usize) -> &'a [u64] { let (a, b) = self.0.split_at(n); self.0 = b; a }
    pub fn elems(&mut self, n: usize) -> Vec<F> { self.words(3 * n).chunks(3).map(|c| F([c[0], c[1], c[2]])).collect() }
}
pub fn plain(t: F, p: &[F], r: F) -> F { p[0] + m(r, t + p[1] + m(r, p[1])) }
pub fn cubic(t: F, p: &[F], r: F) -> F { p[0] + m(r, t + p[1] + p[2] + m(r, p[1] + m(r, p[2]))) }
#[cfg(feature = "tests")] thread_local!(/** the check that both verifiers leave out */ pub static DELETED: std::cell::Cell<&'static str> = const { std::cell::Cell::new("") };
    /** the sum of the two sides of step 9 */ pub static RESIDUE: std::cell::Cell<F> = const { std::cell::Cell::new(F::ZERO) });
pub fn check(ok: bool, why: &'static str) -> Result<(), &'static str> { #[cfg(feature = "tests")] let ok = ok || DELETED.get() == why; if ok { Ok(()) } else { Err(why) } }
/// The initial tests. Returns the circuit that the statement names.
pub fn initial<'a>(d: &'a Description, x: &[u64; 8], proof: &[u64]) -> Result<&'a Circuit, &'static str> { let c = d.find(x[5]).ok_or("circuit number")?;
    check((1..=62).contains(&x[6]), "tier")?; check(proof.len() == c.shape.cost().1, "length")?; check(x[0] == 1, "x0")?; Ok(c) }
/// Weights that join Omega in steps 8 and 9: a sum of tables ten(.) over the variables from `off` on.
pub enum Added { Zeta(F, F), Columns(F, Vec<usize>), Points(F, Vec<usize>) }
impl Added { fn at(&self, r: &[F], off: usize) -> F { let r = &r[off..]; let n: Vec<F> = r.iter().map(|x| F::ONE + *x).collect();
    let horner = |v: Vec<F>, g: F| v.into_iter().rev().fold(F::ZERO, |s, x| m(s, g) + x);
    match self {
        Added::Zeta(g, z) => { PRODUCTS.set(PRODUCTS.get() + r.len()); m(*g, prod(subspace(*z, r.len()).iter().enumerate().map(|(b, s)| n[b] + m(r[b], *s)))) }
        Added::Points(g, x) => prod([*g, *g, horner(x.iter().map(|x| prod((0..r.len()).map(|b| n[b] + r[b].mulk(omega((x >> b) as u64))))).collect(), *g)]),
        Added::Columns(g, x) => { let (b, gp, e) = (bases(), pow_m(*g, 17), eq_tab(&r[..4])); // Lemma 5(d)
            let c: Vec<F> = (0..16).map(|j| { let f = |w: &[F], k: &[u64; 16]| (0..16).fold(F::ZERO, |s, i| s + w[i].mulk(ksq(k[i], j))); m(f(&gp, &b.delta), f(&e, &b.beta)) }).collect();
            // The factor of variable s depends on x >> s only, so neighbouring queries share the products over the high variables.
            let nv = r.len() - 4; let conj: Vec<[u64; 16]> = (0..16).map(|j| std::array::from_fn(|i| ksq(omega(1 << i), j))).collect();
            let (mut seen, mut part) = (vec![usize::MAX; nv], vec![c; nv + 1]);
            m(gp[2], horner(x.iter().map(|x| { for s in (0..nv).rev() { if seen[s] != x >> s { seen[s] = x >> s;
                for j in 0..16 { part[s][j] = m(part[s + 1][j], n[4 + s] + r[4 + s].mulk(span(&conj[j], x >> s))); } } } part[0].iter().fold(F::ZERO, |a, b| a + *b) }).collect(), gp[16])) } } } }

pub fn verify(d: &Description, x: &[u64; 8], proof: &[u64]) -> Result<Report, &'static str> {
    let c = initial(d, x, proof)?; let sh = &c.shape; let (nu, tau, nw) = (sh.nu(), sh.tau(), sh.nw); PRODUCTS.set(0);
    let (rd, tw) = (&mut Reader(proof), Tweaks { tier: x[6], shape: sh.id }); let tr = &mut Transcript::new(tw, d.digest);
    // steps 0 to 3
    let mut root = rd.words(4); tr.absorb(&[root, x].concat()); let r = sq_m(tr.chal(), nw); check(!r[0].is_zero() && r[0] != F::ONE, "rho")?;
    let mut t = F::ZERO;
    let xi: Vec<F> = order1(nw).iter().map(|&b| { let p = rd.elems(2); let z = tr.round(&p); t += m(r[b] + z, p[0]) + m(r[b] + m(z, z), p[1]); z }).collect(); let xi = scatter(&order1(nw), &xi);
    let v = rd.elems(3); check(t == m(v[0], v[1]) + v[2], "step 2")?; let a1 = pow_m(tr.round(&v), 5);
    t = v[2] + m(a1[1], v[0]) + m(a1[2], v[1]) + m(a1[4], fold_m(&x.map(F::k), &xi[..3]));
    let s: Vec<F> = (0..nu + 6).map(|_| { let p = rd.elems(2); let z = tr.round(&p); t = plain(t, &p, z); z }).collect(); let s = scatter(&order3(nu, c.kb), &s);
    let w = rd.elems(1); check(t == m(w[0], xi_at(c, &r, &xi, a1[1], &s)), "step 3")?; tr.round(&w); let wt = Weights::new(sh, tr.keys(), &s);
    // steps 4 and 5
    let mut y = rd.elems(7); let g0 = tr.round(&y); y.push(y.iter().fold(m(wt.eta[0], w[0]), |s, y| m(s + *y, s + *y)));
    let mut h = rd.elems(765); let z = tr.round(&h); h.insert(255, dot_m(&y, &pow_m(g0, 8))); let sz = subspace(z, 10); check(!sz[8].is_zero(), "z")?;
    for s in &sz { h = h.chunks(2).map(|p| if p.len() == 2 { p[0] + m(*s, p[1]) } else { p[0] }).collect(); }
    let lz = lagrange(z); PRODUCTS.set(PRODUCTS.get() + 3 * 256); let [gz, gp] = wt.at_z(g0, &lz);
    // steps 6 and 7
    let (mut t, mut t2) = (h[0], F::ZERO);
    let et: Vec<F> = (0..tau).map(|i| { let mut p = rd.elems(5 + (i == 0) as usize); let z = tr.round(&p); if i == 0 { t2 = p.remove(0); t += t2; } t2 = plain(t2, &p[..2], z); t = cubic(t, &p[2..], z); z }).collect();
    let g: Vec<F> = (0..16).map(|_| { let p = rd.elems(3); let z = tr.round(&p); t = cubic(t, &p, z); z }).collect(); let g = scatter(&order6(), &g);
    let v = rd.elems(3); check(t == m(wt.omega_at(&gz, &et, &g), m(v[0], v[1]) + v[2]), "step 7")?; let a2 = pow_m(tr.round(&v), 4);
    let (mg, m0) = block::backward(&eq_table(&g[..14], F::ONE), a2[1]);
    t = v[2] + m(a2[1], v[0]) + m(a2[2], v[1]) + m0 + m(a2[3], t2);
    let co: Vec<F> = eq_table(&et[..sh.kap], F::ONE).iter().flat_map(|e| lz.iter().flat_map(move |l| bases().v.map(|v| (*l * *e).mulk(v)))).collect();
    // steps 8 and 9; level l is queried after level l + 1 is committed
    let (mut r, mut added, mut fin, mut calls) = (vec![], vec![], vec![], 0); let mut comb = vec![];
    for l in 0..sh.lv.len() { let lv = sh.lv[l]; let mut next = root; let mut zeta = None;
        if l + 1 < sh.lv.len() { next = rd.words(4); tr.absorb(next); let z = tr.chal(); let w = rd.words(4); tr.absorb(w); zeta = Some((z, F([w[0], w[1], w[2]]))); }
        else { let w = rd.words(3 * sh.len(l) + 1); tr.absorb(w); fin = Reader(w).elems(sh.len(l)); }
        let (ground, g, xs) = tr.queries(sh, l); check(ground, "grinding")?;
        let open: Vec<&[u64]> = (0..lv.t).map(|_| rd.words(sh.leaf(l) + 8 * height(lv.d))).collect(); let (rt, n) = root_of(tw, sh, l, &open, &xs); calls += n; check(rt == root, "root")?; root = next;
        let vals: Vec<F> = if l == 0 { bitmap::combine(&co, &open).concat() } else { open.iter().map(|o| dot_m(&comb, &(0..1 << lv.k).map(|i| symbol(o, i)).collect::<Vec<_>>())).collect() };
        t += prod([g, g, vals.iter().rev().fold(F::ZERO, |s, v| m(s, g) + *v)]);
        if let Some((z, y)) = zeta { t += m(g, y); added.push((Added::Zeta(g, z), r.len())); }
        added.push((if l == 0 { Added::Columns(g, xs) } else { Added::Points(g, xs) }, r.len()));
        let k = sh.lv.get(l + 1).map_or(sh.m(l), |u| u.k); for _ in 0..k { let p = rd.elems(2); let z = tr.round(&p); check(!z.is_zero(), "zero challenge")?; t = plain(t, &p, z); r.push(z); }
        if zeta.is_some() { comb = eq_tab(&r[r.len() - k..]); } }
    let u = sh.ups; let (r_in, r_hi, r_y) = (&r[7..9], &r[9..9 + u], [&r[..7], &r[9 + u..]].concat());
    let o1 = m(eq_m(&et[sh.kap..], r_hi), m(eq_m(&g[14..], r_in), mle(&mg, &r_y)) + m(a2[3], wt.prime_at(&gp, &et, r_in, &r_y)));
    let o = added.iter().fold(o1, |s, (a, off)| s + a.at(&r, *off));
    t += m(fold_m(&fin, &r[r.len() - sh.m(sh.lv.len() - 1)..]), o); #[cfg(feature = "tests")] RESIDUE.set(t); check(t.is_zero(), "step 9")?;
    Ok(Report { calls: calls + tr.calls, products: PRODUCTS.get() }) }
/// Row i of a symbol of a level above 0: runs of eight rows, limb by limb.
pub fn symbol(w: &[u64], i: usize) -> F { let o = 24 * (i / 8) + i % 8; F([w[o], w[o + 8], w[o + 16]]) }
