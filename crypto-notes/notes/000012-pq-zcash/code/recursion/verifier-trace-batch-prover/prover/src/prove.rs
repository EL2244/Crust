//! The prover of Section B.
use crate::{bases::*, block, buf::Buf, circuit::*, commit::*, embed::*, f8::*, gates::*, open::*, sumcheck::*, transcript::*, weights::*, wiring::*, *};
use std::time::Instant;
/// The proof so far, and the transcript.
pub struct Out { pub words: Vec<u64>, pub tr: Transcript }
impl Out { pub fn round(&mut self, m: &[F]) -> F { self.words.extend(m.iter().flat_map(|x| x.0)); self.tr.round(m) } }
/// Working memory for one circuit. `times` has the seconds that the parts of the last proof took.
pub struct Prover { level0: Level0, wiring: Wiring, embed: Embed, omega: Omega, f0: Buf<F8>, open: Open, pub times: Vec<(&'static str, f64)>, /** test hook: see `Level0::commit` */ pub flip: Option<(usize, usize, bool)>,
    /** test hook: send the values in steps 3 and 7 that make the verifier's checks pass */ pub cheat: bool,
    /** test hooks: send the circuit's own value of c in step 2; do not grind */ pub true_c: bool, pub lazy: bool }
impl Prover {
    /// seconds spent grinding in the last proof
    pub fn grinding(&self) -> f64 { self.open.grinding }
    pub fn new(c: &Circuit) -> Prover { let sh = &c.shape;
        Prover { level0: Level0::new(sh), wiring: Wiring::new(c), embed: Embed::new(), omega: Omega::new(), f0: Buf::new(ROW * sh.blocks() / 1024), open: Open::new(sh), times: vec![], flip: None, cheat: false, true_c: false, lazy: false } }
    /// None if a challenge is degenerate or a nonce is missing (Lemma 11).
    pub fn prove(&mut self, digest: &Dg, c: &Circuit, t: &mut Table) -> Option<Vec<u64>> { let sh = &c.shape; let (tau, tw) = (sh.tau(), Tweaks { tier: t.x[6], shape: sh.id });
        let mut clock = Instant::now(); self.times.clear(); let times = &mut self.times; let mut lap = |n| { times.push((n, clock.elapsed().as_secs_f64())); clock = Instant::now(); };
        let o = &mut Out { words: Vec::with_capacity(sh.cost().1), tr: Transcript::new(tw, *digest) };
        let trees = Trees::new(tw, 0, sh.lv[0].d, self.level0.commit(sh, tw, &mut t.w, self.flip));
        o.words.extend(trees.root); o.tr.absorb(&[&trees.root[..], &t.x].concat()); let r = squares(o.tr.chal(), sh.nw); if r[0].is_zero() || r[0] == F::ONE { return None; } lap("trace and commitment");
        let (xi, a1) = self.wiring.rows(c, t, &r, o, self.true_c); lap("step 1"); let at = o.words.len(); let (s, mut w) = self.wiring.words(c, &t.w, &r, &xi, a1, o);
        if self.cheat { let m = crate::verify::Reader(&o.words[at - 9..]).elems(3 + 2 * s.len()); let t0 = m[2] + a1 * m[0] + a1.sq() * m[1] + a1.frob(2) * mle(&t.x.map(F::k), &xi[..3]);
            w = order3(sh.nu(), c.kb).iter().zip(m[3..].chunks(2)).fold(t0, |t, (b, p)| plain(t, p, s[*b])) * xi_at(c, &r, &xi, a1, &s).inv(); }
        o.round(&[w]); let wt = Weights::new(sh, o.tr.keys(), &s); let wired = by_place(&t.w, &s); lap("step 3");
        let sums = self.embed.sums(sh, &self.level0.sliced, &wt); lap("sums");
        let hj = self.embed.conjugates(sums, wired, &wt); let mut y: Vec<F> = hj[..7].iter().map(|h| h[..256].iter().fold(F::ZERO, |s, x| s + *x)).collect(); let g0 = o.round(&y); y.push(y.iter().fold(wt.eta[0] * w, |s, y| (s + *y).sq()));
        let mut h: Vec<F> = (0..1024).map(|i| hj.iter().rev().fold(F::ZERO, |s, h| s * g0 + h[i])).collect(); ifft(&mut h, 0); h[766..].fill(F::ZERO); h[255] = dot(&y, &powers(g0, 8));
        let z = o.round(&[&h[..255], &h[256..766]].concat()); let sz = subspace(z, 10); if sz[8].is_zero() { return None; }
        for s in &sz { h = h.chunks(2).map(|p| p[0] + *s * p[1]).collect(); } let lz = lagrange(z); let [gz, gp] = wt.at_z(g0, &lz); lap("polynomial H");
        fold_trace(&self.level0.sliced, &lz, &mut self.f0); lap("f0");
        let mut v = wired_sums(&wt, &self.f0); let mut u: Vec<F> = (0..8).flat_map(|j| eq_table(&wt.s_at(j, 16, 16 + tau), gp[j])).collect();
        let t2 = dot(&u, &v); let mut cl = h[0] + t2; let (mut et, mut n) = (vec![], self.f0.len()); self.omega.start(&wt, &gz);
        for k in 0..tau { if k == sh.kap { message(&self.f0[..n], &mut self.open.f); } let p = tile_round(&self.omega, &wt, &self.f0[..n], k).msg(cl);
            let x = o.round(&[&[t2][..(k == 0) as usize], &msg_scalar(&u, &v), &p].concat()); cl = cubic(cl, &p, x); et.push(x);
            u = fold_scalar(&u, x); v = fold_scalar(&v, x); fold_tiles(&mut self.f0[..n], x); n /= 2; self.omega.bind(&wt, 7 + k, x); if k == 0 { lap("first tile round"); } }
        if sh.ups == 0 { message(&self.f0[..n], &mut self.open.f); }
        let mut tb = gate_tables(&self.omega, &wt, &self.f0[..n]); let mut g = vec![];
        for _ in 0..13 { let h = tb[0].len() / 2; let mut cu = Cubic::new(); for i in 0..h { let [a, b, c, w] = [0, 1, 2, 3].map(|k| [&tb[k][i], &tb[k][i + h]]); cu.acc(a, b, c, w); }
            let p = cu.msg(cl); let x = o.round(&p); cl = cubic(cl, &p, x); g.push(x); let x = F8::splat(x); for t in &mut tb { for i in 0..h { t[i] = t[i].fold(&t[i + h], &x); } t.truncate(h); } }
        let mut tb = tb.map(|t| unpack(&t)); for _ in 0..3 { let p = cubic_scalar(&tb); let x = o.round(&p); cl = cubic(cl, &p, x); g.push(x); tb = tb.map(|t| fold_scalar(&t, x)); }
        if self.cheat { tb[2][0] = cl * tb[3][0].inv() + tb[0][0] * tb[1][0]; } let g = scatter(&order6(), &g); let a2 = o.round(&[tb[0][0], tb[1][0], tb[2][0]]);
        omega1(sh, &wt, &block::backward(&eq_table(&g[..14], F::ONE), a2).0, a2, &u, &et[sh.kap..], &g[14..], &mut self.open.w); lap("other gate rounds");
        self.open.run(sh, o, &self.level0, trees, self.lazy)?; lap("opening"); Some(std::mem::take(&mut o.words)) }
}
pub fn prove(d: &Description, c: &Circuit, t: &mut Table) -> Option<Vec<u64>> { Prover::new(c).prove(&d.digest, c, t) }
