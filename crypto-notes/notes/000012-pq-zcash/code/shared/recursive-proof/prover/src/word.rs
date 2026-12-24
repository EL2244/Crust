//! The tails HL and HH, which commit to one word per symbol. Step H hands the folded row down as one row of words,
//! and step L tests a last level with one response. The steps carry the names that their specification gives them.
use crate::codec::{values_at, Tie};
use crate::cx::*;
use crate::field::{self, basis_at, batch_inv, cantor, dot, eq_table, kinv, kmul, lg, omega, words_of, F, F8, W8};
use crate::pcs::*;
use crate::prove::{fold1, need, send_columns, sum_msg, Ch, Stop};
use crate::shape::Shape;
use crate::simd::V;
use crate::verify::*;

/// Values sent in H1, and coefficients of the random multipliers in H2.
const VALUES: usize = 5;
const TERMS: usize = 4;

/// Whether a test has planted this fault in the prover.
#[cfg(test)]
fn fault(name: &str) -> bool {
    tests::FAULT.get() == name
}
#[cfg(not(test))]
fn fault(_: &str) -> bool {
    false
}

/// An element whose word 2 has trace 1, from three uniform words.
fn outside(w: &[u64]) -> F {
    F([w[0], w[1], kmul(w[2], w[2]) ^ w[2] ^ cantor()[63]])
}
/// The coordinates of v in the basis 1, z, z^2.
fn in_basis(b: &[[u64; 3]; 3], v: F) -> [u64; 3] {
    b.map(|r| kmul(r[0], v.0[0]) ^ kmul(r[1], v.0[1]) ^ kmul(r[2], v.0[2]))
}
/// The minimal polynomial Y^3 + m_2 Y^2 + m_1 Y + m_0 at a word.
fn minimal(m: &[u64; 3], y: u64) -> u64 {
    m[0] ^ kmul(y, m[1] ^ kmul(y, m[2] ^ y))
}
/// Word 0 of a product. The basis 1, y^2, y is dual to 1, y, y^2 under it.
fn tau(a: F, b: F) -> u64 {
    kmul(a.0[0], b.0[0]) ^ kmul(a.0[2], b.0[1]) ^ kmul(a.0[1], b.0[2])
}

/// The multipliers of H2. At a point of K they are one element Psi = D(Y) + m(Y) Z(x), with psi . V = tau(Psi V).
struct Multipliers {
    lm: usize,
    zeta: F,
    d: [F; 3],
    m: [u64; 3],
    z: [F; TERMS],
}
impl Multipliers {
    fn new(w: &[u64], lm: usize) -> Multipliers {
        let zeta = outside(w);
        let b = coordinates(zeta);
        let d = std::array::from_fn(|i| F([b[i][0], b[i][2], b[i][1]]));
        Multipliers { lm, zeta, d, m: in_basis(&b, zeta * zeta * zeta), z: std::array::from_fn(|l| F::at(&w[3 + 3 * l..])) }
    }
    /// The coefficients of 1, X_1, X_2, X_3 in Psi, on the points that share Y with x.
    fn near(&self, x: u64) -> [F; TERMS] {
        let y = omega(x >> self.lm);
        let mut z = self.z.map(|z| z.mulk(minimal(&self.m, y)));
        z[0] += self.d[0] + (self.d[1] + self.d[2].mulk(y)).mulk(y);
        z
    }
    fn at(z: &[F; TERMS], x: u64) -> F {
        let s = omega(x);
        z[0] + z[1].mulk(s) + (z[2] + z[3].mulk(s)).mulk(omega(x >> 1))
    }
}

/// The quotient R of L2.
struct Quotient {
    xi: Vec<F>,
    /// powers of each alpha
    alpha: Vec<Vec<F8>>,
    v: Vec<F>,
    gamma: Vec<F>,
}
fn alpha_powers(names: &[F], w: usize) -> Vec<Vec<F8>> {
    names.iter().skip(1).step_by(2).map(|a| F8::pack(&field::powers(*a, w - 1))).collect()
}
/// sum_i a_i u_i
fn pair(a: &[F8], u: &[V]) -> F {
    let mut s = W8::zero();
    a.iter().zip(u).for_each(|(a, u)| s.fmak_sum(*a, *u));
    s.sum()
}
impl Quotient {
    /// gamma_j / (x + xi_j) at each point, or None if a point is some xi_j
    fn weights(&self, xs: impl Iterator<Item = u64>) -> Option<Vec<F>> {
        let den: Vec<F> = xs.flat_map(|x| self.xi.iter().map(move |e| *e + F::k(omega(x)))).collect();
        (!den.contains(&F::ZERO)).then(|| batch_inv(&den).iter().zip(self.gamma.iter().cycle()).map(|(a, b)| *a * *b).collect())
    }
    fn at(&self, q: &[F], column: &[u64]) -> F {
        let u = message(column, column.len());
        dot(q, &self.alpha.iter().zip(&self.v).map(|(a, v)| pair(a, &u) + *v).collect::<Vec<_>>())
    }
}

/// Products of two tables that share their sum rounds. One whose bits are used up is a constant, and adds nothing to a message.
struct Lane {
    a: Vec<F>,
    f: Vec<F>,
    bits: usize,
}
impl Lane {
    /// For tests: changes f, and leaves its product with a as it is.
    fn bend(&mut self, name: &str) {
        if fault(name) {
            (self.f[0], self.f[1]) = (self.f[0] + self.a[1], self.f[1] + self.a[0]);
        }
    }
}
struct Sums(Vec<Lane>);
impl Sums {
    /// One round, with further elements sent before its message. The challenges 0 and 1 are not answered.
    fn round(&mut self, ch: &mut Ch, first: &[F]) -> Result<F, Stop> {
        self.0.retain(|l| l.bits > 0);
        let h = self.0.iter().map(|l| sum_msg(&l.a, &l.f)).fold([F::ZERO; 2], |s, h| [s[0] + h[0], s[1] + h[1]]);
        let r = ch.send(&[first, &h].concat());
        for l in &mut self.0 {
            (l.a, l.f, l.bits) = (fold1(&l.a, r), fold1(&l.f, r), l.bits - 1);
        }
        need(!r.is_zero() && r != F::ONE).map(|_| r)
    }
    fn rounds(&mut self, ch: &mut Ch, n: usize) -> Result<Vec<F>, Stop> {
        (0..n).map(|_| self.round(ch, &[])).collect()
    }
    fn last(&mut self) -> &mut Lane {
        self.0.last_mut().unwrap()
    }
}
/// A linear form in a row: for each index bit, the factors for 0 and for 1.
type Form = Vec<[F; 2]>;
fn at_point(z: F, bits: usize) -> Form {
    (0..bits).scan(z, |s, _| Some([F::ONE, std::mem::replace(s, s.sq() + *s)])).collect()
}
fn expand(form: &[[F; 2]], scale: F) -> Vec<F> {
    form.iter().fold(vec![scale], |t, e| e.iter().flat_map(|e| t.iter().map(move |x| *x * *e)).collect())
}

/// H1 and H2 on the last lane, whose row has k entries. Returns G, with n words, and the forms for the five values
/// and for the fold.
fn hand_down(ch: &mut Ch, sums: &mut Sums, k: usize, lm: usize, n: usize) -> Result<(Vec<u64>, Vec<Form>, Form), Stop> {
    let faults = if n.is_multiple_of(2) { ["pi", "h", "G"] } else { ["second pi", "second h", "clear G"] };
    let chi: Vec<F> = ch.tr.squeeze(3 + 3 * VALUES)[3..3 + 3 * VALUES].chunks(3).map(outside).collect();
    sums.last().f.truncate(k);
    let (row, m) = (sums.last().f.clone(), lg(k + (3 << lm) + 3));
    let (f8, low) = (F8::pack(&row), lg(k).min(7));
    let mut pi = vec![];
    for x in &chi {
        let (lo, hi) = (F8::pack(&basis_at(*x, low)), basis_at(field::sigma(*x, low), lg(k) - low));
        let part = |a: usize, c: &[F8]| pair(&lo, &c.iter().map(|e| e.0[a]).collect::<Vec<_>>());
        pi.extend((0..3).map(|a| f8.chunks(lo.len()).zip(&hi).fold(F::ZERO, |s, (c, h)| s + *h * part(a, c))));
    }
    pi[7].0[0] ^= fault(faults[0]) as u64;
    let mut theta = vec![sums.round(ch, &pi)?];
    theta.extend(sums.rounds(ch, lm - 1)?);
    sums.last().bend(faults[1]);
    ch.send(&sums.last().f);
    let psi = Multipliers::new(&ch.tr.squeeze(3 + 3 * TERMS), lm);
    let mut g = Vec::with_capacity(n.max(1 << m));
    for (b, c) in evals(&message(words_of(&row), 3), 1, m).chunks(1 << lm).enumerate() {
        let (x0, z) = ((b << lm) as u64, psi.near((b << lm) as u64));
        g.extend(c.iter().enumerate().map(|(i, v)| tau(Multipliers::at(&z, x0 + i as u64), F::at(&v.words()))));
    }
    intt(&mut g, 0);
    g.resize(n, 0);
    g[k / 2] ^= fault(faults[2]) as u64;
    let fold = theta.iter().map(|t| [F::ONE + *t, *t]).chain(at_point(psi.zeta, lg(n) - lm)).collect();
    ch.lap("hand down");
    Ok((g, chi.iter().map(|x| at_point(*x, lg(n))).collect(), fold))
}

/// The tail, from the claim <a, f> on the folded row of level 0.
pub fn prove(
    ch: &mut Ch,
    sh: &Shape,
    f: Vec<F>,
    a: Vec<F>,
    cm: Commit,
    open0: &mut dyn FnMut(&[u64]) -> Vec<Vec<u64>>,
) -> Result<(), Stop> {
    let (row, lv, k1, m1) = (sh.row.unwrap(), sh.lv[1], sh.nfin, sh.m(1));
    let (ka, w) = (lv.k, sh.width(1));
    let mut sums = Sums(vec![Lane { a, f, bits: sh.m(0) }]);
    let (g, mut forms, fold) = hand_down(ch, &mut sums, row.k0, row.lm, k1 << ka)?;
    // H3: commit to G and name it
    let rows = message(&g, w);
    let mut held = rows.clone();
    held[0] = held[0].xor(V::splat64(fault("table") as u64));
    let cm1 = commit_level(&held, &Leaves::plain(sh, 1, &ch.tr.trees), m1, &lv);
    ch.words(&cm1.root);
    let ws = w / 8;
    // the values of the rows under weights on the positions
    let across = |wb: &[F]| {
        let mut s = vec![W8::zero(); ws];
        rows.chunks(ws).zip(wb).for_each(|(r, e)| s.iter_mut().zip(r).for_each(|(s, r)| s.fmak(F8::all(e), *r)));
        s.iter().flat_map(|s| s.red().un()).collect::<Vec<F>>()
    };
    let (mut names, mut alpha, mut named) = (vec![], vec![], vec![]);
    let mut sent: Vec<F> = if let Some(p) = sh.pin {
        // L1
        names = field::elems(&ch.tr.squeeze(6 * p.rho)[..6 * p.rho]);
        alpha = alpha_powers(&names, w);
        named = alpha.iter().map(|a| rows.chunks(ws).map(|r| pair(a, r)).collect::<Vec<F>>()).collect();
        named.iter().zip(names.iter().step_by(2)).map(|(f, xi)| dot(f, &basis_at(*xi, m1))).collect()
    } else {
        forms.insert(0, at_point(ch.tr.challenge(), ka + m1));
        vec![dot(&expand(&forms[0][..ka], F::ONE), &across(&expand(&forms[0][ka..], F::ONE)))]
    };
    sent[0].0[0] ^= fault("name") as u64;
    ch.lap("next level");
    let (xs, gp) = crate::prove::test(ch, sh.lv[0], words_of(&sent))?;
    send_columns(ch, sh.lv[0], &cm, &xs, &open0(&xs));
    // the forms have rank one, so the positions are summed first
    let (nf, t) = (forms.len(), xs.len());
    let gp = field::powers(gp[0], nf + t + 1);
    forms.push(fold);
    let (mut wa, mut wf, mut wb) = (vec![], vec![], vec![]);
    for (form, g) in forms.iter().zip(gp[1..=nf].iter().chain(&gp[nf + t + 1..])) {
        wb.push(expand(&form[ka..], F::ONE));
        wa.extend(expand(&form[..ka], *g));
        wf.extend(across(wb.last().unwrap()));
    }
    let x1: Vec<u64> = xs.iter().map(|x| x >> ka).collect();
    for ((x, c), g) in xs.iter().zip(open_columns(&rows, w, m1, &x1)).zip(&gp[nf + 1..]) {
        wa.extend(tensor(*x, ka).iter().map(|t| g.mulk(*t)));
        wf.extend(c.iter().map(|&u| F::k(u)));
    }
    sums.0.push(Lane { a: wa, f: wf, bits: ka });
    let comb = eq_table(&sums.rounds(ch, ka)?, F::ONE);
    let wa = sums.0.pop().unwrap().a;
    let mut a = any_weights(&x1, &wa[nf + 1..], m1);
    wb.iter().zip(&wa).for_each(|(b, s)| a.iter_mut().zip(b).for_each(|(a, b)| *a += *s * *b));
    let comb8 = F8::pack(&comb);
    let folded: Vec<F> = rows.chunks(ws).map(|r| pair(&comb8, r)).collect();
    sums.0.push(Lane { a, f: folded.clone(), bits: m1 });
    ch.lap("open");
    let Some(p) = sh.pin else {
        // step H again, with G in the clear
        let n = k1 + (3 << row.lm2) + 3;
        let (g, forms, fold) = hand_down(ch, &mut sums, k1, row.lm2, n)?;
        let (xs, gp) = crate::prove::test(ch, lv, &g)?;
        send_columns(ch, lv, &cm1, &xs, &open_columns(&held, w, m1, &xs));
        let gp = field::powers(gp[0], VALUES + lv.t + 1);
        let mut a = any_weights(&xs, &gp[VALUES + 1..], lg(n));
        for (form, g) in forms.iter().zip(&gp[1..]).chain([(&fold, gp.last().unwrap())]) {
            a.iter_mut().zip(expand(form, *g)).for_each(|(a, e)| *a += e);
        }
        sums.0.push(Lane { a, f: g.iter().map(|&u| F::k(u)).collect(), bits: lg(n) });
        sums.rounds(ch, lg(n))?;
        ch.lap("last\n");
        return Ok(());
    };
    // L2
    let (mm, mp) = (p.mm, lg(sh.k2()));
    let inv = batch_inv(&sums.rounds(ch, mm)?.iter().map(|r| F::ONE + *r).collect::<Vec<_>>());
    sums.last().bend("h2");
    let zeta = ch.send(&sums.last().f);
    need(zeta.0[2] != 0)?;
    let gamma = field::elems(&ch.tr.squeeze(3 + 3 * p.rho)[3..3 + 3 * p.rho]);
    let r = Quotient { xi: names.iter().step_by(2).copied().collect(), alpha, v: sent, gamma };
    let tie = Tie { comb, inv, basis: coordinates(zeta) };
    let m = in_basis(&tie.basis, zeta * zeta * zeta);
    let all: Vec<F> = (0..k1).flat_map(|i| named.iter().map(move |f| f[i]).chain([folded[i]])).collect();
    let wide = 3 * p.rho + 3;
    let (ev, q) = (evals(&message(words_of(&all), wide), wide.div_ceil(8), mp), r.weights(0..1 << mp).ok_or(Stop::Unlucky)?);
    let value = |((x, e), q): ((usize, &[V]), &[F])| {
        let e = field::elems(&as_words(e)[..wide]);
        let s = q.iter().zip(&e).zip(&r.v).fold(0, |s, ((q, e), v)| s ^ tau(*q, *e + *v));
        tie.at(x as u64)(e[p.rho]) ^ kmul(s, minimal(&m, omega(x as u64 >> mm)))
    };
    let mut g2: Vec<u64> = ev.chunks(wide.div_ceil(8)).enumerate().zip(q.chunks(p.rho)).map(value).collect();
    intt(&mut g2, 0);
    g2.truncate(sh.k2());
    g2[0] ^= fault("g2") as u64;
    // L3
    let (xs, _) = crate::prove::test(ch, lv, &g2)?;
    let cols = open_columns(&held, w, m1, &xs);
    send_columns(ch, lv, &cm1, &xs, &cols);
    let (q, my): (_, Vec<u64>) =
        (r.weights(xs.iter().copied()).ok_or(Stop::Unlucky)?, xs.iter().map(|x| minimal(&m, omega(x >> mm))).collect());
    let rest = |((q, c), m): ((&[F], &Vec<u64>), &u64)| r.at(q, c).mulk(*m).0[1..].to_vec();
    let mut rho: Vec<u64> = q.chunks(p.rho).zip(&cols).zip(&my).flat_map(rest).collect();
    rho[3] ^= fault("rho") as u64;
    ch.words(&rho);
    let gp = field::powers(ch.tr.challenge(), lv.t);
    // P3, with the index p' + mu p'' and p'' running fastest
    let na = mp - mm;
    sums.last().a.resize(1 << na, F::ZERO);
    sums.last().bits = na;
    let order = (0..1 << mp).map(|i: usize| (i >> na) + ((i & ((1 << na) - 1)) << mm));
    let a = any_weights(&xs, &gp[1..], mp);
    let (a, f) = order.map(|i| (a[i], F::k(g2.get(i).copied().unwrap_or(0)))).unzip();
    sums.0.push(Lane { a, f, bits: na });
    let (mut a, mut f) = (vec![], vec![]);
    for (s, q) in q.chunks(p.rho).enumerate() {
        let mut z = vec![W8::zero(); ws];
        q.iter().zip(&r.alpha).for_each(|(q, a)| z.iter_mut().zip(a).for_each(|(z, a)| z.fma(F8::all(q), *a)));
        a.extend(z.iter().flat_map(|z| z.red().un()));
        f.extend(cols[s].iter().map(|&u| gp[s + 1].mulk(kmul(u, my[s]))));
    }
    sums.0.push(Lane { a, f, bits: ka });
    sums.rounds(ch, na.max(ka))?;
    ch.lap("last\n");
    Ok(())
}

fn words(v: &[Kv]) -> Vec<u64> {
    v.iter().map(|k| k.v()).collect()
}
fn outside_in(c: &mut Cx, w: &[Kv]) -> Fv {
    let u = c.mulk(&w[2], &w[2]).xor(&w[2]).xor(&c.ck(cantor()[63]));
    Fv::pack(&[w[0].clone(), w[1].clone(), u])
}
/// The coordinates of v in the basis 1, z, z^2, as advice.
fn advice(c: &mut Cx, z: [&Fv; 2], v: &Fv) -> [Kv; 3] {
    let e = in_basis(&coordinates(z[0].v), v.v).map(|u| c.word(u));
    c.dot_is(&[(e[1].f(), z[0]), (e[2].f(), z[1])], &v.add(e[0].f()));
    e
}
fn minimal_in(c: &mut Cx, m: &[Kv; 3], y: &Kv) -> Kv {
    let u = c.mulk(y, &y.xor(&m[2])).xor(&m[1]);
    c.mulk(y, &u).xor(&m[0])
}

/// What the verifier keeps of a step H.
struct Handed {
    lm: usize,
    theta: Vec<Fv>,
    h: Vec<Fv>,
    /// the challenge words of H2, and the parts of Psi
    coins: Vec<Kv>,
    d: [Fv; 3],
    m: [Kv; 3],
    /// sigma_s(zeta), and the value of h at zeta
    zeta: Vec<Fv>,
    at_zeta: Fv,
    /// the points of the claims on G (as sigma_s), the claimed values, and the powers of gamma
    points: Vec<Vec<Fv>>,
    claims: Vec<Fv>,
    gamma: Vec<Fv>,
}
impl Handed {
    /// H1 and H2, for a row of k entries and a G with an index of this many bits.
    fn read(c: &mut Cx, tr: &mut Transcript, rd: &mut Reader, t: &mut Fv, k: usize, lm: usize, bits: usize) -> Handed {
        let (zero, one) = (Fv::default(), c.cf(F::ONE));
        let chi = tr.squeeze(c, 3 + 3 * VALUES);
        let pi = tr.elems(c, rd, 3 * VALUES + 2);
        let r = tr.challenge();
        let u = c.mul_add(&r, &pi[3 * VALUES + 1], &t.add(&pi[3 * VALUES + 1]));
        *t = c.mul_add(&r, &u, &pi[3 * VALUES]);
        let theta = [vec![r], sum_rounds(c, tr, rd, t, lm - 1)].concat();
        let u: Vec<Fv> = theta.iter().map(|x| c.mul_add(x, x, x)).collect();
        let u = prod(c, &u);
        c.div(&one, &u);
        let h = tr.elems(c, rd, k.div_ceil(1 << lm));
        let coins = tr.squeeze(c, 3 + 3 * TERMS);
        let zeta = outside_in(c, &coins);
        let zeta = sigmas(c, zeta, bits - lm - 1);
        let z2 = zeta[1].add(&zeta[0]);
        let z3 = c.mul(&z2, &zeta[0]);
        let [y1, y2, m] = [c.cf(F::Y), c.cf(F::Y2), z3].map(|v| advice(c, [&zeta[0], &z2], &v));
        let d = std::array::from_fn(|i| Fv::pack(&[c.ck((i == 0) as u64), y2[i].clone(), y1[i].clone()]));
        let tb = tensors(c, &zeta[..lg(h.len())], one.clone(), Cx::mul);
        let at_zeta = tensor_fold(c, &h, &tb);
        let (mut points, mut claims) = (vec![], vec![]);
        for (x, pi) in chi[3..].chunks(3).zip(pi.chunks_exact(3)).take(VALUES) {
            let x = outside_in(c, x);
            let s = sigmas(c, x, bits - 1);
            let (y, yy) = (&s[lm], s[lm + 1].add(&s[lm]));
            let my = c.dot([(y, &yy.add(m[1].f())), (&yy, m[2].f())], m[0].f());
            let mut x = vec![my.clone(), c.mul(&my, &s[0]), c.mul(&my, &s[1])];
            x.push(c.mul(&x[1], &s[1]));
            // word a of the dual basis gives z_a
            let mut psi = |a: usize, e: &[Kv; 3]| {
                let z = (0..TERMS).map(|l| (&x[l], coins[3 + 3 * l + a].f()));
                c.dot(z.chain([(y, e[1].f()), (&yy, e[2].f())].into_iter().filter(|_| a > 0)), e[0].f())
            };
            let psi = [psi(0, &[one.unpack()[0].clone(), Kv::default(), Kv::default()]), psi(2, &y1), psi(1, &y2)];
            claims.push(c.dot(psi.iter().zip(pi), &zero));
            points.push(s);
        }
        Handed { lm, theta, h, coins, d, m, zeta, at_zeta, points, claims, gamma: vec![] }
    }
    /// (psi . V) at a point of K, given as sigma_s
    fn value(&self, c: &mut Cx, v: &Fv, p: &[Kv]) -> Fv {
        let (y, yy) = (&p[self.lm], p[self.lm + 1].xor(&p[self.lm]));
        let my = minimal_in(c, &self.m, y);
        let mut x = vec![my.clone(), c.mulk(&my, &p[0]), c.mulk(&my, &p[1])];
        x.push(c.mulk(&x[1], &p[1]));
        let z: Vec<Fv> = self.coins[3..3 + 3 * TERMS].chunks(3).map(Fv::pack).collect();
        let psi = c.dot(x.iter().map(|k| k.f()).zip(&z).chain([(y.f(), &self.d[1]), (yy.f(), &self.d[2])]), &self.d[0]);
        c.mul(&psi, v).unpack()[0].f().clone()
    }
    /// Adds the claims to the running value.
    fn merge(&mut self, c: &mut Cx, t: &mut Fv, (queries, gamma): (Vec<(Fv, Vec<Fv>)>, Fv)) {
        for (v, p) in queries {
            self.claims.push(v);
            self.points.push(p);
        }
        self.claims.push(self.at_zeta.clone());
        self.gamma = powers(c, &gamma, self.claims.len());
        *t = c.dot(self.claims.iter().zip(&self.gamma[1..]), t);
    }
    /// The weights on G at the point r.
    fn weight(&self, c: &mut Cx, r: &[Fv]) -> Fv {
        let (k, lm) = (odds(c, r), self.lm);
        let mut at = |s: &[Fv], k: &[Fv], f: Vec<Fv>| prod(c, &s.iter().zip(k).map(|(a, b)| a.add(b)).chain(f).collect::<Vec<_>>());
        let e: Vec<Fv> = self.points.iter().map(|s| at(s, &k, vec![])).collect();
        let low = self.theta.iter().zip(r).map(|(a, b)| a.add(b).add(&self.gamma[0])).collect();
        let fold = at(&self.zeta, &k[lm..], low);
        let (u, lo, hi) = (c.dot(e.iter().zip(&self.gamma[1..]), &Fv::default()), prod(c, &r[..lm]), prod(c, &r[lm..]));
        let u = c.dot([(&u, &lo), (&fold, self.gamma.last().unwrap())], &Fv::default());
        c.mul(&u, &hi)
    }
    /// The factor of the old weights in a rider: h at the first challenges, times the others.
    fn rider(&self, c: &mut Cx, r: &[Fv], bits: usize) -> Fv {
        let u = mle(c, &self.h, &r[..bits]);
        prod(c, &[&[u], &r[bits..]].concat())
    }
}

/// The tail. Returns the point o and a factor u, and leaves in t the value that u times the front's weight must have.
pub fn verify(
    c: &mut Cx,
    sh: &Shape,
    tr: &mut Transcript,
    rd: &mut Reader,
    t: &mut Fv,
    root: Vec<Kv>,
    comb: Vec<Fv>,
) -> (Vec<Fv>, Fv) {
    let (row, k1, m1, ka) = (sh.row.unwrap(), sh.nfin, sh.m(1), sh.lv[1].k);
    let (zero, one, w) = (Fv::default(), c.cf(F::ONE), sh.width(1));
    assert!(sh.gf == 0, "the points of H1 start at word 3 of the state, which a ground fold takes");
    let mut h = Handed::read(c, tr, rd, t, row.k0, row.lm, ka + m1);
    let next = tr.fresh(c, &rd.take(4));
    let (mut names, mut v) = (vec![], vec![]);
    if let Some(p) = sh.pin {
        names = tr.squeeze(c, 6 * p.rho).chunks_exact(3).take(2 * p.rho).map(Fv::pack).collect();
        v = tr.fresh(c, &rd.take(3 * p.rho + 1)).chunks_exact(3).map(Fv::pack).collect();
    } else {
        h.points.insert(0, sigmas(c, tr.challenge(), ka + m1 - 1));
        h.claims.insert(0, Fv::pack(&tr.fresh(c, &rd.take(4))));
    }
    let query = |c: &mut Cx, h: &Handed, l: usize, comb: &[Fv], x: Vec<Kv>, p: Vec<Kv>| {
        let v = folded(c, sh, l, comb, &x);
        (h.value(c, &v, &p), lifted(&p))
    };
    let a = test(c, tr, rd, sh, 0, ka + m1, &root, true, None, |c, x, p| query(c, &h, 0, &comb, x, p));
    h.merge(c, t, a);
    // r holds the challenges of all later sum rounds
    let mut r = sum_rounds(c, tr, rd, t, ka);
    let comb = eq_prefix(c, &r, w);
    if let Some(pin) = sh.pin {
        // L2
        let (mm, mp, mu) = (pin.mm, lg(sh.k2()), 1 << pin.mm);
        let theta = sum_rounds(c, tr, rd, t, mm);
        let rest: Vec<Fv> = theta.iter().map(|x| c.not(x)).collect();
        r.extend(theta);
        let h2 = tr.elems(c, rd, k1 >> mm);
        let z = tr.squeeze(c, 3 + 3 * pin.rho);
        let gamma: Vec<Fv> = z[3..].chunks_exact(3).take(pin.rho).map(Fv::pack).collect();
        let u = c.word(kinv(z[2].v()));
        c.enforcek(&z[2], &u, &c.ck(1));
        let ze = sigmas(c, Fv::pack(&z), mp - mm - 1);
        let (z1, z2, basis) = (ze[0].clone(), ze[1].add(&ze[0]), coordinates(ze[0].v));
        let z3 = c.mul(&z1, &z2);
        let m = advice(c, [&z1, &z2], &z3);
        let mut g2 = tr.fresh(c, &rd.take(sh.k2() + 1));
        g2.pop();
        let tb = tensors(c, &ze, one.clone(), Cx::mul);
        let tops: Vec<Fv> = g2.iter().skip(mu - 1).step_by(mu).map(|k| k.f().clone()).collect();
        let (a, b, u) = (tensor_fold(c, &tops, &tb), tensor_fold(c, &h2, &tb), prod(c, &rest));
        c.enforce(&a, &u, &b);
        let inv = quotients(c, &one, &rest);
        let gv: Vec<Fv> = gamma.iter().zip(&v).map(|(a, b)| c.mul(a, b)).collect();
        // L3
        let solve = |xs: &[u64], cols: &mut [Vec<u64>]| {
            let names = values(&names);
            let (xi, alpha) = (names.iter().step_by(2).copied().collect(), alpha_powers(&names, w));
            let r = Quotient { xi, alpha, v: values(&v), gamma: values(&gamma) };
            let (tie, m, mut rest) = (Tie { comb: values(&comb), inv: values(&inv), basis }, m.clone().map(|k| k.v()), vec![]);
            let (q, comb) = (r.weights(xs.iter().copied())?, F8::pack(&tie.comb));
            for (((c, q), g), &x) in cols.iter_mut().zip(q.chunks(pin.rho)).zip(values_at(&words(&g2), 1, mp, xs)).zip(xs) {
                let (e, my) = (tie.at(x), minimal(&m, omega(x >> mm)));
                let (known, unit) = (r.at(q, c).mulk(my), q.iter().fold(F::ZERO, |s, q| s + *q).mulk(my));
                let d = Some(e(tie.comb[0]) ^ unit.0[0]).filter(|&d| d != 0).map(kinv)?;
                c[0] = kmul(d, g[0] ^ e(pair(&comb, &message(c, w))) ^ known.0[0]);
                rest.extend(&(known + unit.mulk(c[0])).0[1..]);
            }
            Some(rest)
        };
        let (a, _) = test(c, tr, rd, sh, 1, mp, &next, false, Some((0..1, &solve)), |c, x, p| {
            let v = folded(c, sh, 1, &comb, &x);
            let u: Vec<Fv> = inv.iter().zip(&p).map(|(a, b)| a.add(b.f())).collect();
            let u = prod(c, &u);
            let e = in_basis(&basis, u.v * v.v).map(|e| c.word(e));
            c.dot_is(&[(&u, &v), (e[1].f(), &z1), (e[2].f(), &z2)], e[0].f());
            let y = c.mulk(&p[mm], &e[2]).xor(&e[1]);
            let y = c.mulk(&p[mm], &y).xor(&e[0]);
            let q = quotients(c, &one, &names.iter().step_by(2).map(|xi| xi.add(p[0].f())).collect::<Vec<_>>());
            let (my, b) = (minimal_in(c, &m, &p[mm]), c.dot(q.iter().zip(&gv), &zero));
            (x, p, y, q, my, b)
        });
        let rho = tr.fresh(c, &rd.derived(2 * a.len()));
        let g = powers(c, &tr.challenge(), a.len());
        let known = |(a, e): (&(_, _, Kv, _, Kv, Fv), &[Kv])| {
            c.mul_add(a.4.f(), &a.5, &Fv::pack(&[a.2.clone(), e[0].clone(), e[1].clone()]))
        };
        let vs: Vec<Fv> = a.iter().zip(rho.chunks(2)).map(known).collect();
        *t = c.dot(vs.iter().zip(&g[1..]), t);
        // P3
        let na = mp - mm;
        let y = sum_rounds(c, tr, rd, t, na.max(ka));
        r.extend_from_slice(&y);
        let mut wt = h.weight(c, &r[..ka + m1]);
        for x in &y[m1 - mm..na] {
            wt = c.mul_add(&wt, x, &wt);
        }
        let k = odds(c, &y);
        let (ei, ea) = (eq_prefix(c, &y[..ka], w), eq_prefix(c, &y[..na], sh.k2().div_ceil(mu)));
        let mut ga = vec![];
        for (g, alpha) in gamma.iter().zip(names.iter().skip(1).step_by(2)) {
            let s = squares(c, alpha.clone(), ka - 1);
            ga.push(prod(c, &s.iter().zip(&k).map(|(a, b)| a.add(b)).chain([g.clone()]).collect::<Vec<_>>()));
        }
        let g2 = lifted(&g2);
        let gp: Vec<Fv> = (0..mu).map(|i| c.dot(g2.iter().skip(i).step_by(mu).zip(&ea), &zero)).collect();
        let (mut on_g, mut on_rows) = (vec![], vec![]);
        for (x, s, _, q, my, _) in &a {
            let unit = c.ck(1);
            let tb: Vec<Vec<Fv>> = tensors(c, &s[..mm], unit, Cx::mulk).iter().map(|x| lifted(x)).collect();
            let f: Vec<Fv> = s[mm..].iter().zip(&k).map(|(a, b)| b.add(a.f())).chain([tensor_fold(c, &gp, &tb)]).collect();
            on_g.push(prod(c, &f));
            let f = [c.dot(lifted(x).iter().zip(&ei), &zero), c.dot(q.iter().zip(&ga), &zero), my.f().clone()];
            on_rows.push(prod(c, &f));
        }
        // both sums carry every challenge as a factor: with the odds while their bits last, and then as constants
        let (h2, all, late) = (mle(c, &h2, &y[..na]), prod(c, &y), prod(c, &y[na..]));
        let both: Vec<Fv> = on_g.iter().zip(&on_rows).map(|(a, b)| a.add(b)).collect();
        let (u, e) = (c.mul(&h2, &wt), c.dot(both.iter().zip(&g[1..]), &zero));
        t.acc(&c.dot([(&u, &late), (&e, &all)], &zero));
    } else {
        // step H again, with G in the clear
        let n = k1 + (3 << row.lm2) + 3;
        let mut h2 = Handed::read(c, tr, rd, t, k1, row.lm2, lg(n));
        r.extend_from_slice(&h2.theta);
        let mut g = tr.fresh(c, &rd.take(n + 1));
        g.pop();
        let solve = |xs: &[u64], cols: &mut [Vec<u64>]| {
            let (psi, comb) = (Multipliers::new(&words(&h2.coins), row.lm2), values(&comb));
            for ((c, v), &x) in cols.iter_mut().zip(values_at(&words(&g), 1, lg(n), xs)).zip(xs) {
                let p = Multipliers::at(&psi.near(x), x);
                let d = Some(tau(p, comb[0])).filter(|&d| d != 0).map(kinv)?;
                c[0] = kmul(d, v[0] ^ tau(p, pair(&F8::pack(&comb), &message(c, w))));
            }
            Some(vec![])
        };
        let a = test(c, tr, rd, sh, 1, lg(n), &next, true, Some((0..1, &solve)), |c, x, p| query(c, &h2, 1, &comb, x, p));
        h2.merge(c, t, a);
        let y = sum_rounds(c, tr, rd, t, lg(n));
        r.extend_from_slice(&y);
        let (w1, u1) = (h.weight(c, &r[..ka + m1]), h2.rider(c, &y, m1 - row.lm2));
        let (w2, u2) = (h2.weight(c, &y), mle(c, &lifted(&g), &y));
        t.acc(&c.dot([(&w1, &u1), (&w2, &u2)], &zero));
    }
    let bits = sh.m(0) - row.lm;
    ([&h.theta[..], &r[..bits]].concat(), h.rider(c, &r, bits))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::prg;
    thread_local!(pub static FAULT: std::cell::Cell<&'static str> = const { std::cell::Cell::new("") });

    /// The tail alone, on random rows and weights. The prover plants the fault and then goes on as if all were well.
    fn accepts(sh: &Shape, name: &'static str) -> bool {
        FAULT.set(name);
        let (k0, m0, w, key, x) = (sh.dim(0), sh.m(0), sh.rows, [1, 2, 3, 4], [1, 0, 0, 0, 0, 5, 2, 0]);
        let (table, a) = (prg(&key, 0, w * k0), field::elems(&prg(&key, 1, 3 << m0)));
        let comb = &field::elems(&prg(&key, 2, 3 * w));
        let mut f: Vec<F> = table.chunks(w).map(|p| p.iter().zip(comb).fold(F::ZERO, |s, (u, e)| s + e.mulk(*u))).collect();
        f[9].0[0] ^= (name == "row") as u64;
        let (claim, msg, mut ch) = (dot(&a, &f) + F::k((name == "claim") as u64), message(&table, w), Ch::new(sh, &key, &x, 0));
        let cm = commit_level(&msg, &Leaves::plain(sh, 0, &ch.tr.trees), m0, &sh.lv[0]);
        ch.words(&cm.root);
        prove(&mut ch, sh, f, a.clone(), cm, &mut |xs| open_columns(&msg, w, m0, xs)).unwrap();
        let c = &mut Cx::native();
        let (k, x, rd) = (c.cd(&key), x.map(|w| c.ck(w)), &mut Reader::new(&ch.p));
        let tr = &mut Transcript::new(c, &k, proof_tag(sh), &x[6]);
        tr.wired(c, &x);
        let (root, mut t, comb) = (tr.fresh(c, &rd.take(4)), c.cf(claim), comb.iter().map(|e| c.cf(*e)).collect());
        let (o, u) = verify(c, sh, tr, rd, &mut t, root, comb);
        c.ok && rd.i == ch.p.len() && dot(&a, &eq_table(&values(&o), F::ONE)) * u.v == t.v
    }
    #[test]
    fn planted_faults() {
        for (system, i) in [("hl-81", 65), ("hh-81", 65), ("hh-128", 18)] {
            let sh = crate::shorter::system(system).specs.into_iter().find(|s| s.id == i).unwrap().shape;
            assert!(accepts(&sh, ""));
            let last: &[&str] = if sh.pin.is_some() { &["h2", "g2", "rho"] } else { &["second pi", "second h", "clear G"] };
            for name in ["claim", "row", "pi", "h", "G", "table", "name"].iter().chain(last) {
                assert!(!accepts(&sh, name), "{system}: {name}");
            }
        }
    }
}
