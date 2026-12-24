//! The prover: the narrow front (section 3 of the format) and the openings (section 4).
use crate::bits::*;
use crate::block::*;
use crate::field::*;
use crate::hash::*;
use crate::lane::{LaneClaim, Words};
use crate::matrix::*;
use crate::par;
use crate::pcs::*;
use crate::product::Tabs;
use crate::region::Region;
use crate::shape::*;
use crate::simd::*;
use crate::verify::{coordinates, dot_weight, fixed_r, mask_block, pad_place, pad_shift};
use std::time::Instant;

/// The proof so far, and its transcript.
pub struct Ch {
    pub tr: Transcript,
    pub p: Vec<u64>,
    /// the first nonce tried in each search
    pub start: u64,
    clock: Option<Instant>,
}
impl Ch {
    /// Starts the transcript and hashes the statement. With the variable LAPS set, times are printed stage by stage.
    pub fn new(sh: &Shape, key: &Dg, x: &[u64; 8], attempt: u64) -> Ch {
        let mut tr = if sh.plain { Transcript::plain(&sh.digest(), key) } else { Transcript::new(proof_word(sh.tag, x[6]), key) };
        tr.statement(x);
        Ch { tr, p: vec![], start: attempt << 40, clock: std::env::var("LAPS").is_ok().then(Instant::now) }
    }
    pub fn words(&mut self, w: &[u64]) {
        self.p.extend(w);
        self.tr.absorb(w);
    }
    /// Sends elements and draws a challenge.
    pub fn send(&mut self, e: &[F]) -> F {
        self.words(words_of(e));
        self.tr.challenge()
    }
    /// The message of a round that folds rows. With g > 0 it ends in a nonce, and g bits are ground.
    pub fn send_fold(&mut self, h: &[F; 2], g: usize) -> Result<F, Stop> {
        if g == 0 {
            return Ok(self.send(h));
        }
        let nonce = self.tr.grind(words_of(h), g, self.start).ok_or(Unlucky)?;
        self.words(&[words_of(h), &[nonce]].concat());
        Ok(F::at(&self.tr.state[1..]))
    }
    pub fn lap(&mut self, s: &str) {
        if let Some(t) = self.clock {
            eprint!("{s} {:.1} | ", t.elapsed().as_secs_f64() * 1e3);
            self.clock = Some(Instant::now());
        }
    }
}
/// The draws of a hiding proof: the zone (block by block), the row G, the words of T and the salts.
pub struct Coins {
    pub zone: Vec<u64>,
    pub g: Vec<F>,
    pub a: Vec<u64>,
    pub salts: Salts,
}
impl Coins {
    /// All draws from one key of 512 bits.
    pub fn from_key(sh: &Shape, mk: &[u64; 8]) -> Coins {
        let s = |tag: &str, n: usize| Stream::new(mk, tag, n);
        let (zone, g) = (s("zone", sh.zb() * sh.words()).words(), elems(&s("mask", 3 * sh.dim(0) * sh.zk as usize).words()));
        Coins { zone, g, a: s("lkey", sh.nkey()).words(), salts: Salts::Stream(s("salt", sh.ns * sh.lv[0].n())) }
    }
}
/// A circuit, with its matrices in the form that the prover runs.
pub struct Prover {
    pub circuit: Circuit,
    pub packed: Packed,
    /// one copy of the region, if the shape has one
    pub region: Option<std::sync::Arc<Region>>,
    /// goes on with a table that fails its rows, for tests of the verifier
    pub force: bool,
}
impl Prover {
    pub fn new(circuit: Circuit) -> Prover {
        Prover { packed: Packed::new(&circuit), circuit, region: None, force: false }
    }
    /// Writes s into words 180 to 183 of the public block, which no bit constraint sees. Returns false if the glue reads them.
    pub fn salt(&self, table: &mut Table, s: &Dg) -> bool {
        let (zb, pk) = (self.circuit.sh.zb(), &self.packed);
        let free = !pk.reads(zb * pk.cw + J_CUR - J_IO..zb * pk.cw + J_OUT - J_IO) && table.block(zb)[J_LF] == 0;
        if free {
            table.block_mut(zb)[J_CUR..J_OUT].copy_from_slice(s);
        }
        free
    }
    /// From stored matrices, for a fast start. The field circuit is then left without rows.
    pub fn stored(id: u64, sh: &Shape, mut words: &[u64]) -> Prover {
        Prover { packed: Packed::read(&mut words), circuit: Circuit::empty(id, sh), region: None, force: false }
    }
}
/// Why an attempt gives no proof.
#[derive(Debug, PartialEq, Clone, Copy)]
pub enum Stop {
    /// the table does not satisfy the circuit
    Invalid,
    /// a challenge is one that the prover does not answer; another attempt is due
    Unlucky,
}
use Stop::*;
pub(crate) fn need(b: bool) -> Result<(), Stop> {
    if b || crate::feed::goes_on() {
        Ok(())
    } else {
        Err(Unlucky)
    }
}

/// The fold of neighbours at x.
pub fn fold1(v: &[F], x: F) -> Vec<F> {
    v.chunks(2).map(|p| p[0] + x * (p[0] + p.get(1).copied().unwrap_or(F::ZERO))).collect()
}
/// h0 and h2 of a sum round on the product of a and b.
pub fn sum_msg(a: &[F], b: &[F]) -> [F; 2] {
    let (mut s, mut t) = (Wide::zero(), Wide::zero());
    for (p, q) in a.chunks(2).zip(b.chunks(2)) {
        let d = |v: &[F]| v[0] + v.get(1).copied().unwrap_or(F::ZERO);
        s.acc(p[0].wide(&q[0]));
        t.acc(d(p).wide(&d(q)));
    }
    [s.red(), t.red()]
}
/// The coefficients of the matrices: ap has the powers of alpha, eta1 and eta2 the weights of the lanes, y the point y_3..5.
pub fn slot_coefs(ap: &[F], eta1: F, eta2: F, y: &[F]) -> Vec<F> {
    let (mut o, e) = (vec![F::ZERO; NS], eq_table(y, F::ONE));
    o[..4].copy_from_slice(&[ap[3], ap[4], eta1, ap[5]]);
    o[S_DC] = (eta2 * e[0]).mulk(dot_weight(0));
    for i in 0..8 {
        (o[S_DA + i], o[S_DB + i]) = ((ap[6] * e[i]).mulk(dot_weight(i)), ap[7] * e[i]);
    }
    o
}
/// Entry k + l n / 8 in lane l of vector k: neighbours are in neighbouring vectors.
fn by_lanes(v: &[F]) -> Vec<F8> {
    let n = v.len() / 8;
    (0..n).map(|k| F8::from_fn(|l| v[k + l * n])).collect()
}
/// The glue lanes of a table with 2^ng rows, by lanes: products, and eight entries a row for the sums of products.
/// Without sums, the circuit has no rows of the second kind. The flag says whether all rows hold.
fn glue_lanes(pk: &Packed, io: &[u64], ng: usize, sums: bool) -> (Vec<T8>, Vec<[T8; 8]>, bool) {
    let w = |s: usize| by_lanes(&pk.apply(s, io, 1 << ng));
    let mut bad = pk.apply(3, io, 1 << ng).iter().any(|x| !x.is_zero());
    let mut test =
        |x: F8| bad |= x.0[0].xor_and(x.0[1], x.0[1]).words() != [0; 8] || x.0[1].words() != [0; 8] || x.0[2].words() != [0; 8];
    let mul: Vec<T8> = w(0).iter().zip(w(1)).zip(w(2)).map(|((a, b), c)| [*a, b, c]).collect();
    mul.iter().for_each(|t| test(t[0].mul(t[1]).add(t[2])));
    if !sums {
        return (mul, vec![], !bad);
    }
    let mut dots = vec![[[F8::zero(); 3]; 8]; mul.len()];
    for i in 0..8 {
        dots.iter_mut().zip(w(S_DA + i)).zip(w(S_DB + i)).for_each(|((d, a), b)| (d[i][0], d[i][1]) = (a, b));
    }
    let dw: [V; 8] = std::array::from_fn(|i| V::splat64(dot_weight(i)));
    for (d, c) in dots.iter_mut().zip(w(S_DC)) {
        let mut s = W8::zero();
        for i in 0..8 {
            s.fma(d[i][0], d[i][1]);
            d[i][0] = d[i][0].mulk(dw[i]);
        }
        test(s.red().add(c));
        d[0][2] = c.mulk(dw[0]);
    }
    (mul, dots, !bad)
}
/// Folds the first 2 n entries into the first n.
#[inline(always)]
fn fold_entries(c: &mut [T8], n: usize, x: F8) {
    for j in 0..n {
        c[j] = std::array::from_fn(|i| c[2 * j][i].fold(c[2 * j + 1][i], x));
    }
}
/// The lanes of the zero check once the six low variables are bound: tables of (a, b, c) with weights, and eq of the variables left.
#[derive(Clone)]
pub struct Lanes {
    cols: Vec<(F, Vec<T8>)>,
    eq: Vec<F8>,
    /// the last three variables
    tail: Vec<F>,
}
impl Lanes {
    /// eq(r, .) by lanes
    pub fn weights(r: &[F]) -> Vec<F8> {
        let n = r.len() - 3;
        eq_table8(&[&r[n..], &r[..n]].concat(), F::ONE)
    }
    pub fn new(cols: Vec<(F, Vec<T8>)>, r: &[F]) -> Lanes {
        Lanes { cols, eq: Lanes::weights(r), tail: r[r.len() - 3..].to_vec() }
    }
    /// h0 and h2 of the next eq round
    pub fn message(&mut self) -> [F; 2] {
        if self.eq.len() == 1 {
            // the lanes become vectors, with lane 0 alone in use
            let spread = |x: F8| x.un().map(|e| F8::all(&e).mask(1));
            for c in &mut self.cols {
                let t = c.1[0].map(spread);
                c.1 = (0..8).map(|l| [t[0][l], t[1][l], t[2][l]]).collect();
            }
            self.eq = eq_table(&self.tail, F::ONE).iter().map(F8::all).collect();
        }
        self.eq = self.eq.chunks(2).map(|p| p[0].add(p[1])).collect();
        let mut h = [F::ZERO; 2];
        for (m, c) in &self.cols {
            let mut s = [W8::zero(); 2];
            for (p, e) in c.chunks_exact(2).zip(&self.eq) {
                s[0].fma(p[0][0].mul(p[0][1]).add(p[0][2]), *e);
                s[1].fma(p[0][0].add(p[1][0]).mul(p[0][1].add(p[1][1])), *e);
            }
            h = [h[0] + *m * s[0].sum(), h[1] + *m * s[1].sum()];
        }
        h
    }
    pub fn bind(&mut self, x: F) {
        for (_, c) in &mut self.cols {
            let n = c.len() / 2;
            fold_entries(c, n, F8::all(&x));
            c.truncate(n);
        }
    }
    /// The entries of the first lane in order, weighted by c.
    fn first(&self, c: [F; 3]) -> Vec<F> {
        let (v, c) = (&self.cols[0].1, c.map(|x| F8::all(&x)));
        let w: Vec<[F; 8]> = v.iter().map(|t| t[0].mul(c[0]).add(t[1].mul(c[1])).add(t[2].mul(c[2])).un()).collect();
        (0..8 * w.len()).map(|i| w[i % w.len()][i / w.len()]).collect()
    }
    /// (a, b, c) of each lane, after the last round
    pub fn values(&self) -> Vec<[F; 3]> {
        self.cols.iter().map(|c| c.1[0].map(|x| x.un()[0])).collect()
    }
}
/// The pads used so far, and their weights in the verifier's running value.
struct Pads<'a> {
    g: &'a [F],
    next: usize,
    shift: usize,
    weight: Vec<F>,
}
impl Pads<'_> {
    /// The place and value of the next pad.
    fn take(&mut self) -> (usize, F) {
        self.next += 1;
        let p = pad_place(self.next - 1) + self.shift;
        (p, self.g.get(p).copied().unwrap_or(F::ZERO))
    }
    /// A padded sum round.
    fn round(&mut self, ch: &mut Ch, h: [F; 2], ground: usize) -> Result<F, Stop> {
        let (p, q) = (self.take(), self.take());
        let r = ch.send_fold(&[h[0] + p.1, h[1] + q.1], ground)?;
        self.weight.iter_mut().for_each(|e| *e *= r);
        (self.weight[p.0], self.weight[q.0]) = (F::ONE, r + r * r);
        Ok(r)
    }
}

fn dot_lanes(a: &[F8], b: &[F8]) -> F8 {
    let mut s = W8::zero();
    a.iter().zip(b).for_each(|(x, y)| s.fma(*x, *y));
    s.red()
}
/// X1 to X3, for 2^e equations. Returns the slots folded so far, the challenges x' that remain, and xq so far.
fn product_front(
    ch: &mut Ch,
    q: &Region,
    w: &[Vec<u64>],
    e: usize,
    ng: usize,
    force: bool,
) -> Result<(Tabs<9>, Vec<F>, Vec<F>), Stop> {
    let mut slots = q.x.as_ref().unwrap().fill(&w.iter().map(|w| &w[..]).collect::<Vec<_>>());
    ch.lap("slots");
    let mut m = slots.gates();
    if !force && !m.holds() {
        return Err(Invalid);
    }
    let (rho, mut x1): (Vec<F>, Vec<F>) = ((0..e).map(|b| ch.tr.challenge().frob(b)).collect(), vec![]);
    for b in 0..e {
        x1.push(ch.send(&m.msg(&rho[b + 1..])));
        m.fold(x1[b]);
    }
    let g = ch.send(&m.first());
    ch.lap("products");
    let (g, er, mut xq) = ([0, 1, 2, 3].map(|b| g.frob(b)), Tabs::<1> { v: vec![], low: slots.low }.weights(&x1, 0), vec![]);
    for b in 0..4 {
        xq.push(ch.send(&slots.msg(&g, &er)));
        slots.bind(xq[b]);
    }
    let (mut t, ex) = (slots.folded(), e.saturating_sub(ng));
    for b in 0..ex {
        xq.push(ch.send(&t.msg(&x1[b + 1..], F::ONE)));
        t.fold(xq[4 + b]);
    }
    ch.lap("gates");
    Ok((t, x1[ex..].to_vec(), xq))
}

/// One attempt. The table holds the statement; a hiding shape needs coins. The caller verifies a hiding proof before releasing it.
pub fn prove(pr: &Prover, key: &Dg, mut t: Table, coins: Option<Coins>, attempt: u64) -> Result<Vec<u64>, Stop> {
    let (sh, pk) = (&pr.circuit.sh, &pr.packed);
    assert!(!sh.wide() && (sh.zk || sh.salted) == coins.is_some() && sh.nb >= 6);
    // the zone has room for the opened columns and the pads, and the messages of a region have no pads
    assert!(!sh.zk || sh.lv[0].t <= 64 + pad_shift(sh) && sh.nb <= 21 && sh.ring.is_none());
    let (ng, k0, lo, zk, st, zb, m0, d0) = (sh.ng(), sh.k0(), sh.lo(), sh.zk, t.stride, sh.zb(), sh.m(0), sh.dim(0));
    let mut ch = Ch::new(sh, key, &t.statement(sh), attempt);
    // C0: fill the blocks, and commit
    let groups = (sh.cap() - zb).div_ceil(16) * 2;
    let mut ab: Vec<Group> = zeros(groups);
    let ring = sh.ring.zip(pr.region.as_deref());
    let mut pairs: Vec<_> = t.w[zb * st..].chunks_mut(16 * st).zip(ab.chunks_mut(2)).collect();
    par::pieces(&mut pairs, 1, |i, p| {
        let (w, o) = &mut p[0];
        let inside = |u: &usize| ring.is_some_and(|(g, _)| g.owns(16 * i + u));
        let (a, b) = (0..16).find(inside).map_or((0, 0), |a| (a, (0..16).rfind(inside).unwrap() + 1));
        if b - a == 16 {
            return;
        }
        let keep = w[a * st..b * st].to_vec();
        trace16(w, st, o.as_flattened_mut().as_flattened_mut().as_flattened_mut());
        w[a * st..b * st].copy_from_slice(&keep);
        (a..b).for_each(|u| o[u / 8].as_flattened_mut().iter_mut().for_each(|x| x[u % 8] = 0));
    });
    let empty = |g: &Group, j: usize| (0..8).all(|l| g[0][j][l] & g[1][j][l] == 0);
    let io = pk.outer(&t, sh.cap());
    let (mul, mut dots, glue_holds) = glue_lanes(pk, &io, ng, ring.is_none_or(|r| r.0.lane()));
    if !(pr.force || glue_holds && ab.iter().all(|g| (168..180).chain(187..191).all(|j| empty(g, j)))) {
        return Err(Invalid);
    }
    let mut copies: Vec<Vec<u64>> = vec![];
    if let Some((g, q)) = ring.filter(|r| !r.0.lane()) {
        crate::high::factors(q, g, &t, g.copies(sh.cap()), &mut ab);
    } else if let Some((g, q)) = ring {
        for n in 0..g.copies(sh.cap()) {
            copies.push(q.pos.iter().map(|p| t.get((g.block(*p as usize >> 8, n) << 8) as u32 | p & 255)).collect());
            let (rows, ok) = q.factors(&copies[n]);
            if !ok && !pr.force {
                return Err(Invalid);
            }
            for (x, p) in rows.iter().zip(&q.rpos) {
                let (u, j) = (g.block(g.base + *p as usize / RW, n), *p as usize % RW);
                (ab[u / 8][0][j][u % 8], ab[u / 8][1][j][u % 8]) = *x;
            }
        }
    }
    let coins = coins.unwrap_or(Coins { zone: vec![], g: vec![], a: vec![], salts: Salts::Tape(vec![]) });
    for (u, z) in coins.zone.chunks(sh.words()).enumerate() {
        t.block_mut(u)[..z.len()].copy_from_slice(z);
    }
    let g = &coins.g;
    let ws = sh.width(0).next_multiple_of(8);
    let mut msg = vec![V::zero(); ws / 8 * d0.next_multiple_of(8)];
    for (p, o) in as_words_mut(&mut msg).chunks_mut(ws).take(d0).enumerate() {
        let b = &t.block(p >> lo)[p & ((1 << lo) - 1)..];
        for r in 0..sh.rows {
            o[r] = b[r << lo];
        }
        if zk {
            o[sh.rows..sh.rows + 3].copy_from_slice(&g[p].0);
        }
    }
    let leaves = Leaves { ns: sh.ns, a: coins.a.clone(), salts: coins.salts.clone(), ..Leaves::plain(sh, 0, &ch.tr.trees) };
    ch.lap("table");
    let cm = commit_level(&msg, &leaves, m0, &sh.lv[0]);
    ch.words(&[&cm.root[..], &coins.a].concat());
    ch.lap("commit");
    let laned = ring.filter(|r| r.0.lane());
    let (mut gates, shared, mut xq) = match laned {
        Some((g, q)) => product_front(&mut ch, q, &copies, g.e + g.kc, ng, pr.force)?,
        None => (Tabs { v: vec![], low: 0 }, vec![], vec![]),
    };
    drop(copies);
    // N0, N1
    let n = ng - shared.len();
    let rho: Vec<F> = (0..=n).scan(ch.tr.challenge(), |p, _| Some(std::mem::replace(p, p.sq()))).collect();
    let r: Vec<F> = (0..6).map(|b| F::k(fixed_r(b))).chain(shared.iter().chain(&rho[..n]).copied()).collect();
    let eta = powers(rho[n], 3);
    let eh = eq_table(&r[6..], F::ONE);
    let e8: Vec<F8> = (0..3 * groups).map(|i| F8::from_fn(|l| eh[(i % 3 + 4 * (zb + i / 3 * 8 + l)) % eh.len()])).collect();
    // eq(r_b..5, i) = kap(b) x^(i 2^b)
    let kap = |b: usize| (b..6).fold(1, |s, i| kmul(s, 1 ^ fixed_r(i)));
    let shift = pad_shift(sh);
    let mut pads = Pads { g, next: 0, shift, weight: vec![F::ZERO; 256 + shift] };
    let quotient: Vec<F> = skip_round(&ab, &e8).iter().map(|x| x.mulk(kap(0))).collect();
    let z = ch.send(&(0..63).map(|i| quotient[i] + g.get(shift + 128 + i).copied().unwrap_or(F::ZERO)).collect::<Vec<_>>());
    let s6 = sigma(z, 6);
    need(!s6.is_zero())?;
    let zp: Vec<F> = powers(z, 62).iter().map(|x| *x * s6).collect();
    let mut claim = dot(&zp, &quotient);
    pads.weight[shift + 128..shift + 191].copy_from_slice(&zp);
    ch.lap("skip");
    // N2
    let lz = lagrange(z, 6);
    let mut y = vec![];
    // a merged round adds the product lane's h_1..h_8
    let mut merged = |ch: &mut Ch, pads: &mut Pads, y: &mut Vec<F>, h: [F; 2], mut more: Vec<F>| {
        let rb = r[y.len()];
        need(!rb.is_zero())?;
        let (h1, p, q) = ((claim + h[0]) * rb.inv() + h[1], pads.take(), pads.take());
        more.resize(more.len().max(2), F::ZERO);
        (more[0], more[1]) = (more[0] + h1 + p.1, more[1] + h[1] + q.1);
        let x = ch.send(&more);
        (pads.weight[p.0], pads.weight[q.0]) = (rb + x, rb + x * x);
        claim = h[0] + x * (h1 + x * h[1]);
        y.push(x);
        Ok(x)
    };
    let mut eq_round = |ch: &mut Ch, pads: &mut Pads, y: &mut Vec<F>, h: [F; 2]| merged(ch, pads, y, h, vec![]);
    let s = first_two(&mut ab, &lz, &e8);
    let x = eq_round(&mut ch, &mut pads, &mut y, [s[0] + s[2].mulk(4), s[3] + s[4].mulk(4)].map(|h| h.mulk(kap(1))))?;
    let h = [[0, 1, 3], [5, 6, 7]].map(|[a, c, d]| s[a] + x * (s[a] + s[c] + s[d] + x * s[d]));
    eq_round(&mut ch, &mut pads, &mut y, h.map(|h| h.mulk(kap(2))))?;
    let (mut v, mut h) = after_two(&ab, &lz, &y, &e8);
    drop(ab);
    let rows8 = Lanes::weights(&r[6..]);
    for b in 2..6 {
        if b >= 3 {
            let s = sum_lists(par::map_pieces(&mut dots, 64, |k, d| {
                let mut s = [W8::zero(); 2];
                d.iter().zip(&rows8[64 * k..]).for_each(|(c, e)| round_sums(&c[..64 >> b], b, *e, &mut s));
                s.map(|w| w.sum())
            }));
            h = [h[0] + eta[2] * s[0], h[1] + eta[2] * s[1]];
        }
        let x = F8::all(&eq_round(&mut ch, &mut pads, &mut y, h.map(|h| h.mulk(kap(b + 1))))?);
        h = sum_lists(par::map_pieces(&mut v, 48, |k, v| {
            let mut s = [W8::zero(); 2];
            for (c, e) in v.iter_mut().zip(&e8[48 * k..]) {
                fold_entries(c, 32 >> b, x);
                round_sums(&c[..32 >> b], b + 1, *e, &mut s);
            }
            s.map(|w| w.sum())
        }));
        if b >= 3 {
            par::pieces(&mut dots, 64, |_, d| d.iter_mut().for_each(|c| fold_entries(c, 32 >> b, x)));
        }
    }
    let mut flat = [0; 3].map(|_| vec![F::ZERO; (1 << ng).max(4 * (zb + 8 * groups))]);
    for (i, c) in v.iter().enumerate() {
        for k in 0..3 {
            c[0][k].un().iter().enumerate().for_each(|(l, e)| flat[k][i % 3 + 4 * (zb + i / 3 * 8 + l)] = *e);
        }
    }
    let [a, b, c] = flat.map(|x| by_lanes(&x[..1 << ng]));
    let bit_lane = a.iter().zip(b).zip(c).map(|((a, b), c)| [*a, b, c]).collect();
    let sums = dots.iter().map(|d| d[0]).chain(std::iter::repeat([F8::zero(); 3])).take(mul.len()).collect();
    let mut lanes = Lanes::new(vec![(eta[0], bit_lane), (eta[1], mul), (eta[2], sums)], &r[6..]);
    drop((v, dots));
    let (mut by_block, mut by_copy) = (None, None);
    for b in 0..ng {
        if xq.len() == 10 {
            by_copy = Some(Tabs { v: gates.v.clone(), low: gates.low });
        }
        let more = if b < shared.len() { gates.msg(&shared[b + 1..], eta[3]) } else { vec![] };
        let x = merged(&mut ch, &mut pads, &mut y, lanes.message(), more)?;
        lanes.bind(x);
        if b < shared.len() {
            gates.fold(x);
            xq.push(x);
        }
        if b == 1 && ring.is_some() {
            by_block = Some(lanes.clone());
        }
    }
    ch.lap("zero");
    // N3, N4
    let mut ev: Vec<F> = lanes.values().iter().flat_map(|c| [c[0], c[1]]).collect();
    let mut l1 = F::ZERO;
    let pm: Vec<(usize, F)> = (0..8 * zk as usize).map(|_| pads.take()).collect();
    if zk {
        let (mut h1, mut h2) = (pm[0].1, pm[1].1);
        for q in 0..3 {
            let (a, b) = (pm[2 + 2 * q].1, pm[3 + 2 * q].1);
            h1 += eta[q] * (ev[2 * q] * b + ev[2 * q + 1] * a);
            h2 += eta[q] * a * b;
        }
        l1 = ch.send(&[h1, h2]);
        ev.iter_mut().zip(&pm[2..]).for_each(|(e, p)| *e += l1 * p.1);
    }
    if laned.is_some() {
        ev.extend(gates.first());
    }
    let ap = powers(ch.send(&ev), 17);
    need(laned.is_none() || ap[1] != F::ONE)?;
    for (p, w) in pm.iter().zip([F::ONE, l1, ap[1], ap[2], ap[3], ap[4], ap[6], ap[7]]) {
        pads.weight[p.0] = l1 * w;
    }
    let coef = slot_coefs(&ap, eta[1], eta[2], &y[3..6]);
    // L1: eight rounds on the word index of N and of the weighted sums of bits
    let mut eb = eq_table(&y[8..], F::ONE);
    eb[..zb].fill(F::ZERO);
    let mut n = left_mul([ap[1], ap[2], F::ONE], &lz, &eq_table(&y[..8], F::ONE));
    let (mut sums, rs);
    if let Some((g, q)) = ring.filter(|r| !r.0.lane()) {
        let (c, words) = ([ap[1], ap[2], F::ONE], Words { w: &t.w, stride: st, nw: sh.words(), used: sh.cap() });
        (rs, n, sums) = crate::high::rounds(&q.pl, g, c, &y, &lz, &n, by_block.unwrap().first(c), &words, |h| ch.send(&h));
        eb = eq_table(&rs, F::ONE);
        ch.lap("region");
    } else if let Some((g, q)) = ring {
        // the product lane's value on each copy, and then the rounds on the block
        let (xl, a8, e) =
            (q.x.as_ref().unwrap(), ap[9..].iter().map(F8::all).collect::<Vec<_>>(), eq_table(&xq[10 + g.kc..], F::ONE));
        let (v, mut each) = (by_copy.unwrap().each(|s| dot_lanes(s, &a8)), vec![F::ZERO; 1 << g.kc]);
        v.chunks(1 << g.kc).zip(e).for_each(|(v, e)| each.iter_mut().zip(v).for_each(|(s, v)| *s += *v * e));
        let left = xl.left(&ap[9..], &xq[..4], &xq[4..10], &xq[10 + g.kc..]);
        let lane = LaneClaim { xl, left, copies: (eq_table(&xq[10..10 + g.kc], F::ONE), each) };
        let (c, words) = ([ap[1], ap[2], F::ONE], Words { w: &t.w, stride: st, nw: sh.words(), used: sh.cap() });
        (rs, n, sums) = q.pl.rounds(g.kc, c, &y, &lz, &n, by_block.unwrap().first(c), &words, Some(lane), |h| ch.send(&h));
        eb = eq_table(&rs, F::ONE);
        ch.lap("region");
    } else {
        (sums, rs) = (bit_sums(&t.w[zb * st..], st, &eb[zb..]), vec![]);
    }
    let (mut by_row, mut ell) = (vec![], vec![]);
    for b in 0..8 {
        if b == lo {
            by_row = sums.clone();
        }
        let r = pads.round(&mut ch, sum_msg(&n, &sums), 0)?;
        (n, sums) = (fold1(&n, r), fold1(&sums, r));
        ell.push(r);
    }
    // L2: the masks from the zone, and the word that masks the claim
    let (star_pos, star_row) = (96 + shift, (J_IO >> lo) + 1);
    let mut l2 = F::ZERO;
    if zk {
        let (first, em, mut wt) = (mask_block(sh), eq_table(&y[8..8 + k0 - 3], F::ONE), vec![F::ZERO; zb]);
        wt[first..first + em.len()].copy_from_slice(&em);
        let zone = ell[..lo].iter().fold(bit_sums(&t.w[..zb * st], st, &wt), |v, r| fold1(&v, *r));
        let p = pads.take();
        let h1 =
            dot(&ell[lo..].iter().fold(zone.clone(), |v, r| fold1(&v, *r)), &n) + F::k(as_words(&msg)[star_pos * ws + star_row]);
        l2 = ch.send(&[h1 + p.1]);
        pads.weight[p.0] = l2;
        by_row.iter_mut().zip(&zone).for_each(|(a, b)| *a += l2 * *b);
        em.iter().enumerate().for_each(|(i, e)| eb[first + i] = l2 * *e);
        let ej = eq_table(&ell, F::ONE);
        let all: Vec<F> = em.iter().flat_map(|e| ej[..sh.words()].iter().map(move |j| *e * *j)).collect();
        need(!(l1 * l2).is_zero() && rank_f2(&all) == 192)?;
    }
    drop(t);
    // L3
    let (er, nr) = (eq_table(&ell[lo..], F::ONE), 1 << k0);
    let s0 = ch.send(&by_row.chunks(nr).map(|c| dot(c, &er)).collect::<Vec<_>>());
    let s1 = F::at(&ch.tr.more(1));
    ch.lap("bits");
    // L4. The glue's weights live on the rows from ga on, and are folded position by position, eight positions a vector.
    let (cw, scale) = (pk.cw, ell.iter().chain(&rs).fold(F::ONE, |s, x| s * *x));
    let scaled: Vec<F> = coef.iter().map(|c| *c * scale).collect();
    let mut gamma = pk.left(&scaled, &y[6..], sh.cap().next_multiple_of(8 << pk.kb));
    for (i, e) in eq_table(&y[..3], scale * ap[8]).iter().enumerate() {
        gamma[zb * cw + J_M - J_IO + i] += *e;
    }
    gamma[(star_pos >> lo) * cw + (star_row << lo) - J_IO] += l2;
    let (mut ga, mut gb, words) = ((J_IO >> lo) & !1, sh.rows, as_words(&msg));
    let room = gb - ga + 1;
    let mut aw: Vec<[F8; 2]> = vec![[F8::zero(); 2]; d0.div_ceil(8) * room];
    // an entry, and its difference with the next
    let two = |c: &[[F8; 2]], i: usize, w: usize| {
        (c[i], if i + 1 < w { [c[i][0].add(c[i + 1][0]), c[i][1].add(c[i + 1][1])] } else { c[i] })
    };
    let mut s = sum_lists(par::map_pieces(&mut aw, 64 * room, |k, aw| {
        let mut s = [W8::zero(); 2];
        for (c, grp) in aw.chunks_mut(room).zip(64 * k..) {
            for (q, o) in (ga..gb).zip(&mut *c) {
                let place = |l: usize| (8 * grp + l, (q << lo) + (l & ((1 << lo) - 1)));
                o[0] = F8::from_fn(|l| match place(l) {
                    (p, j) if j >= J_IO => gamma[(p >> lo) * cw + j - J_IO],
                    _ => F::ZERO,
                });
                o[1].0[0] = V::from_words(std::array::from_fn(|l| words[place(l).0 * ws + q]));
            }
            for i in (0..gb - ga).step_by(2) {
                let (p, d) = two(c, i, gb - ga);
                s[0].fmak_sum(p[0], p[1].0[0]);
                s[1].fmak_sum(d[0], d[1].0[0]);
            }
        }
        s.map(|w| w.sum())
    }));
    drop(gamma);
    // The ring switch's weights are sums of 64 conjugates, each a product of a row part and a position part.
    // gram[a][q] pairs the weights of row a with the words of row q.
    let conj = |q: usize| {
        let first: Vec<F> = (0..32).scan(s0 * er[q], |a, _| Some(std::mem::replace(a, a.sq()))).collect();
        first.into_iter().chain((0..32).scan((s1 * er[q]).frob(32), |a, _| Some(std::mem::replace(a, a.sq())))).collect()
    };
    let ee: Vec<Vec<F>> = (0..nr).map(conj).collect();
    let (z8, r8) = (F8::pack(&by_row), sh.rows.div_ceil(8));
    let twisted = |x: usize| {
        let (q, j, mut s) = (x / 64, x % 64, W8::zero());
        (0..64).for_each(|i| s.fmak(z8[i * nr / 8 + q], V::splat64(moore()[j][i])));
        (0..j).fold(s.red().mask(((1u32 << (sh.rows - 8 * q).min(8)) - 1) as u8), |a, _| a.sq())
    };
    let uu: Vec<F8> = par::map(8 * r8, |i| [0, 1, 2, 3, 4, 5, 6, 7].map(|j| twisted(8 * i + j))).concat();
    let mut gram = vec![F::ZERO; nr * nr];
    par::pieces(&mut gram, nr, |a, row| {
        for (u, o) in uu.chunks(64).zip(row.chunks_mut(8)) {
            let mut s = W8::zero();
            ee[a].iter().zip(u).for_each(|(e, u)| s.fma(F8::all(e), *u));
            s.red().store(o);
        }
    });
    let mut theta = vec![];
    for b in 0..k0 {
        let (n, mut h) = (nr >> b, s);
        for p in (0..n).step_by(2) {
            h[0] += gram[p * n + p];
            h[1] += gram[p * n + p] + gram[p * n + p + 1] + gram[(p + 1) * n + p] + gram[(p + 1) * n + p + 1];
        }
        let r = pads.round(&mut ch, h, sh.gf)?;
        theta.push(r);
        // if the range now starts at an odd row, it takes in the row before, which has no glue
        let (w0, odd, e, x) = (gb - ga, ga / 2 % 2, F8::pack(&eq_table(&theta, F::ONE)), F8::all(&r));
        (ga, gb) = (ga / 2 - odd, gb.div_ceil(2));
        s = sum_lists(par::map_pieces(&mut aw, 64 * room, |k, aw| {
            let mut s = [W8::zero(); 2];
            for (c, grp) in aw.chunks_mut(room).zip(64 * k..) {
                let old: Vec<_> = if odd == 1 { c[..w0].to_vec() } else { vec![] };
                for i in (0..w0).step_by(2) {
                    let (p, d) = two(if odd == 1 { &old } else { c }, i, w0);
                    c[odd + i / 2] = [p[0].add(d[0].mul(x)), p[1].add(if b == 0 { x.mulk(d[1].0[0]) } else { d[1].mul(x) })];
                }
                if odd == 1 {
                    let folded = |l: usize| {
                        let (mut s, w) = (W8::zero(), &words[(8 * grp + l) * ws + (ga << (b + 1))..]);
                        e.iter().zip(w.chunks(8)).for_each(|(x, k)| s.fmak_sum(*x, unsafe { V::load_n(k.as_ptr(), k.len()) }));
                        s.sum()
                    };
                    c[0] = [F8::zero(), F8::from_fn(folded)];
                }
                for i in (0..gb - ga).step_by(2) {
                    let (p, d) = two(c, i, gb - ga);
                    s[0].fma(p[0], p[1]);
                    s[1].fma(d[0], d[1]);
                }
            }
            s.map(|w| w.sum())
        }));
        let (u, m) = (fold1(&gram, r), n / 2);
        gram = (0..m * m)
            .map(|i| (u[2 * (i / m) * m + i % m], u[(2 * (i / m) + 1) * m + i % m]))
            .map(|(a, c)| a + r * (a + c))
            .collect();
    }
    let comb = eq_table(&theta, F::ONE);
    let (mut f, mut a) = (vec![F::ZERO; 1 << m0], vec![F::ZERO; 1 << m0]);
    for ((c, a), f) in aw.chunks(room).zip(a.chunks_mut(8)).zip(f.chunks_mut(8)) {
        c[0][0].store(a);
        c[0][1].store(f);
    }
    drop(aw);
    // the ring switch's weight at a position is a GF(2)-linear map of eq(ell, low bits) b(u)
    let kj: Vec<F> = (0..64).map(|j| (0..nr).fold(F::ZERO, |s, q| s + comb[q] * ee[q][j])).collect();
    let unit = |i: usize| F(std::array::from_fn(|l| ((i / 64 == l) as u64) << (i % 64)));
    let image = |i: usize| kj.iter().fold((F::ZERO, unit(i)), |(s, e), k| (s + e * *k, e.sq())).0;
    let (phi, el) = (LinMap::new(&(0..192).map(image).collect::<Vec<_>>()), eq_table(&ell[..lo], F::ONE));
    for (p, a) in a.iter_mut().enumerate() {
        *a += phi.elem(&(el[p & ((1 << lo) - 1)] * eb[p >> lo]));
    }
    if zk {
        let span: Vec<F> = comb[..16].iter().flat_map(|e| (0..64).map(move |i| e.mulk(1 << i))).collect();
        let l3 = ch.send(&[dot(&f, &pads.weight), dot(g, &a)]);
        need(!(l3 * comb[star_row]).is_zero() && rank_f2(&span) == 192)?;
        f.iter_mut().zip(g).for_each(|(f, g)| *f += l3 * *g);
        a.iter_mut().for_each(|a| *a *= l3);
        a.iter_mut().zip(&pads.weight).for_each(|(a, w)| *a += *w);
    }
    ch.lap("rows");
    let mut open0 = |xs: &[u64]| xs.iter().zip(open_columns(&msg, leaves.w, m0, xs)).map(|(x, c)| leaves.dress(*x, &c)).collect();
    openings(&mut ch, sh, f, a, cm, &mut open0)?;
    Ok(ch.p)
}

/// n sum rounds on the product of a and f; the challenges 0 and 1 are not answered.
fn rounds(ch: &mut Ch, a: &mut Vec<F>, f: &mut Vec<F>, n: usize) -> Result<Vec<F>, Stop> {
    let mut round = |_| {
        let r = ch.send(&sum_msg(a, f));
        (*a, *f) = (fold1(a, r), fold1(f, r));
        need(!r.is_zero() && r != F::ONE).map(|_| r)
    };
    (0..n).map(&mut round).collect()
}
/// The rows of the multipliers z_i, w of them: entry i at position p is xi_p alpha_p^i.
pub(crate) fn multipliers(seeds: &[u64], w: usize) -> Vec<V> {
    let mut z = vec![V::zero(); w / 8 * (seeds.len() / 2).next_multiple_of(2)];
    for (o, s) in as_words_mut(&mut z).chunks_mut(w).zip(seeds.chunks(2)) {
        o[0] = s[0];
        for i in 1..w {
            o[i] = kmul(o[i - 1], s[1]);
        }
    }
    z
}
/// Grinds on w, sends it with the nonce, and reads the points and the powers gamma, gamma^2, .. of test l.
pub(crate) fn test(ch: &mut Ch, lv: Level, w: &[u64]) -> Result<(Vec<u64>, Vec<F>), Stop> {
    let nonce = ch.tr.grind(w, lv.g, ch.start).ok_or(Unlucky)?;
    ch.words(&[w, &[nonce]].concat());
    ch.lap("grind");
    let n = lv.coins();
    let c = ch.tr.squeeze(n + 3);
    Ok((lv.points(&c), powers(F::at(&c[n..]), lv.t + 1)[1..].to_vec()))
}
pub(crate) fn send_columns(ch: &mut Ch, lv: Level, cm: &Commit, xs: &[u64], cols: &[Vec<u64>]) {
    let (tops, path) = lv.digests();
    ch.p.extend(cm.nodes.last().unwrap()[..tops].concat());
    for (x, c) in xs.iter().zip(cols) {
        ch.p.extend(c);
        cm.path(*x, path, &mut ch.p);
    }
}
/// sum_j g[j] tensor(xs[j], m)
fn point_weights(lv: Level, shift: usize, xs: &[u64], g: &[F], m: usize) -> Vec<F> {
    if lv.draw == Draw::Strata && lv.d >= shift {
        return weights(xs, g, m, lv.d - shift);
    }
    any_weights(xs, g, m)
}
/// The openings, from the claim <a, f> on the folded row of level 0. open0 gives the stored columns of that level.
pub fn openings(
    ch: &mut Ch,
    sh: &Shape,
    mut f: Vec<F>,
    mut a: Vec<F>,
    mut cm: Commit,
    open0: &mut dyn FnMut(&[u64]) -> Vec<Vec<u64>>,
) -> Result<(), Stop> {
    if sh.row.is_some() {
        return crate::word::prove(ch, sh, f, a, cm, open0);
    }
    let (mut msg, mut seeds, mut g1) = (vec![], vec![], vec![]);
    for l in 0..sh.last() {
        // O_l
        let (lv, next, m, nf) = (sh.lv[l], sh.lv[l + 1], sh.m(l), sh.dim(l + 1));
        let (k, w) = (next.k, 3 << next.k);
        f.resize(f.len().max(nf + 1 << k), F::ZERO);
        let rows = message(&words_of(&f)[..w * nf.next_multiple_of(2)], w);
        let c = commit_level(&rows, &Leaves::plain(sh, l + 1, &ch.tr.trees), m - k, &next);
        ch.words(&c.root);
        // eight rows of 2^k entries a vector
        let across = |v: &[F], n: usize, i: usize| {
            F8::from_fn(|j| if (i >> k << 3) + j < n { v[((i >> k << 3) + j << k) + (i & ((1 << k) - 1))] } else { F::ZERO })
        };
        let mut t8: Vec<[F8; 2]> = (0..nf.div_ceil(8) << k).map(|i| [across(&a, nf, i), across(&f, nf, i)]).collect();
        // Weights of rank one are summed over the positions first: pairs (weights on the row index, values of the rows).
        let (mut wa, mut wf, mut at_zeta) = (vec![], vec![], vec![]);
        let sent = if let Some(p) = sh.pinned(l + 1) {
            seeds = ch.tr.squeeze(2 * p.rho)[..2 * p.rho].to_vec();
            let mp = lg(sh.k1());
            let (ez, ef) = (evals(&multipliers(&seeds, w), w / 8, mp), evals(&rows, w / 8, mp));
            let at = |(z, f): (&[V], &[V])| {
                kred(z.iter().zip(f).fold(V::zero(), |s, (x, y)| s.xor3(x.clmul::<0>(*y), x.clmul::<0x11>(*y))).fold128())
            };
            g1 = ez.chunks(w / 8).zip(ef.chunks(w / 8)).map(at).collect();
            intt(&mut g1, 0);
            g1.truncate(sh.k1());
            g1.clone()
        } else {
            let zeta = ch.tr.challenge();
            (wa, at_zeta) = (basis_at(zeta, k), basis_at(sigma(zeta, k), m - k));
            let mut s = vec![W8::zero(); 1 << k];
            for (c, z) in t8.chunks(1 << k).zip(F8::pack(&at_zeta)) {
                s.iter_mut().zip(c).for_each(|(s, c)| s.fma(c[1], z));
            }
            wf = s.iter().map(|x| x.sum()).collect();
            dot(&wa, &wf).0.to_vec()
        };
        ch.lap("next level");
        let (xs, gp) = test(ch, lv, &sent)?;
        let cols = if l == 0 { open0(&xs) } else { open_columns(&msg, sh.width(l), m, &xs) };
        send_columns(ch, lv, &cm, &xs, &cols);
        let skip = !at_zeta.is_empty() as usize;
        wa.iter_mut().for_each(|e| *e *= gp[0]);
        let x1: Vec<u64> = xs.iter().map(|x| x >> k).collect();
        for ((x, c), g) in xs.iter().zip(open_columns(&rows, w, m - k, &x1)).zip(&gp[skip..]) {
            wa.extend(tensor(*x, k).iter().map(|t| g.mulk(*t)));
            wf.extend(elems(&c));
        }
        let mut theta = vec![];
        for b in 0..k {
            let (mut s, h) = ([W8::zero(); 2], sum_msg(&wa, &wf));
            for p in t8.chunks(2 << b) {
                let (p, q) = (p[0], p[1 << b]);
                s[0].fma(p[0], p[1]);
                s[1].fma(p[0].add(q[0]), p[1].add(q[1]));
            }
            let r = ch.send_fold(&[h[0] + s[0].sum(), h[1] + s[1].sum()], sh.gf)?;
            need(!r.is_zero() && r != F::ONE)?;
            theta.push(r);
            (wa, wf) = (fold1(&wa, r), fold1(&wf, r));
            for p in t8.chunks_mut(2 << b) {
                p[0] = [0, 1].map(|i| p[0][i].fold(p[1 << b][i], F8::all(&r)));
            }
        }
        // the weights go on past the rows in use
        let (e, rest) = (eq_table(&theta, F::ONE), a[nf << k..].to_vec());
        f = t8.chunks(1 << k).flat_map(|c| c[0][1].un()).take(nf).collect();
        a = t8.chunks(1 << k).flat_map(|c| c[0][0].un()).take(nf).chain(rest.chunks(1 << k).map(|c| dot(c, &e))).collect();
        a.iter_mut().zip(point_weights(lv, k, &x1, &wa[skip..], m - k)).for_each(|(e, u)| *e += u);
        a.iter_mut().zip(&at_zeta).for_each(|(e, t)| *e += wa[0] * *t);
        (cm, msg) = (c, rows);
        ch.lap("open");
    }
    let (l, m) = (sh.last(), sh.m(sh.last()));
    let (lv, w) = (sh.lv[l], sh.width(l));
    let mut open = |xs: &[u64]| if l == 0 { open0(xs) } else { open_columns(&msg, w, m, xs) };
    let row = message(words_of(&f[..sh.nfin]), 3);
    f.resize(1 << m, F::ZERO);
    let Some(p) = sh.pin else {
        // without the polynomial-multiplier test, the last row is sent
        let (xs, gp) = test(ch, lv, words_of(&f[..sh.nfin]))?;
        send_columns(ch, lv, &cm, &xs, &open(&xs));
        a.iter_mut().zip(point_weights(lv, 0, &xs, &gp, m)).for_each(|(e, u)| *e += u);
        return rounds(ch, &mut a, &mut f, m).map(|_| ());
    };
    // P1
    let (mp, mm) = (sh.mp(), p.mm);
    let io: Vec<F> = rounds(ch, &mut a, &mut f, mm)?.iter().map(|r| (F::ONE + *r).inv()).collect();
    let zeta = ch.send(&f[..sh.nfin >> mm]);
    need(zeta.0[2] != 0)?;
    let cz = coordinates(zeta);
    let value = |(x, v): (usize, &V)| {
        let u = io.iter().enumerate().fold(F::at(&v.words()), |s, (b, i)| s * (*i + F::k(omega(x as u64 >> b))));
        let (e, y) = (cz.map(|r| kmul(r[0], u.0[0]) ^ kmul(r[1], u.0[1]) ^ kmul(r[2], u.0[2])), omega(x as u64 >> mm));
        e[0] ^ kmul(y, e[1] ^ kmul(y, e[2]))
    };
    let mut g2: Vec<u64> = evals(&row, 1, mp).iter().enumerate().map(value).collect();
    intt(&mut g2, 0);
    g2.truncate(sh.k2());
    // P2
    let (xs, gp) = test(ch, lv, &g2)?;
    let cols = open(&xs);
    send_columns(ch, lv, &cm, &xs, &cols);
    // P3
    let (lw, na) = (lg(w), mp - mm);
    let zc = columns(&multipliers(&seeds, 1 << lw), 1 << lw, &xs.iter().map(|&x| tensor(x, lg(p.rho))).collect::<Vec<_>>());
    let pair = |(j, i): (usize, usize)| (gp[j].mulk(cols[j].get(i).copied().unwrap_or(0)), F::k(zc[j][i]));
    let (mut u, mut z): (Vec<F>, Vec<F>) = (0..lv.t << lw).map(|i| pair((i >> lw, i & ((1 << lw) - 1)))).unzip();
    let ri = rounds(ch, &mut u, &mut z, lw)?;
    let pi = ri.iter().fold(F::ONE, |s, x| s * *x);
    let (t1, t2) = (point_weights(lv, 0, &xs, &gp, mp), point_weights(lv, 0, &xs, &u, mp));
    let cj = |s: &[u64]| ri.iter().fold((F::k(s[0]), s[1]), |(v, a), r| (v * (F::ONE + *r + r.mulk(a)), kmul(a, a))).0;
    let cj: Vec<F> = seeds.chunks(2).map(cj).collect();
    a.resize(1 << na, F::ZERO);
    f.resize(1 << na, F::ZERO);
    f.iter_mut().for_each(|e| *e *= pi);
    // the index p' + mu p'', with p'' running fastest
    let order = (0..1 << mp).map(|i: usize| (i >> na) + ((i & ((1 << na) - 1)) << mm));
    for i in order.clone() {
        a.push(t1[i]);
        f.push(pi * F([*g1.get(i).unwrap_or(&0), *g2.get(i).unwrap_or(&0), 0]));
    }
    for i in order {
        a.push(t2[i]);
        f.push(*cj.get(i).unwrap_or(&F::ZERO));
    }
    rounds(ch, &mut a, &mut f, na)?;
    ch.lap("last\n");
    Ok(())
}
