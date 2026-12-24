//! The rounds of G.3 and the compilation of G.6. The verifier does not stop at a failed check: it returns the amount
//! by which each check fails, so that another verifier can be compared with it on any string of words.
use crate::{blake::*, field::*, matrices::*, shape::*, wide};
use std::sync::OnceLock;

/// The tree key, the transcript key and the first state.
#[derive(Clone, Copy)]
pub struct Keys { pub tree: Digest, pub transcript: Digest, pub start: Digest }
const KEY_CONTEXT: &str = "pq shielded test proof keys";
impl Keys {
    fn from(material: &[u64], start: Digest) -> Keys {
        let k = derive_key(KEY_CONTEXT, material).block(0);
        Keys { tree: k[..4].try_into().unwrap(), transcript: k[4..].try_into().unwrap(), start }
    }
    /// G.6: the keys hash the tag and the registry's digest.
    pub fn registry(gen: u64, dom: u64, rank: u64, key: Digest) -> Keys {
        Keys::from(&[&[1 << 54 | gen << 40 | dom << 32 | rank << 12], &key[..]].concat(), key)
    }
    /// The hash-node design's form: the keys hash three words.
    pub fn words(gen: u64, dom: u64, rank: u64, key: Digest) -> Keys { Keys::from(&[gen, dom, rank], key) }
    /// The cell design's form: the keys hash the tag alone, and the level is below 16.
    pub fn cell(dom: u64, level: u64, key: Digest) -> Keys { Keys::from(&[1 << 54 | dom << 32 | level << 28], key) }
}
fn class(key: &Digest, i: usize) -> Digest {
    static C: OnceLock<Vec<Digest>> = OnceLock::new();
    let c = C.get_or_init(|| (0..1024).map(|i| derive_key("pq shielded test proof class", &[i]).digest()).collect())[i];
    std::array::from_fn(|j| key[j] ^ c[j])
}

/// Where the four hints come from.
#[derive(Clone, Copy)]
pub enum Hints<'a> {
    /// Inputs, as inside a circuit.
    Given([F; 4]),
    /// Sums over the entries of the matrices; the other weights are evaluated at the last point by their product forms.
    Summed(&'a Matrices),
    /// As above, but every weight is an explicit table that is folded round by round.
    Tables(&'a Matrices),
}
#[derive(Clone, Default)]
pub struct Options {
    /// Return at the first failed test of grinding or of a root.
    pub stop_early: bool,
    /// Answer the transcript's call on this input (state and message) with this digest.
    pub programmed: Option<(Vec<u64>, Digest)>,
    /// Checks to leave out, by name: "grinding", "roots", "pin", "closing", "nonzero", "gates".
    pub without: Vec<&'static str>,
}

/// What a run leaves. The challenges have the names of Appendix G.
#[derive(Clone, Default)]
pub struct Run {
    pub length_ok: bool, pub finished: bool,
    /// For each level, the grinding bits, and the XOR of the computed root with the claimed one.
    pub grinding: Vec<u64>, pub roots: Vec<Digest>,
    /// Values that must not be zero, in the order in which they arise.
    pub nonzero: Vec<(&'static str, F)>,
    /// The two sides of the test of g2 against h, and of the last equation, added.
    pub pin: F, pub closing: F,
    /// Wide shapes: the two sides of the test in W5, added; the point r_g; the weights wb.
    pub gates: F, pub gate: Vec<F>, pub wb: Vec<F>,
    pub hints: [F; 4],
    pub rho: F, pub x1: Vec<F>, pub gamma: F, pub xq: Vec<F>, pub r: Vec<F>, pub mu: F, pub z: F, pub s6: F, pub xz: Vec<F>,
    pub lambda: [F; 3], pub alpha: F, pub rs: Vec<F>, pub rl: Vec<F>, pub sums: Vec<F>, pub sigma: [F; 2], pub rows: Vec<F>,
    /// The factors of the 32 glue matrices, and the point that the folds reach: word coordinates, then block coordinates.
    pub factors: Vec<F>, pub point: Vec<F>,
    /// The challenges of the levels' sum rounds on the position, and those on i at a pinned level.
    pub rp: Vec<F>, pub ri: Vec<F>, pub ra: Vec<F>,
    pub indices: Vec<Vec<u64>>,
    /// The claim before the message (e0, e2), the input of that message's call, its answer and its place in the proof.
    pub theta: F, pub mask_call: (Vec<u64>, Digest), pub mask_offset: usize,
    /// Omega_1, with Hints::Tables.
    pub omega1: Vec<F>,
    /// The words of the proof that the transcript absorbs, as ranges.
    pub absorbed: Vec<(usize, usize)>,
    pub state: Digest, pub steps: usize, pub most_drawn: usize, pub queries: usize,
    without: Vec<&'static str>,
}
impl Run {
    pub fn accepts(&self) -> bool { self.accepts_without(&self.without) }
    /// The verdict with the named checks left out.
    pub fn accepts_without(&self, without: &[&str]) -> bool {
        let on = |n| !without.contains(&n);
        self.length_ok && self.finished
            && (!on("grinding") || self.grinding.iter().all(|g| *g == 0))
            && (!on("roots") || self.roots.iter().all(|d| *d == [0; 4]))
            && (!on("nonzero") || self.nonzero.iter().all(|x| !x.1.is_zero()))
            && (!on("gates") || self.gates.is_zero())
            && (!on("pin") || self.pin.is_zero())
            && (!on("closing") || self.closing.is_zero())
    }
}

struct Channel<'a> { proof: &'a [u64], at: usize, keys: Keys, state: Digest, last: Output, step: usize, options: &'a Options, input: Vec<u64>, absorbed: Vec<(usize, usize)>, most: usize }
impl Channel<'_> {
    fn read(&mut self, n: usize) -> Vec<u64> {
        self.at += n;
        (self.at - n..self.at).map(|i| *self.proof.get(i).unwrap_or(&0)).collect()
    }
    fn absorb(&mut self, w: &[u64]) {
        for part in w.chunks(124) {
            self.step += 1;
            self.input = [&self.state[..], part].concat();
            self.last = keyed(&class(&self.keys.transcript, self.step), &self.input);
            self.state = match &self.options.programmed { Some((x, y)) if *x == self.input => *y, _ => self.last.digest() };
        }
    }
    fn words(&mut self, n: usize) -> Vec<u64> {
        self.absorbed.push((self.at, self.at + n));
        let w = self.read(n);
        self.absorb(&w);
        w
    }
    fn elements(&mut self, n: usize) -> Vec<F> { self.words(3 * n).chunks(3).map(F::at).collect() }
    fn challenge(&self) -> F { F::at(&self.state) }
    /// The state, then whole output blocks from 1 on.
    fn draw(&mut self, n: usize) -> Vec<u64> {
        self.most = self.most.max(n);
        let mut w = self.state.to_vec();
        for b in 1.. { if w.len() >= n { break; } w.extend(self.last.block(b)); }
        w.truncate(n);
        w
    }
}

/// The claim, with the weights of the pads that it has picked up.
struct Claim { c: F, zk: bool, g: [F; 256], next_g: usize, w: Vec<F>, idle: F }
impl Claim {
    /// The next G-pad: 97 to 127, 191 to 255, then 63 downward.
    fn pad(&mut self, weight: F) {
        if !self.zk { return; }
        let n = self.next_g;
        self.g[if n < 31 { 97 + n } else if n < 96 { 160 + n } else { 159 - n }] += weight;
        self.next_g += 1;
    }
    fn sum_round(&mut self, ch: &mut Channel, padded: bool) -> F {
        let h = ch.elements(2);
        let x = ch.challenge();
        self.c = h[0] + x * (self.c + h[1]) + x * x * h[1];
        if padded {
            for e in self.g.iter_mut() { *e *= x; }
            self.pad(F::ONE);
            self.pad(x + x * x);
        }
        x
    }
}
/// An eq round: the challenge, the amount added, and the weight of each coefficient.
fn eq_round(ch: &mut Channel, degree: usize, r: F) -> (F, F, Vec<F>) {
    let h = ch.elements(degree);
    let x = ch.challenge();
    let w: Vec<F> = (1..=degree).map(|i| r + x.pow(i)).collect();
    (x, inner(&h, &w), w)
}
fn squares(x: F, n: usize) -> Vec<F> { (0..n).map(|i| x.frob(i)).collect() }
fn powers(x: F, n: usize) -> Vec<F> { let mut p = vec![F::ONE]; for i in 0..n { p.push(p[i] * x); } p }

/// W0 to W5. Returns the factors of the families and the powers of alpha.
fn wide_front(sh: &Shape, ch: &mut Channel, cl: &mut Claim, o: &mut Run) -> (Vec<F>, Vec<F>) {
    let (ln, tiles) = (sh.lanes, sh.nb - 11);
    let (second, keys) = (F::at(&ch.last.block(1)), [&ch.last.block(2)[..4], &ch.last.block(3)[..4]].concat());
    ch.most = ch.most.max(24);
    o.r = fixed();
    o.r.extend(squares(second, sh.ng()));
    o.mu = second.frob(sh.ng());
    let (mut glue, mut xi) = (F::ZERO, vec![]);
    for r in &o.r[3..] { let (x, add, _) = eq_round(ch, 2, *r); glue += add; xi.push(x); }
    o.xz = [&xi[..3], &xi].concat();
    let mut y = ch.elements(7);
    y.push((0..7).map(|j| y[j].frob(7 - j)).sum());
    o.gamma = ch.challenge();
    let mut h = ch.elements(765);
    h.insert(255, inner(&y, &powers(o.gamma, 7)));
    o.z = ch.challenge();
    let s = subspace(o.z, 10);
    o.nonzero.push(("s8", s[8]));
    let (mut t, mut x) = (inner(&h, &basis_table(&s)), vec![]);
    for _ in 0..sh.nb + 4 {
        let m = ch.elements(3);
        let r = ch.challenge();
        t = m[0] + r * (t + m[1] + m[2]) + r * r * m[1] + r * r * r * m[2];
        x.push(r);
    }
    let re = [&x[tiles..=tiles], &x[..tiles]].concat();
    o.gate = x[tiles + 1..].iter().rev().copied().collect();
    let v = ch.elements(5 + 2 * ln);
    let lag = wide::lagrange(o.z);
    o.gates = t + wide::weight(o.rho, &keys, o.gamma, &lag, &re, &o.gate) * (v[0] * v[1] + v[2]);
    o.wb = wide::block_weights(&re, &lag);
    o.alpha = ch.challenge();
    let al = powers(o.alpha, 3 * ln + 6);
    let mu: Vec<F> = powers(o.mu, ln + 1).iter().map(|m| *m * al[3 * ln + 6]).collect();
    cl.c = v[2] + al[1] * v[0] + al[2] * v[1] + mu[0] * glue;
    for l in 1..ln + 2 { cl.c += mu[l] * v[2 * l + 1] * v[2 * l + 2] + al[3 * l] * v[2 * l + 1] + al[3 * l + 1] * v[2 * l + 2]; }
    (mu, al)
}
fn fixed() -> Vec<F> { (0..6).map(|b| { let v = 1u64 << (1 << b); F::k(kmul(v, kinv(1 ^ v))) }).collect() }

/// X1 to X3 and N0 to N4. Returns the factors of the families and the powers of alpha.
fn narrow_front(sh: &Shape, ch: &mut Channel, cl: &mut Claim, o: &mut Run) -> (Vec<F>, Vec<F>) {
    let (nb, ng, ln, zk, one) = (sh.nb, sh.ng(), sh.lanes, sh.zk, F::ONE);
    // the product lane
    let (mut lane_claim, mut pi, mut fresh, mut ex) = (F::ZERO, o.rho, ng, 0);
    let mut lane_pads = [0; 2];
    if let Some(e) = sh.lane() {
        ex = e.saturating_sub(ng);
        let mut c1 = F::ZERO;
        for r in squares(o.rho, e) { let (x, add, w) = eq_round(ch, 5, r); c1 += add; cl.w.extend(w); o.x1.push(x); }
        let m = ch.elements(10);
        o.gamma = ch.challenge();
        let bar = squares(o.gamma, 5);
        let side = |s: usize| (0..5).map(|j| m[2 * j + s]).product::<F>();
        lane_claim = (0..16).map(|j| eq(&bar[..4], j) * m[if j < 8 { j } else { 8 + j % 2 }]).sum::<F>() + bar[4] * (c1 + side(0) + side(1));
        for w in &mut cl.w[18..] { *w *= bar[4]; }
        for r in bar[..4].iter().chain(&o.x1[..ex]) { let (x, add, w) = eq_round(ch, 8, *r); lane_claim += add; cl.w.extend(w); o.xq.push(x); }
        lane_pads = [18, cl.w.len()];
        (pi, fresh) = (*o.xq.last().unwrap(), ng.saturating_sub(e));
    }
    // N0
    o.r = fixed();
    o.r.extend(&o.x1[ex..]);
    o.r.extend(squares(pi, fresh));
    o.mu = pi.frob(fresh);
    let mu = powers(o.mu, ln + 2);
    let mu_lane = if sh.lane().is_some() { mu[ln + 2] } else { F::ZERO };
    for w in &mut cl.w[lane_pads[0]..lane_pads[1]] { *w *= mu_lane; }
    // N1
    let h = ch.elements(63);
    o.z = ch.challenge();
    o.s6 = subspace(o.z, 7)[6];
    o.nonzero.push(("s6", o.s6));
    let zp = powers(o.z, 62);
    cl.c = o.s6 * inner(&h, &zp) + mu_lane * lane_claim;
    if zk { for i in 0..63 { cl.g[128 + i] = o.s6 * zp[i]; } }
    // N2
    for b in 0..nb + 8 {
        let merged = (6..6 + o.x1.len() - ex).contains(&b);
        let (x, add, w) = eq_round(ch, if merged { 8 } else { 2 }, o.r[b]);
        cl.c += add;
        cl.pad(w[0]);
        cl.pad(w[1]);
        if merged { cl.w.extend(&w[2..]); o.xq.push(x); }
        o.xz.push(x);
    }
    // N3
    if zk {
        let h = ch.elements(2);
        let l = ch.challenge();
        cl.c += l * h[0] + l * l * h[1];
        cl.pad(l);
        cl.pad(l * l);
        o.lambda[0] = l;
    }
    // N4
    let v = ch.elements(2 * (ln + 2) + if sh.lane().is_some() { 9 } else { 0 });
    o.alpha = ch.challenge();
    let al = powers(o.alpha, 3 * ln + 14);
    for l in 0..ln + 2 {
        let e = if l == 0 { [1, 2] } else { [3 * l, 3 * l + 1] };
        cl.c += mu[l] * v[2 * l] * v[2 * l + 1] + al[e[0]] * v[2 * l] + al[e[1]] * v[2 * l + 1];
        for i in e { cl.pad(o.lambda[0] * al[i]); }
    }
    if sh.lane().is_some() {
        o.nonzero.push(("1 + alpha", one + o.alpha));
        let s = &v[2 * (ln + 2)..];
        cl.c += mu_lane * (0..4).map(|j| s[2 * j] * s[2 * j + 1] + s[8]).product::<F>() + inner(s, &al[3 * ln + 6..]);
    }
    (mu, al)
}

pub fn run(sh: &Shape, keys: Keys, x: &[u64; 7], proof: &[u64], hints: Hints, options: &Options) -> Run {
    let (nb, ln, k0, lo, zk, one) = (sh.nb, sh.lanes, sh.k0(), sh.lo(), sh.zk, F::ONE);
    let mut o = Run { without: options.without.clone(), ..Default::default() };
    let ch = &mut Channel { proof, at: 0, keys, state: keys.start, last: Output::default(), step: 0, options, input: vec![], absorbed: vec![], most: 0 };
    let mut cl = Claim { c: F::ZERO, zk, g: [F::ZERO; 256], next_g: 0, w: vec![F::ZERO; 18], idle: one };
    let statement = [&[1], &x[..]].concat();
    ch.absorb(&statement);

    // step 0
    let head = ch.words(4 + if zk { sh.rows + 10 } else { 0 });
    let (mut root, hankel) = (head[..4].to_vec(), head[4..].to_vec());
    o.rho = ch.challenge();

    let (mu, al) = if sh.wide() { wide_front(sh, ch, &mut cl, &mut o) } else { narrow_front(sh, ch, &mut cl, &mut o) };
    o.factors = vec![F::ZERO; 32];
    for l in 1..=ln { o.factors[4 * (l - 1)..4 * l].copy_from_slice(&[al[3 * l], al[3 * l + 1], mu[l], al[3 * l + 2]]); }
    for i in 0..8 {
        let (e, d) = (eq(&o.xz[3..6], i), eq(&o.r[3..6], i).inv());
        o.factors[16 + i] = al[3 * ln + 3] * e * d;
        o.factors[24 + i] = al[3 * ln + 4] * e;
        if i == 0 { o.factors[8] = mu[ln + 1] * e * d; }
    }
    let factors: [F; 32] = o.factors[..].try_into().unwrap();
    // L1
    let public = al[3 * ln + 5];
    cl.c += public * extension(&statement.iter().map(|w| F::k(*w)).collect::<Vec<_>>(), &o.xz[..3]);
    o.rs = if sh.region.is_some() { (0..nb).map(|_| cl.sum_round(ch, true)).collect() } else { o.xz[8..].to_vec() };
    o.rl = (0..8).map(|_| cl.sum_round(ch, true)).collect();
    cl.idle = o.rl.iter().chain(if sh.region.is_some() { &o.rs[..] } else { &[] }).copied().product();
    // L2
    if zk {
        let h = ch.elements(1);
        o.lambda[1] = ch.challenge();
        cl.c += o.lambda[1] * h[0];
        cl.pad(o.lambda[1]);
    }
    // L3
    o.sums = ch.elements(64);
    o.sigma = [ch.challenge(), F::at(&ch.last.block(1))];
    ch.most = ch.most.max(7);
    let s = sh.region.map_or(0, |r| r.s);
    let p: Vec<F> = squares(o.alpha, 4).into_iter().map(|a| a * (one + a).inv()).collect();
    o.hints = match hints {
        Hints::Given(h) => h,
        Hints::Summed(m) | Hints::Tables(m) => [
            if sh.wide() { wide::v1(&o.gate, o.alpha, &o.rl, &o.sums) } else { v1(o.z, &o.xz, o.alpha, &o.rl, &o.sums) }, F::ZERO,
            if s > 0 { m.region.as_ref().unwrap().v3(o.z, &o.xz[..8 + s], o.alpha, &o.rs[..s], &o.rl, &o.sums) } else { F::ZERO },
            if sh.lane().is_some() { m.region.as_ref().unwrap().v4(&p, &o.xq, &o.rs[..s], &o.rl, &o.sums) } else { F::ZERO },
        ],
    };
    cl.c += if let Some(r) = sh.region {
        let (a, b) = (eq_table(&o.xz[8..8 + s]), eq_table(&o.rs[..s]));
        let above: F = (s..nb).map(|b| one + o.rs[b]).product();
        let psi3 = above * (s..nb).map(|b| one + o.xz[8 + b]).product::<F>();
        let psi1 = eq_points(&o.xz[8..], &o.rs) + psi3 * inner(&a[r.b0..r.b1], &b[r.b0..r.b1]);
        let psi4 = al[3 * ln + 6] * above * squares(o.alpha, 4).into_iter().map(|a| one + a).product::<F>();
        psi1 * o.hints[0] + psi3 * o.hints[2] + if r.e.is_some() { psi4 * o.hints[3] } else { F::ZERO }
    } else { o.hints[0] };
    let mut t = o.sums.clone();
    for j in 0..64 {
        cl.c += o.sigma[j / 32].frob(j) * t.iter().enumerate().map(|(i, e)| e.scale(1 << i)).sum::<F>();
        for e in &mut t { *e = e.square(); }
    }
    // L4
    o.rows = (0..k0).map(|_| cl.sum_round(ch, true)).collect();
    if zk {
        (o.theta, o.mask_offset) = (cl.c, ch.at);
        let e = ch.elements(2);
        let l = ch.challenge();
        o.mask_call = (ch.input.clone(), ch.state);
        cl.c = e[0] + l * cl.c + l * l * e[1];
        o.lambda[2] = l;
    }
    let front = Front { sh, run: o.clone(), g: cl.g, w: cl.w.clone(), idle: cl.idle, public };

    // the levels
    let mut row_weights = eq_table(&o.rows);
    let mut added: Vec<(usize, Vec<(F, F)>)> = vec![]; // rounds done so far; (factor, point) of each vector added to Omega
    let (mut seeds, mut g1, mut g2, mut last_row, mut columns, mut gammas) = (vec![], vec![], vec![], vec![], vec![], vec![]);
    for (l, lv) in sh.levels.iter().enumerate() {
        let (last, mut extra, mut next_root, mut theta, mut zeta) = (l == sh.last(), vec![], vec![], vec![], F::ZERO);
        let pinned = sh.pin.filter(|_| last);
        let message = if !last {
            next_root = ch.words(4);
            if let Some(p) = sh.pin.filter(|_| l + 1 == sh.last()) {
                seeds = ch.draw(2 * p.seeds);
                sh.pinned_sizes().0
            } else { zeta = ch.challenge(); 3 }
        } else if let Some(p) = pinned {
            theta = (0..p.mm).map(|_| cl.sum_round(ch, false)).collect();
            for x in &theta { o.nonzero.extend([("round", *x), ("1 + theta", one + *x)]); }
            o.rp.extend(&theta);
            last_row = ch.elements(sh.k >> p.mm);
            zeta = ch.challenge();
            o.nonzero.push(("zeta_2", F::k(zeta.0[2])));
            sh.pinned_sizes().1
        } else { 3 * sh.k };
        let mut m = ch.words(message + 1);
        m.pop();
        if let Some(p) = pinned {
            let (mu, xs) = (1 << p.mm, basis_table(&subspace(zeta, sh.pinned_sizes().2 - p.mm + 1)));
            let top: F = m.iter().skip(mu - 1).step_by(mu).zip(&xs).map(|(g, x)| x.scale(*g)).sum();
            o.pin = theta.iter().map(|x| one + *x).product::<F>() * top + inner(&last_row, &xs);
            g2 = m;
        } else if last { last_row = m.chunks(3).map(F::at).collect(); }
        else if sh.pin.is_some() && l + 1 == sh.last() { g1 = m; }
        else { extra.push((F::at(&m), zeta)); }
        // Q(l)
        let n = (lv.g + lv.t * lv.d).div_ceil(64);
        let w = ch.draw(n + 3);
        let bits = |from: usize, len: usize| (0..len).fold(0u64, |s, i| s | (w[(from + i) / 64] >> ((from + i) % 64) & 1) << i);
        o.grinding.push(bits(0, lv.g));
        if options.stop_early && !options.without.contains(&"grinding") && bits(0, lv.g) != 0 { return o; }
        let gamma = F::at(&w[n..]);
        let (mut tops, mut indices) = (vec![], vec![]);
        for j in 0..lv.t {
            let index = (j as u64) << lv.d | bits(lv.g + j * lv.d, lv.d);
            let column = ch.read(if l == 0 { sh.rows + 11 * zk as usize } else { 3 << lv.k });
            let mut node = keyed(&class(&keys.tree, 0), &[&column[..], &[(l as u64) << 40 | index]].concat()).digest();
            for i in 1..=lv.d {
                let sibling = ch.read(4);
                let pair = if index >> (i - 1) & 1 == 0 { [&node[..], &sibling].concat() } else { [&sibling, &node[..]].concat() };
                if i < lv.d { node = keyed(&class(&keys.tree, i), &pair).digest() } else { tops.extend(pair) }
            }
            let tau = F::k(omega(index));
            let value: F = if l > 0 { column.chunks(3).zip(&row_weights).map(|(e, w)| F::at(e) * *w).sum() } else {
                let (salt, coded) = column.split_at(8 * zk as usize);
                let u: Vec<u64> = coded.iter().enumerate().map(|(i, c)| salt.iter().enumerate().fold(*c, |s, (j, a)| s ^ kmul(hankel[i + j], *a))).collect();
                u[..sh.rows].iter().zip(&row_weights).map(|(e, w)| w.scale(*e)).sum::<F>() + if zk { o.lambda[2] * F::at(&u[sh.rows..]) } else { F::ZERO }
            };
            if let Some(p) = pinned {
                let s = subspace(tau, p.mm + 1);
                let nu = coordinates(zeta, value * theta.iter().zip(&s).map(|(t, s)| (one + *t).inv() + *s).product::<F>());
                let y = s[p.mm].0[0];
                extra.push((F::Y.scale(nu[0] ^ kmul(y, nu[1] ^ kmul(y, nu[2]))), tau));
                columns.push(column);
            } else { extra.push((value, tau)); }
            indices.push(index);
        }
        let computed = keyed(&class(&keys.tree, 31), &tops).digest();
        o.roots.push(std::array::from_fn(|i| computed[i] ^ root[i]));
        o.queries += lv.t * lv.d + 1;
        if options.stop_early && !options.without.contains(&"roots") && o.roots[l] != [0; 4] { return o; }
        o.indices.push(indices);
        root = next_root;
        let gp = powers(gamma, extra.len());
        cl.c += extra.iter().zip(&gp[1..]).map(|(e, g)| e.0 * *g).sum::<F>();
        if let Some(p) = pinned {
            o.ri = (0..log2_ceil(3 << lv.k)).map(|_| cl.sum_round(ch, false)).collect();
            o.ra = (p.mm..sh.pinned_sizes().2).map(|_| cl.sum_round(ch, false)).collect();
            o.nonzero.extend(o.ri.iter().chain(&o.ra).map(|x| ("round", *x)));
            o.rp.extend(&o.ra[..sh.m(l) - p.mm]);
            gammas = gp;
        } else {
            added.push((o.rp.len(), extra.iter().zip(&gp[1..]).map(|(e, g)| (*g, e.1)).collect()));
            let r: Vec<F> = (0..if last { sh.m(l) } else { sh.levels[l + 1].k }).map(|_| cl.sum_round(ch, false)).collect();
            o.nonzero.extend(r.iter().map(|x| ("round", *x)));
            o.rp.extend(&r);
            if last { o.ra = r } else { row_weights = eq_table(&r) }
        }
    }
    (o.length_ok, o.state, o.steps, o.most_drawn) = (ch.at == proof.len(), ch.state, ch.step, ch.most);
    o.absorbed = std::mem::take(&mut ch.absorbed);
    o.queries += ch.step;
    o.point = [&o.rp[..lo], &o.rows, &o.rp[lo..]].concat();
    if let Hints::Summed(m) | Hints::Tables(m) = hints { o.hints[1] = v2(m, &factors, &o.xz[6..], &o.point); }

    // Omega at the last point
    let mut weight = if let Hints::Tables(m) = hints {
        let mut omega = front.table(m);
        o.omega1 = omega.clone();
        let mut done = 0;
        for (from, vectors) in &added {
            for x in &o.rp[done..*from] { omega = fold_low(&omega, *x); }
            done = *from;
            for (factor, point) in vectors {
                for (w, x) in omega.iter_mut().zip(basis_table(&subspace(*point, o.rp.len() - done))) { *w += *factor * x; }
            }
        }
        extension(&omega, &o.rp[done..])
    } else {
        let mut w = front.at(&o.point, &o.rp, o.hints[1]);
        for (from, vectors) in &added {
            for (factor, point) in vectors {
                let r = &o.rp[*from..];
                w += *factor * subspace(*point, r.len()).iter().zip(r).map(|(s, x)| one + *x + *x * *s).product::<F>();
            }
        }
        w
    };
    o.closing = cl.c + if let Some(p) = sh.pin {
        // G.8(b)
        let (mu, mp) = (1 << p.mm, sh.pinned_sizes().2);
        for x in &o.ra[sh.m(sh.last()) - p.mm..] { weight *= one + *x; }
        let (pi, ei, ea): (F, _, _) = (o.ri.iter().copied().product(), eq_table(&o.ri), eq_table(&o.ra));
        let c: Vec<F> = seeds.chunks(2).map(|s| { let mut u = s[0]; ei.iter().map(|e| { let t = e.scale(u); u = kmul(u, s[1]); t }).sum() }).collect();
        let get = |v: &[u64], i: usize| *v.get(i).unwrap_or(&0);
        // sums over p'' for each p'
        let a: Vec<F> = (0..mu).map(|i| ea.iter().enumerate().map(|(j, e)| *e * F([get(&g1, i + mu * j), get(&g2, i + mu * j), 0])).sum()).collect();
        let b: Vec<F> = (0..mu).map(|i| ea.iter().enumerate().map(|(j, e)| *e * *c.get(i + mu * j).unwrap_or(&F::ZERO)).sum()).collect();
        pi * extension(&last_row, &o.ra) * weight + columns.iter().zip(&o.indices[sh.last()]).zip(&gammas[1..]).map(|((u, index), g)| {
            let s = subspace(F::k(omega(*index)), mp);
            let at: F = u.iter().zip(&ei).map(|(w, e)| e.scale(*w)).sum();
            let low = basis_table(&s[..p.mm]);
            *g * inner(&ea, &basis_table(&s[p.mm..])) * (pi * inner(&low, &a) + at * inner(&low, &b))
        }).sum::<F>()
    } else { extension(&last_row, &o.ra) * weight };
    o.finished = true;
    o
}

/// What fixes Omega_1.
struct Front<'a> { sh: &'a Shape, run: Run, g: [F; 256], w: Vec<F>, idle: F, public: F }
impl Front<'_> {
    /// Terms of Omega on single words, as (row, position, weight): star and the W-pads.
    fn singles(&self) -> Vec<(usize, usize, F)> {
        if !self.sh.zk { return vec![]; }
        let mut s = vec![(self.sh.star_row(), 96, self.run.lambda[1])];
        for (i, w) in self.w.iter().enumerate().filter(|x| !x.1.is_zero()) {
            for t in 0..3 { s.push((42 + 3 * (i % 2) + t, 97 + i / 2, self.idle * *w * F::Y.pow(t))); }
        }
        s.extend(self.dummies());
        s
    }
    /// The dummies' share of the slots' equations in N4: (dummy, slot, gate, equation).
    fn dummies(&self) -> Vec<(usize, usize, F)> {
        if self.sh.lane().is_none() { return vec![]; }
        let o = &self.run;
        let mut at: Vec<(usize, usize, usize)> = (0..10).map(|i| (0, i, (i < 2) as usize)).collect();
        at.push((0, 1, 0));
        at.extend((1..8).map(|slot| (slot, 0, 0)));
        at.iter().enumerate().flat_map(|(i, &(slot, gate, equation))| {
            let g: F = (0..16).filter(|j| gate == if *j < 8 { *j } else { 8 + j % 2 }).map(|j| eq(&o.xq[..4], j)).sum();
            let w = self.idle * o.alpha.pow(3 * self.sh.lanes + 6 + slot) * g * eq(&o.xq[4..], equation);
            (0..3).map(move |t| (42 + 3 * (i % 2) + t, 97 + i / 2, w * F::Y.pow(t)))
        }).collect()
    }
    /// Omega_1 entry by entry.
    fn table(&self, m: &Matrices) -> Vec<F> {
        let (sh, o) = (self.sh, &self.run);
        let (lo, zb) = (sh.lo(), sh.first_block());
        let mut omega = glue_weights(m, o.factors[..].try_into().unwrap(), &o.xz[6..], sh.nb);
        for i in 0..8 { omega[256 * zb + 168 + i] += self.public * eq(&o.xz[..3], i); }
        for w in &mut omega { *w *= self.idle; }
        let (ew, low) = (eq_table(&o.rl), eq_table(&o.rs[..5 - lo]));
        let eb = if sh.wide() { o.wb.clone() } else { eq_table(&o.rs) };
        for (v, w) in omega.iter_mut().enumerate() {
            let (b, j) = (v / 256, v % 256);
            let wt = if b >= zb { ew[j] * eb[b] } else if b >> (5 - lo) == 2 { o.lambda[1] * ew[j] * low[b % low.len()] } else { continue };
            let mut u = [wt * o.sigma[0], (wt * o.sigma[1]).frob(32)];
            for _ in 0..32 { *w += u[0] + u[1]; u = u.map(F::square); }
        }
        for (row, position, w) in self.singles() { omega[256 * (position >> lo) + (row << lo) + position % (1 << lo)] += w; }
        let er = eq_table(&o.rows);
        (0..omega.len() >> sh.k0()).map(|p| {
            let folded: F = er.iter().enumerate().map(|(row, e)| *e * omega[256 * (p >> lo) + (row << lo) + p % (1 << lo)]).sum();
            if sh.zk { o.lambda[2] * folded + *self.g.get(p).unwrap_or(&F::ZERO) } else { folded }
        }).collect()
    }
    /// The extension of Omega_1 at the point rp, where point is rp with the rows' challenges put in.
    fn at(&self, point: &[F], rp: &[F], v2: F) -> F {
        let (sh, o) = (self.sh, &self.run);
        let public = self.public * eq_points(&o.xz[..3], &point[..3]) * eq(&point[3..], (256 * sh.first_block() + 168) / 8);
        let mut w = self.idle * (v2 + public);
        if sh.wide() {
            let (e, mut word, mut block, mut sigma) = (eq_table(&point[8..]), o.rl.clone(), o.wb.clone(), o.sigma);
            for j in 0..64 {
                w += sigma[j / 32] * eq_points(&word, &point[..8]) * inner(&e, &block);
                for x in word.iter_mut().chain(&mut block).chain(&mut sigma) { *x = x.square(); }
            }
            return w;
        }
        // eq splits at the five low bits of the position with the row, and at the zone's end
        let (n1, n2) = (5 + sh.k0(), 8 + sh.k0());
        let mut a = [&o.rl[..], &o.rs].concat();
        let (mut zone, mut l2, mut sigma) = (eq(&a[n2..], 0), o.lambda[1], o.sigma);
        let point_zone = eq(&point[n2..], 0);
        for j in 0..64 {
            let mut high = eq_points(&a[n1..], &point[n1..]);
            if sh.zk { high += point_zone * (zone * eq_points(&a[n1..n2], &point[n1..n2]) + l2 * eq(&point[n1..n2], 2)); }
            w += sigma[j / 32] * high * eq_points(&a[..n1], &point[..n1]);
            for x in a.iter_mut().chain(&mut sigma).chain([&mut zone, &mut l2]) { *x = x.square(); }
        }
        if !sh.zk { return w; }
        let (er, ep) = (eq_table(&o.rows), eq_table(&rp[..8]));
        w += point_zone * self.singles().iter().map(|(row, position, u)| *u * er[*row] * ep[*position]).sum::<F>();
        o.lambda[2] * w + point_zone * inner(&self.g, &ep)
    }
}

/// Accept or reject, with the hints summed from the matrices.
pub fn verify(sh: &Shape, keys: Keys, x: &[u64; 7], proof: &[u64], m: &Matrices) -> bool {
    // grinding and roots do not read the hints
    let early = Options { stop_early: true, ..Default::default() };
    run(sh, keys, x, proof, Hints::Given([F::ZERO; 4]), &early).finished && run(sh, keys, x, proof, Hints::Summed(m), &early).accepts()
}
/// Words in a proof of this shape.
pub fn length(sh: &Shape) -> usize {
    let o = run(sh, Keys::cell(0, 0, [0; 4]), &[0; 7], &[], Hints::Given([F::ZERO; 4]), &Options::default());
    o.absorbed.last().unwrap().1
}
