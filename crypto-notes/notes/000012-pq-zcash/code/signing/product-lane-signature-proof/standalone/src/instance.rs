//! Section F: ML-DSA as an instance of the relation.
use crate::oracle::words;
use crate::relation::*;
use crate::ring::Q;
use mldsa::native::{self, Set};

const GAMMA: u32 = (Q - 1) / 32;
/// The weights of Lemma 10 for the range [0, bound], and the bits of a member.
fn range(bound: u32) -> Vec<u32> { let n = (bound + 1).ilog2(); (0..n).map(|i| 1 << i).chain([bound + 1 - (1 << n)]).collect() }
fn encode(bound: u32, x: u32) -> u64 { let n = (bound + 1).ilog2(); (if x < 1 << n { x } else { x - (bound + 1 - (1 << n)) | 1 << n }) as u64 }

/// Positions, in words, of the parts of the witness.
#[derive(Debug)]
pub struct Layout { pub t1: usize, pub w1: usize, pub z: usize, pub u: usize, pub c: usize, pub slack: usize, pub message: usize, pub states: usize, pub stream: usize, pub steps: usize, pub carries: usize }
impl Layout {
    // Step e has the words (J, n, s), O, P and Z, and then N and S after it. Those of the last step are linear words.
    pub fn j(&self, e: usize) -> usize { self.steps + 15 * e }
    pub fn o(&self, e: usize) -> usize { self.j(e) + 1 }
    pub fn p(&self, e: usize) -> usize { self.j(e) + 5 }
    pub fn zz(&self, e: usize) -> usize { self.j(e) + 6 }
    /// N_e, with S_e four words on, for e > 0.
    pub fn n(&self, e: usize) -> usize { if self.j(e - 1) + 7 == self.carries { self.c } else { self.j(e - 1) + 7 } }
    // The next two are positions of bits.
    pub fn carry(&self, m: usize, k: usize) -> usize { 64 * self.carries + 128 * k + m }
    fn byte(&self, m: usize) -> usize { 64 * self.stream + 64 + 8 * m }
}
pub struct Instance { pub set: Set, pub ctx: [u8; 6], pub rho: [u8; 32], pub layout: Layout, pub relation: Relation }

/// Appends the segments of SHAKE256 on whole lanes, and returns the last state. Its first eight lanes are the statement if public is set.
fn sponge(segments: &mut Vec<Segment>, next: &mut usize, mut m: Vec<Lane>, public: bool) -> Vec<Lane> {
    m.push(Lane { constant: 0x1f, ..Lane::default() });
    m.resize(m.len().next_multiple_of(17), Lane::default());
    m.last_mut().unwrap().constant ^= 1 << 63;
    let mut state = vec![Lane::default(); 25];
    for block in m.chunks(17) {
        for (s, l) in state.iter_mut().zip(block) { s.words.extend(&l.words); s.constant = l.constant; s.statement = l.statement; }
        for part in 0..6 {
            let output: Vec<Lane> = (0..25).map(|i| if public && part == 5 && i < 8 { Lane { statement: Some(i), ..Lane::default() } } else { *next += 1; Lane::word(*next - 1) }).collect();
            segments.push(Segment { input: std::mem::replace(&mut state, output.clone()), output, rc: round_constants(part) });
        }
    }
    state
}

impl Instance {
    pub fn new(set: Set, ctx: [u8; 6], rho: [u8; 32]) -> Instance {
        let Set { k, l, tau, om, ct, .. } = set;
        let mut next = 0;
        let mut take = |n: usize| { next += n; next - n };
        let (t1, w1, z, u, c, slack, pads, late) = (take(40 * k), take(16 * k), take(80 * l), take(84 * k), take(8), take(1), take(46), take(2));
        let (linear_words, message, states) = (take(0), take(4), take(0));

        let constant = |b: &[u8]| words(b).into_iter().map(|constant| Lane { constant, ..Lane::default() }).collect::<Vec<_>>();
        let run = |from: usize, n: usize| (from..from + n).map(Lane::word).collect::<Vec<_>>();
        let mut segments = vec![];
        let tr = sponge(&mut segments, &mut next, [constant(&rho), run(t1, 40 * k)].concat(), false);
        let mu = sponge(&mut segments, &mut next, [tr[..8].to_vec(), constant(&[&[0, 6], &ctx[..]].concat()), run(message, 4)].concat(), true);
        let ctilde = sponge(&mut segments, &mut next, [mu[..8].to_vec(), run(w1, 16 * k)].concat(), false);
        let stream = sponge(&mut segments, &mut next, ctilde[..ct / 8].to_vec(), false)[0].words[0];
        let layout = Layout { t1, w1, z, u, c, slack, message, states, stream, steps: next, carries: next + 15 * tau - 8 };

        let poly = |at: usize, weights: Vec<u32>, offset: u32| Packed { at: 64 * at, n: 256, stride: weights.len(), bit_stride: 1, weights, offset };
        let bz = set.zmax() as u32;
        let ring = Ring {
            c: Packed { at: 64 * c, n: 256, stride: 1, bit_stride: 256, weights: vec![1, Q - 2], offset: 0 },
            t: (0..k).map(|i| poly(t1 + 40 * i, (13..23).map(|b| Q - (1 << b) % Q).collect(), 0)).collect(),
            own: (0..k).map(|i| vec![poly(w1 + 16 * i, (1..5).map(|b| GAMMA << b).collect(), 0), poly(u + 84 * i, [range(2 * GAMMA - 1), vec![GAMMA, Q - GAMMA]].concat(), Q + 1 - GAMMA)]).collect(),
            matrix: native::expand_a(&set, &rho).iter().map(|r| r.iter().map(|a| native::intt(a).iter().map(|&x| (Q - x as u32) % Q).collect()).collect()).collect(),
            z: (0..l).map(|j| poly(z + 80 * j, range(2 * bz), Q - bz)).collect(),
            count: vec![Packed { at: 64 * u + 19, n: 256 * k, stride: 21, bit_stride: 1, weights: vec![1, 1], offset: 0 }, Packed { n: 1, ..poly(slack, range(om as u32), Q - om as u32) }],
        };
        let pads = Packed { at: 64 * pads, n: 114, stride: 1, bit_stride: 128, weights: (0..23).map(|b| 1 << b).collect(), offset: 0 };
        let relation = Relation { words: layout.carries + 16, linear_words, pads, late, segments, rows: sampler_rows(&layout, tau), ring };
        Instance { set, ctx, rho, layout, relation }
    }

    /// The statement and the witness words for a key, message and signature. None if FIPS 204 rejects, or in the three cases of Theorem 6.
    pub fn witness(&self, pk: &[u8], message: &[u8; 32], signature: &[u8]) -> Option<(Statement, Vec<u64>)> {
        let (set, at, ring) = (&self.set, &self.layout, &self.relation.ring);
        if pk.len() != 32 + 320 * set.k || pk[..32] != self.rho { return None; }
        let (sig, key) = (native::sig_decode(set, signature)?, native::key(set, pk));
        let mu: Statement = words(&native::mu(&key.tr, &self.ctx, message)).try_into().unwrap();
        let r = native::wapprox(&key, &sig.z, &native::ball(set.tau, &native::h(&sig.ct, 136))?.0);
        let mut b = vec![0; self.relation.words];
        b[at.t1..at.w1].copy_from_slice(&words(&pk[32..]));
        b[at.message..at.states].copy_from_slice(&words(message));
        for (p, z) in ring.z.iter().zip(&sig.z) { for v in 0..256 {
            if z[v].abs() > set.zmax() { return None; }
            p.set(&mut b, v, encode(2 * set.zmax() as u32, (z[v] + set.zmax()) as u32));
        } }
        let (q, g, mut hints) = (Q as i64, GAMMA as i64, 0);
        for i in 0..set.k { for v in 0..256 {
            let w1 = native::use_hint(sig.h[i][v], r[i][v]);
            let eps = (r[i][v] - 2 * g * w1 + q / 2).rem_euclid(q) - q / 2;
            if eps <= -2 * g || eps > 2 * g { return None; }
            let (p, pp) = ((eps > g) as i64, (eps <= -g) as i64);
            hints += p + pp;
            ring.own[i][0].set(&mut b, v, w1 as u64);
            ring.own[i][1].set(&mut b, v, encode(2 * GAMMA - 1, (eps - g * (p - pp) + g - 1) as u32) | (p as u64) << 19 | (pp as u64) << 20);
        } }
        ring.count[1].set(&mut b, 0, encode(set.om as u32, (set.om as u32).checked_sub(hints as u32)?));
        self.derive(&mut b, &mu).then_some(())?;
        let ctilde = &self.relation.segments[self.relation.segments.len() - 6].input;
        (words(&sig.ct) == (0..set.ct / 8).map(|i| ctilde[i].value(&b, &mu)).collect::<Vec<_>>()).then_some((mu, b))
    }
    /// Fills in the states of the sponges and of the sampler. False if 64 or more bytes are skipped.
    pub fn derive(&self, b: &mut [u64], mu: &Statement) -> bool {
        for s in &self.relation.segments {
            let a = s.rc.iter().fold(std::array::from_fn(|i| s.input[i].value(b, mu)), |a, &rc| quadratic(&linear(&a), rc));
            for i in 0..25 { for &w in &s.output[i].words { b[w] = a[i]; } }
        }
        self.sample(b)
    }
    /// Runs SampleInBall on the stream, and records its steps.
    pub fn sample(&self, b: &mut [u64]) -> bool {
        let (at, tau) = (&self.layout, self.set.tau);
        b[at.steps..].fill(0);
        let (mut cells, mut e) = ([0u64; 8], 0); // N and S
        for m in 0..tau + 63 {
            let byte = b[at.byte(m) / 64] >> (at.byte(m) % 64) & 255;
            let looks = e < tau && m - e < 64;
            let other = if looks { (tau - 1 - e) as u64 } else { 0 };
            let carries = (byte + other ^ byte ^ other) >> 1;
            for k in 0..8 { let x = at.carry(m, k); b[x / 64] |= (carries >> k & 1) << (x % 64); }
            if !looks { continue; }
            b[at.p(e)] |= 1 << (m - e);
            if carries >> 7 == 1 { continue; }
            b[at.zz(e)] |= 1 << (m - e);
            let (j, i) = (byte as usize, 256 - tau + e);
            let (n, s, sign) = (cells[j / 64] >> (j % 64) & 1, cells[4 + j / 64] >> (j % 64) & 1, b[at.stream] >> e & 1);
            b[at.j(e)] = byte | n << 8 | s << 9;
            b[at.o(e) + j / 64] = 1 << (j % 64);
            cells[j / 64] ^= (n ^ 1) << (j % 64); cells[i / 64] ^= n << (i % 64);
            cells[4 + j / 64] ^= (s ^ sign) << (j % 64); cells[4 + i / 64] ^= s << (i % 64);
            e += 1;
            b[at.n(e)..at.n(e) + 8].copy_from_slice(&cells);
        }
        e == tau
    }
}

/// The six sampler constraints, in the order of Section F.
fn sampler_rows(at: &Layout, tau: usize) -> [Forms; 3] {
    let mut r = RowBuilder::default();
    let (bit, none): (_, &[Term]) = (Term::bit, &[]);
    let word = |w: usize| Term::packed(64 * w, 64, 0);
    for e in 0..tau {
        let (i, j, o, p, z) = (256 - tau + e, 64 * at.j(e), at.o(e), at.p(e), at.zz(e));
        let before = |t: &dyn Fn(usize) -> Vec<Term>| if e > 0 { t(at.n(e)) } else { vec![] };
        for x in 0..256 {
            let cell = before(&|n| vec![Term::packed(64 * n + x, 1, 8), Term::packed(64 * n + 256 + x, 1, 9)]);
            r.row([(&[bit(64 * o + x)], 0), (&[vec![Term::packed(j, 10, 0)], cell].concat(), x as u64), (none, 0)]);
        }
        r.row([(none, 0), (none, 0), (&[Term::parity(o, 4, 0), Term::parity(z, 1, 1)], 3)]);
        for (half, factor) in [(0, (vec![bit(j + 8)], 1)), (1, (vec![bit(j + 9), bit(64 * at.stream + e)], 0))] { for w in 0..4 {
            let mut c = [vec![word(at.n(e + 1) + 4 * half + w)], before(&|n| vec![word(n + 4 * half + w)])].concat();
            if w == i / 64 { c.push(Term::packed(j + 8 + half, 1, i % 64)); }
            r.row([(&factor.0, factor.1), (&[word(o + w)], 0), (&c, 0)]);
        } }
        let mut c = vec![word(p), Term::packed(64 * p, 63, 1), Term::packed(64 * z, 63, 1)];
        if e > 0 { c.push(word(at.zz(e - 1))); }
        r.row([(none, 0), (none, 0), (&c, (e == 0) as u64)]);
        for u in 0..64 {
            r.row([(&[bit(64 * p + u)], 0), (&[bit(at.carry(e + u, 7))], 1), (&[bit(64 * z + u)], 0)]);
            r.row([(&[bit(64 * z + u)], 0), (&[Term::packed(j, 8, 0), Term::packed(at.byte(e + u), 8, 0)], 0), (none, 0)]);
        }
    }
    for m in 0..tau + 63 { for k in 0..8 { // majority(a, b, c) = a + (a + b)(a + c)
        let a = if k > 0 { vec![bit(at.carry(m, k - 1))] } else { vec![] };
        let sum: Vec<Term> = (0..tau).filter(|&e| e <= m && m - e < 64 && (tau - 1 - e) >> k & 1 == 1).map(|e| bit(64 * at.p(e) + m - e)).collect();
        r.row([(&[&a[..], &[bit(at.byte(m) + k)]].concat(), 0), (&[&a[..], &sum].concat(), 0), (&[&a[..], &[bit(at.carry(m, k))]].concat(), 0)]);
    } }
    r.forms
}
