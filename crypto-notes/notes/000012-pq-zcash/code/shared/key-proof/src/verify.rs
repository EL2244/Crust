//! Ver, the verifier outside any circuit.
use crate::field::*;
use crate::format::*;
use crate::hash::*;
use crate::rounds::*;

#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Refusal {
    Length,
    Grinding,
    Sum,
    Cap,
}

/// A key proof read along its transcript, before the equation on the sum and the trees are tested.
pub struct Parsed {
    pub f: Word,
    pub u: Word,
    pub cap: Word,
    pub messages: Vec<Vec<E>>,
    pub nonces: Vec<u32>,
    /// all messages had their ground bits
    pub ground: bool,
    pub coins: Coins,
    /// the state after the last message
    pub last: Word,
    /// the weights of the witness symbols before the switch
    pub mu: Vec<E>,
    /// what is left of the claim once pads and public words are removed: the sum over witness symbols
    pub claim: E,
    pub positions: Vec<usize>,
    /// with the two symbols that the equations on columns determine
    pub columns: Vec<[u64; 16]>,
    pub siblings: Vec<Vec<Word>>,
}

pub fn parse(fmt: &Format, f: &Word, u: &Word, proof: &[u8]) -> Option<Parsed> {
    let (s, p) = (&fmt.shape, &fmt.program);
    if proof.len() != s.bytes() {
        return None;
    }
    let mut rest = proof;
    let mut read = |n: usize| {
        let (a, b) = rest.split_at(n);
        rest = b;
        a
    };
    let cap: Word = words(read(32)).try_into().unwrap();
    let mut t = Transcript::new(STEP, 1 + s.cap_steps(), &cap);
    let z = multipliers(s, &t);
    let (mut messages, mut nonces, mut coin, mut ta, mut good) = (vec![], vec![], vec![], vec![], true);
    for (len, bits) in s.messages() {
        let m = words(read(16 * len));
        nonces.push(u32::from_le_bytes(read(4).try_into().unwrap()));
        t.absorb(&m, *nonces.last().unwrap());
        good &= ground(&t.last, bits);
        if ta.is_empty() {
            ta = t.zero_check();
        }
        messages.push(elements(&m));
        coin.push(t.coin());
    }
    let (lr, m) = (s.lr(), &messages);
    let part = |i: usize, n: usize| coin[i..i + n].to_vec();
    let c = Coins {
        ta,
        rho: part(1, 9),
        s: part(10, 6),
        ab: [m[16][0], m[16][1]],
        th: coin[16],
        r: part(17, 7),
        sg: part(24, 7),
        u: part(31, lr),
        be: coin[31 + lr],
    };

    // the running value
    let run = |v: E, i: usize, n: usize| (i..i + n).fold(v, |v, j| plain(v, &m[j], coin[j]));
    let v = (0..9).fold(E::ZERO, |v, j| v + (c.ta[j] + c.rho[j]) * m[1 + j][0] + (c.ta[j] + c.rho[j].sq()) * m[1 + j][1]);
    let mut v = run(v, 10, 6) + c.ab[0] * (c.ab[1] + c.th) + c.th.sq() * c.ab[1];
    let (kernels, terms) = (c.kernels(fmt), c.terms(fmt));
    for &(i, k, e) in terms.iter().filter(|t| t.0 >= p.nw) {
        let x = if i < p.nw + 4 { u[i - p.nw] } else { p.consts[i - p.nw - 4] };
        v += e * (0..64).filter(|l| x >> l & 1 == 1).fold(E::ZERO, |v, l| v + kernels[k][l]);
    }
    let v = (0..7).fold(run(v, 17, 7), |v, b| v + m[24 + b][0] + c.sg[b] * m[24 + b][0].frob(1 << b));
    let (v, n, y) = (run(v, 31, lr), &m[31 + lr], &m[32 + lr]);
    let pads = c.pads(s);
    let (a, e) = (c.over_rows(s, &c.data_weights(s, &[], &pads)), c.pad_row(s, &pads));
    let claim = n[0] + c.be * (n[1] + c.be * (v + c.be * n[2]));
    let claim = (0..s.m).fold(claim, |v, x| v + (c.be * a[x] + e[x]) * y[s.h() + x]);
    let mu = c.mu(&c.word_weights(fmt, &kernels, &terms));

    // the columns
    let (co, positions) = (c.combination(s), t.positions(s));
    let (mut columns, mut siblings) = (vec![], vec![]);
    for &i in &positions {
        let (mut col, b) = (elements(&words(read(16 * (s.w + 1)))), basis_at(i, s.k1()));
        col.push(dot_k(y, &b) + dot(&co, &col));
        col.push((0..s.w + 2).fold(dot_k(&m[0], &b), |v, k| v + dot_k(&z[k], &b) * col[k]));
        col.resize(8, E::ZERO);
        columns.push(limbs(&col).try_into().unwrap());
        siblings.push((0..s.d).map(|_| words(read(32)).try_into().unwrap()).collect());
    }
    let last = t.state();
    Some(Parsed { f: *f, u: *u, cap, messages, nonces, ground: good, coins: c, last, mu, claim, positions, columns, siblings })
}

impl Parsed {
    /// the data part of the last combination
    pub fn data(&self, s: &Shape) -> &[E] {
        &self.messages.last().unwrap()[s.h()..]
    }

    pub fn sum_holds(&self, s: &Shape) -> bool {
        let c = &self.coins;
        self.claim == c.be * dot(&c.over_rows(s, &c.symbol_weights(&self.mu)), self.data(s))
    }

    pub fn cap_holds(&self, fmt: &Format) -> bool {
        let mut t = head(fmt, &self.f, &self.u);
        let key = t.state();
        let top = |((&i, col), path): ((&usize, &[u64; 16]), &Vec<Word>)| {
            path.iter().enumerate().fold(column_digest(&self.f, i, col), |h, (l, y)| {
                low(&call(NODE, l + 1, i >> (l + 1), &key, &if i >> l & 1 == 1 { pair(y, &h) } else { pair(&h, y) }))
            })
        };
        t.absorb(&self.positions.iter().zip(&self.columns).zip(&self.siblings).flat_map(top).collect::<Vec<_>>(), 0);
        t.state() == self.cap
    }
}

pub fn verify(fmt: &Format, f: &Word, u: &Word, proof: &[u8]) -> Result<(), Refusal> {
    let p = parse(fmt, f, u, proof).ok_or(Refusal::Length)?;
    if !p.ground {
        Err(Refusal::Grinding)
    } else if !p.cap_holds(fmt) {
        Err(Refusal::Cap)
    } else if !p.sum_holds(&fmt.shape) {
        Err(Refusal::Sum)
    } else {
        Ok(())
    }
}
