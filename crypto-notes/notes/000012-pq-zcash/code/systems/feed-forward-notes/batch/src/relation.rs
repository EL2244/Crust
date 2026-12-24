//! The challenges of a session, the link of step 3 and the constraints of step 5.

use crate::field::*;
use crate::note::Side;
use crate::oracle::*;
use crate::params::*;
use crate::seed_tree::*;
use crate::wire::*;

#[derive(Clone, Default, PartialEq)]
pub struct Challenges {
    pub multipliers: Vec<Vec<u64>>,
    pub st2: Digest,
    pub chi: [L; 3],
    pub rho0: [L; 6],
    pub rho: Vec<L>,
    pub lambda: Vec<L>,
    pub zeta: L,
    pub positions: Vec<usize>,
}

impl Challenges {
    /// The weight of each entry of F_0 in the entry of F_J that it folds to.
    pub fn fold_weights(&self, p: &Params) -> Vec<L> {
        (0..FOLDS).fold(vec![ONE], |low, l| {
            lagrange(p.folds[l], self.rho[l]).iter().flat_map(|x| low.iter().map(move |w| *w * *x)).collect()
        })
    }
}

/// The six messages of a slot. Those that are not yet sent are empty.
pub type Messages = [Vec<L>; MESSAGES];
/// (f(x), f'(x), f_0(x)) over F_p, with the salt
pub type Column = ([u64; 5], [u64; 2]);
pub const COLUMN_BYTES: usize = 56;

/// z has coefficients in F_p, and the others in L.
pub fn message_bytes(o: usize, m: &[L]) -> Vec<u8> {
    match o {
        Z => m.iter().flat_map(|x| x.0.to_le_bytes()).collect(),
        _ => bytes(m).to_vec(),
    }
}

pub fn message_digest(o: usize, m: &[L]) -> Digest {
    hash(Type::Message, o as u32, &[&message_bytes(o, m)])
}

pub fn leaves(sd: &Digest, n: usize, column: impl Fn(usize) -> (usize, Column)) -> Vec<Digest> {
    let mut out = vec![NO_DIGEST; n];
    let input = |i: usize| {
        let (x, (c, salt)) = column(i);
        (x as u32, [salt[0], salt[1], c[0], c[1], c[2], c[3], c[4], 0])
    };
    blocks(sd, Type::Leaf, n, input, |i, o| out[i] = first_half(&o));
    out
}

/// What sd commits to.
#[derive(Clone, Default)]
pub struct Statement {
    pub sigma: Digest,
    /// h, pos and X(h)
    pub inputs: [(Digest, u8, [L; 3]); 2],
    pub exit: u64,
    pub memo: Vec<u8>,
}

/// G_m(sigma)
pub struct Masks {
    pub input: [L; 2],
    pub output: [[L; 3]; 2],
    pub side: [Side; 2],
}

impl Statement {
    pub fn digest(&self) -> Digest {
        let chain = self.inputs.iter().enumerate().fold(NO_DIGEST, |before, (i, (h, pos, x))| {
            hash(Type::Input, i as u32, &[bytes(&self.sigma), bytes(&before), bytes(h), &[*pos], bytes(x)])
        });
        let mut memo = [0; MEMO + 1];
        memo[0] = self.memo.len() as u8;
        memo[1..=self.memo.len()].copy_from_slice(&self.memo);
        hash(Type::Sd, 0, &[bytes(&self.sigma), bytes(&chain), bytes(&[self.exit]), &memo])
    }
    pub fn masks(&self) -> Masks {
        let mut g = expand(Type::Mask, 0, &[bytes(&self.sigma)]);
        let (input, output) = ([g.ext(), g.ext()], [g.triple(), g.triple()]);
        Masks { input, output, side: [(); 2].map(|_| Side { tag: g.words(), nonce: g.words() }) }
    }
}

pub fn xor_side(p: &Params, a: &Side, mask: &Side) -> Side {
    let nonce = if p.seeded { std::array::from_fn(|i| a.nonce[i] ^ mask.nonce[i]) } else { NO_DIGEST };
    Side { tag: [a.tag[0] ^ mask.tag[0], a.tag[1] ^ mask.tag[1]], nonce }
}

/// What a wallet sends in step 3, apart from the first fold.
#[derive(Clone, Default)]
pub struct Link {
    pub r: Digest,
    pub counter: u32,
    pub z: [[L; 3]; 2],
    pub side: [Side; 2],
    pub y: [L; 2],
}

/// What follows from a link: ed, the wallet's own challenge and the coefficients that it gives.
#[derive(Clone)]
pub struct Linked {
    pub ed: Digest,
    pub delta: Delta,
    pub theta: L,
    /// theta^j for j <= tau, the three sums of theta^j Delta_j j^i, and theta^(tau + 1)
    pub coefficients: [L; LINK],
}

pub const LINK: usize = LANES + 4;

fn read_delta(mut a: Answer) -> Option<(Delta, L)> {
    let delta = unpack_delta(bytes(&a.words::<3>()));
    (copath(&delta).len() <= COPATH).then(|| (delta, a.ext()))
}

impl Link {
    /// Everything but Y
    pub fn shown(&self, p: &Params) -> Vec<u8> {
        let mut b = [bytes(&self.r), bytes(&[self.counter]), bytes(&self.z)].concat();
        for s in &self.side {
            b.extend(bytes(&s.tag));
            b.extend(if p.seeded { bytes(&s.nonce) } else { &[] });
        }
        b
    }
    pub fn read(p: &Params, r: &mut Reader) -> Res<Link> {
        let mut link = Link { r: r.words()?, counter: r.int(4)? as u32, ..Default::default() };
        link.z.as_flattened_mut().copy_from_slice(&r.exts(6)?);
        for s in &mut link.side {
            *s = Side { tag: r.words()?, nonce: if p.seeded { r.words()? } else { NO_DIGEST } };
        }
        Ok(link)
    }
    pub fn ed(&self, p: &Params, ch: &Challenges, slot: usize, sd: &Digest) -> Digest {
        let state = [bytes(&ch.st2), bytes(&[slot as u32]), bytes(sd), bytes(&ch.chi), bytes(&ch.rho0)].concat();
        let [a, b] = &self.side;
        let outputs = [bytes(&self.z), bytes(&[a.tag, b.tag]), bytes(&[a.nonce, b.nonce])].concat();
        hash(Type::Ed, p.class(), &[&state, bytes(&self.r), &outputs])
    }
    /// Sets the counter to the least valid one.
    pub fn grind(&mut self, p: &Params, ch: &Challenges, slot: usize, sd: &Digest) {
        let ed = self.ed(p, ch, slot, sd);
        self.counter =
            grind(Type::Delta, p.class(), &ed, p.zeros(Type::Delta, p.z_delta), |a| read_delta(a).is_some()) as u32;
    }
    pub fn challenge(&self, p: &Params, ch: &Challenges, slot: usize, sd: &Digest) -> Res<Linked> {
        let ed = self.ed(p, ch, slot, sd);
        let answer = challenge(Type::Delta, p.class(), &ed, self.counter as u64, p.zeros(Type::Delta, p.z_delta));
        let (delta, theta) = answer.and_then(read_delta).ok_or("Delta not valid")?;
        Ok(Linked::new(p, ed, delta, theta))
    }
    pub fn digest(&self, p: &Params, l: &Linked) -> Digest {
        let challenge = [bytes(&[self.counter]), &l.delta, bytes(&[l.theta])].concat();
        hash(Type::Link, p.class(), &[bytes(&l.ed), &challenge, bytes(&self.y)])
    }
}

impl Linked {
    pub fn new(p: &Params, ed: Digest, delta: Delta, theta: L) -> Linked {
        let (mut c, theta_to) = ([ZERO; LINK], powers(theta, theta, LANES + 1));
        for j in 0..LANES {
            c[j] = theta_to[j];
            for i in 0..3 {
                c[LANES + i] += theta_to[j] * (delta[j] as u64 * (j as u64 + 1).pow(i as u32));
            }
        }
        c[LINK - 1] = match p.off {
            Some(Check::Net) => ZERO,
            Some(Check::Exponent) => theta_to[LANES - 1],
            _ => theta_to[LANES],
        };
        Linked { ed, delta, theta, coefficients: c }
    }
    /// The fingerprint Y of input i.
    pub fn fingerprint(&self, ch: &Challenges, s: &Statement, i: usize, mask: L, q: &[L]) -> L {
        let exit = if i == 0 { self.coefficients[LINK - 1] * s.exit } else { ZERO };
        mask + dot(&self.coefficients[..LANES], q) + dot(&ch.rho0[3..], &s.inputs[i].2) + exit
    }
}

/// A linear form in the messages, as (message, index, coefficient).
pub type Form = Vec<(usize, usize, L)>;

pub fn evaluate(form: &Form, m: [&[L]; MESSAGES]) -> L {
    let mut s = SumL::default();
    form.iter().for_each(|&(o, j, c)| s.mac(c, m[o][j]));
    s.value()
}

pub fn borrow(m: &Messages) -> [&[L]; MESSAGES] {
    std::array::from_fn(|o| &m[o][..])
}

/// A multiple of x (x - 1) ... (x - n + 1) by a sign, for even n.
#[inline(always)]
fn vanishing(x: L, n: u64) -> L {
    let y = x * (fp(n - 1) - x);
    (1..n / 2).fold(y, |r, i| r * (y - fp(i * (n - 1 - i))))
}

/// The polynomial Gamma. It reads the wires, which stand in the place of f-bar, and the fold
/// messages only through the linear forms listed here.
///
/// Form 0 collects all that enters linearly. Each input then has V, mu, <rho'', chi'>, the
/// q_l(rho_l), beta, e and its digits, and each output has its digits. The weights lambda are
/// those of the two memberships, the six output equations, and then the ranges in the same order.
pub struct Relation<'a> {
    pub p: &'a Params,
    pub ch: &'a Challenges,
    pub forms: Vec<Form>,
}

const PRODUCT: usize = LANES + 3;
const QUOTIENT: usize = PRODUCT + 1;
const BETA: usize = QUOTIENT + FOLDS;
const TOP: usize = BETA + FOLDS;

impl<'a> Relation<'a> {
    pub fn new(p: &'a Params, ch: &'a Challenges) -> Relation<'a> {
        let wires = |from: usize, n: usize| (from..from + n).map(|j| vec![(F_BAR, j, ONE)]);
        let mut forms: Vec<Form> = vec![vec![]];
        for i in 0..2 {
            let (w, lambda) = (p.input(i), ch.lambda[i]);
            forms[0].push((F_BAR, w.mask, -lambda));
            forms[0].extend((0..3).map(|c| (F_BAR, w.chi + c, lambda * ch.rho0[c])));
            forms[0].extend((0..3).map(|c| (F_BAR, w.mu + c, lambda * ch.rho0[3 + c])));
            forms[0].extend((0..3).map(|c| (F_BAR, p.output(i) + DIGITS + c, ch.lambda[2 + 3 * i + c])));
            forms.extend(wires(w.v, LANES + 3));
            forms.push((0..3).map(|c| (F_BAR, w.chi + c, ch.rho0[3 + c])).collect());
            for l in 0..FOLDS {
                let n = p.folds[l] - 1;
                let term = |(j, x): (usize, L)| [(1 + l, i * n + j, x), (F_BAR, w.pads[l] + j, -x)];
                forms.push(powers(ONE, ch.rho[l], n).into_iter().enumerate().flat_map(term).collect());
            }
            forms.extend(wires(w.beta, FOLDS + p.top_bits + DIGITS));
        }
        (0..2).for_each(|o| forms.extend(wires(p.output(o), DIGITS)));
        Relation { p, ch, forms }
    }

    pub fn read(&self, m: [&[L]; MESSAGES]) -> Vec<L> {
        self.forms.iter().map(|f| evaluate(f, m)).collect()
    }

    fn input<'v>(&self, v: &'v [L], i: usize) -> &'v [L] {
        let n = TOP + self.p.top_bits + DIGITS;
        &v[1 + i * n..]
    }

    /// The point e at which input i reads the table.
    pub fn top<'v>(&self, v: &'v [L], i: usize) -> &'v [L] {
        &self.input(v, i)[TOP..TOP + self.p.top_bits]
    }

    /// Gamma without its terms in Y, Z-tilde and the table.
    pub fn gamma(&self, v: &[L], link: &[L]) -> L {
        let (p, ch) = (self.p, self.ch);
        let (mut sum, mut ranges) = (SumL::default(), ch.lambda[8..].iter());
        let mut range = |x: L, n: usize, check: Check| {
            let weight = *ranges.next().unwrap();
            if p.checks(check) {
                sum.mac(weight, vanishing(x, n as u64));
            }
        };
        let value = |digits: &[L]| digits[..DIGITS].iter().rev().fold(ZERO, |v, d| v * 16 + *d);
        let (mut phi, mut net, mut rest) = ([ZERO; 2], ZERO, v[0]);
        for i in 0..2 {
            let x = self.input(v, i);
            let digits = &x[TOP + p.top_bits..][..DIGITS];
            let amount = value(digits);
            net += amount;
            phi[i] = amount * x[PRODUCT] - dot(&link[..PRODUCT], x);
            for l in 0..FOLDS {
                phi[i] += (ch.rho[l] - x[BETA + l]) * x[QUOTIENT + l];
                range(x[BETA + l], p.folds[l], Check::Folds);
            }
            self.top(v, i).iter().for_each(|e| range(*e, 2, Check::Bits));
            digits.iter().for_each(|d| range(*d, 16, Check::Digits));
        }
        for o in 0..2 {
            let digits = &self.input(v, 2)[o * DIGITS..][..DIGITS];
            let amount = value(digits);
            net -= amount;
            rest += amount * dot(&ch.lambda[2 + 3 * o..], &ch.chi);
            digits.iter().for_each(|d| range(*d, 16, Check::Digits));
        }
        sum.value() + rest + ch.lambda[0] * (phi[0] - link[LINK - 1] * net) + ch.lambda[1] * phi[1]
    }

    /// The terms of Gamma in Y and Z-tilde.
    pub fn public(&self, link: &Link) -> L {
        dot(&self.ch.lambda[..2], &link.y) - dot(&self.ch.lambda[2..], link.z.as_flattened())
    }

    /// The three algebraic checks of the clear form. table(i, e) is the extension of F_J at e.
    pub fn check(
        &self,
        m: &Messages,
        link: &Link,
        linked: &Linked,
        columns: &[Column],
        mut table: impl FnMut(usize, &[L]) -> Res<L>,
    ) -> Res<()> {
        let (p, ch, v) = (self.p, self.ch, self.read(borrow(m)));
        let mut gamma = self.gamma(&v, &linked.coefficients) + self.public(link);
        for i in 0..2 {
            gamma -= ch.lambda[i] * table(i, self.top(&v, i))?;
        }
        let masked = horner(&m[PI], ch.zeta) - horner(&m[F_BAR][p.omega()..], ch.zeta);
        if gamma != ch.zeta * masked && p.checks(Check::Zeta) {
            return Err("check at zeta");
        }
        for (&position, (c, _)) in ch.positions.iter().zip(columns) {
            let x = point(position, p.log_positions);
            let at = |poly: &[L]| poly.iter().rev().fold(ZERO, |r, a| r * x + *a);
            let combined = (0..4).fold(c[4], |s, l| add(s, mul(horner_fp(&ch.multipliers[l], x), c[l])));
            let holds = at(&m[F_BAR]) == L(c[0], c[1]) + ch.zeta * L(c[2], c[3]) && at(&m[Z]) == fp(combined);
            if !holds && p.checks(Check::Columns) {
                return Err("column check");
            }
        }
        Ok(())
    }
}
