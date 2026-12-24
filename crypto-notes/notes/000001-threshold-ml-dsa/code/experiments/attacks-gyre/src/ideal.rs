//! The members of locked batches as one box that holds its values in the clear, for plays on millions of attempts.
//!
//! The box draws xi, m, m', u and R uniform on their ranges, as the circuit of A.5 gives them on a uniform tape, and
//! forms E by the rule that the rounds of A.6 compute (a test holds it against the circuit). The steps of A.7 are those
//! of the copied source, for one attempt at a time, and no attempt is void. Three duties of A.8 are written into the
//! box: the key of the task is the stored one, the opened D is checked, and a mask leaves only after the test. The runs
//! on members show that members keep them.
use crate::bounds::{Bound, Sparse};
use crate::circuit::{CENTRE, N1, N2, Ready, SHIFT, apply};
use crate::field::Shares;
use crate::finish::{self, Challenge, Key};
use crate::switch::Switch;
use crate::task::Sharing;
use crate::world::{Record, World};
use mldsa::Q;
use mldsa::ring::{add, centre, from_signed, mul, sub};

/// What one attempt shows.
pub struct Attempt {
    /// D as the members were told it.
    pub d: Vec<u32>,
    /// w1 and the challenge.
    pub challenge: Challenge,
    /// psi and psi'.
    pub opened: Vec<u32>,
    /// The packed mask, if it left.
    pub mask: Option<Vec<u32>>,
}

/// The box.
pub struct Ideal {
    key: Key,
    share: Shares,
}

/// A judge, which holds s1 and s2.
pub struct Judge(Vec<i32>);

/// The digit E on [1, 16], for members that were told this D.
pub fn digit(u: u32, r: u32, d: u32) -> u32 {
    let wrap = (r >= (Q - d) / 256 * 256) as u32;
    (u + 15 + wrap - r % 16) % 16 + 1
}

/// A fast source for the draws of the box (SplitMix64). A value is within 2^-41 of uniform.
struct Draws(u64);

impl Draws {
    fn below(&mut self, n: u32) -> u32 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let x = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        (((x ^ (x >> 31)) as u128 * n as u128) >> 64) as u32
    }
}

impl Ideal {
    /// The holders of the stored sharing, on a task that names this key under its name. None if they refuse it.
    pub fn join(world: &World, record: &Record, stored: &Sharing, named: &Key) -> Option<Ideal> {
        (named.rho == stored.key.rho && (named.t == stored.key.t || Switch::StoredT.on())).then_some(())?;
        let s1 = Shares(world.with_key(record, <[u32]>::to_vec));
        Some(Ideal { share: finish::transformed(named, &s1.0), key: named.clone() })
    }

    /// Attempt number n on mu, where the coordinator adds shift to each value of D. None if the check fails.
    pub fn attempt(&self, n: u64, mu: &[u8; 64], shift: u32) -> Option<Attempt> {
        (shift == 0 || Switch::PlainCheck.on()).then_some(())?;
        let mut draws = Draws(u64::from_le_bytes(harness::seed::fixed("attacks-gyre/ideal", n)));
        let xi: Vec<_> = (0..N1).map(|_| draws.below(Q)).collect();
        let m: Vec<_> = (0..N1).map(|_| from_signed(draws.below(576) as i32 - 288)).collect();
        let y: Vec<_> = (0..N1).map(|c| sub(sub(xi[c] / 8, CENTRE), m[c])).collect();
        let w = apply(&self.key.stock.a, &y);
        let (mut x, mut e, mut d) = (Vec::with_capacity(N2), Vec::with_capacity(N2), Vec::with_capacity(N2));
        for c in 0..N2 {
            let (mask, u, r) = (from_signed(draws.below(18) as i32 - 9), draws.below(16), draws.below(Q));
            x.push(add(mul(16, add(add(w.0[c], mask), SHIFT)), u));
            d.push(add(sub(x[c], r), shift));
            e.push(digit(u, r, d[c]));
        }
        let ready =
            Ready { xi: Shares(xi), m: Shares(m), m2: Shares::zeros(0), x: Shares(x), e: Shares(e), d };
        let challenge = finish::challenge(mu, &ready.d, &finish::digits(&ready).0);
        let opened = finish::responses(&self.share.0, &ready, &challenge).0.clone();
        let passed = Switch::OwnTest.on() || finish::accepts(&self.key, &challenge, &opened);
        let mask = passed.then(|| finish::mask(&ready).0.clone());
        Some(Attempt { d: ready.d.clone(), challenge, opened, mask })
    }
}

impl Judge {
    /// For the key of a key generation, which this record holds.
    pub fn of(world: &World, record: &Record, key: &Key) -> Judge {
        let s1 = world.with_key(record, <[u32]>::to_vec);
        let product = apply(&key.stock.a, &s1);
        let s2 = (0..N2).map(|c| sub(key.t[c], product.0[c]));
        Judge(s1.iter().copied().chain(s2).map(centre).collect())
    }

    /// Coefficient j of c times element i of (s1, s2).
    pub fn product(&self, c: &Sparse, i: usize, j: usize) -> i32 {
        c.row(j).map(|(place, sign)| sign * self.0[256 * i + place]).sum()
    }

    /// The count of bounds that the key does not meet.
    pub fn broken(&self, bounds: &[Bound]) -> usize {
        let holds = |b: &Bound| (self.product(&b.c, b.element as usize, b.j as usize) >= b.edge) == b.above;
        bounds.iter().filter(|b| !holds(b)).count()
    }

    /// The count of wrong coefficients in a guess of the elements of (s1, s2) from this one on.
    pub fn wrong(&self, first: usize, guess: &[i32]) -> usize {
        guess.iter().zip(&self.0[256 * first..]).filter(|pair| pair.0 != pair.1).count()
    }
}
