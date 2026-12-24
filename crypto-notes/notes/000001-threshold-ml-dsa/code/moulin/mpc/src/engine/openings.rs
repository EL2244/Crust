//! The 24 opening claims, three lanes of eight digits, which tie each opened value to the ciphertexts (E3,
//! E7).
//!
//! Claim (l, k) maps (lk, sk) to part 0 of M_lk lk + M_sk sk. With di the digits k of lane l's weights on a
//! pair and lw its weights on a ciphertext, -M_lk sums di A A' over the pairs, and -M_sk sums di (ct A' + ct'
//! A), and lw A over the ciphertexts if k = 0. The public side sums di dp, and lw ct if k = 0, and its
//! constant term alone is read.
//!
//! The products of a pair are reduced mod each prime of Q1 and cut into six limbs below 2^33 (in long sessions,
//! eight below 2^25). Digits times limbs, summed over all pairs, then fit one auxiliary prime.
use super::Setting;
use super::multiply::{OWN_BITS, own_product};
use super::params::{DIGITS, LANES, LINKS, OPENING_BOUND, OPENING_INTERVAL, OPENING_TAIL, RADIX};
use super::recent::Recent;
use super::sample::{Big, Draws, big, interval, near};
use crate::crs::Crs;
use crate::error::{Abort, check};
use crate::field::Fp;
use crate::program::Program;
use crate::ring::{AUX, BASE, Evals, FIELD, I192, Modulus, N, PRIMES, Residues, Sums, from_slots, wide};
use crate::secret::Secret;
use crate::toss::Coin;

/// Claim (l, k) has the number 8 l + k among these.
const OPENINGS: usize = LANES * DIGITS;
/// The limbs of a value mod Q1, the first limb of each prime, and the bits of a low limb where a prime has
/// two.
const LIMBS: usize = size!(limbs);
const FIRST_LIMB: [usize; 5] = size!(first limbs);
const LIMB_BITS: u32 = 25;
/// The caps on a layout, and the sizes of the sums that they bound: of digits times limbs, of products of two
/// residues, of weights times residues, and of a map on values below 2^57.
const MOST_PAIRS: usize = size!(pairs);
const MOST_CIPHERTEXTS: usize = size!(ciphertexts);
const LIMB_SUM_BITS: u32 = 59;
const PRODUCT_BITS: u32 = 2 * 49 + 14 + 1;
const SINGLE_BITS: u32 = size!(bits of singles);
const MAP_BITS: u32 = 49 + 57 + 14;
const _: () = assert!(
    (RADIX / 2 * (MOST_PAIRS * N) as i64) << size!(bits of a limb) < 11 << 56,
    "the sums stay below 3/8 of the prime"
);
const _: () =
    assert!(MOST_CIPHERTEXTS << (49 + 43 + 14 - 64) <= 1 << (SINGLE_BITS - 64), "the sums hold the weights");
/// The pairs that are summed at once, and the points of one block.
const GROUP: usize = 8;
const POINTS: usize = 32;

/// The sum of 45^k x_k, mod P.
fn joined(x: &[I192]) -> Fp {
    let mut sum = Fp::ZERO;
    for k in 0..x.len() {
        sum = sum * Fp::reduce(RADIX as u64) + Fp::reduce(FIELD.of_big(x[x.len() - 1 - k]));
    }
    sum
}

/// The interval masks iv, and the masks lm, which join to 0 mod P in each lane.
pub fn masks(draws: &Draws) -> (Big, Big) {
    let iv = interval(draws, "lane-interval", 0, OPENING_INTERVAL, OPENINGS);
    let mut lm = big(draws, "lane", 0, OPENING_TAIL, OPENINGS);
    for c in 0..OPENINGS {
        lm[c] = lm[c].add(iv[c]);
    }
    for l in 0..LANES {
        let at = DIGITS * l;
        lm[at] = near(lm[at], joined(&lm[at..at + 1]) - joined(&lm[at..at + DIGITS]));
    }
    (iv, lm)
}

/// E3: each interval mask plus the party's own term lies in the inner range.
pub fn test_own(iv: &[I192], own: &[I192]) -> Result<(), Abort> {
    let mut outside = 0;
    for c in 0..OPENINGS {
        outside |= OPENING_INTERVAL.outside(iv[c].add(own[c]));
    }
    check(Abort::OwnTerms, ct::open(core::hint::black_box(outside)) == 0)
}

/// A lane's weight on each slot, and its weighted sum of the opened values less their constants.
pub fn weigh(toss: &Coin, program: &Program, lane: usize) -> (Vec<Fp>, Fp) {
    program.weigh(toss.stream(LINKS + lane, 0))
}

/// The digits in [-22, 22] of a number of size below P/2, lowest first.
fn digits(x: i64) -> [i8; DIGITS] {
    let (mut rest, mut out) = ((x + RADIX.pow(DIGITS as u32) / 2) as u64, [0; DIGITS]);
    for k in 0..DIGITS {
        out[k] = (rest % RADIX as u64) as i8 - (RADIX / 2) as i8;
        rest /= RADIX as u64;
    }
    out
}

/// A lane's weights as ring elements: lw for each ciphertext, and the digits of lw for each pair. Where all
/// weights are 0, the entry is empty.
struct Lane {
    singles: Vec<Vec<i64>>,
    digits: Vec<Vec<[i8; DIGITS]>>,
    total: Fp,
}

impl Lane {
    fn new(ciphertexts: usize, weights: &[Fp], total: Fp) -> Self {
        let mut lane = Self { singles: Vec::new(), digits: Vec::new(), total };
        for v in 0..weights.len() / N {
            let (block, mut any, mut cut) = (&weights[N * v..N * (v + 1)], false, Vec::new());
            for i in 0..N {
                any |= block[i] != Fp::ZERO;
            }
            let element = if any { from_slots(block).to_vec() } else { Vec::new() };
            if v < ciphertexts {
                lane.singles.push(element);
            } else {
                for i in 0..element.len() {
                    cut.push(digits(element[i]));
                }
                lane.digits.push(cut);
            }
        }
        lane
    }
}

/// The limbs of an element mod Q1, limb by limb.
fn limbs(x: &Residues) -> Vec<i64> {
    let mut out = vec![0; LIMBS * N];
    for g in 0..4 {
        let (centred, at) = (x.centred_row(g, 0, N), N * FIRST_LIMB[g]);
        if FIRST_LIMB[g + 1] - FIRST_LIMB[g] == 1 {
            out[at..at + N].copy_from_slice(&centred);
        } else {
            for i in 0..N {
                out[at + i] = centred[i] & ((1 << LIMB_BITS) - 1);
                out[at + N + i] = centred[i] >> LIMB_BITS;
            }
        }
    }
    out
}

/// The residue mod prime number g from the sums on its limbs, which lie step apart from place at on.
fn unlimb(g: usize, sums: &[u64], at: usize, step: usize) -> u64 {
    let (prime, first) = (PRIMES[g], at + step * FIRST_LIMB[g]);
    let mut x = sums[first] as i64 as i128;
    if FIRST_LIMB[g + 1] - FIRST_LIMB[g] == 2 {
        x += (sums[first + step] as i64 as i128) << LIMB_BITS;
    }
    prime.of_wide(x)
}

/// The constant terms of each digit element times x, for coefficients of x below 2^40 in size.
fn constants(digits: &[[i8; DIGITS]], x: &[i64]) -> [i64; DIGITS] {
    let mut sums = [0i64; DIGITS];
    for k in 0..DIGITS {
        sums[k] = (digits[0][k] as i64).wrapping_mul(x[0]);
    }
    for i in 1..N {
        let (digit, value) = (digits[i], x[N - i]);
        for k in 0..DIGITS {
            sums[k] = sums[k].wrapping_sub((digit[k] as i64).wrapping_mul(value));
        }
    }
    sums
}

/// The transforms of one ciphertext: A and ct for each prime of Q1, and the party's phase.
struct Side {
    a: Vec<Evals>,
    ct: Vec<Evals>,
    phase: Evals,
}

/// The sums over all pairs and ciphertexts.
struct Totals {
    recent: Recent,
    sides: Vec<Side>,
    /// Whether the weights on each ciphertext have been added.
    added: Vec<bool>,
    /// The transformed digits and limbs of the pairs that wait, and the sums by claim, map and limb.
    digits: Vec<Evals>,
    limbs: Vec<Evals>,
    maps: Sums,
    /// The sums of lw A by lane and prime.
    singles: Vec<Sums>,
    /// The constant terms: of di ct ct' by claim and limb, of lw ct by lane and prime, and od by claim.
    paired: Vec<u64>,
    single: Vec<i128>,
    own: Big,
}

impl Totals {
    fn new(ciphertexts: usize) -> Self {
        let mut singles = Vec::new();
        for _ in 0..4 * LANES {
            singles.push(Sums::zero(N, SINGLE_BITS, N));
        }
        Self {
            recent: Recent::new(),
            sides: Vec::new(),
            added: vec![false; ciphertexts],
            digits: Vec::new(),
            limbs: Vec::new(),
            maps: Sums::zero(N, LIMB_SUM_BITS, OPENINGS * 2 * LIMBS * N),
            singles,
            paired: vec![0; OPENINGS * LIMBS],
            single: vec![0; 4 * LANES],
            own: Secret::new(vec![I192::ZERO; OPENINGS]),
        }
    }

    /// The position of ciphertext k among the kept sides. Its own weights are added when it first comes.
    fn side(&mut self, crs: &Crs, ct: &[Residues], phases: &[i64], lanes: &[Lane], k: usize) -> usize {
        let (at, fresh) = self.recent.position(k);
        if fresh {
            let phase = Evals::of(N, OWN_BITS, &phases[N * k..N * (k + 1)]);
            let mut side = Side { a: Vec::new(), ct: Vec::new(), phase };
            for g in 0..4 {
                side.a.push(Evals::of(N, PRODUCT_BITS, &crs.a(k).centred_row(g, 0, N)));
                side.ct.push(Evals::of(N, PRODUCT_BITS, &ct[k].centred_row(g, 0, N)));
            }
            if at == self.sides.len() { self.sides.push(side) } else { self.sides[at] = side }
        }
        if !self.added[k] {
            self.added[k] = true;
            for l in 0..LANES {
                self.add_single(l, &lanes[l].singles[k], at, &ct[k]);
            }
        }
        at
    }

    fn add_single(&mut self, l: usize, lw: &[i64], at: usize, ct: &Residues) {
        if lw.len() == N {
            let weights = Evals::of(N, SINGLE_BITS, lw);
            for g in 0..4 {
                self.singles[4 * l + g].add_product(&self.sides[at].a[g], &weights);
                let (row, mut sum) = (ct.row(g), lw[0] as i128 * ct.row(g)[0] as i128);
                for i in 1..N {
                    sum = sum.wrapping_sub((lw[i] as i128).wrapping_mul(row[N - i] as i128));
                }
                self.single[4 * l + g] += sum;
            }
        }
    }

    /// The limbs of A A' and ct A' + ct' A, and those of ct ct'.
    fn products(&self, x: usize, y: usize) -> (Vec<i64>, Vec<i64>) {
        let (x, y, zero) = (&self.sides[x], &self.sides[y], Residues::zero(Modulus::Q1, N));
        let (mut both, mut crossed, mut hidden) = (zero.clone(), zero.clone(), zero);
        for g in 0..4 {
            let mut sum = Sums::zero(N, PRODUCT_BITS, N);
            sum.add_product(&x.a[g], &y.a[g]);
            sum.residues(PRIMES[g], both.row_mut(g));
            sum = Sums::zero(N, PRODUCT_BITS, N);
            sum.add_product(&x.ct[g], &y.a[g]);
            sum.add_product(&y.ct[g], &x.a[g]);
            sum.residues(PRIMES[g], crossed.row_mut(g));
            sum = Sums::zero(N, PRODUCT_BITS, N);
            sum.add_product(&x.ct[g], &y.ct[g]);
            sum.residues(PRIMES[g], hidden.row_mut(g));
        }
        let mut mapped = limbs(&both);
        mapped.extend_from_slice(&limbs(&crossed));
        (mapped, limbs(&hidden))
    }

    /// Adds pair p, whose sides stand at positions x and y.
    fn add_pair(&mut self, lanes: &[Lane], p: usize, x: usize, y: usize) {
        let ((mapped, hidden), mut rows) = (self.products(x, y), vec![0; OPENINGS * N]);
        let own = thirds(&own_product(&self.sides[x].phase, &self.sides[y].phase));
        for l in 0..LANES {
            let digits = &lanes[l].digits[p];
            if digits.len() == N {
                for i in 0..N {
                    for k in 0..DIGITS {
                        rows[N * (DIGITS * l + k) + i] = digits[i][k] as i64;
                    }
                }
                self.add_constants(l, digits, &hidden, &own);
            }
        }
        self.digits.push(Evals::of(N, LIMB_SUM_BITS, &rows));
        self.limbs.push(Evals::of(N, LIMB_SUM_BITS, &mapped));
        if self.digits.len() == GROUP {
            self.gather();
        }
    }

    fn add_constants(&mut self, l: usize, digits: &[[i8; DIGITS]], hidden: &[i64], own: &[i64]) {
        for m in 0..LIMBS {
            let sums = constants(digits, &hidden[N * m..N * (m + 1)]);
            for k in 0..DIGITS {
                let at = LIMBS * (DIGITS * l + k) + m;
                self.paired[at] = self.paired[at].wrapping_add(sums[k] as u64);
            }
        }
        for m in 0..3 {
            let sums = Secret::new(constants(digits, &own[N * m..N * (m + 1)]));
            for k in 0..DIGITS {
                let at = DIGITS * l + k;
                self.own[at] = self.own[at].add(I192::from_i64(sums[k]).shl(40 * m as u32));
            }
        }
    }

    /// Adds digits times limbs of the pairs that wait, block of points by block.
    fn gather(&mut self) {
        let (mut di, mut li) = (vec![[0; GROUP]; OPENINGS * POINTS], vec![[0; GROUP]; 2 * LIMBS * POINTS]);
        for block in 0..N / POINTS {
            load(&mut di, &self.digits, block);
            load(&mut li, &self.limbs, block);
            for e in 0..OPENINGS * 2 * LIMBS {
                let (c, m, at) = (e / (2 * LIMBS), e % (2 * LIMBS), N * e + POINTS * block);
                let (x, y) = (&di[POINTS * c..POINTS * (c + 1)], &li[POINTS * m..POINTS * (m + 1)]);
                let out = &mut self.maps.row_mut(0)[at..at + POINTS];
                for i in 0..POINTS {
                    let mut open = 0u128;
                    for t in 0..GROUP {
                        open = open.wrapping_add(wide(x[i][t], y[i][t]));
                    }
                    out[i] = AUX[0].add(out[i], AUX[0].reduce(open));
                }
            }
        }
        self.digits = Vec::new();
        self.limbs = Vec::new();
    }
}

/// Puts the values of each element at one block of points side by side for the pairs that wait.
fn load(into: &mut [[u64; GROUP]], waiting: &[Evals], block: usize) {
    for t in 0..waiting.len() {
        let row = waiting[t].row(0);
        for e in 0..into.len() / POINTS {
            let from = &row[N * e + POINTS * block..N * e + POINTS * (block + 1)];
            for i in 0..POINTS {
                into[POINTS * e + i][t] = from[i];
            }
        }
    }
}

/// Integers below 2^118 in three limbs of 40 bits, limb by limb. The last keeps the sign.
fn thirds(x: &[i128]) -> Secret<Vec<i64>> {
    let mut out = Secret::new(vec![0; 3 * N]);
    for i in 0..N {
        out[i] = x[i] as i64 & ((1 << 40) - 1);
        out[N + i] = (x[i] >> 40) as i64 & ((1 << 40) - 1);
        out[2 * N + i] = (x[i] >> 80) as i64;
    }
    out
}

/// Writes -x so that its parts meet those of a factor: place 128 m + j gets the coefficient of Z^(128 m - j).
fn reflect(g: usize, x: &[u64], out: &mut [u64]) {
    for at in 0..N {
        let (start, j) = (at / BASE * BASE, at % BASE);
        out[at] = if start >= j { PRIMES[g].sub(0, x[start - j]) } else { x[N - j] };
    }
}

pub struct Openings {
    /// M_lk and M_sk of each claim in turn, reflected.
    maps: Residues,
    /// The constant term of each public side, and each lane's weighted sum of opened values.
    public: Residues,
    totals: Vec<Fp>,
}

impl Openings {
    /// The claims of toss 2, and the party's own terms od.
    pub fn new(
        setting: &Setting,
        crs: &Crs,
        toss: &Coin,
        program: &Program,
        ct: &[Residues],
        ms: &[i64],
        phases: &[i64],
    ) -> (Self, Big) {
        let (layout, mut lanes) = (&setting.layout, Vec::new());
        assert!(layout.pairs() <= MOST_PAIRS && ct.len() <= MOST_CIPHERTEXTS, "the layout keeps its caps");
        for l in 0..LANES {
            let (weights, total) = weigh(toss, program, l);
            lanes.push(Lane::new(ct.len(), &weights, total));
        }
        let mut totals = Totals::new(ct.len());
        for p in 0..layout.pairs() {
            if lanes[0].digits[p].len() + lanes[1].digits[p].len() + lanes[2].digits[p].len() > 0 {
                let x = totals.side(crs, ct, phases, &lanes, layout.pair(p)[0]);
                let y = totals.side(crs, ct, phases, &lanes, layout.pair(p)[1]);
                totals.add_pair(&lanes, p, x, y);
            }
        }
        for k in 0..ct.len() {
            if !totals.added[k]
                && lanes[0].singles[k].len() + lanes[1].singles[k].len() + lanes[2].singles[k].len() > 0
            {
                totals.side(crs, ct, phases, &lanes, k);
            }
        }
        totals.gather();
        let own = totals.own.clone();
        let mut openings = Self::of(totals, vec![lanes[0].total, lanes[1].total, lanes[2].total]);
        // The terms of dp in ms are minus the claims on (ms, 0).
        let in_ms = openings.on(ms, &vec![0; N]);
        for g in 0..4 {
            for c in 0..OPENINGS {
                let x = openings.public.row(g)[c];
                openings.public.row_mut(g)[c] = PRIMES[g].sub(x, in_ms.row(g)[BASE * c]);
            }
        }
        (openings, own)
    }

    fn of(mut sums: Totals, totals: Vec<Fp>) -> Self {
        let (mut singles, limbs) = (Residues::zero(Modulus::Q1, LANES * N), sums.maps.words());
        while let Some(sum) = sums.singles.pop() {
            let (l, g) = (sums.singles.len() / 4, sums.singles.len() % 4);
            sum.residues(PRIMES[g], &mut singles.row_mut(g)[N * l..N * (l + 1)]);
        }
        let (mut maps, mut public) =
            (Residues::zero(Modulus::Q1, OPENINGS * 2 * N), Residues::zero(Modulus::Q1, OPENINGS));
        let mut x = vec![0; N];
        for g in 0..4 {
            for e in 0..OPENINGS * 2 {
                let (l, with_singles) = (e / (2 * DIGITS), e % (2 * DIGITS) == 1);
                for i in 0..N {
                    let single = if with_singles { singles.row(g)[N * l + i] } else { 0 };
                    x[i] = PRIMES[g].add(unlimb(g, &limbs, LIMBS * N * e + i, N), single);
                }
                reflect(g, &x, &mut maps.row_mut(g)[N * e..N * (e + 1)]);
            }
            for c in 0..OPENINGS {
                let single =
                    if c % DIGITS == 0 { PRIMES[g].of_wide(sums.single[4 * (c / DIGITS) + g]) } else { 0 };
                public.row_mut(g)[c] = PRIMES[g].add(unlimb(g, &sums.paired, LIMBS * c, 1), single);
            }
        }
        Self { maps, public, totals }
    }

    /// The 24 claims on values in the places of lk and sk, as elements of the base subring in turn. The
    /// values for lk lie below 2^57 in size, and those for sk far below.
    pub fn on(&self, lk: &[i64], sk: &[i64]) -> Residues {
        let mut values = Secret::new(Vec::with_capacity(2 * N));
        values.extend_from_slice(lk);
        values.extend_from_slice(sk);
        let (values, mut out) =
            (Evals::of_parts(N, MAP_BITS, &values), Residues::zero(Modulus::Q1, OPENINGS * BASE));
        for g in 0..4 {
            let mut sum = Sums::zero(BASE, MAP_BITS, OPENINGS * BASE);
            sum.add_inner(
                &Evals::of_parts(N, MAP_BITS, &self.maps.centred_row(g, 0, self.maps.len)),
                &values,
            );
            sum.residues(PRIMES[g], out.row_mut(g));
        }
        out
    }

    /// E7 on the summed claims: each term keeps its bound, and the terms of a lane join to its weighted sum.
    pub fn test(&self, claims: &[Residues], parties: usize) -> Result<(), Abort> {
        let (bound, mut terms, mut holds) =
            (OPENING_BOUND.mul_u64(parties as u64), self.public.clone(), true);
        for g in 0..4 {
            for c in 0..OPENINGS {
                let x = terms.row(g)[c];
                terms.row_mut(g)[c] = PRIMES[g].add(x, claims[c].row(g)[0]);
            }
        }
        for l in 0..LANES {
            let mut lane = Vec::new();
            for k in 0..DIGITS {
                lane.push(terms.centred(DIGITS * l + k));
                holds &= lane[k].above(bound) == 0;
            }
            holds &= joined(&lane) == self.totals[l];
        }
        check(Abort::Openings, holds)
    }
}
