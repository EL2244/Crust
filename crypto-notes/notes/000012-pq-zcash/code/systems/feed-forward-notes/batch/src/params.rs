//! The parameters of Section I, at profile P1 and for two inputs and two outputs.

use crate::field::*;
use crate::oracle::Type;

/// Copies per note, k.
pub const COPIES: usize = 16;
/// Seeds per lane N = 2^7, lanes and co-path limit.
pub const LOG_SEEDS: usize = 7;
pub const SEEDS: usize = 1 << LOG_SEEDS;
pub const LANES: usize = 19;
pub const COPATH: usize = 98;
/// The largest family.
pub const FAMILY: usize = 8;
/// Hexadecimal digits of a value.
pub const DIGITS: usize = 13;
pub const FOLDS: usize = 3;
/// The messages that the compressed form replaces: z, the three folds, Pi and f-bar.
pub const MESSAGES: usize = FOLDS + 3;
pub const Z: usize = 0;
pub const PI: usize = FOLDS + 1;
pub const F_BAR: usize = FOLDS + 2;
/// The expiry window w_e, in blocks.
pub const WINDOW: usize = 8;
/// The longest message of a slot, in bytes.
pub const MEMO: usize = 32;

/// What the states of a session hash: the clear messages, the commitments of Sigma, or both, as in
/// Proposition 7(b).
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Session {
    Clear,
    Compressed,
    Either,
}

/// A check that a test may switch off, to show that it is what stops an attack.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Check {
    /// the term that ties net to the exit
    Net,
    /// the exponent tau + 1 of that term, which no lane shares
    Exponent,
    /// the ranges of the digits of values, of the beta_l and of the bits of e
    Digits,
    Folds,
    Bits,
    /// the equations of the outputs
    Outputs,
    /// the check at zeta and the two column checks of the clear form
    Zeta,
    Columns,
    /// the weights of W and of the out-of-domain answers in step 4 of Sigma, and those of the slots
    SigmaW,
    SigmaAnswers,
    SigmaWeights,
    /// the last claims of steps 3, 4 and 5 of Sigma, and the two kinds of claim in step 6
    SigmaTable,
    SigmaSlots,
    SigmaWires,
    SigmaEvaluation,
    SigmaColumns,
    /// both checks that read the values of the rows: SigmaWires and SigmaEvaluation
    SigmaRows,
    Sketch,
    Nullifiers,
    Delta,
    /// the zero bits of the challenges of one type
    Zeros(Type),
    Signature,
    StepEight,
}

#[derive(Clone)]
pub struct Params {
    pub session: Session,
    pub seeded: bool,
    pub log_slots: usize,
    pub folds: [usize; FOLDS],
    pub top_bits: usize,
    pub degree: usize,
    /// n_f, s, t, the positions N' and the depth of the tree over them
    pub wires: usize,
    pub multiplier: usize,
    pub shown: usize,
    pub positions: usize,
    pub log_positions: usize,
    /// zero bits
    pub z_rho0: u32,
    pub z_delta: u32,
    pub z_fold: [u32; FOLDS],
    pub z_lambda: u32,
    pub z_zeta: u32,
    pub z_x: u32,
    /// Sigma: packing, inverse rate, queries and zero bits
    pub log_pack: usize,
    pub log_rate: usize,
    pub queries: usize,
    pub z_sigma: u32,
    pub z_q: u32,
    /// The variables of F_J that a posted contraction has fixed.
    pub contracted: usize,
    pub off: Option<Check>,
    /// For tests: the aggregator commits to false values on the last quarter of Sigma's domain.
    pub spoiled: bool,
    pub fold_coefficients: Vec<Interpolator>,
    pub pi_coefficients: Interpolator,
    /// for f and f', and for f_0
    pub encoders: [Encoder; 2],
}

/// A shape of the table, with the length of the validators' sketch.
#[derive(Clone, Copy)]
pub struct Shape {
    pub folds: [usize; FOLDS],
    pub top_bits: usize,
    pub contracted: usize,
}

pub const ROWS_26: Shape = Shape { folds: [16, 8, 8], top_bits: 16, contracted: 7 };
pub const ROWS_32: Shape = Shape { folds: [32, 32, 16], top_bits: 18, contracted: 6 };

fn log_binomial(n: usize, k: usize) -> f64 {
    (0..k).map(|i| ((n - i) as f64 / (i + 1) as f64).log2()).sum()
}

impl Params {
    /// Chooses t, s and the zero bits so that every edge of Theorem 5 has density at most 2^-128,
    /// and the parameters of Sigma within the range of Lemma 7(b).
    pub fn new(
        shape: Shape,
        log_slots: usize,
        session: Session,
        seeded: bool,
        log_positions: usize,
        z_x: u32,
    ) -> Params {
        let Shape { folds, top_bits, contracted } = shape;
        let degree = *folds.iter().chain(&[16, top_bits]).max().unwrap();
        let input = LANES + 7 + FOLDS + top_bits + DIGITS + folds.iter().map(|a| a - 1).sum::<usize>();
        let constrained = 2 * input + 2 * (DIGITS + 3) + degree - 1;
        let log_p = 64.0 + (1.0 - 0.5f64.powi(32)).log2();
        let target = 128.0 + log_slots as f64;
        // With two histories in each list, every edge of the session has to be half as dense.
        let extra = (session == Session::Either) as u32;
        let (shown, wires, multiplier, positions) = (10..)
            .find_map(|t| {
                let (n_f, n) = (constrained + t + 1, (1 << log_positions) / t * t);
                let s = (1..)
                    .find(|s| (s + 1) as f64 * log_p >= target + extra as f64 + log_binomial(n, n_f + 2 * s + 1))?;
                let spot = t as f64 * (n as f64 / (n_f + 3 * s) as f64).log2();
                (spot >= target - z_x as f64).then_some((t, n_f, s, n))
            })
            .unwrap();
        let zeros = |e: f64| (target + e.log2() - 2.0 * log_p).ceil() as u32 + extra;
        let log_len = |n: usize| n.next_power_of_two().ilog2() as usize;
        let mut p = Params {
            session,
            seeded,
            log_slots,
            folds,
            top_bits,
            degree,
            wires,
            multiplier,
            shown,
            positions,
            log_positions,
            z_rho0: zeros(1.0),
            z_delta: 10 + extra,
            z_fold: folds.map(|a| zeros(a as f64 - 1.0)),
            z_lambda: zeros(1.0),
            z_zeta: zeros(degree as f64),
            z_x: z_x + extra,
            log_pack: 0,
            log_rate: 0,
            queries: 0,
            z_sigma: if degree <= 16 { 12 } else { 13 },
            z_q: z_x - 2,
            contracted,
            off: None,
            spoiled: false,
            fold_coefficients: folds.iter().map(|&a| Interpolator::new(0, a)).collect(),
            pi_coefficients: Interpolator::new(1, degree),
            encoders: [wires, wires + multiplier].map(|n| Encoder::new(log_len(n), log_positions)),
        };
        p.choose_code();
        p
    }

    /// The packing and rate with the fewest estimated bytes. Rates below 2^-6 would save little,
    /// and each halving doubles the aggregator's work on the codewords.
    fn choose_code(&mut self) {
        let mut best = f64::MAX;
        for pack in 0..8 {
            for rate in 1..=6 {
                let log_n = self.log_slots + pack + rate;
                let t = ((128.0 - self.z_q as f64) / (rate as f64 / 2.0 - 1.05f64.log2())).ceil();
                let rows = |o: usize| self.widths()[o].div_ceil(1 << pack);
                let all: usize = (0..MESSAGES).map(rows).sum();
                let column = 2 * all - rows(Z);
                let paths = 32.0 * MESSAGES as f64 * (log_n as f64 - t.log2() + 0.6);
                let size = t * (8.0 * column as f64 + paths) + (16 * all + (32 << (self.log_slots + pack))) as f64;
                if log_n <= 23 && size < best {
                    (best, self.log_pack, self.log_rate, self.queries) = (size, pack, rate, t as usize);
                }
            }
        }
    }

    pub fn checks(&self, c: Check) -> bool {
        let rows = self.off == Some(Check::SigmaRows) && matches!(c, Check::SigmaWires | Check::SigmaEvaluation);
        self.off != Some(c) && !rows
    }
    /// The zero bits z that a challenge of this type must have.
    pub fn zeros(&self, ty: Type, z: u32) -> u32 {
        if self.checks(Check::Zeros(ty)) { z } else { 0 }
    }
    pub fn slots(&self) -> usize {
        1 << self.log_slots
    }
    /// The rows that fold to one entry of F_J.
    pub fn block(&self) -> usize {
        self.folds.iter().product()
    }
    pub fn has_clear(&self) -> bool {
        self.session != Session::Compressed
    }
    pub fn has_sigma(&self) -> bool {
        self.session != Session::Clear
    }
    /// The lengths of the six messages.
    pub fn widths(&self) -> [usize; MESSAGES] {
        let fold = |l: usize| 2 * (self.folds[l] - 1);
        [self.wires + self.multiplier, fold(0), fold(1), fold(2), self.degree, self.wires]
    }
    pub fn constraints(&self) -> usize {
        2 + 6 + 2 * (FOLDS + self.top_bits) + 4 * DIGITS
    }
    /// The tweak of ed, of the digest of step 3 and, with the step number added, of the states. It
    /// fixes the classes that their pointers name.
    pub fn class(&self) -> u32 {
        let code = self.log_slots + self.log_pack + self.log_rate;
        let depths = self.log_slots | self.top_bits << 4 | code << 9 | self.log_positions << 14 | self.log_pack << 19;
        (depths as u32) << 10 | (self.session as u32) << 8
    }
    /// What st_1 hashes.
    pub fn encoding(&self) -> Vec<u32> {
        let sizes = [self.log_slots, self.top_bits, self.wires, self.multiplier, self.shown, self.positions];
        let sigma = [self.log_pack, self.log_rate, self.queries];
        let zeros = [self.z_rho0, self.z_delta, self.z_lambda, self.z_zeta, self.z_x, self.z_sigma, self.z_q];
        let sizes = sizes.iter().chain(&self.folds).chain(&sigma).map(|&x| x as u32);
        [self.session as u32, self.seeded as u32].into_iter().chain(sizes).chain(zeros).chain(self.z_fold).collect()
    }

    // The wires, in the order of Section F.1.
    pub fn input(&self, i: usize) -> InputWires {
        let pads = self.folds.iter().map(|a| a - 1).sum::<usize>();
        let v = self.shown + 1 + i * (LANES + 7 + FOLDS + self.top_bits + DIGITS + pads);
        let (mu, beta) = (v + LANES, v + LANES + 7);
        let digits = beta + FOLDS + self.top_bits;
        let pad = |l: usize| digits + DIGITS + self.folds[..l].iter().map(|a| a - 1).sum::<usize>();
        InputWires { v, mu, chi: mu + 3, mask: mu + 6, beta, e: beta + FOLDS, digits, pads: [pad(0), pad(1), pad(2)] }
    }
    /// The digits of output o, which its masked invoice follows.
    pub fn output(&self, o: usize) -> usize {
        self.input(2).v + o * (DIGITS + 3)
    }
    pub fn omega(&self) -> usize {
        self.output(2)
    }
}

pub struct InputWires {
    pub v: usize,
    pub mu: usize,
    pub chi: usize,
    pub mask: usize,
    pub beta: usize,
    pub e: usize,
    pub digits: usize,
    pub pads: [usize; FOLDS],
}
