//! The public side of an attempt: what has opened, and the tests on it. Signers and the coordinator compute it alike.
use crate::Abort;
use crate::key::Group;
use crate::profile::BETA;
use crate::profile::BOUND;
use crate::profile::CORE;
use crate::profile::Form;
use crate::profile::G;
use crate::profile::NONCE;
use crate::profile::Profile;
use crate::profile::Range;
use crate::profile::Runs;
use crate::rule;
use crate::values;
use mldsa::Poly;
use mldsa::Q;
use mldsa::Set;
use mldsa::SignedPoly;
use mldsa::ring;
use seed_engine::wire;

/// Bytes of the four digits of W.
pub const TOP_BYTES: usize = 4 * CORE / 8;
const GAMMA2: i64 = G / 2;
const OMEGA: usize = 55;

/// The constants of the tests under one key.
#[cfg_attr(feature = "lab", derive(Clone))]
pub struct Limits {
    profile: Profile,
    /// The ranges of each place of a nonce and of a core.
    ranges: (Vec<Range>, Vec<Range>),
    t0: [SignedPoly; 6],
    /// For each slot its places in a block, and a mask of its places in a core.
    pub(crate) slots: Vec<(Runs, Vec<u64>)>,
    pub(crate) without: u64,
}

impl Limits {
    /// For a key.
    pub fn new(group: &Group) -> Limits {
        let mut t0 = [[0; 256]; 6];
        for i in 0..6 {
            t0[i] = mldsa::round::power2rounds(&group.t[i]).1;
        }
        let (p, mut slots) = (&group.profile, Vec::new());
        for s in 0..p.slots {
            let (runs, mut mask) = (p.runs(p.block(), s), vec![0; CORE / 64]);
            for stage in 0..p.stages {
                values::scatter_bits(&mut mask, stage * p.block(), &[u64::MAX; CORE / 64], 0, 1, &runs);
            }
            slots.push((runs, mask));
        }
        Limits { profile: *p, ranges: p.places(), t0, slots, without: 0 }
    }

    /// Whether a rule is in force. Only tests leave rules out.
    pub(crate) fn holds(&self, rule: u64) -> bool {
        !cfg!(feature = "lab") || self.without & rule == 0
    }

    /// The ranges of a place of a core.
    fn at_core(&self, l: usize) -> &Range {
        &self.ranges.1[l]
    }

    /// The ranges of a place of a nonce.
    fn at_nonce(&self, l: usize) -> &Range {
        &self.ranges.0[l]
    }

    /// Bytes of the common part of the reply to a step.
    pub fn reply_bytes(&self, step: usize) -> usize {
        if step == 0 {
            TOP_BYTES
        } else if step <= self.profile.stages {
            wire::bytes(self.profile.block(), 23)
        } else {
            wire::bytes(NONCE, 23)
        }
    }

    /// Bytes that a signer sends in a step.
    pub fn sent_bytes(&self, step: usize) -> usize {
        if step <= self.profile.stages {
            self.reply_bytes(step)
        } else if step == self.profile.stages + 1 {
            self.reply_bytes(step) + 64 * self.profile.f
        } else {
            wire::bytes(NONCE, self.profile.release_bits().unwrap_or(23))
        }
    }
}

/// What an attempt has shown.
pub struct View {
    mu: [u8; 64],
    /// x_0, the public top digits and the rounded remainder of each place.
    x0: Vec<u32>,
    high: Vec<u8>,
    rest: Vec<i64>,
    /// The reply to the top.
    pub top: Vec<u8>,
    /// w_1.
    pub w1: [Poly; 6],
    /// The commitment hash.
    pub c_tilde: [u8; 64],
    /// The challenge.
    pub c: Poly,
    /// The sums of the blocks, psi' - x_0.
    pub low: [Poly; 6],
    /// psi.
    pub psi: [Poly; 5],
}

impl View {
    /// From D or J, and mu.
    pub fn new(limits: &Limits, difference: &[u32], mu: &[u8; 64]) -> View {
        let (p, q) = (&limits.profile, Q as u64);
        let (mut x0, mut high, mut rest) = (vec![0; CORE], vec![0; CORE], vec![0; CORE]);
        for l in 0..CORE {
            let d = difference[l] as u64;
            if p.form == Form::Exact {
                let (j, remainder) = values::grid(difference[l], p.middle);
                x0[l] = (16 * d % q) as u32;
                high[l] = (j >> p.middle) as u8 & 15;
                rest[l] = remainder;
            } else {
                x0[l] = (16 * ((q - 1) >> p.cell_bits) * d % q) as u32;
                high[l] = (d >> (p.cell_bits - 4)) as u8 & 15;
            }
        }
        let (top, zero) = (Vec::new(), [0; 256]);
        View {
            mu: *mu,
            x0,
            high,
            rest,
            top,
            w1: [zero; 6],
            c_tilde: [0; 64],
            c: zero,
            low: [zero; 6],
            psi: [zero; 5],
        }
    }

    /// psi' at a place.
    pub fn low_part(&self, l: usize) -> i64 {
        ring::add(self.low[l / 256][l % 256], self.x0[l]) as i64
    }

    /// Takes the common part of the reply to a step before the release, and says whether the attempt goes on.
    pub fn take(&mut self, limits: &Limits, step: usize, reply: &[u8]) -> Result<bool, Abort> {
        let (stages, n) = (limits.profile.stages, limits.profile.block());
        if reply.len() != limits.reply_bytes(step) {
            return Err(Abort::Malformed);
        }
        if step == 0 {
            return Ok(self.take_top(reply));
        }
        if step > stages {
            let sums = wire::take_residues(reply, NONCE)?;
            for l in 0..NONCE {
                self.psi[l / 256][l % 256] = sums[l];
            }
            return Ok(self.nonce_passes(limits));
        }
        let (sums, from) = (wire::take_residues(reply, n)?, (step - 1) * n);
        for l in from..from + n {
            self.low[l / 256][l % 256] = sums[l - from];
        }
        Ok(self.block_passes(limits, from, n) && (step < stages || self.hints_pass(limits)))
    }

    fn take_top(&mut self, reply: &[u8]) -> bool {
        for l in 0..CORE {
            let mut w = self.high[l];
            for e in 0..4 {
                w += ((reply[e * CORE / 8 + l / 8] >> (l % 8)) & 1) << e;
            }
            self.w1[l / 256][l % 256] = w as u32 & 15;
        }
        self.top = reply.to_vec();
        self.c_tilde = mldsa::hash::commitment_hash(Set::MlDsa65, &self.mu, &self.w1);
        let (c, whole) = mldsa::sample::try_challenge(Set::MlDsa65, &self.c_tilde);
        self.c = c;
        whole
    }

    /// The greatest and the least low part that the masks allow at a place.
    fn ends(&self, limits: &Limits, l: usize) -> (i64, i64) {
        let (p, v) = (&limits.profile, self.low_part(l) + self.w1[l / 256][l % 256] as i64 - 8 * G);
        if p.form == Form::Coarse {
            return (v >> 4, v >> 4);
        }
        let centre = limits.at_core(l).centres.1;
        ((v >> 4) + centre, -((15 * p.t() as i64 - v) >> 4) - p.mask_sums().1 + centre)
    }

    fn block_passes(&self, limits: &Limits, from: usize, n: usize) -> bool {
        let margin = if limits.holds(rule::MARGIN) { 16 * BETA } else { 0 };
        let mut good = true;
        for l in from..from + n {
            let (low, (below, above)) = (self.low_part(l), limits.at_core(l).block);
            let rest = if limits.holds(rule::REMAINDER) { self.rest[l] } else { 0 };
            good &= rest + above + margin <= low && low < rest + Q as i64 - below - margin;
            if limits.profile.form == Form::Exact && limits.holds(rule::MASK_RANGE) {
                let (most, least) = self.ends(limits, l);
                good &= least > BETA - GAMMA2 && most < GAMMA2 - BETA;
            }
        }
        good
    }

    fn hints_pass(&self, limits: &Limits) -> bool {
        let mut count = 0;
        for i in 0..6 {
            let shift = ring::challenge_times(&self.c, &limits.t0[i]);
            for j in 0..256 {
                let (most, least) = self.ends(limits, 256 * i + j);
                count += (most + shift[j] as i64 > GAMMA2 || least + shift[j] as i64 <= -GAMMA2) as usize;
            }
        }
        count <= OMEGA || !limits.holds(rule::HINTS)
    }

    fn nonce_passes(&self, limits: &Limits) -> bool {
        let (p, mut good) = (&limits.profile, true);
        for l in 0..NONCE {
            let (range, psi) = (limits.at_nonce(l), self.psi[l / 256][l % 256] as i64);
            good &= range.nonce.1 + 8 * BETA <= psi && psi < Q as i64 - range.nonce.0 - 8 * BETA;
            if p.form == Form::Exact {
                let c0 = range.centres.0;
                let least = 8 * (G + p.mask_sums().0 - c0 - BOUND) + 7 * p.t() as i64;
                good &= least <= psi && psi < 8 * (G - c0 + BOUND) - 6;
            }
        }
        good || !limits.holds(rule::NONCE_RANGE)
    }

    /// z from g and the sum of the releases, or None if 8 does not divide a numerator.
    pub fn response(&self, limits: &Limits, g: &[u8], released: &[u32]) -> Option<[Poly; 5]> {
        let (p, mut z, mut whole) = (&limits.profile, [[0; 256]; 5], true);
        for l in 0..NONCE {
            let (mut sum, centre) = (released[l] as i64, limits.at_nonce(l).centres.0 - G);
            if p.form == Form::Coarse {
                let (shift, bits) = (32 * p.t() as u64, p.release_bits().unwrap_or(23));
                sum = ((released[l] as u64 + shift) & ((1 << bits) - 1)) as i64 - shift as i64;
            }
            let top = self.psi[l / 256][l % 256] as i64 + g[l] as i64 - sum;
            whole &= top & 7 == 0;
            z[l / 256][l % 256] = ring::reduce_signed((top >> 3) + centre);
        }
        if whole { Some(z) } else { None }
    }
}
