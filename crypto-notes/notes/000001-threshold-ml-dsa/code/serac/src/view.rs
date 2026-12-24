//! The public side of an attempt: what has opened, and the tests on it. Signers and the coordinator compute it alike.
use crate::Abort;
use crate::key;
use crate::profile::CORE;
use crate::profile::Kind;
use crate::profile::NONCE;
use crate::profile::Part;
use crate::profile::Profile;
use crate::rule;
use mldsa::Poly;
use mldsa::Q;
use mldsa::Set::MlDsa65;
use mldsa::ring;
use nunatak_cores::profile::Runs;
use nunatak_cores::values;
use seed_engine::Set;
use seed_engine::prime;
use seed_engine::prime::Six;
use seed_engine::wire;

/// The margin 16 beta.
const MARGIN: i64 = 16 * 196;
/// Bytes of the three first values toward a keeper.
pub const FIRST: usize = 64 + Six::BYTES;

/// The constants under one key.
#[derive(Clone)]
pub struct Limits {
    /// The profile.
    pub profile: Profile,
    /// The window of each place of a stage.
    window: Vec<(i64, i64)>,
    /// For each slot its places in a stage, and the mask of its places in a core.
    pub slots: Vec<(Runs, [u64; CORE / 64])>,
    pub(crate) without: u64,
    /// At a party of the sealed form, the name of the key.
    #[cfg(feature = "sealed")]
    pub(crate) kid: Option<seed_engine::hash::Digest>,
}

/// The mask of these places in each stage of a core.
fn mask_of(runs: &Runs, stages: usize, block: usize) -> [u64; CORE / 64] {
    let mut mask = [0; CORE / 64];
    for stage in 0..stages {
        values::scatter_bits(&mut mask, stage * block, &[u64::MAX; CORE / 64], 0, 1, runs);
    }
    mask
}

impl Limits {
    /// For a profile.
    pub fn new(profile: &Profile) -> Limits {
        let (c, mut window, mut slots) = (&profile.cores, Vec::new(), Vec::new());
        let ranges = c.places().1;
        for l in 0..c.block() {
            window.push(ranges[l].block);
        }
        for s in 0..c.slots {
            let runs = c.runs(c.block(), s);
            let mask = mask_of(&runs, c.stages, c.block());
            slots.push((runs, mask));
        }
        Limits {
            profile: *profile,
            window,
            slots,
            without: 0,
            #[cfg(feature = "sealed")]
            kid: None,
        }
    }

    /// The same with rules left out.
    #[cfg(feature = "lab")]
    pub fn without(profile: &Profile, without: u64) -> Limits {
        Limits { without, ..Limits::new(profile) }
    }

    /// Whether a rule is in force. Only tests leave rules out.
    pub(crate) fn holds(&self, rule: u64) -> bool {
        !cfg!(feature = "lab") || self.without & rule == 0
    }

    /// Bytes of the top of a block in all stages.
    pub fn top_bytes(&self, part: &Part) -> usize {
        wire::bytes(4 * self.profile.cores.stages * part.1, 1)
    }

    /// Bytes of the common part of the reply to the top or to a stage.
    pub fn reply_bytes(&self, parts: &[Part], step: usize) -> usize {
        let c = &self.profile.cores;
        if step > 0 {
            return wire::bytes(c.block(), 23) + 7 * (step == c.stages) as usize;
        }
        let mut sum = 0;
        for b in 0..parts.len() {
            sum += self.top_bytes(&parts[b]);
        }
        sum
    }

    /// Bytes that signer j sends for the top, a stage or, after the stages, the release of the second kind.
    pub fn sent_bytes(&self, parts: &[Part], step: usize, j: usize) -> usize {
        let (p, mut top, mut places) = (&self.profile, 0, 0);
        for b in 0..parts.len() {
            if (parts[b].2 >> j) & 1 == 1 {
                top += self.top_bytes(&parts[b]);
                places += parts[b].1;
            }
        }
        let tags = if p.kind == Kind::First { 64 * p.cores.f } else { 0 };
        #[cfg(feature = "sealed")]
        if p.seals(step) {
            let low = wire::bytes(places, 23) + 7 * (step == p.cores.stages) as usize;
            return 32 * (p.t - 1) + if step == 0 { top } else { low };
        }
        if step == 0 {
            top
        } else if step <= p.cores.stages {
            wire::bytes(places, 23) + (7 + tags) * (step == p.cores.stages) as usize
        } else {
            (FIRST + 32) * (p.cores.f + 1) + wire::bytes(NONCE, 23)
        }
    }
}

/// What an attempt has shown.
pub struct View {
    mu: [u8; 64],
    difference: Vec<u32>,
    /// The blocks of a stage.
    pub parts: Vec<Part>,
    /// The four digits of the reply to the top, by place.
    pub top: Vec<u64>,
    /// w_1.
    pub w1: [Poly; 6],
    /// The commitment hash.
    pub c_tilde: [u8; 64],
    /// The challenge.
    pub c: Poly,
    /// The first half of c(X) c(1 / X).
    pub square: [i64; 128],
    /// The sums of the blocks, psi' - x_0.
    pub low: Vec<u32>,
    /// D.
    pub d: u64,
}

/// Writes the top of one block, from exactly its bytes, at its places.
fn place_top(top: &mut [u64], limits: &Limits, part: &Part, b: &[u8]) -> Result<(), Abort> {
    let (c, (from, len, _)) = (&limits.profile.cores, *part);
    let bits = wire::take_bits(b, 4 * c.stages * len)?;
    for i in 0..4 * c.stages {
        wire::copy_bits(top, i / c.stages * CORE + i % c.stages * c.block() + from, &bits, i * len, len);
    }
    Ok(())
}

/// The four digits at place l plus a public number, modulo 16.
fn high(top: &[u64], lead: u32, l: usize) -> u32 {
    let mut w = lead;
    for e in 0..4 {
        w += (((top[(e * CORE + l) / 64] >> (l % 64)) & 1) as u32) << e;
    }
    w & 15
}

impl View {
    /// From the reply J', mu and the signers.
    pub fn new(limits: &Limits, difference: &[u32], mu: &[u8; 64], signers: Set) -> View {
        View {
            mu: *mu,
            difference: difference.to_vec(),
            parts: limits.profile.parts(signers),
            top: vec![0; 4 * CORE / 64],
            w1: [[0; 256]; 6],
            c_tilde: [0; 64],
            c: [0; 256],
            square: [0; 128],
            low: vec![0; CORE],
            d: 0,
        }
    }

    /// Takes the common part of the reply to the top or to a stage, and says whether the attempt goes on.
    pub fn take(&mut self, limits: &Limits, step: usize, reply: &[u8]) -> Result<bool, Abort> {
        let c = &limits.profile.cores;
        if step > c.stages || reply.len() != limits.reply_bytes(&self.parts, step) {
            return Err(Abort::Malformed);
        }
        if step == 0 {
            return self.take_top(limits, reply);
        }
        let (n, len) = (c.block(), wire::bytes(c.block(), 23));
        let sums = wire::take_residues(&reply[..len], n)?;
        if step == c.stages {
            self.d = prime::take(&reply[len..], 1)?[0];
        }
        Ok(self.take_low(limits, &sums, (step - 1) * n))
    }

    /// Keeps the sums of a stage from place from on, and says whether all lie in the window.
    fn take_low(&mut self, limits: &Limits, sums: &[u32], from: usize) -> bool {
        let (q, mut good) = (Q as i64, true);
        let cell = ((q - 1) >> (limits.profile.cores.middle + 4)) * 16;
        let margin = if limits.holds(rule::MARGIN) { MARGIN } else { 0 };
        for l in 0..sums.len() {
            self.low[from + l] = sums[l];
            let (low, (below, above)) =
                ((sums[l] as i64 + cell * self.difference[from + l] as i64) % q, limits.window[l]);
            good &= above + margin <= low && low < q - below - margin;
        }
        good
    }

    fn take_top(&mut self, limits: &Limits, reply: &[u8]) -> Result<bool, Abort> {
        let (mut top, mut at, mut state) = (vec![0; 4 * CORE / 64], 0, Ok(()));
        for b in 0..self.parts.len() {
            let size = limits.top_bytes(&self.parts[b]);
            if state.is_ok() {
                state = place_top(&mut top, limits, &self.parts[b], &reply[at..at + size]);
            }
            at += size;
        }
        state?;
        self.top = top;
        for l in 0..CORE {
            self.w1[l / 256][l % 256] = high(&self.top, self.difference[l] >> limits.profile.cores.middle, l);
        }
        self.c_tilde = mldsa::hash::commitment_hash(MlDsa65, &self.mu, &self.w1);
        let (challenge, whole) = mldsa::sample::try_challenge(MlDsa65, &self.c_tilde);
        self.c = challenge;
        self.square = key::correlation(&[ring::centred(&challenge)]);
        Ok(whole && (key::spread(&self.square) <= 1700 || !limits.holds(rule::ADMITTED)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_window_keeps_its_margin_at_both_ends() {
        for (t, n, f, without) in [(3, 4, 1, 0), (5, 9, 4, 0), (17, 25, 8, 0), (3, 4, 1, rule::MARGIN)] {
            let (p, q) = (Profile::row(t, n, f, 2).unwrap(), Q as i64);
            let (limits, ranges) = (Limits { without, ..Limits::new(&p) }, p.cores.places().1);
            let margin = if limits.holds(rule::MARGIN) { 3136 } else { 0 };
            for (step, l) in [(1, 0), (1, 767), (2, 300)] {
                let (below, above) = ranges[l].block;
                let edges = [above + margin - 1, above + margin, q - below - margin - 1, q - below - margin];
                let passes = edges.map(|low| {
                    let mut view = View::new(&limits, &[3; CORE], &[0; 64], (1 << t) - 1);
                    let shift = 48 * ((q - 1) >> (p.cores.middle + 4));
                    let (mut sums, mut reply) = (vec![Q / 4; 768], Vec::new());
                    sums[l] = (low - shift).rem_euclid(q) as u32;
                    wire::put_values(&mut reply, &sums, 23);
                    reply.resize(limits.reply_bytes(&view.parts, step), 0);
                    view.take(&limits, step, &reply).unwrap()
                });
                assert_eq!(passes, [false, true, true, false]);
            }
        }
    }

    /// A fill bit in the top of any block, which leaves the view as it was.
    #[test]
    fn a_fill_bit_in_any_block_is_refused() {
        let limits = Limits::new(&Profile::row(5, 5, 2, 1).unwrap());
        let (mut view, mut end, mut seen) = (View::new(&limits, &[0; CORE], &[0; 64], 31), 0, 0);
        let good = vec![1u8; limits.reply_bytes(&view.parts, 0)];
        assert!(view.take(&limits, 0, &good).is_ok());
        let top = view.top.clone();
        for part in view.parts.clone() {
            end += limits.top_bytes(&part);
            let mut bad = vec![0u8; good.len()];
            bad[end - 1] = 128;
            if part.1 % 2 == 1 {
                assert!(view.take(&limits, 0, &bad) == Err(Abort::Malformed) && view.top == top);
                seen += (end < good.len()) as usize;
            }
        }
        assert!(seen > 1);
    }
}
