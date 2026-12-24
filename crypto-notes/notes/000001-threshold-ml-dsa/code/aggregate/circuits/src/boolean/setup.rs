//! The setup of the inner proof's Boolean half: the key `vk`, group 0 of the opening and its claim.
//! Group 0 commits the slot oracle O1, as in specs/aggregate-inner-proof.md, section 9.
//! The Boolean half that runs over a `Setup` is in specs/aggregate-inner-proof.md, section 8.
use crate::boolean::field::E;
use crate::boolean::linear_check::*;
use crate::boolean::opening;
use crate::boolean::rounds::*;
use crate::boolean::transcript::*;
/// The count of salt words that the prover chooses freely at the start of the transcript.
pub const SALT: usize = 4;
/// The most claims that one group of the opening may carry.
/// `Setup::security_bits` counts the opening's rounds for this many.
pub const MAX_CLAIMS: usize = 10;

/// The choices from which a `Setup` is built.
#[derive(Clone, Copy, Debug)]
pub struct Config {
    /// The bits of security that every round must reach.
    pub bits: f64,
    /// The base-2 log of group 0's inverse rate.
    pub log_inv_rate: usize,
    /// The count of low bits of a slot's word index that are row variables of group 0.
    pub log_row: usize,
    /// The level that every group of the opening takes; the key `vk` also absorbs it.
    pub level: u32,
    /// The pinned schedule of the opening.
    pub schedule: opening::Schedule,
}
impl Config {
    /// Builds a config for a rate, a count of row bits and a schedule, with the target bits and level 1.
    pub fn new(log_inv_rate: usize, log_row: usize, schedule: opening::Schedule) -> Self {
        Self { bits: crate::boolean::field::TARGET_BITS, log_inv_rate, log_row, level: 1, schedule }
    }
}
/// The setup of the Boolean half: the prepared slot circuit, the slot bits, the opening's parameters and
/// `vk`.
pub struct Setup {
    /// The prepared slot circuit.
    pub prep: Prepared,
    /// The count of slot bits: there are `2^n` slots.
    pub n: usize,
    /// The config that built this setup.
    pub cfg: Config,
    /// The groups and levels of the opening.
    pub params: opening::Params,
    /// The key: a hash of a fixed label, the circuit's digest, `n`, the row bits, the word 1, the level
    /// and `param_words`. An inner system replaces it by the key of its class and version.
    pub vk: crate::boolean::merkle::Digest,
}
/// Lists the opening's parameters as words, each list after its length.
/// So distinct parameters give distinct words.
pub fn param_words(p: &opening::Params) -> Vec<u64> {
    let mut w = vec![0, 1 + opening::LIST_MAX, 1 << 20, p.groups.len(), p.levels.len(), p.pows.len()];
    w.extend(p.pows.iter().map(|x| *x as usize));
    for g in &p.groups {
        w.extend([g.kappa, g.log_msg, g.log_inv_rate, 0, g.queries, g.level as usize, g.oracles.len()]);
        for o in &g.oracles {
            w.push(o.len());
            w.extend(o);
        }
    }
    for l in &p.levels {
        w.extend([l.fold, l.log_inv_rate, 0, l.queries]);
    }
    w.into_iter().map(|x| x as u64).collect()
}
impl Setup {
    /// Builds group 0 over the columns of O1 that meet a used range, and gives every group the config's
    /// level. It then pins the schedule and calls `with_params`.
    pub(super) fn with_schedule(prep: Prepared, n: usize, cfg: Config, extra: Vec<opening::Group>) -> Self {
        let c = &prep.circuit;
        let a = cfg.log_row;
        let kappa = c.log_words() - a;
        let cols: Vec<usize> =
            (0..1 << kappa).filter(|k| c.used.iter().any(|u| u.0 < (k + 1) << a && u.1 > k << a)).collect();
        let g = opening::Group {
            kappa,
            log_msg: n + a,
            log_inv_rate: cfg.log_inv_rate,
            level: cfg.level,
            queries: 0,
            oracles: vec![cols],
        };
        let groups: Vec<opening::Group> = [g]
            .into_iter()
            .chain(extra.into_iter().map(|g| opening::Group { level: cfg.level, ..g }))
            .collect();
        let params = opening::Params::pinned(groups, &cfg.schedule, cfg.bits);
        Self::with_params(prep, n, cfg, params)
    }
    /// Builds a setup from given parameters and derives `vk`. Panics unless group 0 fits the circuit and
    /// covers every used range, every group has the config's level, and the rounds reach the config's bits.
    pub fn with_params(prep: Prepared, n: usize, cfg: Config, params: opening::Params) -> Self {
        let a = cfg.log_row;
        let (c, g) = (&prep.circuit, &params.groups[0]);
        assert!(
            g.kappa + a == c.log_words()
                && g.log_msg == n + a
                && g.oracles.len() == 1
                && params.groups.iter().all(|g| g.level == cfg.level)
        );
        assert!(
            c.used
                .iter()
                .all(|u| u.0 == u.1 || (u.0 >> a..=(u.1 - 1) >> a).all(|k| g.oracles[0].contains(&k)))
        );
        params.boundaries();
        let mut h = Sponge::new(0);
        h.absorb_bytes(b"aggregate/slot-key");
        for x in
            prep.digest.iter().chain(&[n as u64, a as u64, 1, cfg.level as u64]).chain(&param_words(&params))
        {
            h.absorb(*x);
        }
        let vk = h.squeeze_n();
        let s = Self { prep, n, cfg, params, vk };
        assert!(s.security_bits() >= cfg.bits, "parameters give {} bits", s.security_bits());
        s
    }
    /// Returns the bits of the weakest round that this setup counts.
    /// These rounds are the zerocheck's skip round, the samples, the opening's rounds and a digest collision.
    pub fn security_bits(&self) -> f64 {
        let e = E::BITS as f64;
        let p = &self.params;
        let codes = p.group_codes();
        let pairs: f64 = p
            .groups
            .iter()
            .zip(&codes)
            .map(|(g, c)| {
                let l = 2f64.powf(c.log_list);
                l * (l - 1.0).max(0.0) / 2.0 * (g.log_msg + g.kappa + 6) as f64
            })
            .sum();
        // The skip round has degree at most 127. Here it takes group 0's list; a class's lines take both.
        (e - 127f64.log2() - codes[0].log_list)
            .min(e - pairs.max(1.0).log2())
            .min(p.security_bits(MAX_CLAIMS))
            .min(32.0 * crate::boolean::merkle::DIG as f64)
    }
    /// Observes `vk`, the public words, the statement's length and the statement.
    pub fn observe_with(&self, public: &[u64], statement: &[u64], ch: &mut impl Challenger) {
        ch.observe(&self.vk);
        ch.observe(public);
        ch.observe(&[statement.len() as u64]);
        ch.observe(statement);
    }
    /// Returns group 0's claim on O1 at the point that the linear check leaves.
    pub fn claims(&self, x: &EvalClaim) -> [opening::Claim; 1] {
        let a = self.cfg.log_row;
        [opening::Claim {
            w_col: opening::Weights::Eq(x.p_j[a..].to_vec()),
            w_bit: opening::Weights::Eq(x.p_s.clone()),
            p_row: [&x.out[..], &x.p_j[..a]].concat(),
            value: x.value,
        }]
    }
}
