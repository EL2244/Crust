//! Round errors: the ledger of a proof's rounds, each with its error in bits (aggregate-proof-system.md
//! section 9 for the outer format).
//!
//! A Ledger is made for one proof's parameters. It first fixes the code of every level of the inner format
//! (the list parameter m, and with it the list L_i), so that the rounds between the first commitment and the
//! opening can be charged L_0 each. The parts of the verifier before the opening (the Keccak layers, the
//! linear check and ring switch, the rows and the statement) add their lines in the order of the protocol,
//! and opening() then adds the opening's lines. Each line is -log2 of the chance that its round makes a false
//! claim true. The builder checks that every line meets the target; no verifier reads a ledger. The outer
//! format has lines of its own, which Ledger::outer lists whole.
use super::list_bounds::Analysis;
use super::list_bounds::MOST_EXTRACTION;
use super::list_bounds::Q_BITS;
use super::list_bounds::Shape;
use super::params::M0_MAX;
use super::params::Params;
use super::transcript::grind_bits;
use super::transcript::outer_pow;
use crate::outer::field::ED;

/// The bits of the field of the challenges in this build.
pub const FIELD_BITS: f64 = 64.0 * ED as f64;
/// The bits that each round of the inner format must reach.
pub const INNER_TARGET: f64 = super::params::INNER_TARGET as f64;
/// The bits of the smaller field of the format near category 3 (two-layer-variants.md section 2).
pub const E2_BITS: f64 = super::transcript::SMALL_BITS as f64;
/// The coordinates of the ring switch's challenge in the format near category 3: 64 claims of ED - 1 limbs
/// each, padded to a power of two.
pub const SWITCH_ND: usize = (64 * (ED - 1)).next_power_of_two().trailing_zeros() as usize;
/// The largest list parameter tried at the levels after the first.
pub const M_CAP: u64 = 1024;

pub use crate::boolean::opening::errors::{Code, code_at, fold_numerator};
/// The code at the largest m from 3 to m_max whose fold round meets the target; None if none does.
pub fn best_code(dim: usize, rate: usize, field_bits: f64, target: f64, m_max: u64) -> Option<Code> {
    let ok = |m| {
        let c = code_at(dim, rate, m);
        fold_numerator(&c) <= field_bits - target && c.alpha < 1.0
    };
    let (mut lo, mut hi) = (3u64, m_max.max(3));
    if !ok(lo) {
        return None;
    }
    while lo < hi {
        let mid = (lo + hi).div_ceil(2);
        if ok(mid) { lo = mid } else { hi = mid - 1 }
    }
    Some(code_at(dim, rate, lo))
}
/// The queries that, with the grinding, reach the target; 0.001 bit is left for the batching term that shares
/// the round.
pub fn queries(c: &Code, grind: usize, target: f64) -> usize {
    ((target + 0.001 - grind_bits(grind)) / -c.alpha.log2()).ceil().max(1.0) as usize
}
/// The bits of the query round of a level of the inner format: 2^-g (alpha^t + L_next (t + 2) / Q).
pub fn query_bits(c: &Code, t: usize, grind: usize, next_list: f64, field_bits: f64) -> f64 {
    let t = t as f64;
    let (q, b) = (t * c.alpha.log2(), (next_list * (t + 2.0)).log2() - field_bits);
    let sum = q.max(b) + (1.0 + 2f64.powf(q.min(b) - q.max(b))).log2();
    grind_bits(grind) - sum
}

/// The bits of the query round of a level of the outer format: 2^-g (alpha^t + 1 / Q).
pub fn index_bits(alpha: f64, t: usize, grind: usize) -> f64 {
    let queries = t as f64 * alpha.log2() + Q_BITS;
    Q_BITS + grind_bits(grind) - (queries.exp2() + 1.0).log2()
}
/// The code of level i of the outer format.
pub fn outer_shape(p: &Params, i: usize) -> Shape {
    Shape { n: p.n_after(i), k: p.levels[i].k, depth: p.depth(i) }
}
/// An analysis of each level of the outer format. Each level takes the largest agreement at which its queries
/// meet the target with 0.001 bit to spare, since the list and the decoder's work fall as it grows. None if
/// that agreement lies too near the Johnson bound for a list or, at level 0, for the decoder.
pub fn outer_analysis(p: &Params) -> Option<Vec<Analysis>> {
    let goal = p.target() as f64 + 0.001;
    let level = |(i, l): (usize, &super::params::Level)| {
        let s = outer_shape(p, i);
        let (rows, k) = (s.rows(), l.k as u64);
        let meets = |a: u64| index_bits((a + k - 2) as f64 / rows as f64, l.queries(), l.grind) >= goal;
        let (mut lo, mut hi) = (s.degree(), rows.checked_sub(k)?);
        while lo < hi {
            let mid = hi - (hi - lo) / 2;
            if meets(mid) { lo = mid } else { hi = mid - 1 }
        }
        s.at(lo).filter(|_| i > 0 || s.extraction(lo, p.cols()) < MOST_EXTRACTION)
    };
    p.levels.iter().enumerate().map(level).collect()
}

/// The rounds of one proof with their errors in bits.
#[derive(Clone, Debug)]
pub struct Ledger {
    /// The lines: a name and the bits.
    pub lines: Vec<(String, f64)>,
    /// The bits of the field of the challenges.
    pub field_bits: f64,
    /// The bits that each line must reach.
    pub target: f64,
    /// The code of each level of the inner format, fixed when the ledger is made.
    pub codes: Vec<Code>,
    /// The grinding value of each nonce of the outer format, in the order of the protocol.
    pub nonces: Vec<usize>,
    p: Params,
    /// Set once the binding sample is drawn: later rounds carry a list of one.
    sampled: bool,
    opened: bool,
}
impl Ledger {
    /// The ledger of a proof with these parameters, in this build's field and at its format's target.
    pub fn new(p: &Params) -> Self {
        Self::with(p, FIELD_BITS, p.target() as f64)
    }
    /// The grinding value before a round of this degree over the smaller field.
    pub fn short_nonce(&self, degree: usize) -> usize {
        if self.p.outer_class().is_some() {
            outer_pow(degree)
        } else {
            super::transcript::level3_pow_bits(degree)
        }
    }
    /// The ledger of a proof with these parameters in a field of field_bits bits, against a target.
    pub fn with(p: &Params, field_bits: f64, target: f64) -> Self {
        // For each level the largest m (capped, M0_MAX at level 0) whose fold meets the target, then the
        // smallest m at or below it whose queries still meet the target: the smallest list that serves.
        let scalar = if p.outer_class().is_some() { 0 } else { p.levels.len() };
        let codes = (0..scalar)
            .map(|i| {
                let (l, dim) = (&p.levels[i], p.n_after(i));
                let cap = if i == 0 { M0_MAX } else { M_CAP };
                match best_code(dim, l.rate, field_bits, target, cap) {
                    None => code_at(dim, l.rate, 3),
                    Some(c) if c.m <= 3 => c,
                    Some(c) => {
                        let (mut lo, mut hi) = (3, c.m);
                        while lo < hi {
                            let mid = (lo + hi) / 2;
                            if queries(&code_at(dim, l.rate, mid), l.grind, target) <= l.queries() {
                                hi = mid
                            } else {
                                lo = mid + 1
                            }
                        }
                        code_at(dim, l.rate, lo)
                    }
                }
            })
            .collect();
        Self {
            lines: Vec::new(),
            field_bits,
            target,
            codes,
            nonces: Vec::new(),
            p: p.clone(),
            sampled: false,
            opened: false,
        }
    }
    /// The list at level 0, which multiplies each round before the binding sample.
    pub fn l0(&self) -> f64 {
        self.codes[0].list
    }
    /// Adds a line given in bits.
    pub fn bits(&mut self, name: impl Into<String>, bits: f64) {
        self.lines.push((name.into(), bits))
    }
    /// Adds a round over the field of the challenges: a false claim survives only at a root of a non-zero
    /// polynomial of this degree for each element of the list, which is L_0, or 1 after the binding sample.
    pub fn round(&mut self, name: impl Into<String>, degree: f64) {
        let l = if self.sampled { 1.0 } else { self.l0() };
        self.round_list(name, degree, l)
    }
    /// Adds a round with a list of its own.
    pub fn round_list(&mut self, name: impl Into<String>, degree: f64, list: f64) {
        let b = self.field_bits - (degree * list).log2();
        self.bits(name, b)
    }
    /// Adds a round over the smaller field with g bits of grinding: 2^-g degree / 2^192 over E' near category
    /// 3, after the binding sample, and 2^-g degree / Q over E_2 in the outer format, after the first points.
    pub fn round_e2(&mut self, name: impl Into<String>, degree: f64, g: usize) {
        assert!(self.sampled, "E' rounds follow the binding sample");
        if self.p.outer_class().is_some() {
            return self.ground(name, degree, g);
        }
        self.bits(name, E2_BITS + g as f64 - degree.log2())
    }
    /// Adds a round of the outer format whose error is numerator / Q before a nonce of this grinding value.
    fn ground(&mut self, name: impl Into<String>, numerator: f64, grind: usize) {
        self.nonces.push(grind);
        self.bits(name, Q_BITS + grind_bits(grind) - numerator.log2())
    }
    /// The lines of the outer format (aggregate-proof-system.md section 9) under this analysis of each level.
    /// Without one, the ledger holds a single line of no bits.
    pub fn outer(p: &Params, field_bits: f64, found: Option<Vec<Analysis>>) -> Self {
        let mut l = Self::with(p, field_bits, p.target() as f64);
        let (Some(f), Some(found)) = (p.frame(), found) else {
            l.bits("no analysis of the levels", 0.0);
            return l;
        };
        let lay = &p.lay;
        let short =
            |l: &mut Self, name: String, degree: usize| l.ground(name, degree as f64, outer_pow(degree));
        // A level's first points follow its root and take no nonce.
        let points = |l: &mut Self, i: usize| l.bits(format!("level {i} points"), -found[i].bad_points[0]);
        points(&mut l, 0);
        l.sampled = true;
        super::keccak_layers::front::ledger_slices(lay, &mut l, true);
        short(&mut l, "switch, row point and rho".into(), lay.m() + 7);
        // The last five row rounds have one degree more.
        for k in (0..lay.m()).rev() {
            short(&mut l, format!("row round {k}"), if k >= 5 { 3 } else { 4 })
        }
        l.ground("selectors, statement point and batching", (lay.sl + 5) as f64, f.gm);
        for (i, (lv, x)) in p.levels.iter().zip(&found).enumerate() {
            for j in 0..lv.k {
                if j > 0 {
                    short(&mut l, format!("level {i} merge {j}"), 1)
                }
                // Of the Q^2 pairs of draws, 3.5 Q + L may serve a cheat. The next points come in the same
                // round.
                let next = x.bad_points.get(j + 1).map_or(0.0, |e| (e + Q_BITS).exp2());
                l.ground(
                    format!("level {i} fold {j}"),
                    3.5 + x.list as f64 * (-Q_BITS).exp2() + next,
                    outer_pow(4),
                )
            }
            if i + 1 < found.len() {
                points(&mut l, i + 1)
            }
            l.nonces.push(lv.grind);
            l.bits(format!("level {i} queries"), index_bits(x.alpha, lv.queries(), lv.grind))
        }
        for k in (0..p.final_vars()).rev() {
            short(&mut l, format!("final round {k}"), 2)
        }
        l
    }
    /// Adds the binding sample, drawn after the first root: C(L_0, 2) 2^mu / Q. Later rounds carry a list of
    /// one.
    pub fn binding_sample(&mut self) {
        let l = self.l0();
        let b = self.field_bits - (l * (l - 1.0) / 2.0).max(1.0).log2() - self.p.lay.mu as f64;
        self.bits("binding sample", b);
        self.sampled = true;
    }
    /// Adds the ring switch of the format near category 3: its challenge of SWITCH_ND coordinates, with a
    /// list of one.
    pub fn switch_level3(&mut self) {
        self.round_list(format!("two-field ring switch, delta in E^{SWITCH_ND}"), SWITCH_ND as f64, 1.0)
    }
    /// Adds the rounds of the opening: for each level its fold rounds, the sample outside the domain of the
    /// next level (if its list is above one) and its query round, then the last rounds.
    pub fn opening(&mut self) {
        assert!(!self.opened, "one opening a ledger");
        self.opened = true;
        let (fb, p) = (self.field_bits, self.p.clone());
        for (i, l) in p.levels.iter().enumerate() {
            let c = self.codes[i];
            self.bits(
                format!("level {i} fold, {} rounds (m = {}, list {})", l.k, c.m, c.list),
                fb - fold_numerator(&c),
            );
            let next = self.codes.get(i + 1).map_or(1.0, |n| n.list);
            let v = p.n_after(i);
            if next > 1.0 {
                self.bits(
                    format!("level {i} out-of-domain sample ({v} variables, list {next})"),
                    fb - (next * (next - 1.0) / 2.0).log2() - v as f64,
                )
            }
            let t = l.queries();
            let b = query_bits(&c, t, l.grind, next, fb);
            self.bits(
                format!(
                    "level {i} queries ({t} at {:.4} bits, grind {:.3})",
                    -c.alpha.log2(),
                    grind_bits(l.grind)
                ),
                b,
            );
        }
        self.bits(format!("final rounds ({})", p.final_vars()), fb - 1.0);
    }
    /// Charges each run of challenges, drawn with no message of the prover between them and named by prefixes
    /// of lines, as one line whose error is the sum of its lines' errors. It panics on a prefix that matches no line.
    pub fn charge_runs(&mut self, runs: &[&[&str]]) {
        for run in runs {
            for p in *run {
                assert!(
                    self.lines.iter().any(|(n, _)| n.starts_with(p)),
                    "no line of the ledger begins with {p}"
                )
            }
            let (inr, out): (Vec<_>, Vec<_>) =
                self.lines.drain(..).partition(|(n, _)| run.iter().any(|p| n.starts_with(p)));
            self.lines = out;
            let e: f64 = inr.iter().map(|x| 2f64.powf(-x.1)).sum();
            self.lines.push((
                format!("run: {}", inr.iter().map(|x| x.0.as_str()).collect::<Vec<_>>().join(" + ")),
                -e.log2(),
            ));
        }
    }
    /// The smallest line in bits.
    pub fn min(&self) -> f64 {
        self.lines.iter().map(|x| x.1).fold(f64::INFINITY, f64::min)
    }
    /// Whether every line meets the target.
    pub fn meets(&self) -> bool {
        self.min() >= self.target
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outer::layout::Layout;
    use crate::outer::params::ProofFormat;

    fn two_lines() -> Ledger {
        let lay = Layout { mu: 14, lu: 4, nb: 2, na: 1, mi: 3, sl: 6, cut: 1 << 12 };
        let mut l = Ledger::new(&Params { lay, levels: vec![], format: ProofFormat::Inner });
        l.bits("first", 218.5);
        l.bits("second", 218.5);
        l
    }
    #[test]
    fn a_run_adds_its_errors_against_the_inner_target() {
        let mut l = two_lines();
        assert!(l.meets());
        l.charge_runs(&[&["first", "second"]]);
        assert!(l.min() == 217.5 && !l.meets())
    }
    #[test]
    #[should_panic(expected = "no line of the ledger begins with third")]
    fn a_run_names_lines_that_exist() {
        two_lines().charge_runs(&[&["first", "third"]])
    }
}
