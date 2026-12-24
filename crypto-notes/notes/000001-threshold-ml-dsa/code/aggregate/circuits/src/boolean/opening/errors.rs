//! Round-error formulas for the opening, as in specs/aggregate-inner-proof.md, section 11.
//! It bounds the agreement, the list size and the count of bad fold challenges of a Reed-Solomon code.
//! It picks the multiplicity and the query count that meet a target.
//! A `Ledger` records named rounds with their security in bits.
/// Bounds for one Reed-Solomon code at one multiplicity.
#[derive(Clone, Copy, Debug)]
pub struct Code {
    /// The chance that one query passes a word outside the list: `(a - 1) / n` for the agreement `a` in rows.
    pub alpha: f64,
    /// Bound on the list of codewords at the agreement `a`.
    pub list: f64,
    /// The log2 of the count of bad challenges of one fold.
    pub log_exc: f64,
    /// The multiplicity of the list decoding, at least 3.
    pub m: u64,
}
/// Returns the bounds for a code of dimension `k` and length `n` at multiplicity `m`.
/// It panics unless `k` is at least 8, `n` is at least `2 k` and `m` is at least 3.
pub fn code_kn(k: f64, n: f64, m: u64) -> Code {
    let d = (k - 1.0).max(0.5);
    let rho = d / n;
    let (mf, h) = (m as f64, m as f64 + 0.5);
    assert!(k >= 8.0 && 2.0 * k <= n && m >= 3, "outside the proved range");
    // The agreement a is at least (1 + 1/(2m)) sqrt(n d) rows; exc is the count of bad fold challenges.
    let (a, exc) = (((n * d).sqrt() * (1.0 + 0.5 / mf)).ceil(), 8.0 * n * h.powi(3) / (3.0 * rho));
    let list = (n * (a - d) / (a * a - n * d)).floor();
    Code { alpha: (a - 1.0) / n, list, log_exc: exc.log2(), m }
}
/// Returns `code_kn` for `2^dim` coefficients at inverse rate `2^rate`.
pub fn code_at(dim: usize, rate: usize, m: u64) -> Code {
    code_kn(2f64.powi(dim as i32), 2f64.powi((dim + rate) as i32), m)
}
/// Returns the log2 of the numerator of a fold round's error: bad challenges plus twice the list.
pub fn fold_numerator(c: &Code) -> f64 {
    (2f64.powf(c.log_exc) + 2.0 * c.list).log2()
}
/// The largest multiplicity that `best_code_kn` tries.
pub const M_CAP: u64 = 1024;
/// Returns the code at the largest multiplicity from 3 to `M_CAP` whose fold round meets `target` bits.
/// It returns `None` if multiplicity 3 already fails, so the field is too small.
pub fn best_code_kn(k: f64, n: f64, field_bits: f64, target: f64) -> Option<Code> {
    let ok = |m| {
        let c = code_kn(k, n, m);
        fold_numerator(&c) <= field_bits - target && c.alpha < 1.0
    };
    let (mut lo, mut hi) = (3u64, M_CAP);
    if !ok(lo) {
        return None;
    }
    while lo < hi {
        let mid = (lo + hi).div_ceil(2);
        if ok(mid) { lo = mid } else { hi = mid - 1 }
    }
    Some(code_kn(k, n, lo))
}
/// Returns `best_code_kn` for `2^dim` coefficients at inverse rate `2^rate`.
pub fn best_code(dim: usize, rate: usize, field_bits: f64, target: f64) -> Option<Code> {
    best_code_kn(2f64.powi(dim as i32), 2f64.powi((dim + rate) as i32), field_bits, target)
}
/// Returns the count of queries, at least 1, that reach `target` bits with `grind` bits of grinding.
pub fn queries(c: &Code, grind: usize, target: f64) -> usize {
    // A margin of 0.001 bit leaves room for the batching term that shares the query round.
    ((target + 0.001 - grind as f64) / -c.alpha.log2()).ceil().max(1.0) as usize
}

/// The named rounds of one proof, each with its security in bits.
#[derive(Clone, Debug, Default)]
pub struct Ledger(pub Vec<(String, f64)>);
impl Ledger {
    /// Appends a round named `name` with `bits` bits of security.
    pub fn bits(&mut self, name: impl Into<String>, bits: f64) {
        self.0.push((name.into(), bits))
    }
    /// Records an out-of-domain sample over `vars` variables against a list of `list` codewords.
    /// Its error is the chance that two codewords of the list agree at the sample.
    pub fn pin(&mut self, name: impl Into<String>, vars: usize, list: f64, field_bits: f64) {
        self.bits(name, field_bits - (list * (list - 1.0) / 2.0).max(1.0).log2() - vars as f64)
    }
    /// Returns the bits of the weakest round.
    pub fn min(&self) -> f64 {
        min_bits(&self.0)
    }
    /// Records the rounds of an opening over `vars` variables and returns the list size at level 0.
    /// A level is (fold, log2 of inverse rate, queries, grinding bits).
    /// Each level gets a fold round, an out-of-domain round if the next list exceeds 1, and a query round.
    /// One round for the final rounds follows the levels.
    /// If a fold round cannot meet `target`, it records one round of 0 bits and returns 1.
    pub fn opening(
        &mut self,
        vars: usize,
        levels: &[(usize, usize, usize, usize)],
        field_bits: f64,
        target: f64,
    ) -> f64 {
        let mut mu = vars;
        let codes: Vec<Option<Code>> = levels
            .iter()
            .map(|v| {
                mu -= v.0;
                best_code(mu, v.1, field_bits, target)
            })
            .collect();
        if codes.iter().any(|c| c.is_none()) {
            self.bits("field too small for a fold round", 0.0);
            return 1.0;
        }
        // The least multiplicity whose queries still meet the target gives the smallest list.
        let mut mu = vars;
        let codes: Vec<Code> = codes
            .into_iter()
            .flatten()
            .zip(levels)
            .map(|(c, v)| {
                mu -= v.0;
                let (mut lo, mut hi) = (3.min(c.m), c.m);
                while lo < hi {
                    let mid = (lo + hi) / 2;
                    if queries(&code_at(mu, v.1, mid), v.3, target) <= v.2 { hi = mid } else { lo = mid + 1 }
                }
                code_at(mu, v.1, lo)
            })
            .collect();
        let mut mu = vars;
        for (i, (v, c)) in levels.iter().zip(&codes).enumerate() {
            mu -= v.0;
            self.bits(format!("level {i} fold (m={}, list {})", c.m, c.list), field_bits - fold_numerator(c));
            let next = codes.get(i + 1).map_or(1.0, |n| n.list);
            if next > 1.0 {
                self.bits(
                    format!("level {i} out-of-domain"),
                    field_bits - (next * (next - 1.0) / 2.0).log2() - mu as f64,
                )
            }
            let t = v.2 as f64;
            // Add the query error q and the batching error b, both as log2.
            let (q, b) = (t * c.alpha.log2(), (next * (t + 2.0)).log2() - field_bits);
            let sum = q.max(b) + (1.0 + 2f64.powf(q.min(b) - q.max(b))).log2();
            self.bits(
                format!("level {i} queries ({t} at {:.4} bits, grind {})", -c.alpha.log2(), v.3),
                v.3 as f64 - sum,
            );
        }
        self.bits("final rounds", field_bits - 1.0);
        codes[0].list
    }
}
/// Returns the least bits in a list of rounds.
pub fn min_bits(r: &[(String, f64)]) -> f64 {
    r.iter().map(|x| x.1).fold(f64::INFINITY, f64::min)
}
