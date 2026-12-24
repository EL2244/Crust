//! Recovers t0, the low part of an ML-DSA-65 public vector, from the public key and stock signatures alone.
//!
//! Each signature shows u = r0 + c t0 with |r0| <= B, so t0 lies in the polytope |u - c x| <= B. The crate finds a
//! candidate by rounding a centre of that polytope, and proves in integers that the polytope is that one point.
#![forbid(unsafe_code)]

mod certificate;
mod open;
mod projection;
mod row;

pub use certificate::Certificate;
pub use open::{Challenge, Opened, open};
pub use projection::Projection;
pub use row::Row;

/// The degree of the ring.
pub const N: usize = 256;
/// The number of polynomials in t0.
pub const K: usize = 6;
/// The weight of a challenge.
pub const TAU: usize = 49;
/// gamma2 - beta - 1, the largest size of r0 that the signer lets pass.
pub const B: i32 = 261_691;

/// What the rows so far say of one polynomial.
pub enum Verdict {
    /// The rows leave this point alone.
    Pinned(Box<[i32; N]>),
    /// The candidate meets all rows that were kept, and no proof was found that it is alone.
    Open,
    /// The candidate breaks a row.
    Broken,
}

/// The search for one polynomial of t0. It keeps the rows near their bound and drops the rest, which can only enlarge
/// the polytope, so a verdict Pinned stays true.
pub struct Search {
    bound: i32,
    rows: Vec<Row>,
    centre: [f64; N],
    candidate: [i32; N],
    temperature: f64,
    window: i32,
    seen: usize,
}

impl Search {
    /// A search under a bound on r0, which is B except in tests and controls.
    pub fn new(bound: i32) -> Self {
        Self {
            bound,
            rows: Vec::new(),
            centre: [0.0; N],
            candidate: [0; N],
            temperature: bound as f64,
            window: i32::MAX,
            seen: 0,
        }
    }

    /// Takes one polynomial of u with its challenge.
    pub fn add(&mut self, c: &Challenge, u: &[i32; N]) {
        let y = c.times(&self.candidate);
        for j in 0..N {
            if self.bound - (u[j] - y[j]).abs() < self.window {
                self.rows.push(Row::new(c, j, u[j]));
            }
        }
        self.seen += 1;
    }

    /// Moves the centre, rounds it, and narrows the window. It is to be called after about 256 signatures, and again
    /// at least each time that their number doubles.
    pub fn refine(&mut self) {
        // At this scale about 256 rows lie within one unit of their bound.
        let unit = self.bound as f64 / self.seen.max(1) as f64;
        while self.temperature > unit {
            self.temperature = unit.max(self.temperature / 2.0);
            let tolerance = if self.temperature > unit { 0.3 } else { 1e-3 };
            row::newton(&self.rows, self.bound as f64, self.temperature, false, tolerance, &mut self.centre);
        }
        for j in 0..N {
            self.candidate[j] = self.centre[j].clamp(-4095.0, 4096.0).round() as i32;
        }
        self.window = (16.0 * unit) as i32 + 8;
        let (bound, window, candidate) = (self.bound, self.window, self.candidate);
        self.rows.retain(|row| bound - row.residue(&candidate).abs() < window);
    }

    /// The rounded centre.
    pub fn candidate(&self) -> &[i32; N] {
        &self.candidate
    }

    /// The centre.
    pub fn centre(&self) -> &[f64; N] {
        &self.centre
    }

    /// The rows that are kept.
    pub fn rows(&self) -> &[Row] {
        &self.rows
    }

    /// The rows at their bound, each turned so that a feasible step d has <a, d> >= 0. None if a row is broken.
    pub fn tight(&self) -> Option<Vec<Row>> {
        let mut tight = Vec::new();
        for row in &self.rows {
            let r = row.residue(&self.candidate);
            if r.abs() > self.bound {
                return None;
            }
            if r.abs() == self.bound {
                tight.push(if r > 0 { *row } else { row.negated() });
            }
        }
        Some(tight)
    }

    /// Tests the candidate.
    pub fn verdict(&self) -> Verdict {
        match self.tight() {
            None => Verdict::Broken,
            Some(tight) => match Certificate::find(&tight) {
                Some(_) => Verdict::Pinned(Box::new(self.candidate)),
                None => Verdict::Open,
            },
        }
    }
}
