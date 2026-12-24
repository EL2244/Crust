//! A second solver, with no linear program: one projection for each signature.
use crate::open::Challenge;
use crate::row::Row;
use crate::{N, TAU};

/// A point that moves toward t0. Its distance to each point of the polytope never grows.
pub struct Projection {
    bound: i32,
    x: [f64; N],
}

impl Projection {
    /// Starts from 0.
    pub fn new(bound: i32) -> Self {
        Self { bound, x: [0.0; N] }
    }

    /// Projects the point on the row of this signature that it breaks the most, and gives the excess.
    pub fn add(&mut self, c: &Challenge, u: &[i32; N]) -> f64 {
        let mut r = u.map(|v| v as f64);
        for k in 0..TAU {
            let (a, s) = (c.at[k] as usize, c.sign[k] as f64);
            for j in a..N {
                r[j] -= s * self.x[j - a];
            }
            for j in 0..a {
                r[j] += s * self.x[N + j - a];
            }
        }
        let mut worst = 0;
        for j in 1..N {
            if r[j].abs() > r[worst].abs() {
                worst = j;
            }
        }
        let excess = r[worst].abs() - self.bound as f64;
        if excess <= 0.0 {
            return 0.0;
        }
        Row::new(c, worst, 0).add_to(excess * r[worst].signum() / TAU as f64, &mut self.x);
        excess
    }

    /// The point.
    pub fn point(&self) -> &[f64; N] {
        &self.x
    }
}
