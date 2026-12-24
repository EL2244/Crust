//! Sums of named samples, which add up over runs.
use std::collections::BTreeMap;

/// The count, sum, sum of squares, least and greatest value of a sample.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Sample(pub [f64; 5]);

impl Sample {
    const EMPTY: Sample = Sample([0.0, 0.0, 0.0, f64::INFINITY, f64::NEG_INFINITY]);

    fn join(&mut self, [n, sum, squares, low, high]: [f64; 5]) {
        let x = self.0;
        self.0 = [x[0] + n, x[1] + sum, x[2] + squares, x[3].min(low), x[4].max(high)];
    }

    /// The count.
    pub fn count(&self) -> u64 {
        self.0[0] as u64
    }

    /// The sum, for a sample of zeros and ones.
    pub fn ones(&self) -> u64 {
        self.0[1] as u64
    }

    /// The mean.
    pub fn mean(&self) -> f64 {
        self.0[1] / self.0[0]
    }

    /// The variance.
    pub fn variance(&self) -> f64 {
        self.0[2] / self.0[0] - self.mean() * self.mean()
    }

    /// The largest size.
    pub fn largest(&self) -> f64 {
        self.0[4].max(-self.0[3])
    }

    /// The deviations by which the mean lies off a model with this mean and variance.
    pub fn z(&self, mean: f64, variance: f64) -> f64 {
        (self.mean() - mean) / (variance / self.0[0]).sqrt()
    }

    /// The same for the mean of the squares, with the fourth moment of a normal law.
    pub fn z_squares(&self, variance: f64) -> f64 {
        (self.0[2] / self.0[0] / variance - 1.0) / (2.0 / self.0[0]).sqrt()
    }
}

/// Samples by name.
#[derive(Clone, Default)]
pub struct Tally(BTreeMap<String, Sample>);

impl Tally {
    /// Adds a value.
    pub fn add(&mut self, name: &str, x: f64) {
        self.join(name, [1.0, x, x * x, x, x]);
    }

    /// Adds one or zero.
    pub fn note(&mut self, name: &str, yes: bool) {
        self.add(name, yes as u8 as f64);
    }

    fn join(&mut self, name: &str, x: [f64; 5]) {
        match self.0.get_mut(name) {
            Some(sample) => sample.join(x),
            None => self.0.entry(name.into()).or_insert(Sample::EMPTY).join(x),
        }
    }

    /// A sample, which may be empty.
    pub fn of(&self, name: &str) -> Sample {
        self.0.get(name).copied().unwrap_or(Sample::EMPTY)
    }

    /// One line for each sample, behind an equals sign.
    pub fn lines(&self) -> String {
        let line = |(name, x): (&String, &Sample)| {
            format!("= {name} {} {:e} {:e} {:e} {:e}\n", x.0[0], x.0[1], x.0[2], x.0[3], x.0[4])
        };
        self.0.iter().map(line).collect()
    }

    /// Adds all such lines of a text.
    pub fn read(&mut self, text: &str) {
        for line in text.lines().filter_map(|x| x.strip_prefix("= ")) {
            let words: Vec<_> = line.split(' ').collect();
            self.join(words[0], [1, 2, 3, 4, 5].map(|i| words[i].parse().expect("a number")));
        }
    }
}
