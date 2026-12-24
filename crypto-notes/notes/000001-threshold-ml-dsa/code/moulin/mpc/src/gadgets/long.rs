//! Calls for a design that forms its own nonce from signs, and whose noise has thresholds of its own.
use super::*;

impl Signs {
    /// The signs themselves.
    pub fn values(&self, program: &mut Program) -> Wires {
        program.lanes(&[self.times(Fp::ONE)])
    }

    /// BySign: each sign times a value, on twins whose left slots are the sources and whose right slots are these masks.
    pub fn by(&self, program: &mut Program, values: Wires, masks: Wires) -> Wires {
        program.times_sign(self.a, self.inverses, values, masks)
    }
}

impl Noise {
    /// Starts the comparisons as compare does, with these thresholds for the digits of E.
    pub fn compare_under(&mut self, program: &mut Program, thresholds: &[u64; THRESHOLDS.len()]) {
        for row in 0..THRESHOLDS.len() {
            let u = THRESHOLDS[row].0;
            self.comparisons.push(program, self.numbers[u], self.pairs[u], thresholds[row]);
        }
        for c in NUMBERS..NUMBERS + CANDIDATES {
            self.comparisons.push(program, self.numbers[c], self.pairs[c], P);
        }
    }
}
