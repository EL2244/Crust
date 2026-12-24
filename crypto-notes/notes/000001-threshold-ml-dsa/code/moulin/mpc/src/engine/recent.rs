//! Which ciphertexts' transforms are at hand. A ciphertext recurs in the pairs that follow it, so the last
//! few are kept.

/// The three keys of a stack, its masks and one more.
const KEPT: usize = 7;

pub struct Recent {
    /// The ciphertext at each position, and the time of its last use.
    held: Vec<usize>,
    used: Vec<usize>,
    time: usize,
}

impl Recent {
    pub fn new() -> Self {
        Self { held: Vec::new(), used: Vec::new(), time: 0 }
    }

    /// The position of ciphertext k, and whether the caller must fill it. A new position follows the old ones
    /// while there is room, and else replaces the one used longest ago.
    pub fn position(&mut self, k: usize) -> (usize, bool) {
        let (mut found, mut oldest) = (self.held.len(), 0);
        for s in 0..self.held.len() {
            if self.held[s] == k {
                found = s;
            }
            if self.used[s] < self.used[oldest] {
                oldest = s;
            }
        }
        let fresh = found == self.held.len();
        if fresh && found < KEPT {
            self.held.push(k);
            self.used.push(0);
        } else if fresh {
            found = oldest;
            self.held[found] = k;
        }
        self.time += 1;
        self.used[found] = self.time;
        (found, fresh)
    }
}
