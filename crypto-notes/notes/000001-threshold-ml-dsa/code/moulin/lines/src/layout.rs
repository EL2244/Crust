//! Points, lines and the order of a block's values. Point (k, y, z) has level k. Line (a; b, c) has direction a and holds
//! the points (k, b + a k, c + a^2 k) mod the prime. Two lines share at most one point, since the levels are distinct
//! mod the prime.
use moulin_core::dist::COORDINATES;

use crate::profile::{KINDS, Profile, RUNS, SHORT};

impl Profile {
    /// The points of one level, and the lines of one direction.
    pub const fn plane(&self) -> usize {
        self.prime * self.prime
    }

    /// All points.
    pub const fn points(&self) -> usize {
        self.levels * self.plane()
    }

    /// The lines that are dropped, so that the number of entries is the order of a Paley matrix.
    pub const fn dropped(&self) -> usize {
        self.plane() - self.counts[0] - self.counts[1] - self.counts[2]
    }

    /// The lines that are kept. Each gives one entry.
    pub const fn lines(&self) -> usize {
        self.directions * self.plane() - self.dropped()
    }

    /// The coordinates of all nonces of a block. Coordinate v belongs to attempt v div 2816.
    pub const fn coordinates(&self) -> usize {
        self.attempts * COORDINATES
    }

    /// The place of the lines' second own signs among the secret signs. The first own signs follow the points.
    pub const fn second(&self) -> usize {
        self.points() + self.lines()
    }

    /// The place of the outer signs, one for each coordinate.
    pub const fn outer(&self) -> usize {
        self.points() + 2 * self.lines()
    }

    /// All secret signs of a block.
    pub const fn signs(&self) -> usize {
        self.outer() + self.coordinates()
    }

    /// The place of point (k, y, z).
    pub fn point(&self, k: usize, y: usize, z: usize) -> usize {
        (self.prime * k + y) * self.prime + z
    }

    /// The place of the point of line (a; b, c) on level k.
    pub fn meets(&self, a: usize, b: usize, c: usize, k: usize) -> usize {
        self.point(k, (b + a * k) % self.prime, (c + a * a * k) % self.prime)
    }

    /// The kind of line (a; b, c), for i = prime b + c.
    pub fn kind(&self, a: usize, i: usize) -> usize {
        if a < self.mixed || (a == self.mixed && i < self.counts[0]) {
            0
        } else if a == self.mixed && i < self.counts[0] + self.counts[1] {
            1
        } else if a > self.mixed || i < self.plane() - self.dropped() {
            2
        } else {
            KINDS
        }
    }

    /// The number of a kept line, which is the place of its entry.
    pub fn place(&self, a: usize, i: usize) -> usize {
        let skipped = if a > self.mixed { self.dropped() } else { 0 };
        self.plane() * a + i - skipped
    }

    /// The weight of level k on a line of this kind. The levels of the short sum weigh 1, and a dropped line weighs 0.
    pub fn weight(&self, kind: usize, k: usize) -> u64 {
        if kind >= KINDS {
            return 0;
        }
        let (mut weight, mut start) = (1, SHORT);
        for run in 0..RUNS {
            let length = self.lengths[kind][run];
            if k >= start && k < start + length {
                weight = self.weights[kind][run];
            }
            start += length;
        }
        weight
    }

    /// The weights of all levels, with that of level k and a kind at place 4k + kind.
    pub fn level_weights(&self) -> Vec<u64> {
        let mut out = Vec::with_capacity((KINDS + 1) * self.levels);
        for k in 0..self.levels {
            for kind in 0..KINDS + 1 {
                out.push(self.weight(kind, k));
            }
        }
        out
    }
}

#[cfg(test)]
mod tests;
