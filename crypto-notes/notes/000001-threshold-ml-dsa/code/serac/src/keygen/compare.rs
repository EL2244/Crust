//! Comparisons of shared numbers with public ones, by trees of kept products modulo P. A node covers a run of bits, and
//! holds whether these bits of the number lie below those of the bound, and whether they are equal.
use super::program::Turns;
use seed_engine::prime;
use seed_engine::program::Form;
use seed_engine::program::Wire;
use seed_engine::run::Run;
use zeroize::Zeroizing;

/// The places of some comparisons side by side.
pub struct Tree {
    /// The round after which the leaves stand.
    from: usize,
    /// For each level the left factors, the right factors and the linear part, and the kept wire.
    pub levels: Vec<([Wire; 3], Wire)>,
}

impl Tree {
    /// For count numbers of this many bits, which stand after round from.
    pub(super) fn new(c: &mut Turns, count: usize, bits: usize, from: usize) -> Tree {
        let (mut levels, mut width) = (Vec::new(), bits);
        while width > 1 {
            let (lanes, ready) = (2 * count * (width / 2), from + levels.len());
            let (left, right, rest) = (c.given(lanes, ready), c.given(lanes, ready), c.given(lanes, ready));
            levels.push(([left, right, rest], c.keep(Form::product(left, right, Some(rest)), 0)));
            width = width.div_ceil(2);
        }
        Tree { from, levels }
    }
}

/// The points of the nodes of one level, number by number and from the low bits up.
#[derive(Default)]
pub struct Nodes {
    count: usize,
    below: Zeroizing<Vec<u64>>,
    equal: Zeroizing<Vec<u64>>,
}

impl Nodes {
    /// From the points of the bits of all numbers, and one public bound for each.
    pub fn leaves(bits: &[u64], bounds: &[u64]) -> Nodes {
        let (count, width) = (bounds.len(), bits.len() / bounds.len());
        let (mut below, mut equal) = (Zeroizing::new(vec![0; bits.len()]), Zeroizing::new(bits.to_vec()));
        for i in 0..bits.len() {
            if (bounds[i / width] >> (i % width)) & 1 == 1 {
                below[i] = prime::sub(1, bits[i]);
            } else {
                equal[i] = prime::sub(1, bits[i]);
            }
        }
        Nodes { count, below, equal }
    }

    /// The factors and linear parts that join the nodes in pairs. The lanes for below come first.
    fn pairs(&self) -> (Vec<u64>, Vec<u64>, Vec<u64>) {
        let (width, lanes) =
            (self.below.len() / self.count, self.count * (self.below.len() / self.count / 2));
        let (mut left, mut right, mut rest) = (vec![0; 2 * lanes], vec![0; 2 * lanes], vec![0; 2 * lanes]);
        for i in 0..lanes {
            let low = i / (width / 2) * width + 2 * (i % (width / 2));
            (left[i], right[i], rest[i]) = (self.equal[low + 1], self.below[low], self.below[low + 1]);
            (left[lanes + i], right[lanes + i]) = (self.equal[low + 1], self.equal[low]);
        }
        (left, right, rest)
    }

    /// The next level from the kept values. A last node with no partner moves up.
    fn join(&mut self, kept: &[u64]) {
        let (width, lanes) = (self.below.len() / self.count, kept.len() / 2);
        let (half, next) = (width / 2, width.div_ceil(2));
        let (mut below, mut equal) = (vec![0; self.count * next], vec![0; self.count * next]);
        for c in 0..self.count {
            (below[(c + 1) * next - 1], equal[(c + 1) * next - 1]) =
                (self.below[(c + 1) * width - 1], self.equal[(c + 1) * width - 1]);
            below[c * next..c * next + half].copy_from_slice(&kept[c * half..(c + 1) * half]);
            equal[c * next..c * next + half].copy_from_slice(&kept[lanes + c * half..lanes + (c + 1) * half]);
        }
        (self.below, self.equal) = (Zeroizing::new(below), Zeroizing::new(equal));
    }

    /// Takes the level that the last reply gave and gives the next one. It says whether the roots stand.
    pub fn step(&mut self, tree: &Tree, run: &mut Run) -> bool {
        let done = run.done();
        if done < tree.from || done > tree.from + tree.levels.len() {
            return false;
        }
        let level = done - tree.from;
        if level > 0 {
            self.join(run.wide(tree.levels[level - 1].1));
        }
        if level == tree.levels.len() {
            return true;
        }
        let (left, right, rest) = self.pairs();
        run.give_primes(tree.levels[level].0[0], left);
        run.give_primes(tree.levels[level].0[1], right);
        run.give_primes(tree.levels[level].0[2], rest);
        false
    }

    /// After the last level, for each number the point of whether it lies below its bound.
    pub fn roots(&self) -> &[u64] {
        &self.below
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_root_says_whether_the_number_is_below() {
        for width in [9, 49] {
            let near = |x: u64| [0, x, x + 1, x ^ 1 << (width - 1), x ^ 1 << (x % width), (1 << width) - 1];
            let x: Vec<u64> =
                (1..40u64).map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> (65 - width)).collect();
            let pairs: Vec<(u64, u64)> =
                x.iter().flat_map(|&x| near(x).map(|y| [(x, y), (y, x)])).flatten().collect();
            let bits: Vec<u64> = pairs.iter().flat_map(|p| (0..width).map(|i| p.0 >> i & 1)).collect();
            let mut nodes = Nodes::leaves(&bits, &pairs.iter().map(|p| p.1).collect::<Vec<_>>());
            while nodes.below.len() > nodes.count {
                let (a, b, c) = nodes.pairs();
                nodes.join(&(0..a.len()).map(|i| a[i] * b[i] + c[i]).collect::<Vec<_>>());
            }
            assert!(pairs.iter().zip(nodes.below.iter()).all(|(p, &b)| b == (p.0 < p.1) as u64));
        }
    }
}
