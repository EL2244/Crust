//! Comparisons of shared bits with public numbers, as trees of products. A node holds whether its bits lie under those
//! of the number, and whether they are equal. The lowest node of a level needs no test of equality.
use seed_engine::large;
use zeroize::Zeroize;

/// The nodes of some comparisons of one width, comparison by comparison and from the lowest up.
pub struct Tree {
    width: usize,
    nodes: Vec<[u64; 2]>,
}

impl Drop for Tree {
    fn drop(&mut self) {
        self.nodes.zeroize();
    }
}

/// The left factors, the right factors and the linear parts of a level.
pub struct Forms {
    pub left: Vec<u64>,
    pub right: Vec<u64>,
    pub linear: Vec<u64>,
}

/// The products of one comparison at a level with this many nodes.
pub fn products(width: usize) -> usize {
    2 * (width / 2) - 1
}

impl Tree {
    /// With no comparison.
    pub fn new(width: usize, count: usize) -> Tree {
        Tree { width, nodes: Vec::with_capacity(width * count) }
    }

    /// Adds the comparison of the number with these bits, the lowest first, with y.
    pub fn add(&mut self, bits: &[u64], y: u64) {
        for i in 0..self.width {
            let other = large::sub(1, bits[i]);
            self.nodes.push(if (y >> i) & 1 == 1 { [other, bits[i]] } else { [0, other] });
        }
    }

    /// Appends the forms that join the nodes 2 i and 2 i + 1 of comparison c.
    fn pair(&self, c: usize, i: usize, out: &mut Forms) {
        let (low, high) = (self.nodes[c * self.width + 2 * i], self.nodes[c * self.width + 2 * i + 1]);
        out.left.push(high[1]);
        out.right.push(low[0]);
        out.linear.push(high[0]);
        if i > 0 {
            out.left.push(high[1]);
            out.right.push(low[1]);
            out.linear.push(0);
        }
    }

    /// The forms of the next level.
    pub fn forms(&self) -> Forms {
        let count = self.nodes.len() / self.width * products(self.width);
        let (left, right) = (Vec::with_capacity(count), Vec::with_capacity(count));
        let mut out = Forms { left, right, linear: Vec::with_capacity(count) };
        for c in 0..self.nodes.len() / self.width {
            for i in 0..self.width / 2 {
                self.pair(c, i, &mut out);
            }
        }
        out
    }

    /// Node i of the next level of comparison c.
    fn joined(&self, kept: &[u64], c: usize, i: usize) -> [u64; 2] {
        let at = c * products(self.width);
        if 2 * i + 1 == self.width {
            self.nodes[c * self.width + 2 * i]
        } else if i == 0 {
            [kept[at], 0]
        } else {
            [kept[at + 2 * i - 1], kept[at + 2 * i]]
        }
    }

    /// Takes the kept values of these forms.
    pub fn take(&mut self, kept: &[u64]) {
        let (next, count) = (self.width.div_ceil(2), self.nodes.len() / self.width);
        for c in 0..count {
            for i in 0..next {
                let node = self.joined(kept, c, i);
                self.nodes[c * next + i] = node;
            }
        }
        self.nodes[count * next..].fill([0; 2]);
        self.nodes.truncate(count * next);
        self.width = next;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_root_compares() {
        let mut s = seed_engine::hash::oracle("frazil/test", &[]);
        for width in [2, 9, 49] {
            let (mut tree, mut want) = (Tree::new(width, 400), Vec::new());
            for i in 0..400 {
                let x = large::draw(&mut s) % (1 << width);
                let y = [x, x + 1, x ^ 1 << (i % width), large::draw(&mut s)][i % 4] % (1 << width);
                tree.add(&(0..width).map(|b| x >> b & 1).collect::<Vec<_>>(), y);
                want.push((x < y) as u64);
            }
            let mut kept = Vec::new();
            while tree.width > 1 {
                let Forms { left: a, right: b, linear: c } = tree.forms();
                kept = (0..a.len()).map(|i| large::add(large::mul(a[i], b[i]), c[i])).collect();
                tree.take(&kept);
            }
            assert_eq!(kept, want);
        }
    }
}
