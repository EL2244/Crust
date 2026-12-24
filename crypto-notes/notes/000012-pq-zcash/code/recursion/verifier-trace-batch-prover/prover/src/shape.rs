//! Shapes (Sections B and I), with the calls and bytes that the proof format gives them.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Level { pub k: usize, pub d: usize, pub t: usize, pub g: u32 }
/// `ups`, `kap` and `nw` are upsilon, kappa and n_w. Level 0 has k = 0.
#[derive(Clone, Debug, PartialEq)]
pub struct Shape { pub id: u64, pub ups: usize, pub kap: usize, pub nw: usize, pub lv: Vec<Level> }
pub const SLOTS: usize = 104;
/// Wired words of a block, and the first wired slot.
pub const WORDS: usize = 40;
pub const WIRED: usize = 84;

/// The listed shapes: rows 1 to 5 of Section I, row 5 with n_w = 20, and, with the feature "tests", two small ones with no security.
pub fn listed(id: u64) -> Option<Shape> {
    const T: [(usize, usize, usize, u32); 3] = [(4, 8, 216, 15), (4, 9, 56, 14), (4, 7, 41, 12)];
    const U: [(usize, usize, usize, u32); 4] = [(0, 8, 233, 17), (4, 8, 232, 15), (4, 9, 63, 14), (4, 7, 47, 12)];
    let (ups, kap, nw, lv): (_, _, _, Vec<_>) = match id {
        1 => (3, 2, 21, [&[(0, 8, 214, 17)], &T[..]].concat()),
        2 => (3, 1, 20, [&[(0, 8, 214, 17)], &T[..]].concat()),
        3 => (2, 0, 18, vec![(0, 9, 109, 16), (4, 9, 110, 14), (4, 9, 47, 14)]),
        4 => (3, 2, 21, [&[(0, 8, 210, 22)], &T[..]].concat()),
        5 => (3, 2, 21, U.to_vec()),
        6 => (3, 2, 20, U.to_vec()),
        #[cfg(feature = "tests")] 7 => (1, 0, 12, vec![(0, 9, 21, 3), (4, 8, 40, 2), (4, 8, 7, 2)]),
        #[cfg(feature = "tests")] 8 => (0, 1, 14, vec![(0, 8, 21, 0), (4, 9, 11, 2), (5, 5, 8, 2)]),
        _ => return None,
    };
    let s = Shape { id, ups, kap, nw, lv: lv.into_iter().map(|(k, d, t, g)| Level { k, d, t, g }).collect() };
    s.check();
    Some(s)
}
/// Height of the ternary tree over 2^d leaves.
pub fn height(d: usize) -> usize { let (mut z, mut h) = (1usize << d, 0); while z > 1 { z = z.div_ceil(3); h += 1; } h }
impl Shape {
    pub fn tau(&self) -> usize { self.ups + self.kap }
    pub fn nu(&self) -> usize { self.tau() + 12 }
    pub fn blocks(&self) -> usize { 1 << self.nu() }
    pub fn rows(&self) -> usize { 1024 << self.kap }
    pub fn m(&self, l: usize) -> usize { 16 + self.ups - self.lv[..=l].iter().map(|v| v.k).sum::<usize>() }
    /// N_l, the number of entries of a level-l message that may be nonzero
    pub fn len(&self, l: usize) -> usize { SLOTS << (self.m(l) - 7) }
    /// n_l, the length of the code
    pub fn n(&self, l: usize) -> usize { self.lv[l].t << self.lv[l].d }
    /// 64-bit words in a leaf
    pub fn leaf(&self, l: usize) -> usize { if l == 0 { self.rows() / 4 } else { 3 << self.lv[l].k } }
    /// output blocks beyond block 0 that hold the indices of a query round
    pub fn index_blocks(&self, l: usize) -> usize { self.lv[l].t.div_ceil(4 * (64 / self.lv[l].d)) }
    fn check(&self) {
        let j = self.lv.len() - 1;
        assert!(self.tau() >= 1 && self.nw >= 3 && self.nw <= 28 && j >= 1 && j < 16 && self.id < 256 && self.lv[0].k == 0 && self.m(j) >= 7);
        for (l, v) in self.lv.iter().enumerate() {
            let dim = if l == 0 { self.len(0) / 16 } else { self.len(l) };
            assert!(self.n(l) <= 1 << 16 && dim <= self.n(l) && v.g <= 30 && v.d >= 4 && (l == 0 || v.k >= 3) && self.leaf(l) / 8 < 4096);
        }
        assert!(self.lv[0].d >= 8); // the encoder works on runs of 256 positions
    }
    /// Lengths in words of the transcript's messages in steps 0 to 7. The first includes the statement.
    pub fn front(&self) -> Vec<usize> {
        [vec![12], vec![6; self.nw], vec![9], vec![6; self.nu() + 6], vec![3, 21, 3 * 765, 18], vec![15; self.tau() - 1], vec![9; 16], vec![9]].concat()
    }
    /// The verifier's hash calls, and the proof's length in words.
    pub fn cost(&self) -> (usize, usize) {
        let f = self.front();
        let (mut calls, mut words) = (f.iter().map(|w| w.div_ceil(8)).sum::<usize>() + 3, f.iter().sum::<usize>() - 8);
        for (l, v) in self.lv.iter().enumerate() {
            calls += v.t * (self.leaf(l) / 8 + height(v.d)) + v.t.div_ceil(2) + self.index_blocks(l);
            words += v.t * (self.leaf(l) + 8 * height(v.d));
            if let Some(u) = self.lv.get(l + 1) { calls += 2 + u.k; words += 8 + 6 * u.k; }
            else { calls += (3 * self.len(l) + 1).div_ceil(8) + self.m(l); words += 3 * self.len(l) + 1 + 6 * self.m(l); }
        }
        (calls, words)
    }
}
