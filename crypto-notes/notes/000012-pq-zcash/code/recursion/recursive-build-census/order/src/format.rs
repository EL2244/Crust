//! What the page on the proof format says the verifier hashes.

/// Levels are (kappa, d, t, g).
pub struct Shape {
    pub name: &'static str,
    b: usize,
    rows: usize,
    hides: usize,
    wide: bool,
    pub levels: &'static [(usize, usize, usize, usize)],
    k: usize,
    r: usize,
    lmu: usize,
}
pub fn shape(tag: u64) -> Option<Shape> {
    let s =
        |name, b, rows, hides, wide, levels, k, r, lmu| Some(Shape { name, b, rows, hides, wide, levels, k, r, lmu });
    match tag {
        1 => s("Pool", 12, 52, 1, false, &[(6, 13, 48, 21), (5, 13, 16, 16)], 496, 101, 4),
        3 => s("Seal", 11, 52, 0, false, &[(6, 14, 36, 21), (4, 14, 14, 20)], 496, 112, 4),
        2 => s("Big", 17, 106, 0, true, &[(7, 11, 237, 16), (4, 10, 91, 14), (4, 9, 32, 14)], 960, 97, 5),
        4 => s("Mid", 14, 106, 0, true, &[(7, 12, 63, 17), (5, 11, 21, 16)], 640, 98, 5),
        _ => None,
    }
}
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Role {
    /// no challenge is read
    Silent,
    Plain,
    Root(usize),
    Test(usize),
}
/// A hash step: its words, the state included, the further output blocks read, and its role.
pub type Step = (usize, usize, Role);
pub fn steps(messages: &[Step]) -> Vec<Step> {
    let mut o = vec![];
    for &(w, more, role) in messages {
        let full = (w - 1) / 124;
        o.extend(vec![(128, 0, Role::Silent); full]);
        o.push((4 + w - 124 * full, more, role));
    }
    o
}
impl Shape {
    pub fn column(&self, l: usize) -> usize {
        if l == 0 { self.rows + 11 * self.hides } else { 3 << self.levels[l].0 }
    }
    pub fn steps(&self) -> Vec<Step> {
        use Role::*;
        let (b, h, j, mu) = (self.b, self.hides, self.levels.len() - 1, 1 << self.lmu);
        let more = |w: usize| (w - 4).div_ceil(8);
        let test = |l: usize| more((self.levels[l].3 + self.levels[l].2 * self.levels[l].1).div_ceil(64) + 3);
        let rounds = |n: usize, w: usize| vec![(w, 0, Plain); n];
        let mut m = vec![(8, 0, Silent), (4 + h * (self.rows + 10), 3 * self.wide as usize, Root(0))];
        if self.wide {
            m.extend([rounds(b + 5, 6), rounds(1, 21), rounds(1, 2295), rounds(b + 4, 9), rounds(1, 21)].concat());
        } else {
            m.extend([rounds(1, 189), rounds(b + 8 + h, 6), rounds(1, 18)].concat());
        }
        m.extend([rounds(8, 6), rounds(h, 3), vec![(192, 1, Plain)], rounds(self.levels[0].0 + h, 6)].concat());
        for l in 0..j {
            let (seeds, sent) = if l + 1 < j { (0, 3) } else { (more(2 * (self.r + 1)), self.k + self.r) };
            m.extend([(4, seeds, Root(l + 1)), (sent + 1, test(l), Test(l))]);
            m.extend(rounds(self.levels[l + 1].0, 6));
        }
        let (w, k2) = (3usize << self.levels[j].0, self.k + 3 * mu - 1);
        let bits = |x: usize| (usize::BITS - (x - 1).leading_zeros()) as usize;
        m.extend(rounds(self.lmu, 6));
        m.extend([(3 * self.k / mu, 0, Plain), (k2 + 1, test(j), Test(j))]);
        m.extend(rounds(bits(w) + bits(k2.max(self.k + self.r)) - self.lmu, 6));
        steps(&m)
    }
}

pub type Digest = [u64; 4];
fn words(b: &[u8; 32]) -> Digest {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}
pub fn offset(i: u64) -> Digest {
    words(&blake3::derive_key("pq shielded test proof class", &i.to_le_bytes()))
}
pub fn named_key(name: &str) -> Digest {
    words(&blake3::derive_key(&format!("pq shielded test{name}"), &[]))
}
/// The chaining value with which derive_key starts on its key material.
pub fn keys_context() -> Digest {
    words(&blake3::hazmat::hash_derive_key_context("pq shielded test proof keys"))
}
