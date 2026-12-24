//! Append-only ternary trees of fixed depth; absent children are padding subtrees.
use base::*;
pub fn pads(dom: u64, n: usize) -> Vec<Dg> { let mut v = vec![if dom == D_TILE { hw(app(dom, 0), &[!0; 12]) } else { hk("empty", &[]) }];
    for l in 0..n { let p = v[l]; v.push(h3(app(dom, l as u64 + 1), &p, &p, &p)); } v }
#[derive(Clone)] pub struct Tree { dom: u64, l0: usize, pub lv: Vec<Vec<Dg>>, pad: Vec<Dg> }
impl Tree {
    /// leaves sit at level l0
    pub fn new(dom: u64, l0: usize, depth: usize, leaves: Vec<Dg>) -> Tree { assert!((leaves.len() as u128) <= 3u128.pow(depth as u32), "tree full"); let mut t = Tree { dom, l0, lv: vec![leaves], pad: pads(dom, l0 + depth)[l0..].to_vec() };
        for l in 0..depth { let n = (0..(t.lv[l].len() + 2) / 3).map(|j| t.up(l, j)).collect(); t.lv.push(n); } t }
    fn at(&self, l: usize, i: usize) -> Dg { *self.lv[l].get(i).unwrap_or(&self.pad[l]) }
    fn up(&self, l: usize, j: usize) -> Dg { h3(app(self.dom, (self.l0 + l + 1) as u64), &self.at(l, 3 * j), &self.at(l, 3 * j + 1), &self.at(l, 3 * j + 2)) }
    pub fn len(&self) -> usize { self.lv[0].len() }
    pub fn root(&self) -> Dg { self.at(self.lv.len() - 1, 0) }
    /// overwrite leaf i, or append when i = len
    pub fn set(&mut self, mut i: usize, mut x: Dg) { for l in 0..self.lv.len() { if i == self.lv[l].len() { self.lv[l].push(x) } else { self.lv[l][i] = x } if l + 1 < self.lv.len() { i /= 3; x = self.up(l, i); } } assert!(i == 0, "tree full"); }
    pub fn path(&self, mut i: usize) -> Path { (0..self.lv.len() - 1).map(|l| { let (p, b) = (i % 3, i - i % 3); i /= 3; (p as u8, [self.at(l, b + (p == 0) as usize), self.at(l, b + 2 - (p == 2) as usize)]) }).collect() }
}
