//! Append-only trees of fixed depth, binary or ternary by the hash mode; absent children are padding subtrees.
use base::*;
pub fn pads(n: usize) -> Vec<Dg> { let mut v = vec![hk("empty", &[])];
    for l in 0..n { let p = v[l]; v.push(parent(l, &[p; ARITY])); } v }
#[derive(Clone)] pub struct Tree { pub lv: Vec<Vec<Dg>>, pad: Vec<Dg>, l0: usize }
impl Tree {
    /// leaves sit at level l0
    pub fn new(l0: usize, depth: usize, leaves: Vec<Dg>) -> Tree { assert!((leaves.len() as u128) <= (ARITY as u128).pow(depth as u32), "tree full"); let mut t = Tree { lv: vec![leaves], pad: pads(l0 + depth)[l0..].to_vec(), l0 };
        for l in 0..depth { let n = (0..t.lv[l].len().div_ceil(ARITY)).map(|j| t.up(l, j)).collect(); t.lv.push(n); } t }
    fn at(&self, l: usize, i: usize) -> Dg { *self.lv[l].get(i).unwrap_or(&self.pad[l]) }
    fn children(&self, l: usize, j: usize) -> [Dg; ARITY] { std::array::from_fn(|k| self.at(l, ARITY * j + k)) }
    fn up(&self, l: usize, j: usize) -> Dg { parent(self.l0 + l, &self.children(l, j)) }
    pub fn len(&self) -> usize { self.lv[0].len() }
    pub fn root(&self) -> Dg { self.at(self.lv.len() - 1, 0) }
    /// overwrite leaf i, or append when i = len
    pub fn set(&mut self, mut i: usize, mut x: Dg) { for l in 0..self.lv.len() { if i == self.lv[l].len() { self.lv[l].push(x) } else { self.lv[l][i] = x } if l + 1 < self.lv.len() { i /= ARITY; x = self.up(l, i); } } assert!(i == 0, "tree full"); }
    pub fn path(&self, mut i: usize) -> Path { (0..self.lv.len() - 1).map(|l| { let p = step(i % ARITY, &self.children(l, i / ARITY)); i /= ARITY; p }).collect() }
}
