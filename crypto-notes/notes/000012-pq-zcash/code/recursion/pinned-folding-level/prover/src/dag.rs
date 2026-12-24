//! Matrices over F2 given as a program of XORs. The rows of the layered block are long sums,
//! and the program shares them: a product with a vector, on either side, costs one addition a node.
use prover::field::F;
use prover::hash::*;
use std::collections::HashMap;

/// A node: 0 is the zero form.
pub type Node = u32;

#[derive(Default)]
pub struct Dag {
    /// (a, b) is the sum of two earlier nodes, and (INPUT, c) is the bit in column c
    pub nodes: Vec<(u32, u32)>,
    /// rows[k][r] is row r of matrix k
    pub rows: Vec<Vec<Node>>,
    inputs: HashMap<u32, Node>,
}
pub const INPUT: u32 = !0;

impl Dag {
    pub fn new(matrices: usize, rows: usize) -> Dag {
        Dag { nodes: vec![(0, 0)], rows: vec![vec![0; rows]; matrices], inputs: HashMap::new() }
    }
    pub fn input(&mut self, column: usize) -> Node {
        let nodes = &mut self.nodes;
        *self.inputs.entry(column as u32).or_insert_with(|| {
            nodes.push((INPUT, column as u32));
            nodes.len() as u32 - 1
        })
    }
    pub fn xor(&mut self, a: Node, b: Node) -> Node {
        if a == 0 || b == 0 {
            return a | b;
        }
        self.nodes.push((a, b));
        self.nodes.len() as u32 - 1
    }
    /// The value of every node, given the values of the columns.
    pub fn forward<T: Copy>(&self, zero: T, column: impl Fn(usize) -> T, add: impl Fn(T, T) -> T) -> Vec<T> {
        let mut v = Vec::with_capacity(self.nodes.len());
        v.push(zero);
        for &(a, b) in &self.nodes[1..] {
            v.push(if a == INPUT { column(b as usize) } else { add(v[a as usize], v[b as usize]) });
        }
        v
    }
    /// The transposed pass: from weights on nodes to weights on columns, as (column, weight).
    pub fn backward(&self, mut w: Vec<F>) -> Vec<(u32, F)> {
        let mut out = Vec::with_capacity(self.inputs.len());
        for (i, &(a, b)) in self.nodes.iter().enumerate().skip(1).rev() {
            let u = w[i];
            if a == INPUT {
                out.push((b, u));
            } else {
                w[a as usize] += u;
                w[b as usize] += u;
            }
        }
        out
    }
    pub fn digest(&self) -> Dg {
        let w: Vec<u64> =
            self.nodes.iter().map(|n| (n.0 as u64) << 32 | n.1 as u64).chain(self.rows.iter().flatten().map(|r| *r as u64)).collect();
        let start = [self.nodes.len() as u64, self.rows.len() as u64, self.rows[0].len() as u64, 0];
        w.chunks(8)
            .enumerate()
            .fold(start, |s, (i, c)| h(tweak(T_TR, 11, 0, i as u64), &s, &std::array::from_fn(|j| *c.get(j).unwrap_or(&0))))
    }
}
