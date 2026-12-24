//! A region and its product lane, read from their texts (G.8), with the hints v3 and v4 as sums over every term.
use crate::{field::*, shape::{log2_ceil, Region}};

#[derive(Clone, Copy)]
enum Node { Word(usize), Leaves(usize, usize), Xor(usize, usize) }
#[derive(Clone, Default)]
pub struct Text {
    b0: usize, b1: usize,
    nodes: Vec<Node>,
    /// place, rotation, mask
    leaves: Vec<(usize, u32, u64)>,
    /// nodes a, b, c and the number n
    constraints: Vec<[usize; 4]>,
    lane: Option<Lane>,
}
#[derive(Clone, Default)]
struct Lane { places: Vec<usize>, tables: Vec<[F; 8]>, classes: Vec<Vec<u64>>, forms: Vec<[u64; 5]> }

impl Text {
    /// None if the words are not a text of the form of G.8.
    pub fn parse(w: &[u64]) -> Option<Text> {
        let mut at = 0;
        let mut take = |n: usize| { at += n; w.get(at - n..at) };
        let head: Vec<usize> = take(5)?.iter().map(|x| *x as usize).collect();
        let (b0, b1) = (head[0], head[0] + head[1]);
        let inside = |place: usize| (256 * b0..256 * b1).contains(&place);
        let low = |x: u64| (x & 0x7fff_ffff) as usize;
        let mut nodes = vec![];
        for (i, x) in take(head[2])?.iter().enumerate() {
            let (a, b) = (low(x >> 31), low(*x));
            nodes.push(match x >> 62 {
                0 if a < i && b < i => Node::Xor(a, b),
                1 if a <= b && b <= head[4] => Node::Leaves(a, b),
                2 if inside((x ^ 1 << 63) as usize) => Node::Word((x ^ 1 << 63) as usize),
                _ => return None,
            });
        }
        let leaves: Vec<_> = take(2 * head[4])?.chunks(2).map(|x| ((x[0] / 256) as usize, (x[0] % 256) as u32, x[1])).collect();
        let half = |x: u64| [(x >> 32) as usize, x as u32 as usize];
        let constraints: Vec<[usize; 4]> = take(2 * head[3])?.chunks(2).map(|x| [half(x[0]), half(x[1])].concat().try_into().unwrap()).collect();
        let mut numbers: Vec<usize> = constraints.iter().map(|c| c[3]).collect();
        numbers.sort();
        numbers.dedup();
        let formed = matches!(nodes.first(), Some(Node::Leaves(0, 0))) && leaves.iter().all(|l| inside(l.0) && l.1 < 64)
            && numbers.len() == constraints.len() && numbers.last().is_none_or(|n| *n < 192 * head[1])
            && constraints.iter().all(|c| c[..3].iter().all(|n| *n < nodes.len()));
        if !formed { return None; }
        let mut lane = None;
        if let Some(counts) = take(4) {
            let n: Vec<usize> = counts.iter().map(|x| *x as usize).collect();
            let places: Vec<usize> = take(n[3])?.iter().map(|x| *x as usize).collect();
            let tables = take(24 * n[0])?.chunks(24).map(|t| std::array::from_fn(|i| F::at(&t[3 * i..]))).collect();
            let classes = take(64 * n[1])?.chunks(64).map(|c| c.to_vec()).collect();
            let forms = take(450 * n[2])?.chunks(5).map(|f| f.try_into().unwrap()).collect();
            if !places.iter().all(|p| inside(*p)) { return None; }
            lane = Some(Lane { places, tables, classes, forms });
        } else { at -= 4; }
        (at == w.len()).then_some(Text { b0, b1, nodes, leaves, constraints, lane })
    }
    pub fn numbers(&self) -> Region {
        Region { b0: self.b0, b1: self.b1, s: log2_ceil(self.b1).max(6), e: self.lane.as_ref().map(|l| 6 + log2_ceil(l.forms.len() / 90)) }
    }
    /// xz is cut to 8 + s coordinates and rs to s.
    pub fn v3(&self, z: F, xz: &[F], alpha: F, rs: &[F], rl: &[F], sums: &[F]) -> F {
        let (lag, ew, eb, cw, cb) = (lagrange(z), eq_table(&xz[..8]), eq_table(&xz[8..]), eq_table(rl), eq_table(rs));
        let word: Vec<F> = (0..256 * self.b1).map(|p| cw[p % 256] * cb[p / 256]).collect();
        let row: Vec<F> = self.constraints.iter().map(|c| ew[c[3] % 192] * eb[self.b0 + c[3] / 192]).collect();
        // bit i of every node, as the weight of the columns that it XORs
        parallel(64, |i| {
            let mut v: Vec<F> = Vec::with_capacity(self.nodes.len());
            for n in &self.nodes {
                v.push(match *n {
                    Node::Word(p) => word[p] * sums[i],
                    Node::Xor(a, b) => v[a] + v[b],
                    Node::Leaves(a, b) => self.leaves[a..b].iter().map(|&(p, turn, mask)| {
                        let from = (i + 64 - turn as usize) % 64;
                        if mask >> from & 1 == 1 { word[p] * sums[from] } else { F::ZERO }
                    }).sum(),
                });
            }
            let side = |k: usize| self.constraints.iter().zip(&row).map(|(c, r)| *r * v[c[k]]).sum::<F>();
            lag[i] * (alpha * side(0) + alpha * alpha * side(1) + side(2))
        }).into_iter().sum()
    }
    /// xq: four coordinates for the gate's index j (gate(j) = j for j < 8, else 8 + j mod 2), then e for the equation.
    pub fn v4(&self, p: &[F], xq: &[F], rs: &[F], rl: &[F], sums: &[F]) -> F {
        let lane = self.lane.as_ref().unwrap();
        let (ep, ej, el, eg, cw, cb) = (eq_table(p), eq_table(&xq[..4]), eq_table(&xq[4..10]), eq_table(&xq[10..]), eq_table(rl), eq_table(rs));
        let gate: Vec<F> = (0..10).map(|g| (0..16).filter(|j| g == if *j < 8 { *j } else { 8 + j % 2 }).map(|j| ej[j]).sum()).collect();
        let word: Vec<F> = lane.places.iter().map(|q| cw[q % 256] * cb[q / 256]).collect();
        let one = word[0] * sums[0];
        // a word to the power 2^b is the sum of its bits i times x^(i 2^b)
        let power: Vec<F> = (0..64).map(|b| (0..64).map(|i| sums[i] * F::k(1 << i).frob(b)).sum()).collect();
        parallel(lane.forms.len() / 90, |group| {
            let mut total = F::ZERO;
            for (n, f) in lane.forms[90 * group..90 * (group + 1)].iter().enumerate() {
                let w = f[0] as u32 as usize;
                let value = |l: usize| match f[0] >> 32 {
                    1 => {
                        let entry = lane.classes[w][l];
                        let (bits, g, i, t) = (entry >> 48, (entry >> 40 & 255) as usize, (entry >> 32 & 255) as usize, &lane.tables[entry as u32 as usize]);
                        let (a, b) = (f[1 + g] as u32 as usize, (f[1 + g] >> 32) as usize);
                        let beta = [0, a, a + 1, b, a + 2, b + 1, b + 2, b + 3];
                        t[0] * one + (1..1 << bits).map(|m| t[m] * word[beta[m]] * sums[i]).sum::<F>()
                    }
                    2 => word[w + l] * power[f[1] as usize] + one.scale(f[2]),
                    _ => (word[w + l] + F::Y * word[w + 64 + l] + F::Y * F::Y * word[w + 128 + l]) * power[0],
                };
                if f[0] != 0 { total += gate[n / 9] * ep[n % 9] * (0..64).map(|l| el[l] * value(l)).sum::<F>(); }
            }
            eg[group] * total
        }).into_iter().sum()
    }
    /// The constraints of the bit lane that a table breaks; word(place) reads the table.
    pub fn broken(&self, word: impl Fn(usize) -> u64) -> Vec<usize> {
        let mut v: Vec<u64> = vec![];
        for n in &self.nodes {
            v.push(match *n {
                Node::Word(p) => word(p),
                Node::Xor(a, b) => v[a] ^ v[b],
                Node::Leaves(a, b) => self.leaves[a..b].iter().fold(0, |s, l| s ^ (word(l.0) & l.2).rotate_left(l.1)),
            });
        }
        self.constraints.iter().filter(|c| v[c[0]] & v[c[1]] != v[c[2]]).map(|c| c[3]).collect()
    }
}
