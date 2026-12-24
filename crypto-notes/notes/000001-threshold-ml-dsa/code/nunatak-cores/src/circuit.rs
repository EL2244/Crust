//! The binary circuits: additions, the chain of an item, and the carry of a public number through kept digits.
use crate::profile::Chain;
use crate::profile::Term;
use seed_engine::Set;
use seed_engine::program::Form;
use seed_engine::program::Program;
use seed_engine::program::Public;
use seed_engine::program::Wire;

/// What names a public vector.
pub trait Handle: Copy {}

impl<T: Copy> Handle for T {}

/// What the circuits ask of a program. Tests run them on bits in the clear.
pub trait Gates {
    /// A vector of bits.
    type Bits: Copy;
    /// A public vector of bits.
    type Shown: Handle;
    /// The round after which a vector stands.
    fn ready(&self, a: Self::Bits) -> usize;
    /// a + b.
    fn xor(&mut self, a: Self::Bits, b: Self::Bits) -> Self::Bits;
    /// 1 + a.
    fn not(&mut self, a: Self::Bits) -> Self::Bits;
    /// a times public bits.
    fn and(&mut self, a: Self::Bits, p: Self::Shown) -> Self::Bits;
    /// a plus public bits.
    fn flip(&mut self, a: Self::Bits, p: Self::Shown) -> Self::Bits;
    /// A kept sum of products and a linear part.
    fn keep(&mut self, products: Vec<(Self::Bits, Self::Bits)>, linear: Option<Self::Bits>) -> Self::Bits;
}

/// A program with the panel of its kept places.
pub struct Builder {
    /// The program.
    pub program: Program,
    /// The panel.
    pub wide: Set,
}

impl Gates for Builder {
    type Bits = Wire;
    type Shown = Public;

    fn ready(&self, a: Wire) -> usize {
        self.program.ready(a)
    }

    fn xor(&mut self, a: Wire, b: Wire) -> Wire {
        self.program.xor(a, b)
    }

    fn not(&mut self, a: Wire) -> Wire {
        self.program.not(a)
    }

    fn and(&mut self, a: Wire, p: Public) -> Wire {
        self.program.and(a, p)
    }

    fn flip(&mut self, a: Wire, p: Public) -> Wire {
        self.program.flip(a, p)
    }

    fn keep(&mut self, products: Vec<(Wire, Wire)>, linear: Option<Wire>) -> Wire {
        self.program.keep(Form { products, linear, star: None }, self.wide, 0)
    }
}

/// Takes out the first of the wires that stand first.
fn first<C: Gates>(c: &C, column: &mut Vec<C::Bits>) -> C::Bits {
    let mut at = 0;
    for i in 1..column.len() {
        if c.ready(column[i]) < c.ready(column[at]) {
            at = i;
        }
    }
    column.remove(at)
}

/// Algorithm 1, on columns that are not empty, two or more of them.
pub fn add<C: Gates>(c: &mut C, mut columns: Vec<Vec<C::Bits>>) -> Vec<C::Bits> {
    let n = columns.len();
    for i in 0..n - 2 {
        while columns[i].len() > 1 {
            let (x, y) = (first(c, &mut columns[i]), first(c, &mut columns[i]));
            let (carry, sum);
            if columns[i].is_empty() {
                carry = c.keep(vec![(x, y)], None);
                sum = c.xor(x, y);
            } else {
                let z = first(c, &mut columns[i]);
                let (left, right) = (c.xor(x, z), c.xor(y, z));
                carry = c.keep(vec![(left, right)], Some(z));
                sum = c.xor(left, y);
            }
            columns[i + 1].push(carry);
            columns[i].push(sum);
        }
    }
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let (mut sum, mut products) = (columns[i][0], Vec::new());
        for j in 1..columns[i].len() {
            products.push((columns[i][j], sum));
            sum = c.xor(sum, columns[i][j]);
        }
        if i + 2 == n && !products.is_empty() {
            let carry = c.keep(products, None);
            columns[n - 1].push(carry);
        }
        out.push(sum);
    }
    out
}

/// The columns of some words, with the subtracted ones complemented.
fn columns<C: Gates>(c: &mut C, words: &[Vec<C::Bits>], terms: &[Term]) -> Vec<Vec<C::Bits>> {
    let mut out = Vec::new();
    for i in 0..words[0].len() {
        let mut column = Vec::new();
        for t in 0..terms.len() {
            let digit = words[terms[t].0][i];
            column.push(if terms[t].1 < 0 { c.not(digit) } else { digit });
        }
        out.push(column);
    }
    out
}

/// The digits of each line, from the words of the summands. further[r][e] lists the further bits of line r in column
/// e of its last columns.
pub fn lines<C: Gates>(
    c: &mut C,
    chain: &Chain,
    mut words: Vec<Vec<C::Bits>>,
    further: &[Vec<Vec<C::Bits>>],
) -> Vec<Vec<C::Bits>> {
    for a in 0..chain.inner.len() {
        let all = columns(c, &words, &chain.inner[a]);
        let word = add(c, all);
        words.push(word);
    }
    let mut out = Vec::new();
    for r in 0..chain.lines.len() {
        let mut all = columns(c, &words, &chain.lines[r]);
        let from = all.len() - further[r].len();
        for e in 0..further[r].len() {
            for j in 0..further[r][e].len() {
                all[from + e].push(further[r][e][j]);
            }
        }
        out.push(add(c, all));
    }
    out
}

/// The carry out of the sum of the digits y and the public digits j, from the products of the pairs of digits.
pub fn carry<C: Gates>(c: &mut C, y: &[C::Bits], pairs: &[C::Bits], j: &[C::Shown]) -> C::Bits {
    let mut out = y[0];
    for i in 0..y.len().div_ceil(2) {
        let (generate, pass);
        if 2 * i + 1 < y.len() {
            let (low, high) = (c.and(y[2 * i], j[2 * i + 1]), c.and(y[2 * i + 1], j[2 * i + 1]));
            let t = c.xor(pairs[i], low);
            let (both, flipped) = (c.and(t, j[2 * i]), c.flip(y[2 * i + 1], j[2 * i + 1]));
            generate = c.xor(both, high);
            let other = c.and(flipped, j[2 * i]);
            pass = c.xor(t, other);
        } else {
            generate = c.and(y[2 * i], j[2 * i]);
            pass = c.flip(y[2 * i], j[2 * i]);
        }
        out = if i == 0 { generate } else { c.keep(vec![(pass, out)], Some(generate)) };
    }
    out
}

#[cfg(test)]
mod tests;
