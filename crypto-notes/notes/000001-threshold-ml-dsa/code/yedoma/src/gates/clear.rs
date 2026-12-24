//! The circuits on bits in the clear, with counts of what a program would send.
use super::{Gates, Side, Sizes};

/// Vectors of bits, one byte for each lane, by their numbers.
#[derive(Default)]
pub struct Clear {
    /// The values, and the round after which they stand.
    pub wires: Vec<(Vec<u8>, usize)>,
    /// Kept bits.
    pub kept: usize,
    /// Products of bits outside dots.
    pub products: usize,
    /// Products of whole values that dots leave to the check.
    pub joined: usize,
    /// Calls of keep so far.
    pub places: usize,
    /// The call of keep whose products are left out, as a planted fault.
    pub fault: Option<usize>,
    /// Calls of keep and dot so far.
    pub made: usize,
    /// The call of keep or dot whose bits are all flipped, as a planted fault.
    pub flip: Option<usize>,
}

impl Clear {
    /// A vector that stands after this round.
    pub fn input(&mut self, bits: Vec<u8>, ready: usize) -> usize {
        self.wires.push((bits, ready));
        self.wires.len() - 1
    }

    /// The low bits of numbers, as vectors.
    pub fn inputs(&mut self, numbers: &[u64], bits: usize, ready: usize) -> Vec<usize> {
        (0..bits).map(|b| self.input(numbers.iter().map(|x| (x >> b) as u8 & 1).collect(), ready)).collect()
    }

    /// The values of a vector.
    pub fn bits(&self, a: usize) -> &[u8] {
        &self.wires[a].0
    }

    /// The numbers whose bits, lowest first, are these vectors.
    pub fn numbers(&self, digits: &[usize]) -> Vec<u64> {
        let at = |l| digits.iter().enumerate().map(|(b, &w)| (self.bits(w)[l] as u64) << b).sum();
        (0..self.count(digits[0])).map(at).collect()
    }

    fn result(&mut self, mut bits: Vec<u8>, ready: usize) -> usize {
        if self.flip == Some(self.made) {
            bits.iter_mut().for_each(|x| *x ^= 1);
        }
        self.made += 1;
        self.input(bits, ready)
    }

    fn both(&mut self, a: usize, b: usize, op: fn(u8, u8) -> u8) -> usize {
        assert_eq!(self.count(a), self.count(b));
        let bits = self.bits(a).iter().zip(self.bits(b)).map(|(&x, &y)| op(x, y)).collect();
        self.input(bits, self.ready(a).max(self.ready(b)))
    }

    fn entry(&self, side: Side<usize>, i: usize, b: usize, outer: usize) -> Option<&[u8]> {
        let at = side.start + i as isize * side.row + b as isize * side.step;
        self.bits(side.wire).chunks(outer).nth(usize::try_from(at).ok()?)
    }
}

impl Gates for Clear {
    type Wire = usize;
    type Shown = usize;

    fn count(&self, a: usize) -> usize {
        self.wires[a].0.len()
    }

    fn ready(&self, a: usize) -> usize {
        self.wires[a].1
    }

    fn xor(&mut self, a: usize, b: usize) -> usize {
        self.both(a, b, |x, y| x ^ y)
    }

    fn not(&mut self, a: usize) -> usize {
        self.input(self.bits(a).iter().map(|x| x ^ 1).collect(), self.ready(a))
    }

    fn and(&mut self, a: usize, p: usize) -> usize {
        self.both(a, p, |x, y| x & y)
    }

    fn zeros(&mut self, count: usize) -> usize {
        self.input(vec![0; count], 0)
    }

    fn concat(&mut self, parts: &[(usize, usize, usize)]) -> usize {
        let bits = parts.iter().flat_map(|&(w, from, len)| self.bits(w)[from..from + len].to_vec()).collect();
        self.input(bits, parts.iter().map(|p| self.ready(p.0)).max().unwrap())
    }

    fn keep(&mut self, products: Vec<(usize, usize)>, linear: Option<usize>) -> usize {
        let count = self.count(products[0].0);
        let mut sum = linear.unwrap_or_else(|| self.zeros(count));
        for &(a, b) in &products {
            let p = self.and(a, b);
            let p = if self.fault == Some(self.places) { self.xor(p, p) } else { p };
            sum = self.xor(sum, p);
        }
        self.places += 1;
        self.kept += count;
        self.products += count * products.len();
        self.result(self.bits(sum).to_vec(), self.ready(sum) + 1)
    }

    fn keep_top(&mut self, products: Vec<(usize, usize)>, linear: Option<usize>) -> usize {
        self.keep(products, linear)
    }

    fn dot(&mut self, left: Side<usize>, right: Side<usize>, s: Sizes) -> usize {
        assert!(
            s.cols <= 256
                && self.count(left.wire).is_multiple_of(s.outer)
                && self.count(right.wire).is_multiple_of(s.outer)
        );
        let mut out = vec![0; s.rows * s.cols * s.outer];
        for (i, lanes) in out.chunks_mut(s.outer).enumerate() {
            for b in 0..s.inner {
                let sides =
                    (self.entry(left, i / s.cols, b, s.outer), self.entry(right, i % s.cols, b, s.outer));
                if let (Some(x), Some(y)) = sides {
                    (0..s.outer).for_each(|o| lanes[o] ^= x[o] & y[o]);
                }
            }
        }
        self.kept += out.len();
        self.joined += s.inner * s.outer;
        self.result(out, self.ready(left.wire).max(self.ready(right.wire)) + 1)
    }

    fn open(&mut self, a: usize, after: usize) -> usize {
        self.input(self.bits(a).to_vec(), self.ready(a).max(after) + 1)
    }
}
