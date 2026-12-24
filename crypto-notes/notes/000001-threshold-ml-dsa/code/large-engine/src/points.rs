//! Points, slots and lanes. A point of a wire lies in GR(2^n, 8) = Z[z] / (2^n, z^8 + z^4 + z^3 + z + 1), or in the field
//! of residues, where only coordinate 0 counts.
use crate::base::Base;
use crate::base::Matrix;
use crate::base::Planes;
use crate::base::Ring;

/// A public element of the ring of points.
pub type Element = [u64; 8];

/// The image of each lane under in, modulo 2^64.
pub const IN: [Element; 4] = [
    [
        0x303f75ff301d2630,
        0xa6803256c9cf50e4,
        0x5da98fabdb6cd3ee,
        0xad2acfacc25f2457,
        0x7062863cd3a994f4,
        0xbc4615fb8279a0a1,
        0x7071d97c3890b445,
        0xe9a95b19c3633078,
    ],
    [
        0xb4410bdfe2ca4f28,
        0x6b22e0ce70b6f686,
        0x19aa884044cdaf1a,
        0x7c9ba93c6a751fc4,
        0xb606d501897b7ec1,
        0x49b77ffe1ca4fbb2,
        0x97ad7f8addbc9e57,
        0xbb43ed34af44aa8f,
    ],
    [
        0xdb747d24922d5a10,
        0x966f1153e60e16a7,
        0xd9390f6c7bc790da,
        0x0d77770daa6bbdc8,
        0x7e42bb4e12e2048e,
        0x853918c29c682317,
        0xe26d14c29493f66d,
        0xdefddf6f0cae0278,
    ],
    [
        0x400b00fc5aeb3099,
        0x57eddb86df6ba1ef,
        0xaf72d8a763fdec1e,
        0xc8c2100928bffe1d,
        0x5b53e9738ff8e7bd,
        0x74c95143c4794096,
        0x15739236551eb6f7,
        0x7c14d84280aa2281,
    ],
];

/// The map out, lane by lane, on coordinates.
pub const OUT: [Element; 4] = [
    [
        0x1,
        0xa43b1875a39139a3,
        0xa565efa62e088d7d,
        0x765436a8a2f911e8,
        0x8b6ba13c6fdf8864,
        0xd024690abf5d310f,
        0x9d49986143a1dde8,
        0x125cd01f24ac26d6,
    ],
    [
        0x1,
        0xa65730a37f12d609,
        0xd7bf000eb5e59b10,
        0xcf0aab5af057b459,
        0xeba1df12269ae991,
        0x536dd807073e1a8b,
        0x1482c62da6633c86,
        0x7ceef729bacf0942,
    ],
    [
        0x1,
        0xa26accbc3f520378,
        0x4e7d41faebe91561,
        0x978eb86ed59f85f7,
        0x762281fe6c13b728,
        0xff7468f2213b89e1,
        0x79392f58b05c2e30,
        0x7ff8726f81a88758,
    ],
    [
        0x1,
        0x84b596e03935e18b,
        0x9755765768210075,
        0x7a0e3781c84e2f83,
        0x4700ac0f4756b38e,
        0xfe273ceff1321142,
        0xa3c06287199b02ab,
        0x8eedb5ae71138117,
    ],
];

/// The holders, the degree and the slots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Terms {
    /// The holders M.
    pub n: usize,
    /// The corrupt ones f.
    pub f: usize,
    /// The slots kappa.
    pub slots: usize,
    /// The slots of the whole list of holders, after which the points begin.
    base: usize,
    /// The number in this list of each holder, by rank.
    numbers: [u8; 256],
}

impl Terms {
    /// For a whole list of holders.
    pub const fn new(n: usize, f: usize, slots: usize) -> Terms {
        let (mut numbers, mut j) = ([0; 256], 0);
        while j < 256 {
            numbers[j] = j as u8;
            j += 1;
        }
        Terms { n, f, slots, base: slots, numbers }
    }

    /// For some holders of a whole list, in rising order, on its first slots. Other arguments give terms that are not
    /// valid.
    pub fn among(&self, members: &[usize], slots: usize) -> Terms {
        let (mut out, mut good) = (
            Terms { n: members.len(), slots, ..*self },
            self.whole() && self.valid() && members.len() <= self.n,
        );
        for i in 0..if good { members.len() } else { 0 } {
            good &= members[i] < self.n && (i == 0 || members[i - 1] < members[i]);
            out.numbers[i] = members[i] as u8;
        }
        out.numbers[members.len().min(256)..].fill(0);
        if !good {
            out.f = 0;
        }
        if out.n == self.n && slots == self.slots && good { *self } else { out }
    }

    /// Whether these are the terms of a whole list.
    pub fn whole(&self) -> bool {
        *self == Terms::new(self.n, self.f, self.slots)
    }

    /// The number of the holder with this rank.
    pub fn number(&self, rank: usize) -> usize {
        self.numbers[rank % 256] as usize
    }

    /// The numbers of two holders, for labels.
    pub(crate) fn ends(&self, a: usize, b: usize) -> [u8; 2] {
        [self.number(a) as u8, self.number(b) as u8]
    }

    /// The most slots for n holders beside f corrupt ones.
    pub fn most(n: usize, f: usize) -> Terms {
        Terms::new(n, f, ((n + 1).saturating_sub(2 * f) / 2).min(256usize.saturating_sub(n)))
    }

    /// Whether M >= 2 f' + 1, slots lie apart from points, and kappa >= 2 on a whole list or kappa >= 1 on a part.
    pub fn valid(&self) -> bool {
        let mut small = self.n <= 256 && self.f <= 256 && self.slots <= 256;
        for i in 1..if small { self.n } else { 0 } {
            small &= self.numbers[i - 1] < self.numbers[i];
        }
        let sizes = small && self.f >= 1 && self.slots >= 1 && self.base >= 2 && self.slots <= self.base;
        sizes
            && self.n > 2 * self.degree()
            && self.base + self.number(self.n - 1) < 256
            && self.n + self.base <= 256
    }

    /// f', the degree of a packed wire.
    pub fn degree(&self) -> usize {
        self.f + self.slots - 1
    }

    /// The values of a packed wire with lanes.
    pub fn values(&self, ring: Ring) -> usize {
        self.slots * ring.lanes()
    }

    /// Three bytes, and for a part of a list the slots of the list and the numbers.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = vec![self.n as u8, self.f as u8, self.slots as u8];
        if !self.whole() {
            out.push(self.base as u8);
            out.extend_from_slice(&self.numbers[..self.n.min(256)]);
        }
        out
    }

    /// Slot s, from 0 on.
    pub fn slot<B: Base>(&self, s: usize) -> Element {
        if B::RING == Ring::Q { constant(B::neg(s as u64)) } else { digits(s) }
    }

    /// The point of the holder with rank j.
    pub fn point<B: Base>(&self, j: usize) -> Element {
        if B::RING == Ring::Q {
            constant(self.number(j) as u64 + 1)
        } else {
            digits(self.base + self.number(j))
        }
    }
}

/// A value as an element.
pub fn constant(a: u64) -> Element {
    [a, 0, 0, 0, 0, 0, 0, 0]
}

/// The element whose coordinates are the bits of a.
pub fn digits(a: usize) -> Element {
    let mut out = [0; 8];
    for c in 0..8 {
        out[c] = (a as u64 >> c) & 1;
    }
    out
}

/// a - b.
pub fn sub<B: Base>(a: &Element, b: &Element) -> Element {
    let mut out = [0; 8];
    for c in 0..B::RING.planes() {
        out[c] = B::add(a[c], B::neg(b[c]));
    }
    out
}

/// z a.
pub fn double<B: Base>(a: &Element) -> Element {
    let top = B::neg(a[7]);
    [top, B::add(a[0], top), a[1], B::add(a[2], top), B::add(a[3], top), a[4], a[5], a[6]]
}

/// a b.
pub fn mul<B: Base>(a: &Element, b: &Element) -> Element {
    let (mut out, mut shifted) = ([0; 8], *a);
    for c in 0..B::RING.planes() {
        for d in 0..B::RING.planes() {
            out[d] = B::add(out[d], B::mul(shifted[d], b[c]));
        }
        shifted = double::<B>(&shifted);
    }
    out
}

/// 1 / a for a unit: its power 254 modulo 2, and then Newton's rule.
pub fn inverse<B: Base>(a: &Element) -> Element {
    assert!(B::RING != Ring::Huge);
    if B::RING == Ring::Q {
        return constant(B::inverse(a[0]));
    }
    let (mut out, mut square) = (constant(1), *a);
    for _ in 1..8usize {
        square = mul::<B>(&square, &square);
        out = mul::<B>(&out, &square);
    }
    for _ in 0..if B::RING == Ring::Bit { 0 } else { 6usize } {
        out = mul::<B>(&out, &sub::<B>(&constant(2), &mul::<B>(a, &out)));
    }
    out
}

/// Tr(z^k) for k under 15.
pub fn traces<B: Base>() -> [u64; 15] {
    let (mut out, mut power) = ([0; 15], constant(1));
    for k in 0..15 {
        let mut column = power;
        for c in 0..B::RING.planes() {
            out[k] = B::add(out[k], column[c]);
            column = double::<B>(&column);
        }
        power = double::<B>(&power);
    }
    out
}

/// The weights of the nodes in interpolation at each element of a list, by element and then by node.
pub fn lagrange<B: Base>(nodes: &[Element], at: &[Element]) -> Vec<Element> {
    assert!(B::RING != Ring::Huge);
    let (n, mut below) = (nodes.len(), Vec::with_capacity(nodes.len()));
    for i in 0..n {
        let mut product = constant(1);
        for k in 0..n {
            if k != i {
                product = mul::<B>(&product, &sub::<B>(&nodes[i], &nodes[k]));
            }
        }
        below.push(inverse::<B>(&product));
    }
    let (mut out, mut after) = (Vec::with_capacity(n * at.len()), vec![constant(1); n + 1]);
    for x in 0..at.len() {
        for k in 0..n {
            after[n - 1 - k] = mul::<B>(&after[n - k], &sub::<B>(&at[x], &nodes[n - 1 - k]));
        }
        let mut before = constant(1);
        for i in 0..n {
            out.push(mul::<B>(&below[i], &mul::<B>(&before, &after[i + 1])));
            before = mul::<B>(&before, &sub::<B>(&at[x], &nodes[i]));
        }
    }
    out
}

/// The matrix over the values of a matrix of elements with these columns.
pub fn expand<B: Base>(elements: &[Element], cols: usize) -> Matrix {
    let w = B::RING.planes();
    let mut out = Matrix::new(elements.len() / cols * w, cols * w);
    for i in 0..elements.len() {
        let mut column = elements[i];
        for c in 0..w {
            for d in 0..w {
                out.at[(i / cols * w + d) * cols * w + i % cols * w + c] = column[d];
            }
            column = double::<B>(&column);
        }
    }
    out
}

/// The map from the points at the nodes to those at a list of elements, in any ring.
pub fn map<B: Base>(nodes: &[Element], at: &[Element]) -> Matrix {
    if B::RING == Ring::Huge {
        crate::huge::expand(&crate::huge::lagrange(nodes, at), nodes.len())
    } else {
        expand::<B>(&lagrange::<B>(nodes, at), nodes.len())
    }
}

/// in for lane b.
pub fn lane_in<B: Base>(b: usize) -> Element {
    let mut out = constant(1);
    for c in 0..if B::RING == Ring::Q { 0 } else { 8 } {
        out[c] = B::of(IN[b][c]);
    }
    out
}

/// out for lane b, as a row on coordinates.
pub fn lane_out<B: Base>(b: usize) -> Element {
    let mut out = constant(1);
    for c in 0..if B::RING == Ring::Q { 0 } else { 8 } {
        out[c] = B::of(OUT[b][c]);
    }
    out
}

/// Adds x y, lane by lane, for vectors of points of one length.
pub fn add_product<B: Base>(out: &mut Planes<B>, x: &Planes<B>, y: &Planes<B>) {
    let w = B::RING.planes();
    let mut long = Planes::<B>::new(2 * w - 1, x.count);
    for c in 0..w {
        for d in 0..w {
            B::add_product(long.plane_mut(c + d), x.plane(c), y.plane(d));
        }
    }
    out.add_scaled(&lower(&long), 1);
}

/// The points that planes of the powers of z up to 2 w - 2 stand for.
pub fn lower<B: Base>(long: &Planes<B>) -> Planes<B> {
    let (w, mut power) = (B::RING.planes(), constant(1));
    let mut out = Planes::new(w, long.count);
    for k in 0..2 * w - 1 {
        for c in 0..w {
            if power[c] != 0 {
                B::add_scaled(out.plane_mut(c), long.plane(k), power[c]);
            }
        }
        power = double::<B>(&power);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::base::{Bit, Q, Small, Wide};

    fn dot<B: Base>(a: &Element, b: &Element) -> u64 {
        (0..8).fold(0, |s, c| B::add(s, B::mul(a[c], b[c])))
    }

    fn all<B: Base>() {
        for (a, b, c) in (0..64).map(|i| (i / 16, i / 4 % 4, i % 4)).filter(|_| B::RING != Ring::Q) {
            let product = mul::<B>(&lane_in::<B>(a), &lane_in::<B>(b));
            assert_eq!(dot::<B>(&lane_out::<B>(c), &product), (a == b && b == c) as u64);
        }
        let t = Terms::most(25, 8);
        let nodes: Vec<_> = (0..13).map(|j| t.point::<B>(j)).collect();
        let at = [t.slot::<B>(3), t.point::<B>(20)];
        let weights = lagrange::<B>(&nodes, &at);
        for x in 0..2 {
            let cube = |p: &Element| mul::<B>(p, &mul::<B>(p, p));
            let sum = (0..13).fold([0; 8], |s, i| {
                sub::<B>(&s, &sub::<B>(&[0; 8], &mul::<B>(&weights[13 * x + i], &cube(&nodes[i]))))
            });
            assert_eq!(sum, cube(&at[x]));
        }
        let m = expand::<B>(&weights[..4], 2);
        assert!(m.inverse::<B>().is_some());
    }

    #[test]
    fn lanes_multiply_and_weights_interpolate() {
        all::<Bit>();
        all::<Small>();
        all::<Wide>();
        all::<Q>();
    }
}
