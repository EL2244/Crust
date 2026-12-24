//! The check in L and in L (x) B. An element of L (x) B is five elements u_0 to u_4 of L, for the sum of u_t (x) y^t, and
//! T takes the trace on B.
//!
//! Weights. A stream gives 1,024 elements a'_b and then elements a_a in turn, 32 bytes each with the last bit cleared. A
//! list of values is cut into chunks of 1,024, each chunk takes the next a_a, and its value number b has the weight
//! a_a a'_b.
//!
//! Batch. The stream serves the places in the order of sending, each a list over the attempts, and then the lists of
//! the bits of each owner and of the drawn bits, where each chunk takes four elements a_a, for the rows
//! Tr(DUAL[c] x) = 0 with c = 1 to 4. X lists w (x) DUAL[0] x and Y lists 1 (x) y, place by place, product by product and
//! attempt by attempt. Then follow the sum of w (x) theta v over all linear parts, masks and rows of the domain beside
//! 1, x_0 beside 0, and 0 beside y_0. Z is the sum of w e over the replies e.
use super::wire;
use super::wire::Wire;
use crate::Abort;
use crate::dealt::gf;
use crate::dealt::gf::Big;
use crate::dealt::gf::DEGREE;
use crate::dealt::gf::DUAL;
use crate::dealt::gf::Lanes;
use crate::dealt::gf::SMALL;
use crate::dealt::gf::Sum;
use core::hint::black_box;
use mldsa::keccak::Stream;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Values of a chunk.
const CHUNK: usize = 1024;
/// Zero bits ahead of the factors, so that a read may begin up to a word before an entry.
const LEAD: usize = 64;

/// An element of L (x) B.
pub type Twin = [Big; SMALL];

/// The blocks of each level for n entries.
pub fn plan(n: usize) -> Vec<usize> {
    let (mut levels, mut below) = (1, 1);
    while 8 * below < n {
        levels += 1;
        below *= 8;
    }
    let mut out = vec![8; levels];
    out[0] = n.div_ceil(below);
    out
}

/// The same 255 elements of B, read by the other index: word c of u_t trades places with word t of u_c.
pub fn flip(x: &[Big]) -> Twin {
    let mut out = [Big::ZERO; SMALL];
    for t in 0..SMALL {
        for c in 0..SMALL {
            out[t].0[c] = x[c].0[t];
        }
    }
    out
}

/// The elements v_s with T(c x y) = the sum of x_s v_s.
fn dual(c: u8, y: &Twin) -> Twin {
    let mut out = [Big::ZERO; SMALL];
    for s in 0..SMALL {
        for t in 0..SMALL {
            if gf::trace(gf::mul(gf::mul(c, 1 << s), 1 << t)) == 1 {
                out[s] = out[s].plus(&y[t]);
            }
        }
    }
    out
}

/// T(c x y), for a public c.
pub fn trace(c: u8, x: &Twin, y: &Twin) -> Big {
    let (v, mut sum) = (dual(c, y), Sum::ZERO);
    for s in 0..SMALL {
        sum.add(&x[s], &v[s]);
    }
    sum.reduce()
}

/// Whether a coin is one of the nodes 0 to 14.
pub fn is_node(coin: &Big) -> bool {
    let mut found = false;
    for m in 0..15 {
        found |= *coin == Big::small(m);
    }
    found
}

/// The weights of the nodes 0 to n - 1 at a public coin.
fn basis(n: usize, coin: &Big) -> Vec<Big> {
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        let (mut above, mut below) = (Big::ONE, 1);
        for l in 0..n {
            if l != i {
                above = above.times(&coin.plus(&Big::small(l as u8)));
                below = gf::mul(below, (i ^ l) as u8);
            }
        }
        out.push(above.scale(gf::inverse(below)));
    }
    out
}

/// The weights of the nodes 0 to b - 1 at the node m.
fn nodes(b: usize, m: usize) -> Vec<u8> {
    let mut xs = Vec::with_capacity(b);
    for i in 0..b {
        xs.push(i as u8);
    }
    gf::weights(&xs, m as u8)
}

/// Adds x under a mask of all ones or all zeros.
#[inline(always)]
fn add_if(to: &mut Big, x: &Big, mask: u64) {
    for c in 0..SMALL {
        to.0[c] ^= x.0[c] & mask;
    }
}

/// One mask for each bit of element number k. The compiler is kept from seeing that a mask has two values.
#[inline(always)]
fn masks(x: &Wire, k: usize) -> Lanes {
    let mut out = x.lanes(k / 64);
    for t in 0..SMALL {
        out[t] = ((out[t] >> (k % 64)) & 1).wrapping_neg();
    }
    black_box(out)
}

/// A stream of weights.
pub struct Weights {
    near: Vec<Big>,
    /// For each word of a chunk and each of the 255 bits of an element, this bit of the 64 elements a'_b.
    columns: Vec<[u64; 256]>,
    stream: Stream,
}

impl Weights {
    /// Reads the elements a'_b.
    pub fn new(mut stream: Stream) -> Weights {
        let (mut near, mut columns) = (Vec::with_capacity(CHUNK), vec![[0u64; 256]; CHUNK / 64]);
        for b in 0..CHUNK {
            near.push(Big::draw(&mut stream));
            for z in 0..SMALL * DEGREE {
                columns[b / 64][z] |= ((near[b].0[z / DEGREE] >> (z % DEGREE)) & 1) << (b % 64);
            }
        }
        Weights { near, columns, stream }
    }

    /// The sum of a'_b over the set bits, where bits begins at word first of a chunk.
    fn dot(&self, first: usize, bits: &[u64]) -> Big {
        let mut sums = [0u64; 256];
        for w in 0..bits.len() {
            let (x, column) = (bits[w], &self.columns[first + w]);
            for z in 0..256 {
                sums[z] ^= x & column[z];
            }
        }
        for z in 0..256 {
            let mut x = sums[z];
            x ^= x >> 32;
            x ^= x >> 16;
            x ^= x >> 8;
            x ^= x >> 4;
            x ^= x >> 2;
            sums[z] = (x ^ (x >> 1)) & 1;
        }
        let mut out = Big::ZERO;
        for c in 0..SMALL {
            for z in 0..DEGREE {
                out.0[c] |= sums[DEGREE * c + z] << z;
            }
        }
        sums.zeroize();
        out
    }

    /// The same for the chunk of a string that begins at bit from, among count bits in all.
    fn chunk(&self, s: &[u64], from: usize, count: usize) -> Big {
        let (here, mut bits) = ((count - from).min(CHUNK), [0u64; CHUNK / 64]);
        for w in 0..here.div_ceil(64) {
            bits[w] = s[from / 64 + w] & wire::low(here - 64 * w);
        }
        let out = self.dot(0, &bits[..here.div_ceil(64)]);
        bits.zeroize();
        out
    }

    /// The same for each plane.
    fn planes(&self, x: &Wire, from: usize, count: usize) -> Zeroizing<Twin> {
        let mut out = Zeroizing::new([Big::ZERO; SMALL]);
        for e in 0..SMALL {
            out[e] = self.chunk(x.plane(e), from, count);
        }
        out
    }

    /// Adds the weighted sum of the first count elements.
    pub fn add_form(&mut self, x: &Wire, count: usize, sum: &mut Sum) {
        for from in (0..count).step_by(CHUNK) {
            let (planes, mut inner) = (self.planes(x, from, count), Big::ZERO);
            for e in 0..SMALL {
                inner = inner.plus(&planes[e].scale(1 << e));
            }
            sum.add(&Big::draw(&mut self.stream), &inner);
            inner.zeroize();
        }
    }

    /// Adds the four rows of the domain for each of the first count elements, or only reads their weights.
    fn add_domain(&mut self, x: &Wire, count: usize, holds: bool, sums: &mut [Sum; SMALL]) {
        for from in (0..count).step_by(CHUNK) {
            let planes = self.planes(x, from, count);
            for c in 1..SMALL {
                let far = Big::draw(&mut self.stream);
                if holds {
                    add_turned(DUAL[c], &far, &planes, sums);
                }
            }
        }
    }
}

/// Adds far times the weighted sum of theta x, from the sums on the planes of x.
fn add_turned(theta: u8, far: &Big, planes: &Twin, sums: &mut [Sum; SMALL]) {
    for t in 0..SMALL {
        let mut inner = Big::ZERO;
        for e in 0..SMALL {
            add_if(&mut inner, &planes[e], ((gf::mul(theta, 1 << e) >> t) as u64 & 1).wrapping_neg());
        }
        sums[t].add(far, &inner);
        inner.zeroize();
    }
}

/// A place as the batch reads it.
pub struct Line {
    /// The factors.
    pub products: Vec<(Wire, Wire)>,
    /// The linear part plus the mask.
    pub rest: Wire,
    /// The reply.
    pub shown: Vec<u64>,
    /// Whether the place has a row, as all have unless a test leaves them out.
    pub holds: bool,
}

/// The values that the rows of the domain read, each list with its count and whether its rows hold.
pub type Domain<'a> = (&'a Wire, usize, bool);

/// A signer's points of the claim in the first two levels, where the factors stay bits.
pub struct Batch {
    count: usize,
    entries: usize,
    /// The blocks of both levels together, and their size.
    blocks: usize,
    size: usize,
    weights: Weights,
    /// For each product, the element a_a of each chunk.
    far: Vec<Big>,
    left: Wire,
    right: Wire,
    tail: Zeroizing<[[Twin; 2]; 3]>,
    /// For each pair of blocks, T(L_j <X in the first, Y in the second>).
    cross: Zeroizing<Vec<Big>>,
    /// The weights of the blocks of the first level at its coin.
    first: Vec<Big>,
    z: Zeroizing<Big>,
}

impl Batch {
    /// For count attempts, at the weight L_j. last holds x_0 and y_0.
    pub fn new(
        lines: &[Line],
        count: usize,
        mut weights: Weights,
        domain: (&[Wire], usize, bool),
        drawn: Domain,
        last: &[Twin; 2],
        weight: u8,
    ) -> Result<Batch, Abort> {
        let mut entries = 0;
        for p in 0..lines.len() {
            entries += count * lines[p].products.len();
        }
        let (plan, words) = (plan(entries + 3), (LEAD + entries).div_ceil(64));
        let (mut left, mut right) = (Wire(wire::room(SMALL * words)?), Wire(wire::room(SMALL * words)?));
        let (mut sums, mut z) = (Zeroizing::new([Sum::ZERO; SMALL]), Sum::ZERO);
        let (mut far, mut at) = (Vec::new(), LEAD);
        for p in 0..lines.len() {
            let (line, mut own) = (&lines[p], Vec::new());
            for from in (0..count).step_by(CHUNK) {
                let drawn = Big::draw(&mut weights.stream);
                let a = if line.holds { drawn } else { Big::ZERO };
                add_turned(DUAL[0], &a, &weights.planes(&line.rest, from, count), &mut sums);
                z.add(&a, &weights.chunk(&line.shown, from, count));
                own.push(a);
            }
            for t in 0..line.products.len() {
                left.add_span(at, &line.products[t].0, 0, count);
                right.add_span(at, &line.products[t].1, 0, count);
                far.extend_from_slice(&own);
                at += count;
            }
        }
        for i in 0..domain.0.len() {
            weights.add_domain(&domain.0[i], domain.1, domain.2, &mut sums);
        }
        weights.add_domain(drawn.0, drawn.1, drawn.2, &mut sums);
        let mut tail = Zeroizing::new([[[Big::ZERO; SMALL]; 2]; 3]);
        for t in 0..SMALL {
            tail[0][0][t] = sums[t].reduce();
        }
        tail[0][1][0] = Big::ONE;
        (tail[1][0], tail[2][1]) = (last[0], last[1]);
        let (blocks, size) = (8 * plan[0], 1 << (3 * (plan.len() - 2)));
        let cross = Zeroizing::new(vec![Big::ZERO; blocks * blocks]);
        let (z, first) = (Zeroizing::new(z.reduce()), Vec::new());
        let mut out =
            Batch { count, entries, blocks, size, weights, far, left, right, tail, cross, first, z };
        out.cross_bits(weight)?;
        let mut turned = Wire(wire::room(SMALL * words)?);
        turned.add_scaled(&out.left, DUAL[0]);
        out.left = turned;
        out.cross_tail(weight);
        Ok(out)
    }

    /// The entries from at on that share a block, a product and a chunk: their count, the element a_a and the first b.
    fn run(&self, at: usize) -> (usize, usize, usize) {
        let (product, k) = (at / self.count, at % self.count);
        let here = (self.count - k).min(CHUNK - k % CHUNK).min(self.size - at % self.size);
        (here, product * self.count.div_ceil(CHUNK) + k / CHUNK, k % CHUNK)
    }

    /// The cross terms of the products. Each is a weight times bit 0 of L_j x y.
    fn cross_bits(&mut self, weight: u8) -> Result<(), Abort> {
        let mut dual = Wire(wire::room(self.left.0.len())?);
        let words = dual.words();
        for e in 0..SMALL {
            let plane = Zeroizing::new(self.left.bit_times(gf::mul(weight, 1 << e)));
            dual.0[e * words..(e + 1) * words].copy_from_slice(&plane);
        }
        let mut sums = Zeroizing::new(vec![Sum::ZERO; self.blocks]);
        let mut x = Zeroizing::new([[0u64; SMALL]; CHUNK / 64]);
        let (mut bits, mut at) = (Zeroizing::new([0u64; CHUNK / 64]), 0);
        while at < self.entries {
            let (here, a, b) = self.run(at);
            let span = (b % 64 + here).div_ceil(64);
            for w in 0..span {
                let keep = wire::low(b % 64 + here - 64 * w) & !wire::low(if w == 0 { b % 64 } else { 0 });
                for e in 0..SMALL {
                    x[w][e] = wire::word(dual.plane(e), LEAD + at - b % 64 + 64 * w) & keep;
                }
            }
            for other in 0..(self.entries - at % self.size).div_ceil(self.size) {
                let from = LEAD + other * self.size + at % self.size - b % 64;
                for w in 0..span {
                    bits[w] = 0;
                    for e in 0..SMALL {
                        bits[w] ^= x[w][e] & wire::word(self.right.plane(e), from + 64 * w);
                    }
                }
                sums[other].add(&self.far[a], &self.weights.dot(b / 64, &bits[..span]));
            }
            at += here;
            if at.is_multiple_of(self.size) || at == self.entries {
                for other in 0..self.blocks {
                    self.cross[(at - 1) / self.size * self.blocks + other] = sums[other].reduce();
                    sums[other] = Sum::ZERO;
                }
            }
        }
        Ok(())
    }

    /// The entry at a position, in X and in Y.
    fn entry(&self, at: usize) -> Zeroizing<[Twin; 2]> {
        let mut out = Zeroizing::new([[Big::ZERO; SMALL]; 2]);
        if at < self.entries {
            let (_, a, b) = self.run(at);
            let w = self.far[a].times(&self.weights.near[b]);
            let (x, y) = (masks(&self.left, LEAD + at), masks(&self.right, LEAD + at));
            for t in 0..SMALL {
                add_if(&mut out[0][t], &w, x[t]);
                add_if(&mut out[1][t], &Big::ONE, y[t]);
            }
        } else if at < self.entries + 3 {
            *out = self.tail[at - self.entries];
        }
        out
    }

    /// The cross terms of the last three entries. A block has eight positions or more, so these have three positions.
    fn cross_tail(&mut self, weight: u8) {
        for q in 0..3 {
            let (block, at) = ((self.entries + q) / self.size, (self.entries + q) % self.size);
            for other in 0..self.blocks {
                let e = self.entry(other * self.size + at);
                let (row, column) = (block * self.blocks + other, other * self.blocks + block);
                self.cross[row] = self.cross[row].plus(&trace(weight, &self.tail[q][0], &e[1]));
                if other != block {
                    self.cross[column] = self.cross[column].plus(&trace(weight, &e[0], &self.tail[q][1]));
                }
            }
        }
    }

    /// The cross terms of the b blocks of the level that stands.
    fn pairs(&self, b: usize) -> Zeroizing<Vec<Big>> {
        let mut out = Zeroizing::new(vec![Big::ZERO; b * b]);
        for i in 0..self.blocks / 8 {
            for l in 0..self.blocks / 8 {
                if self.first.is_empty() {
                    for j in 0..8 {
                        out[i * b + l] =
                            out[i * b + l].plus(&self.cross[(8 * i + j) * self.blocks + 8 * l + j]);
                    }
                } else {
                    let both = self.first[i].times(&self.first[l]);
                    for j in 0..64 {
                        let term = &self.cross[(8 * i + j / 8) * self.blocks + 8 * l + j % 8];
                        out[j] = out[j].plus(&both.times(term));
                    }
                }
            }
        }
        out
    }

    /// The terms T(L_j <X(m), Y(m)>) at the nodes 1 to 2b - 2.
    fn values(&self, b: usize) -> Vec<Big> {
        let (pairs, mut out) = (self.pairs(b), vec![Big::ZERO; 2 * b - 2]);
        for m in 1..2 * b - 1 {
            let w = nodes(b, m);
            for i in 0..b * b {
                out[m - 1] = out[m - 1].plus(&pairs[i].scale(gf::mul(w[i / b], w[i % b])));
            }
        }
        out
    }

    /// X and Y after the second coin.
    fn fold(&self, second: &[Big], z: Zeroizing<Big>) -> Result<Whole, Abort> {
        let mut out = Whole { x: wire::room(self.size)?, y: wire::room(self.size)?, z };
        let mut at = 0;
        while at < self.entries {
            let (here, a, b) = self.run(at);
            let both = self.first[at / self.size / 8].times(&second[at / self.size % 8]);
            let far = both.times(&self.far[a]);
            for k in 0..here {
                let (w, to, i) = (far.times(&self.weights.near[b + k]), at % self.size + k, LEAD + at + k);
                let (x, y) = (masks(&self.left, i), masks(&self.right, i));
                for t in 0..SMALL {
                    add_if(&mut out.x[to][t], &w, x[t]);
                    add_if(&mut out.y[to][t], &both, y[t]);
                }
            }
            at += here;
        }
        for q in 0..3 {
            let (block, to) = ((self.entries + q) / self.size, (self.entries + q) % self.size);
            let both = self.first[block / 8].times(&second[block % 8]);
            for t in 0..SMALL {
                out.x[to][t] = out.x[to][t].plus(&both.times(&self.tail[q][0][t]));
                out.y[to][t] = out.y[to][t].plus(&both.times(&self.tail[q][1][t]));
            }
        }
        Ok(out)
    }
}

/// A signer's points of the claim from the third level on, where each level has eight blocks.
pub struct Whole {
    x: Vec<Twin>,
    y: Vec<Twin>,
    z: Zeroizing<Big>,
}

impl Drop for Whole {
    fn drop(&mut self) {
        self.x.zeroize();
        self.y.zeroize();
    }
}

/// Adds x times the public weight of each further node.
fn spread(x: &Twin, weights: &[u8; 7], to: &mut [Twin; 7]) {
    for t in 0..SMALL {
        let mut power = x[t];
        for c in 0..SMALL {
            for m in 0..7 {
                if (weights[m] >> c) & 1 == 1 {
                    to[m][t] = to[m][t].plus(&power);
                }
            }
            power = Big(gf::double(&power.0));
        }
    }
}

/// The sum of the eight blocks, each times its public weight.
fn at_coin(v: &[Twin], weights: &[Big]) -> Result<Vec<Twin>, Abort> {
    let size = v.len() / 8;
    let mut out: Vec<Twin> = wire::room(size)?;
    for k in 0..size {
        for t in 0..SMALL {
            let mut sum = Sum::ZERO;
            for i in 0..8 {
                sum.add(&weights[i], &v[i * size + k][t]);
            }
            out[k][t] = sum.reduce();
        }
    }
    Ok(out)
}

impl Whole {
    fn values(&self, weight: u8) -> Vec<Big> {
        let (size, mut weights) = (self.x.len() / 8, [[0u8; 7]; 8]);
        for m in 0..7 {
            let w = nodes(8, 8 + m);
            for i in 0..8 {
                weights[i][m] = w[i];
            }
        }
        let mut sums = Zeroizing::new([Sum::ZERO; 14]);
        for k in 0..size {
            let (mut x, mut y) = ([[Big::ZERO; SMALL]; 7], [[Big::ZERO; SMALL]; 7]);
            for i in 0..8 {
                let (one, two) = (&self.x[i * size + k], dual(weight, &self.y[i * size + k]));
                for t in 0..if i > 0 { SMALL } else { 0 } {
                    sums[i - 1].add(&one[t], &two[t]);
                }
                spread(one, &weights[i], &mut x);
                spread(&two, &weights[i], &mut y);
            }
            for m in 0..7 {
                for t in 0..SMALL {
                    sums[7 + m].add(&x[m][t], &y[m][t]);
                }
            }
        }
        let mut out = Vec::with_capacity(14);
        for m in 0..14 {
            out.push(sums[m].reduce());
        }
        out
    }
}

/// A signer's points of a claim T <X, Y> = Z.
pub enum Claim {
    /// In the first two levels.
    Bits(Box<Batch>),
    /// In the others.
    Whole(Box<Whole>),
}

/// The point of Z at the coin, from the points kept at the nodes 1 to 2b - 2.
fn moved(b: usize, z: &Big, kept: &[Big], coin: &Big) -> Zeroizing<Big> {
    let (far, mut first, mut sum) = (basis(2 * b - 1, coin), Zeroizing::new(*z), Zeroizing::new(Sum::ZERO));
    for m in 1..2 * b - 1 {
        if m < b {
            *first = first.plus(&kept[m - 1]);
        }
        sum.add(&far[m], &kept[m - 1]);
    }
    sum.add(&far[0], &first);
    Zeroizing::new(sum.reduce())
}

impl Claim {
    /// The terms T(L_j <X(m), Y(m)>) at the nodes 1 to 2b - 2 of a level with b blocks.
    pub fn values(&self, b: usize, weight: u8) -> Vec<Big> {
        match self {
            Claim::Bits(batch) => batch.values(b),
            Claim::Whole(whole) => whole.values(weight),
        }
    }

    /// The claim at the coin.
    pub fn fold(self, b: usize, kept: &[Big], coin: &Big) -> Result<Claim, Abort> {
        let near = basis(b, coin);
        match self {
            Claim::Bits(mut batch) => {
                let z = moved(b, &batch.z, kept, coin);
                if batch.first.is_empty() {
                    (batch.first, batch.z) = (near, z);
                    return Ok(Claim::Bits(batch));
                }
                Ok(Claim::Whole(Box::new(batch.fold(&near, z)?)))
            }
            Claim::Whole(whole) => {
                let mut next = Whole { x: Vec::new(), y: Vec::new(), z: moved(b, &whole.z, kept, coin) };
                next.x = at_coin(&whole.x, &near)?;
                next.y = at_coin(&whole.y, &near)?;
                Ok(Claim::Whole(Box::new(next)))
            }
        }
    }

    /// The last list: X and Y as five elements each, by the other index, and Z. It is empty before the third level.
    pub fn list(&self) -> Vec<Big> {
        let mut out = Vec::with_capacity(11);
        if let Claim::Whole(whole) = self {
            out.extend_from_slice(&flip(&whole.x[0]));
            out.extend_from_slice(&flip(&whole.y[0]));
            out.push(*whole.z);
        }
        out
    }
}
