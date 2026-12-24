//! The check of all products: one claim <X, Y> = Z over F, and the levels that fold it to one product.
use super::ext;
use super::ext::Ext;
use super::ext::HOLES;
use super::ext::LEAVES;
use super::small;
use super::small::Wire;
use crate::Abort;
use core::hint::black_box;
use mldsa::keccak::Stream;
use zeroize::Zeroize;

/// The blocks of each level for a vector of n positions.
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

/// An output as the batch reads it: its factors, and its linear part plus its mask and reply.
pub struct Line {
    /// The factors.
    pub products: Vec<(Wire, Wire)>,
    /// The rest.
    pub rest: Wire,
}

/// Elements that go side by side.
const SIDE: usize = 32;
/// One plane of SIDE elements.
type Run = [u32; SIDE];
/// SIDE elements.
type Runs = [Run; 8];

/// A vector over F, plane by plane. Places past its length hold zero.
struct Vector {
    planes: [Vec<u32>; 8],
}

/// Zeros, or a refusal if the allocator refuses. A host that overcommits memory refuses nothing here.
fn room<T: Copy + Default>(count: usize) -> Result<Vec<T>, Abort> {
    let mut out = Vec::new();
    if out.try_reserve_exact(count).is_err() {
        return Err(Abort::Own);
    }
    out.resize(count, T::default());
    Ok(out)
}

impl Drop for Vector {
    fn drop(&mut self) {
        self.planes.zeroize();
    }
}

impl Vector {
    fn zero(n: usize) -> Result<Vector, Abort> {
        let (a, b, c, d) = (room(n)?, room(n)?, room(n)?, room(n)?);
        Ok(Vector { planes: [a, b, c, d, room(n)?, room(n)?, room(n)?, room(n)?] })
    }

    /// The elements from position at on, up to count of them, then zeros.
    fn runs(&self, at: usize, count: usize) -> Runs {
        let (mut out, n) = ([[0u32; SIDE]; 8], self.planes[0].len());
        let count = if at >= n {
            0
        } else if n - at < count {
            n - at
        } else {
            count
        };
        for c in 0..8 {
            if count > 0 {
                out[c][..count].copy_from_slice(&self.planes[c][at..at + count]);
            }
        }
        out
    }

    fn put(&mut self, at: usize, x: &Runs, count: usize) {
        for c in 0..8 {
            self.planes[c][at..at + count].copy_from_slice(&x[c][..count]);
        }
    }

    fn set(&mut self, at: usize, x: &Ext) {
        for c in 0..8 {
            self.planes[c][at] = x.0[c];
        }
    }

    fn first(&self) -> Ext {
        let mut out = [0; 8];
        for c in 0..8 {
            out[c] = self.planes[c][0];
        }
        Ext(out)
    }
}

fn xor(into: &mut Run, x: &Run) {
    for k in 0..SIDE {
        into[k] ^= x[k];
    }
}

/// z times each element.
fn double(x: &Runs) -> Runs {
    let mut out = [x[7], x[0], x[1], x[2], x[3], x[4], x[5], x[6]];
    xor(&mut out[1], &x[7]);
    xor(&mut out[3], &x[7]);
    xor(&mut out[4], &x[7]);
    out
}

/// Adds a public element of K times each element.
fn add_scaled(into: &mut Runs, x: &Runs, a: u8) {
    let mut column = a;
    for c in 0..8 {
        for d in 0..8 {
            if (column >> d) & 1 == 1 {
                xor(&mut into[d], &x[c]);
            }
        }
        column = small::double(column);
    }
}

/// The factors of the leaves, by three halvings.
fn expand(x: &Runs) -> [Run; LEAVES] {
    let mut four = [[0u32; SIDE]; 12];
    four[..8].copy_from_slice(x);
    for i in 0..4 {
        four[8 + i] = x[i];
        xor(&mut four[8 + i], &x[4 + i]);
    }
    let mut out = [[0u32; SIDE]; LEAVES];
    for g in 0..3 {
        let mut two =
            [four[4 * g], four[4 * g + 1], four[4 * g + 2], four[4 * g + 3], four[4 * g], four[4 * g + 1]];
        xor(&mut two[4], &four[4 * g + 2]);
        xor(&mut two[5], &four[4 * g + 3]);
        last_halving(&two, &mut out, 9 * g);
    }
    out
}

/// Three pairs, each with its sum.
fn last_halving(two: &[Run; 6], out: &mut [Run; LEAVES], at: usize) {
    for h in 0..3 {
        out[at + 3 * h] = two[2 * h];
        out[at + 3 * h + 1] = two[2 * h + 1];
        out[at + 3 * h + 2] = two[2 * h];
        xor(&mut out[at + 3 * h + 2], &two[2 * h + 1]);
    }
}

/// Adds to four sums the integer products of the parts of four pairs of planes, by the class of their places.
#[inline(always)]
fn add_parts(sums: &mut [[u64; 4]; 4], x: &[u32], y: &[u32]) {
    let (mut a, mut b) = ([[0u64; 4]; 4], [[0u64; 4]; 4]);
    for i in 0..4 {
        for k in 0..4 {
            a[i][k] = x[k] as u64 & ((HOLES >> 32) << i);
            b[i][k] = y[k] as u64 & ((HOLES >> 32) << i);
        }
    }
    for r in 0..4 {
        for i in 0..4 {
            for k in 0..4 {
                sums[r][k] ^= a[i][k].wrapping_mul(b[(r + 4 - i) % 4][k]);
            }
        }
    }
}

/// Adds the inner product of two runs of elements to the sums of the leaves.
fn add_inner(leaves: &mut [[u64; 1]; LEAVES], x: &Runs, y: &Runs) {
    let (x, y) = (expand(x), expand(y));
    for l in 0..LEAVES {
        let mut sums = [[0u64; 4]; 4];
        for k in (0..SIDE).step_by(4) {
            add_parts(&mut sums, &x[l][k..k + 4], &y[l][k..k + 4]);
        }
        for r in 0..4 {
            leaves[l][0] ^= (sums[r][0] ^ sums[r][1] ^ sums[r][2] ^ sums[r][3]) & (HOLES << r);
        }
    }
}

/// All ones where the bit of an attempt is set, for SIDE attempts from k on, in each plane of a wire. The compiler is
/// kept from seeing that a mask has two values.
fn masks(x: &Wire, k: usize) -> Runs {
    let (mut out, w) = ([[0u32; SIDE]; 8], x.words());
    for c in 0..8 {
        let bits = (x.0[c * w + k / 64] >> (k % 64)) as u32;
        for i in 0..SIDE {
            out[c][i] = ((bits >> i) & 1).wrapping_neg();
        }
    }
    black_box(&mut out);
    out
}

/// Adds weights times the elements of K that masks stand for, from the eight multiples of the weights by powers of z.
fn add_weighed(into: &mut Runs, multiples: &[Runs; 8], masks: &Runs) {
    for c in 0..8 {
        for d in 0..8 {
            for k in 0..SIDE {
                into[d][k] ^= multiples[c][d][k] & masks[c][k];
            }
        }
    }
}

/// The next weights of a stream, then zeros, times each power of z.
fn multiples(weights: &mut Stream, count: usize) -> [Runs; 8] {
    let (mut bytes, mut out) = ([0u8; 32 * SIDE], [[[0u32; SIDE]; 8]; 8]);
    weights.squeeze(&mut bytes[..32 * count]);
    for i in 0..SIDE {
        let w = Ext::decode(&bytes[32 * i..32 * i + 32]);
        for c in 0..8 {
            out[0][c][i] = w.0[c];
        }
    }
    for c in 1..8 {
        out[c] = double(&out[c - 1]);
    }
    out
}

/// The elements of K that masks stand for.
fn small_of(masks: &Runs) -> [u8; SIDE] {
    let mut out = [0u8; SIDE];
    for c in 0..8 {
        for i in 0..SIDE {
            out[i] |= masks[c][i] as u8 & (1 << c);
        }
    }
    out
}

/// Adds the inner product of a run of elements and a run of elements of K, given as masks, to fifteen planes.
fn add_inner_small(planes: &mut [[u64; 1]; LEAVES], x: &Runs, masks: &Runs) {
    let mut sums = [[0u32; 8]; 15];
    for k in (0..SIDE).step_by(8) {
        for c in 0..8 {
            for d in 0..8 {
                for i in 0..8 {
                    sums[c + d][i] ^= x[d][k + i] & masks[c][k + i];
                }
            }
        }
    }
    for c in 0..15 {
        for i in 0..8 {
            planes[c][0] ^= sums[c][i] as u64;
        }
    }
}

/// The right vector: over K until the first coin, one byte for each position, and then over F. The box leaves few unset bytes.
enum Right {
    Small(Vec<u8>),
    Wide(Box<Vector>),
}

impl Drop for Right {
    fn drop(&mut self) {
        if let Right::Small(y) = self {
            y.zeroize();
        }
    }
}

impl Right {
    /// The elements from position at on, as Vector::runs gives them, or their masks while they lie in K.
    fn runs(&self, at: usize, count: usize) -> Runs {
        match self {
            Right::Wide(y) => y.runs(at, count),
            Right::Small(y) => {
                let (mut bytes, mut out) = ([0u8; SIDE], [[0u32; SIDE]; 8]);
                let count = if y.len() - at < count { y.len() - at } else { count };
                bytes[..count].copy_from_slice(&y[at..at + count]);
                for c in 0..8 {
                    for i in 0..SIDE {
                        out[c][i] = ((bytes[i] as u32 >> c) & 1).wrapping_neg();
                    }
                }
                black_box(&mut out);
                out
            }
        }
    }

    /// The sum of the blocks, each times its public weight.
    fn at_coin(&self, weights: &[Ext], size: usize) -> Result<Vector, Abort> {
        let n = match self {
            Right::Wide(y) => return at_coin(y, weights, size),
            Right::Small(y) => y.len(),
        };
        let (mut out, mut multiples) = (Vector::zero(size)?, vec![[Ext::ZERO; 8]; weights.len()]);
        for i in 0..weights.len() {
            for c in 0..8 {
                multiples[i][c] = weights[i].scale(1 << c);
            }
        }
        for k in (0..size).step_by(SIDE) {
            let mut sum = [[0u32; SIDE]; 8];
            for i in 0..weights.len() {
                if i * size + k < n {
                    let masks = self.runs(i * size + k, SIDE);
                    for c in 0..8 {
                        for d in 0..8 {
                            for e in 0..SIDE {
                                sum[d][e] ^= multiples[i][c].0[d] & masks[c][e];
                            }
                        }
                    }
                }
            }
            out.put(k, &sum, SIDE);
        }
        Ok(out)
    }
}

/// A signer's points of a claim.
pub struct Claim {
    x: Vector,
    y: Right,
    z: Ext,
}

impl Drop for Claim {
    fn drop(&mut self) {
        self.z.zeroize();
    }
}

impl Claim {
    /// The batch of all outputs of count attempts, with over 64 products, so that the blocks of the first level are whole
    /// runs. The stream gives a weight for each output and attempt in turn, and last
    /// is the mask x_0.
    pub fn batch(lines: &[Line], count: usize, weights: &mut Stream, last: &Ext) -> Result<Claim, Abort> {
        let mut n = 1;
        for p in 0..lines.len() {
            n += count * lines[p].products.len();
        }
        let (mut x, mut y, mut z, mut at) = (Vector::zero(n)?, room(n)?, [[0u32; SIDE]; 8], 0);
        for p in 0..lines.len() {
            for k in (0..count).step_by(SIDE) {
                let here = if count - k < SIDE { count - k } else { SIDE };
                let multiples = multiples(weights, here);
                add_weighed(&mut z, &multiples, &masks(&lines[p].rest, k));
                for t in 0..lines[p].products.len() {
                    let (mut left, right) = ([[0u32; SIDE]; 8], masks(&lines[p].products[t].1, k));
                    add_weighed(&mut left, &multiples, &masks(&lines[p].products[t].0, k));
                    let to = at + t * count + k;
                    x.put(to, &left, here);
                    y[to..to + here].copy_from_slice(&small_of(&right)[..here]);
                }
            }
            at += count * lines[p].products.len();
        }
        x.set(n - 1, last);
        let mut sum = [0; 8];
        for c in 0..8 {
            for i in 0..SIDE {
                sum[c] ^= z[c][i];
            }
        }
        z.zeroize();
        Ok(Claim { x, y: Right::Small(y), z: Ext(sum) })
    }

    /// The points of G at the nodes 1 to 2b - 2, for b blocks of size positions each.
    pub fn values(&self, b: usize, size: usize) -> Vec<Ext> {
        let mut scale = vec![0u8; (b - 1) * b];
        for m in 0..b - 1 {
            for i in 0..b {
                scale[m * b + i] = small::weight(i, b, (b + m) as u8);
            }
        }
        let (mut leaves, wide) = (vec![[[0u64; 1]; LEAVES]; 2 * b - 2], matches!(self.y, Right::Wide(_)));
        for k in (0..size).step_by(SIDE) {
            let here = if size - k < SIDE { size - k } else { SIDE };
            // Blocks that have no position left here hold zeros.
            let (mut x, mut y) = (Vec::with_capacity(b), Vec::with_capacity(b));
            for i in 0..b {
                if i * size + k < self.x.planes[0].len() {
                    x.push(self.x.runs(i * size + k, here));
                    y.push(self.y.runs(i * size + k, here));
                }
            }
            for i in 1..x.len() {
                if wide {
                    add_inner(&mut leaves[i - 1], &x[i], &y[i]);
                } else {
                    add_inner_small(&mut leaves[i - 1], &x[i], &y[i]);
                }
            }
            for m in 0..b - 1 {
                let (mut left, mut right) = ([[0u32; SIDE]; 8], [[0u32; SIDE]; 8]);
                for i in 0..x.len() {
                    add_scaled(&mut left, &x[i], scale[m * b + i]);
                    add_scaled(&mut right, &y[i], scale[m * b + i]);
                }
                if wide {
                    add_inner(&mut leaves[b - 1 + m], &left, &right);
                } else {
                    add_inner_small(&mut leaves[b - 1 + m], &left, &right);
                }
            }
            x.zeroize();
            y.zeroize();
        }
        let mut out = Vec::with_capacity(2 * b - 2);
        for m in 0..2 * b - 2 {
            if wide {
                out.push(Ext::of_planes(&ext::gather(&leaves[m])));
            } else {
                let (mut planes, mut value) = ([[0u64; 1]; 15], [0; 8]);
                planes.copy_from_slice(&leaves[m][..15]);
                ext::lower(&mut planes);
                for c in 0..8 {
                    value[c] = planes[c][0] as u32;
                }
                out.push(Ext(value));
            }
        }
        leaves.zeroize();
        out
    }

    /// The claim at the coin, from the points of the shown values at the nodes 1 to 2b - 2.
    pub fn fold(&self, b: usize, size: usize, shown: &[Ext], coin: &Ext) -> Result<Claim, Abort> {
        let (near, far) = (ext::basis(b, coin), ext::basis(2 * b - 1, coin));
        let (mut first, mut z) = (self.z, Ext::ZERO);
        for m in 1..2 * b - 1 {
            if m < b {
                first = first.plus(&shown[m - 1]);
            }
            z = z.plus(&far[m].times(&shown[m - 1]));
        }
        z = z.plus(&far[0].times(&first));
        first.zeroize();
        let x = at_coin(&self.x, &near, size)?;
        Ok(Claim { x, y: Right::Wide(Box::new(self.y.at_coin(&near, size)?)), z })
    }

    /// The point of X, once it is one element.
    pub fn left(&self) -> Ext {
        self.x.first()
    }

    /// The point of gamma (X + x) + x Y + Z.
    pub fn error(&self, x: &Ext, gamma: &Ext) -> Ext {
        let (y, mut right) = (self.y.runs(0, 1), [0; 8]);
        for c in 0..8 {
            right[c] = y[c][0];
        }
        gamma.times(&self.x.first().plus(x)).plus(&x.times(&Ext(right))).plus(&self.z)
    }
}

/// The sum of the blocks of a vector, each times its public weight.
fn at_coin(v: &Vector, weights: &[Ext], size: usize) -> Result<Vector, Abort> {
    let n = v.planes[0].len();
    let (mut out, mut factors) = (Vector::zero(if n < size { n } else { size })?, Vec::new());
    for i in 0..weights.len() {
        factors.push(ext::expand(&weights[i]));
    }
    let mut blocks = Vec::with_capacity(weights.len());
    for k in (0..out.planes[0].len()).step_by(SIDE) {
        let here = if out.planes[0].len() - k < SIDE { out.planes[0].len() - k } else { SIDE };
        blocks.clear();
        for i in 0..weights.len() {
            if i * size + k < n {
                blocks.push(expand(&v.runs(i * size + k, here)));
            }
        }
        let mut leaves = [[0u64; SIDE]; LEAVES];
        for l in 0..LEAVES {
            for j in (0..SIDE).step_by(4) {
                let mut sums = [[0u64; 4]; 4];
                for i in 0..blocks.len() {
                    add_parts(&mut sums, &blocks[i][l][j..j + 4], &[factors[i][l]; 4]);
                }
                for e in 0..4 {
                    let (low, high) = (sums[0][e] & HOLES | sums[1][e] & HOLES << 1, sums[2][e] & HOLES << 2);
                    leaves[l][j + e] = low | high | sums[3][e] & HOLES << 3;
                }
            }
        }
        out.put(k, &ext::gather(&leaves), here);
        leaves.zeroize();
    }
    blocks.zeroize();
    Ok(out)
}

#[cfg(test)]
mod tests {
    /// What an unset byte holds depends on the build, and their count does not.
    #[test]
    fn a_right_vector_has_no_room_for_an_element() {
        assert!(size_of::<super::Right>() <= 4 * size_of::<usize>());
    }
}
