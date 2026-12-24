//! The public form of an account, and its digests.
use super::*;

/// The public form of an account.
pub(super) struct Shape {
    /// The inputs modulo p and in each ring.
    pub(super) inputs: [usize; 1 + COUNT],
    pub(super) blocks: [Vec<usize>; COUNT],
    pub(super) levels: usize,
    /// The numbers of the rings that have rows.
    pub(super) rings: Vec<usize>,
}

/// Bytes of a tail up to the end of st.
pub(super) const HEAD: usize = 131;
/// The rings of the inputs.
pub(super) const INPUTS: [Ring; 1 + COUNT] =
    [Ring::Short, RINGS[0], RINGS[1], RINGS[2], RINGS[3], RINGS[4], RINGS[5]];

/// The inputs in each ring, the rings that have rows, and the count of all rows and products.
pub(super) fn counted(sizes: &[[usize; 3]; COUNT], shorts: usize) -> ([usize; 1 + COUNT], Vec<usize>, usize) {
    let (mut inputs, mut rings, mut all) = ([shorts; 1 + COUNT], Vec::new(), 0);
    for i in 0..COUNT {
        let (rows, products) = (sizes[i][0], sizes[i][1]);
        inputs[1 + i] = sizes[i][2];
        if rows > 0 {
            rings.push(i);
        }
        all += rows + products;
    }
    (inputs, rings, all)
}

pub(super) fn deepest(blocks: &[Vec<usize>; COUNT]) -> usize {
    let mut levels = 0;
    for i in 0..COUNT {
        levels = levels.max(blocks[i].len());
    }
    levels
}

/// The count in part l after the inputs, for a ring with these blocks.
pub(super) fn count_in(blocks: &[usize], l: usize, levels: usize) -> usize {
    if l < blocks.len() {
        2 * blocks[l] - 2
    } else if l == levels {
        !blocks.is_empty() as usize
    } else {
        0
    }
}

impl Shape {
    pub(super) fn of(book: &Book) -> Result<Shape, Abort> {
        let (sizes, blocks) = (book.sizes(), book.blocks());
        let ((inputs, rings, all), levels) = (counted(&sizes, book.shorts), deepest(&blocks));
        if rings.is_empty() || all > MOST {
            return Err(Abort::Order);
        }
        Ok(Shape { inputs, blocks, levels, rings })
    }

    /// The place of the masks of a level among those of its ring. After the last level stands x_0.
    pub(super) fn at(&self, ring: usize, level: usize) -> usize {
        let mut out = self.inputs[1 + ring];
        for l in 0..level {
            out += 2 * self.blocks[ring][l] - 2;
        }
        out
    }

    pub(super) fn asks(&self) -> Vec<(Ring, usize)> {
        let mut asks = vec![(Ring::Short, self.inputs[0])];
        for i in 0..COUNT {
            let len = self.blocks[i].len();
            asks.push((RINGS[i], self.at(i, len) + (len > 0) as usize));
        }
        asks
    }

    /// All masks, in the rings of INPUTS.
    pub(super) fn masks(&self, keys: &Keys, j: usize, statement: &Digest) -> Vec<Data> {
        probe::masks(keys, j, statement, &self.asks())
    }

    pub(super) fn part(&self, l: usize) -> [usize; 1 + COUNT] {
        let mut out = [0; 1 + COUNT];
        for i in 0..COUNT {
            out[1 + i] = count_in(&self.blocks[i], l, self.levels);
        }
        out
    }

    /// The counts of the parts of a message: the inputs, each level, and the values x. Each lists the rings of INPUTS.
    pub(super) fn parts(&self) -> Vec<[usize; 1 + COUNT]> {
        let mut out = vec![self.inputs];
        for l in 0..self.levels + 1 {
            out.push(self.part(l));
        }
        out
    }

    /// Whether a ring has this level.
    pub(super) fn has(&self, ring: usize, level: usize) -> bool {
        level < self.blocks[ring].len()
    }

    /// The masks of a level in one ring.
    pub(super) fn kept(&self, masks: &[Data], ring: usize, level: usize) -> Data {
        cut(&masks[1 + ring], self.at(ring, level), 2 * self.blocks[ring][level] - 2)
    }

    /// The x_0 of a ring among the masks, or nothing.
    pub(super) fn last(&self, masks: &[Data], ring: usize) -> Data {
        if self.blocks[ring].is_empty() {
            return Data::None;
        }
        cut(&masks[1 + ring], self.at(ring, self.blocks[ring].len()), 1)
    }

    /// The rings that have rows.
    pub(super) fn rings(&self) -> Vec<Ring> {
        let mut out = Vec::new();
        for i in 0..self.rings.len() {
            out.push(RINGS[self.rings[i]]);
        }
        out
    }

    /// The prover, the levels, and one bit for each ring with rows.
    pub(super) fn head(&self, j: usize) -> [u8; 3] {
        let mut rings = 0;
        for i in 0..self.rings.len() {
            rings |= 1 << self.rings[i];
        }
        [j as u8, self.levels as u8, rings]
    }

    /// Bytes of a tail with no signature.
    pub(super) fn tail(&self) -> usize {
        let mut out = HEAD + 64 * (self.levels + 2);
        for i in 0..self.rings.len() {
            let ring = self.rings[i];
            out += RINGS[ring].bytes(1) * (1 + !self.blocks[ring].is_empty() as usize);
        }
        out
    }
}

pub(super) fn bytes(part: &[usize; 1 + COUNT]) -> usize {
    let mut out = 0;
    for i in 0..1 + COUNT {
        out += INPUTS[i].bytes(part[i]);
    }
    out
}

pub(super) fn take(part: &[usize; 1 + COUNT], b: &[u8]) -> Result<Vec<Data>, Abort> {
    let (mut out, mut at) = (Vec::with_capacity(1 + COUNT), 0);
    for i in 0..1 + COUNT {
        let len = INPUTS[i].bytes(part[i]);
        out.push(Data::decode(INPUTS[i], part[i], &b[at..at + len])?);
        at += len;
    }
    Ok(out)
}

/// Bytes of all parts, and first more.
pub(super) fn all_bytes(parts: &[[usize; 1 + COUNT]], first: usize) -> usize {
    let mut out = first;
    for l in 0..parts.len() {
        out += bytes(&parts[l]);
    }
    out
}

/// The x_0 of each ring among the masks, or nothing.
pub(super) fn lasts(shape: &Shape, masks: &[Data]) -> [Data; COUNT] {
    let (k, f, p) = (shape.last(masks, 0), shape.last(masks, 1), shape.last(masks, 2));
    [k, f, p, shape.last(masks, 3), shape.last(masks, 4), shape.last(masks, 5)]
}

/// Zero in each ring.
pub(super) fn noughts() -> [Data; COUNT] {
    let (k, f, p) = (zeros(RINGS[0], 1, 1), zeros(RINGS[1], 1, 1), zeros(RINGS[2], 1, 1));
    [k, f, p, zeros(RINGS[3], 1, 1), zeros(RINGS[4], 1, 1), zeros(RINGS[5], 1, 1)]
}

/// The coins of a digest of the chain of an account.
pub(super) fn coins(h: &Digest) -> Stream {
    hash::oracle("seed-engine/firm-account-coins", &[h])
}

pub(super) fn put_all(all: &[(Ring, Data)]) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..all.len() {
        put(&mut out, all[i].0, &all[i].1);
    }
    out
}

/// st.
pub(super) fn statement(kid: &Digest, case: &[u8], shadow: &Sheet) -> Digest {
    let (b, len) = (put_all(&shadow.book.constants()), (case.len() as u32).to_le_bytes());
    hash::digest("seed-engine/firm-statement", &[kid, &[shadow.j as u8], &shadow.form(), &len, case, &b])
}

pub(super) fn step(before: &Digest, part: &[u8]) -> Digest {
    hash::digest("seed-engine/firm-account", &[before, part])
}

pub(super) fn summary(kid: &Digest, case: &[u8], tail: &[u8]) -> Digest {
    hash::digest("seed-engine/firm-summary", &[kid, &(case.len() as u32).to_le_bytes(), case, tail])
}
