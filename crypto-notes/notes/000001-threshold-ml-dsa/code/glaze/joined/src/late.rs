//! What the late form adds to a block (specs/glaze-joined-forms.md): veils on the images before the cut into cells,
//! one rotation for each attempt, and a tree that binds each radius at Commit.
use crate::blocks;
use crate::form::LATE;
use crate::grid;
use crate::keys::{Group, Key};
use crate::relation::Short;
use glaze::draw::Draw;
use glaze::nonce::Nonce;
use glaze::params::Q;
use glaze::ring::{Int, N};
use glaze_proof::Fp;
use glaze_proof::field::quotient;
use zeroize::{Zeroize, Zeroizing};

/// Bytes of the salt of a radius.
pub const SALT: usize = 64;

/// Whether the group signs in the late form.
pub fn serves(g: &Group) -> bool {
    g.row.form.kind == LATE
}

/// The number under which attempt k of block b takes its rotation.
pub fn turn(g: &Group, b: usize, k: usize) -> usize {
    if serves(g) { b * g.row.core.per_block + k } else { b }
}

/// Bytes of the root of the radii, which follows the seed in the opening of a block.
pub fn root_bytes(g: &Group) -> usize {
    if serves(g) { g.follows.numbers.layout.block.digest } else { 0 }
}

/// Bytes of the salt and the path of a radius in the reply to Prove.
pub fn path_bytes(g: &Group) -> usize {
    if serves(g) { SALT + root_bytes(g) * blocks::depth(g.row.core.per_block) } else { 0 }
}

/// Adds or takes away the stream of a pair: values below q, from 3 bytes a try with the top bit cleared. The places
/// of the refused tries show, and the values kept do not depend on them.
fn add_stream(d: &mut Draw, up: bool, out: &mut [Int]) {
    let (mut b, mut at, mut x) = ([0u8; 408], 408, 0);
    while x < out.len() * N {
        if at == b.len() {
            d.fill(&mut b);
            at = 0;
        }
        let v = b[at] as i64 | (b[at + 1] as i64) << 8 | (b[at + 2] as i64 & 127) << 16;
        at += 3;
        if ct::open(v < Q) {
            out[x / N][x % N] += if up { v } else { -v };
            x += 1;
        }
    }
    b.zeroize();
}

/// The party's veil for attempt k of block b. The veils of the set add up to zero.
pub fn veil(key: &Key, sid: &[u8; 64], b: usize, k: usize, rows: usize) -> Zeroizing<Vec<Int>> {
    let mut out = Zeroizing::new(vec![[0i64; N]; rows]);
    let (block, attempt) = ((b as u32).to_le_bytes(), (k as u16).to_le_bytes());
    for i in 0..key.set.len() {
        let other = key.set[i];
        if other != key.id {
            let (low, high) = if key.id < other { (key.id, other) } else { (other, key.id) };
            let (low, high) = ((low as u16).to_le_bytes(), (high as u16).to_le_bytes());
            let parts: [&[u8]; 6] = [&key.pairs[other], sid, &block, &attempt, &low, &high];
            add_stream(&mut Draw::new("glaze-joined/veil", &parts), key.id < other, &mut out);
        }
    }
    out
}

/// The nonce of glaze::nonce::build, with the cells of its veiled image. The draw is made again while a coefficient of
/// the veiled image is q - 1.
pub fn nonce(d: &mut Draw, g: &Group, key: &Key, g0: &[i128], veil: &[Int]) -> Nonce {
    loop {
        let n0 = Zeroizing::new(g.samplers.draw(d));
        let centres = Zeroizing::new(if grid::bits(&g.row) > 0 {
            grid::centres(&key.tested, g0, &n0)
        } else {
            glaze::nonce::centres(&key.tested, g0, &n0)
        });
        let mut y = vec![[0i64; N]; centres.len()];
        for j in 0..y.len() {
            for i in 0..N {
                y[j][i] = g.samplers.rounder.round(d, centres[j][i]);
            }
        }
        let (mut w, mut top) = (Zeroizing::new(g.public.image(&y)), false);
        let mut cells = vec![[0u16; N]; w.len()];
        for r in 0..w.len() {
            mldsa::ring::add_assign(&mut w[r], &Zeroizing::new(glaze::fips::reduce(&veil[r])));
            for i in 0..N {
                top |= w[r][i] as i64 == Q - 1;
                cells[r][i] = quotient(w[r][i] as u64, g.follows.score.cell as u64) as u16;
            }
        }
        let nonce = Nonce { y, cells };
        if !ct::open(top) {
            return nonce;
        }
    }
}

/// The leaf of the masked radius of attempt k.
fn leaf(size: usize, context: &[u8], k: usize, salt: &[u8], masked: Fp) -> Short {
    let (value, mut out) = (Zeroizing::new(masked.to_u64().to_le_bytes()), [0u8; 64]);
    let parts: [&[u8]; 4] = [context, &(k as u16).to_le_bytes(), salt, &value[..]];
    Draw::new("glaze-joined/radius-leaf", &parts).fill(&mut out[..size]);
    out
}

/// The context of the tree of radii, which is longer than that of the tree of leaves.
fn apart(context: &[u8]) -> Vec<u8> {
    let mut out = context.to_vec();
    out.push(1);
    out
}

/// The salts and leaves of a block's radii. It is empty off the late form, and is wiped when dropped.
#[derive(Default)]
pub struct Radii {
    salts: Zeroizing<Vec<[u8; SALT]>>,
    leaves: Zeroizing<Vec<Short>>,
}

impl Radii {
    /// Room for the radii of one block.
    pub fn new(count: usize) -> Radii {
        Radii {
            salts: Zeroizing::new(Vec::with_capacity(count)),
            leaves: Zeroizing::new(Vec::with_capacity(count)),
        }
    }

    /// Takes the next radius, less the mask that the block holds for it, under a salt from the stream.
    pub fn push(&mut self, g: &Group, context: &[u8], d: &mut Draw, masked: Fp) {
        let k = self.salts.len();
        self.salts.push([0; SALT]);
        d.fill(&mut self.salts[k]);
        self.leaves.push(leaf(root_bytes(g), context, k, &self.salts[k], masked));
    }

    /// The root.
    pub fn root(&self, g: &Group, context: &[u8]) -> Zeroizing<Vec<u8>> {
        let size = root_bytes(g);
        Zeroizing::new(blocks::root_and_path(size, &apart(context), &self.leaves, 0).0[..size].to_vec())
    }

    /// The salt and the path of attempt k.
    pub fn open(&self, g: &Group, context: &[u8], k: usize) -> Zeroizing<Vec<u8>> {
        let (size, mut out) = (root_bytes(g), Zeroizing::new(Vec::with_capacity(path_bytes(g))));
        out.extend_from_slice(&self.salts[k]);
        let path = blocks::root_and_path(size, &apart(context), &self.leaves, k).1;
        out.extend_from_slice(&blocks::held!(blocks::packed(size, &path)));
        out
    }
}

/// Whether this salt and path lead from the masked radius of attempt k to the root. All values are public.
pub fn bound(g: &Group, context: &[u8], k: usize, masked: Fp, opened: &[u8], root: &[u8]) -> bool {
    let size = root_bytes(g);
    if opened.len() != path_bytes(g) || root.len() != size {
        return false;
    }
    let (leaf, path) =
        (leaf(size, context, k, &opened[..SALT], masked), blocks::shorts(size, &opened[SALT..]));
    blocks::climb(size, &apart(context), &leaf, k, &path)[..size] == *root
}
