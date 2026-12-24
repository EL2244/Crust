//! The tables T and Kc of the slot circuit (inner 8; flat 4 and 11), as lists of the places where they are 1.
use crate::binary::{E, eq_table};
use crate::{Checked, Refusal, bytes_of};
use sha2::{Digest, Sha256};

/// SHA-256 of the two lists (flat 11).
const LISTS: [u64; 4] = [0x1c27669c87f3d6fb, 0xeac17696167feaf5, 0x35400dc636db4296, 0x6f593a1209a8ab52];

/// The points at which a decision diagram is 1, unless it has more than this many or the file has another shape.
///
/// A file is little-endian u32 numbers: the count m <= 64 of levels; for each level, from the lowest up, the coordinate
/// that it tests and its count of nodes; the top node; then for each node its two children, for the bits 0 and 1.
/// Nodes 0 and 1 are the constants, and the others follow in the order of the file. A path that skips a level takes
/// both values of its coordinate.
pub fn ones(file: &[u8], most: usize) -> Option<Vec<u64>> {
    let numbers: Vec<usize> = file.as_chunks().0.iter().map(|b| u32::from_le_bytes(*b) as usize).collect();
    let (&m, rest) = numbers.split_first().filter(|x| *x.0 <= 64)?;
    let (levels, rest) = rest.split_at_checked(2 * m)?;
    let (&top, children) = rest.split_first().filter(|x| file.len() == 8 * (1 + m + x.1.len() / 2))?;
    let mut first = 2 + children.len() / 2;
    let mut found = vec![(top, 0u64)];
    for &[coordinate, count] in levels.as_chunks().0.iter().rev() {
        let end = first;
        first = first.checked_sub(count).filter(|&f| f >= 2)?;
        let bit = 1u64.checked_shl(coordinate.try_into().ok()?)?;
        let mut next = Vec::new();
        for (node, point) in found {
            let inside = (first..end).contains(&node);
            let [low, high] = [0, 1].map(|b| if inside { children[2 * (node - 2) + b] } else { node });
            next.extend([(low, point), (high, point | bit)].into_iter().filter(|x| x.0 != 0));
        }
        if next.len() > most {
            return None;
        }
        found = next;
    }
    (first == 2 && found.iter().all(|x| x.0 == 1)).then(|| found.iter().map(|x| x.1).collect())
}

/// The pinned tables.
pub struct Tables {
    /// The ones of the whole form's T, as row + 2^20 b + 2^26 j with row = b' + 64 c + 128 idx, rising.
    t: Vec<u64>,
    /// The ones of Kc, as row, rising.
    kc: Vec<u64>,
    /// The ones of T in the whole and in the registered form, as [places] gives them.
    places: [Vec<[usize; 3]>; 2],
}

/// The ones of T as (j, idx, b' + 64 c + 128 b), rising. In the registered form input l < 8 of unit 2 reads word
/// 6,496 + l and not 8,176 + l (flat 4).
fn places(t: &[u64], registered: bool) -> Vec<[usize; 3]> {
    let place = |&x: &u64| {
        let (row, b, j) = (x as usize & 0xf_ffff, (x >> 20) as usize & 63, (x >> 26) as usize);
        let moved = registered && row >> 6 & 1 == 1 && (64..72).contains(&(row >> 7));
        [if moved { j - 8176 + 6496 } else { j }, row >> 7, row % 128 + 128 * b]
    };
    let mut all: Vec<_> = t.iter().map(place).collect();
    all.sort();
    all
}

impl Tables {
    /// Takes the two lists of flat 11, and refuses Unsupported unless they have the printed digest.
    pub fn from_lists(t: Vec<u64>, kc: Vec<u64>) -> Checked<Tables> {
        let counted = |list: &[u64]| bytes_of(&[&[list.len() as u64], list].concat());
        let digest = Sha256::digest([counted(&t), counted(&kc)].concat());
        if digest[..] != *LISTS.map(u64::to_be_bytes).as_flattened() {
            return Err(Refusal::Unsupported);
        }
        Ok(Tables { places: [false, true].map(|registered| places(&t, registered)), t, kc })
    }
    /// Reads the two shipped diagrams. The coordinates of T are the row (20), the word j (13) and the bit b (6).
    pub fn load(terms: &[u8], constants: &[u8]) -> Checked<Tables> {
        let (t, kc) = (ones(terms, 363_715), ones(constants, 33_690));
        let (t, mut kc) = t.zip(kc).ok_or(Refusal::Unsupported)?;
        let listed = |x: u64| (x & 0xf_ffff) | (x >> 33 & 63) << 20 | (x >> 20 & 0x1fff) << 26;
        let mut t: Vec<u64> = t.into_iter().map(listed).collect();
        t.sort();
        kc.sort();
        Self::from_lists(t, kc)
    }
    /// The lists.
    pub fn lists(&self) -> [&[u64]; 2] {
        [&self.t, &self.kc]
    }
    /// T~(zc; pj, ps). Entries with one word and one idx share these two factors.
    pub fn t_at<const D: usize>(&self, zc: &[E<D>], pj: &[E<D>], ps: &[E<D>], registered: bool) -> E<D> {
        let (low, idx, word, bit) = (eq_table(&zc[..7]), eq_table(&zc[7..]), eq_table(pj), eq_table(ps));
        let both: Vec<E<D>> = (0..128 * 64).map(|x| low[x % 128] * bit[x / 128]).collect();
        let group = |g: &[[usize; 3]]| word[g[0][0]] * idx[g[0][1]] * g.iter().map(|x| both[x[2]]).sum();
        self.places[usize::from(registered)].chunk_by(|x, y| x[..2] == y[..2]).map(group).sum()
    }
    /// Kc~(zc).
    pub fn kc_at<const D: usize>(&self, zc: &[E<D>]) -> E<D> {
        let (low, idx) = (eq_table(&zc[..7]), eq_table(&zc[7..]));
        let group = |g: &[u64]| idx[g[0] as usize >> 7] * g.iter().map(|&row| low[row as usize % 128]).sum();
        self.kc.chunk_by(|x, y| x >> 7 == y >> 7).map(group).sum()
    }
}
