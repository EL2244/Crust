//! Merkle trees on the columns: forests of 5-ary trees under h for hidden layers, binary trees under rho for the last layer.
use crate::encode::{Buffers, Encoder, Rows};
use crate::keccak::{self, State};
use crate::sha::{self, Digest, Fixed, Midstate};
use rayon::prelude::*;
use std::arch::x86_64::*;
use std::collections::{BTreeMap, BTreeSet};

type Z = __m512i;

/// Trees of the given depths side by side; the leaves are the positions 0, 1, .. in order. A node at height j >= 1 over the leaves
/// from a has the index a / 5^j, which is whole when the depths do not increase.
pub struct Forest5 {
    pub depths: Vec<u32>,
    levels: Vec<Vec<Digest>>,
}
impl Forest5 {
    pub fn leaves(depths: &[u32]) -> u64 {
        depths.iter().map(|d| 5u64.pow(*d)).sum()
    }
    pub fn build(rows: &Rows, depths: &[u32], start: &State, layer: u8, rounds: usize) -> Forest5 {
        assert!(depths.windows(2).all(|w| w[0] >= w[1]) && depths.iter().all(|d| *d >= 1));
        let n = Self::leaves(depths) as usize;
        assert!(n <= 1 << rows.f.l);
        let len = crate::encode::column_len(rows.r, rows.f.l);
        let enc = Encoder::new(rows, &keccak::pad(&vec![0; len], &keccak::tag_leaf(layer))[len..], 12);
        let mut leaves = vec![[0u8; 32]; n.next_multiple_of(enc.chunk_len())];
        enc.each(&mut leaves, enc.chunk_len(), |b, c, o| unsafe {
            enc.encode_with(c, b, |first, cols| {
                for (j, col) in (first..).zip(cols.chunks(enc.words)) {
                    let mut s = start.map(|x| _mm512_set1_epi64(x as i64));
                    for block in col.chunks(21) {
                        for i in 0..21 {
                            s[i] = _mm512_xor_si512(s[i], block[i]);
                        }
                        keccak::permute8(&mut s, rounds);
                    }
                    for (q, d) in digests8(&s).into_iter().enumerate() {
                        o[(q << enc.c) + j] = d;
                    }
                }
            });
        });
        leaves.truncate(n);
        let mut levels = vec![leaves];
        for h in 1..=depths[0] {
            let count = depths.iter().filter(|d| **d >= h).map(|d| 5usize.pow(d - h)).sum::<usize>();
            let (below, mut o) = (levels.last().unwrap(), vec![[0u8; 32]; count]);
            let tag = u64::from_le_bytes(keccak::pad(&[0; 160], &keccak::tag_node(layer, h as u8, 0))[160..].try_into().unwrap());
            o.par_chunks_mut(8).enumerate().with_min_len(64).for_each(|(c, o)| unsafe {
                let (lanes, mask) = (_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), ((1u32 << o.len()) - 1) as u8);
                let (p, at) = (below.as_ptr().add(40 * c) as *const i64, _mm512_mullo_epi64(lanes, _mm512_set1_epi64(20)));
                let mut s = start.map(|x| _mm512_set1_epi64(x as i64));
                for i in 0..20 {
                    s[i] = _mm512_xor_si512(s[i], _mm512_mask_i64gather_epi64::<8>(_mm512_setzero_si512(), mask, at, p.add(i)));
                }
                s[20] = _mm512_xor_si512(s[20], _mm512_add_epi64(lanes, _mm512_set1_epi64((tag + 8 * c as u64) as i64)));
                keccak::permute8(&mut s, rounds);
                o.copy_from_slice(&digests8(&s)[..o.len()]);
            });
            levels.push(o);
        }
        Forest5 { depths: depths.to_vec(), levels }
    }
    pub fn cap(&self) -> Vec<Digest> {
        roots5(&self.depths).iter().map(|(h, i)| self.levels[*h as usize][*i as usize]).collect()
    }
    /// the five children of the node (height, index)
    pub fn children(&self, height: u32, index: u64) -> [Digest; 5] {
        self.levels[height as usize - 1][5 * index as usize..][..5].try_into().unwrap()
    }
}
unsafe fn digests8(s: &[Z; 25]) -> [Digest; 8] {
    let t: [[u64; 8]; 4] = std::mem::transmute([s[0], s[1], s[2], s[3]]);
    std::mem::transmute::<[[u64; 4]; 8], _>(std::array::from_fn(|q| t.map(|x| x[q])))
}
/// the roots (height, index), in the order of the cap
pub fn roots5(depths: &[u32]) -> Vec<(u32, u64)> {
    let mut a = 0;
    depths
        .iter()
        .map(|d| {
            let i = a / 5u64.pow(*d);
            a += 5u64.pow(*d);
            (*d, i)
        })
        .collect()
}
/// the distinct nodes (height, index) on the paths of these positions, by height and then index
pub fn nodes5(depths: &[u32], positions: &[u64]) -> Vec<(u32, u64)> {
    let mut o = Vec::with_capacity(positions.len() * depths[0] as usize);
    for p in positions {
        let (mut end, mut x) = (0, *p);
        let d = depths
            .iter()
            .find(|d| {
                end += 5u64.pow(**d);
                *p < end
            })
            .unwrap();
        for h in 1..=*d {
            x /= 5;
            o.push((h, x));
        }
    }
    o.sort_unstable();
    o.dedup();
    o
}

/// 'trees' binary trees of one height. Leaf: rho(B(1, layer) || column bytes). Node: rho(B(2, layer, height) || left || right).
/// B pads its bytes with zeros to 64. The levels below 'low' are not kept, and are made again for an opening.
pub struct Forest2 {
    pub trees: usize,
    pub height: u32,
    layer: u8,
    enc: Encoder,
    low: usize,
    levels: Vec<Vec<Digest>>,
}
fn leaf_state(layer: u8) -> Midstate {
    Midstate::tagged(&[1, layer])
}
fn node_state(layer: u8, height: u32) -> Midstate {
    Midstate::tagged(&[2, layer, height as u8])
}
/// the two halves of a vector of sixteen digests: eight lanes each of two points
type Pair = [Z; 8];

/// SHA-256 of the columns of two points of an encoded chunk, which end in their padding
#[inline(always)]
pub(crate) unsafe fn hash_columns(start: &Midstate, x: &[Z], y: &[Z]) -> Pair {
    let lo = _mm512_setr_epi32(0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30);
    let hi = _mm512_add_epi32(lo, _mm512_set1_epi32(1));
    let mut h = start.lanes();
    for (x, y) in x.chunks_exact(8).zip(y.chunks_exact(8)) {
        sha::compress16(
            &mut h,
            std::array::from_fn(|i| sha::swap16(_mm512_permutex2var_epi32(x[i / 2], if i % 2 == 0 { lo } else { hi }, y[i / 2]))),
        );
    }
    h
}
#[inline(always)]
unsafe fn hash_nodes(start: &Midstate, end: &Fixed, l: &Pair, r: &Pair) -> Pair {
    let mut h = start.lanes();
    sha::compress16(&mut h, std::array::from_fn(|i| if i < 8 { l[i] } else { r[i - 8] }));
    end.compress16(&mut h);
    h
}
impl Forest2 {
    pub fn build(rows: &Rows, trees: usize, height: u32, layer: u8) -> Forest2 {
        assert!(height >= 5 && trees << height <= 1 << rows.f.l);
        let len = crate::encode::column_len(rows.r, rows.f.l);
        let enc = Encoder::new(rows, &sha::padding(64 + len as u64), height as usize - 3);
        let low = enc.c - 1;
        let mut t = Forest2 { trees, height, layer, enc, low, levels: vec![] };
        let mut level = vec![[0u8; 32]; trees << (height as usize - low)];
        t.enc.each(&mut level, 16, |b, c, o| {
            t.chunk(c, b, &mut |h, j, v| {
                if h == low {
                    put(o, 2, j, v)
                }
            })
        });
        let end = Fixed::new(&sha::padding(128));
        for h in low as u32 + 1..=height {
            let (start, mut o) = (node_state(layer, h), vec![[0u8; 32]; level.len() / 2]);
            o.par_chunks_mut(16).zip(level.par_chunks(32)).with_min_len(64).for_each(|(o, d)| unsafe {
                let (at, mask, p) = (
                    _mm512_setr_epi32(0, 16, 32, 48, 64, 80, 96, 112, 128, 144, 160, 176, 192, 208, 224, 240),
                    ((1u32 << o.len()) - 1) as u16,
                    d.as_ptr() as *const i32,
                );
                let w = |i: usize| sha::swap16(_mm512_mask_i32gather_epi32::<4>(_mm512_setzero_si512(), mask, at, p.add(i)));
                o.copy_from_slice(
                    &sha::digests16(&hash_nodes(&start, &end, &std::array::from_fn(w), &std::array::from_fn(|i| w(8 + i))))[..o.len()],
                );
            });
            t.levels.push(std::mem::replace(&mut level, o));
        }
        t.levels.push(level);
        t
    }
    /// Hashes chunk c up to height 'low'. see(h, [j, j'], v) gets the nodes j and j' at height h in each of the eight lanes.
    fn chunk(&self, c: usize, b: &mut Buffers, see: &mut impl FnMut(usize, [usize; 2], &Pair)) {
        unsafe {
            let (w, leaf, end) = (self.enc.words, leaf_state(self.layer), Fixed::new(&sha::padding(128)));
            let start = node_state(self.layer, 1);
            // level[i] holds the nodes 2 i and 2 i + 1
            let mut level: Vec<Pair> = Vec::with_capacity(1 << (self.enc.c - 2));
            self.enc.encode_with(c, b, |j, cols| {
                let col = |i: usize| &cols[i * w..][..w];
                let (l, r) = (hash_columns(&leaf, col(0), col(2)), hash_columns(&leaf, col(1), col(3)));
                see(0, [j, j + 2], &l);
                see(0, [j + 1, j + 3], &r);
                level.push(hash_nodes(&start, &end, &l, &r));
            });
            for h in 1..=self.low {
                for (i, v) in level.iter().enumerate() {
                    see(h, [2 * i, 2 * i + 1], v);
                }
                if h == self.low {
                    break;
                }
                let start = node_state(self.layer, h as u32 + 1);
                for i in 0..level.len() / 2 {
                    let (x, y) = (level[2 * i], level[2 * i + 1]);
                    let (l, r) = (
                        std::array::from_fn(|k| _mm512_shuffle_i64x2::<0x44>(x[k], y[k])),
                        std::array::from_fn(|k| _mm512_shuffle_i64x2::<0xee>(x[k], y[k])),
                    );
                    level[i] = hash_nodes(&start, &end, &l, &r);
                }
                level.truncate(level.len() / 2);
            }
        }
    }
    pub fn roots(&self) -> Vec<Digest> {
        self.levels.last().unwrap().clone()
    }
    /// the digests that the paths do not determine, roots of untouched trees included, in the order that 'roots_from' reads them
    pub fn open(&self, _rows: &Rows, positions: &[u64]) -> Vec<Digest> {
        let (c, n) = (self.enc.c, self.enc.chunk_len() as u64);
        let chunks: BTreeSet<u64> = positions.iter().map(|p| p / n).collect();
        let lower: BTreeMap<u64, Vec<Vec<Digest>>> = chunks
            .into_par_iter()
            .map(|k| {
                let mut l: Vec<Vec<Digest>> = (0..=self.low).map(|h| vec![[0; 32]; 8 << (c - h)]).collect();
                self.chunk(k as usize, &mut self.enc.buffers(), &mut |h, j, v| put(&mut l[h], 1 << (c - h), j, v));
                (k, l)
            })
            .collect();
        missing(self.trees, self.height, positions)
            .into_iter()
            .map(|(h, i)| {
                let h = h as usize;
                if h >= self.low {
                    self.levels[h - self.low][i as usize]
                } else {
                    lower[&(i / (n >> h))][h][(i % (n >> h)) as usize]
                }
            })
            .collect()
    }
}
/// stores node j[half] of lane q at q * stride + j[half]
fn put(o: &mut [Digest], stride: usize, j: [usize; 2], v: &Pair) {
    for (l, d) in unsafe { sha::digests16(v) }.into_iter().enumerate() {
        o[l % 8 * stride + j[l / 8]] = d;
    }
}
/// the nodes (height, index) whose digests are sent, by height and then index
fn missing(trees: usize, height: u32, positions: &[u64]) -> Vec<(u32, u64)> {
    let (mut on, mut o) = (positions.to_vec(), vec![]);
    on.sort_unstable();
    for h in 0..height {
        let mut i = 0;
        while i < on.len() {
            if i + 1 < on.len() && on[i + 1] == on[i] ^ 1 {
                i += 2;
            } else {
                o.push((h, on[i] ^ 1));
                i += 1;
            }
        }
        for x in on.iter_mut() {
            *x /= 2;
        }
        on.dedup();
    }
    o.extend((0..trees as u64).filter(|t| !on.contains(t)).map(|t| (height, t)));
    o
}
pub fn siblings2(trees: usize, height: u32, positions: &[u64]) -> usize {
    missing(trees, height, positions).len()
}
/// the roots, from distinct positions, their columns' bytes and the sent digests
pub fn roots_from(trees: usize, height: u32, layer: u8, positions: &[u64], columns: &[Vec<u8>], sent: &[Digest]) -> Vec<Digest> {
    let list = missing(trees, height, positions);
    assert!(list.len() == sent.len() && positions.len() == columns.len());
    let mut level: BTreeMap<u64, Digest> = positions.iter().zip(columns).map(|(p, c)| (*p, leaf_state(layer).finish(c))).collect();
    for h in 0..=height {
        level.extend(list.iter().zip(sent).filter(|(n, _)| n.0 == h).map(|(n, d)| (n.1, *d)));
        if h == height {
            break;
        }
        let (start, v) = (node_state(layer, h + 1), level.into_iter().collect::<Vec<_>>());
        level = v.chunks(2).map(|p| (p[0].0 / 2, start.finish(&[p[0].1, p[1].1].concat()))).collect();
    }
    level.into_values().collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{encode::column_bytes, small::Small};
    fn rows(f: &Small, r: usize, k: usize) -> Rows<'_> {
        Rows { f, r, k, coef: (0..(r * k) as u32).map(|i| i.wrapping_mul(2654435761) >> (32 - f.l)).collect() }
    }
    #[test]
    fn five_ary_paths() {
        for (l, r, k, n) in [(23, 64, 70, 24), (24, 56, 33, 12)] {
            let f = Small::new(l);
            let (rows, depths, start) = (rows(&f, r, k), [4, 4, 3, 1], keccak::key_state(&[3; 32], n));
            let t = Forest5::build(&rows, &depths, &start, 2, n);
            let pos = [0, 624, 1300, 1379];
            let nodes = nodes5(&depths, &pos);
            assert_eq!(nodes.len(), 4 + 3 + 3 + 1);
            let node = |h: u32, i: u64| keccak::hash(&start, &t.children(h, i).concat(), &keccak::tag_node(2, h as u8, i), n);
            for p in pos {
                assert_eq!(
                    t.children(1, p / 5)[p as usize % 5],
                    keccak::hash(&start, &column_bytes(&rows.column(p as u32), l), &keccak::tag_leaf(2), n)
                );
            }
            for (h, i) in nodes {
                match roots5(&depths).iter().position(|x| *x == (h, i)) {
                    Some(j) => assert_eq!(t.cap()[j], node(h, i)),
                    None => assert_eq!(t.children(h + 1, i / 5)[i as usize % 5], node(h, i)),
                }
            }
        }
    }
    #[test]
    fn binary_paths() {
        for (l, r, k, trees, height) in [(27, 19, 40, 3, 10), (24, 30, 5, 1, 5), (25, 159, 175, 2, 12)] {
            let f = Small::new(l);
            let rows = rows(&f, r, k);
            let t = Forest2::build(&rows, trees, height, 1);
            let pos = [31, 3, 2, 17, (1 << height) - 2];
            let cols: Vec<_> = pos.iter().map(|p| column_bytes(&rows.column(*p as u32), l)).collect();
            let mut sent = t.open(&rows, &pos);
            assert_eq!(sent.len(), siblings2(trees, height, &pos));
            assert_eq!(roots_from(trees, height, 1, &pos, &cols, &sent), t.roots());
            sent[2][5] ^= 1;
            assert_ne!(roots_from(trees, height, 1, &pos, &cols, &sent), t.roots());
        }
    }
}
