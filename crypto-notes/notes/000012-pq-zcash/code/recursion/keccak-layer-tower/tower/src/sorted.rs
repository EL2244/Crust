//! The sorted tree of the page on shorter Merkle paths (Section B there), for the last layer.
//! A leaf is SHA-512 of a block with the salt, the column, zeros to a multiple of 8 bytes, and the position. An inner call is one
//! SHA-256 compression. Its chaining value comes from the salt and the level, and its block is the two children, with the nonce
//! and the counter in the bits below them.
use crate::bits::{BitReader, BitWriter};
use crate::encode::{column_len, Encoder, Rows};
use crate::sha::{self, Digest, Midstate};
use crate::sha512;
use rayon::prelude::*;
use std::arch::x86_64::*;
use std::collections::BTreeMap;

type Z = __m512i;
/// a digest in the top bits of 256, the highest word first
type U = [u64; 4];

#[derive(Clone, Copy, Debug)]
pub struct Level {
    pub bits: u32,
    pub calls: u32,
    pub zeros: u32,
}
/// n0 roots; levels from the cap down to the leaves; the lowest f levels are sorted in 2^f blocks
#[derive(Clone, Debug)]
pub struct Shape {
    pub n0: usize,
    pub f: usize,
    pub levels: Vec<Level>,
}
impl Shape {
    /// levels as BITS/CALLS/ZEROS,..
    pub fn parse(n0: usize, f: usize, levels: &str) -> Shape {
        let levels: Vec<Level> = levels
            .split(',')
            .map(|l| {
                let x: Vec<u32> = l.split('/').map(|x| x.parse().unwrap()).collect();
                Level { bits: x[0], calls: x[1], zeros: x[2] }
            })
            .collect();
        let s = Shape { n0, f, levels };
        let h = s.height();
        assert!(h < 64 && f < h && (n0 << h) >> (2 * f) >= 1 && (f == 0 || (n0 << h) % (1 << (2 * f)) == 0));
        assert!(
            s.levels[h].calls == 1
                && s.levels[h].zeros == 0
                && s.levels.iter().all(|l| l.calls >= 1 && l.bits >= 128 && l.bits + l.zeros <= 256 && l.zeros <= 24)
        );
        for j in 0..h {
            let (l, room) = (s.levels[j], (256 - s.levels[j + 1].bits).min(32));
            assert!((l.zeros == 0 || l.zeros + 7 <= room) && (l.calls - 1) as u64 >> room == 0, "an inner input does not fit one block");
        }
        s
    }
    pub fn height(&self) -> usize {
        self.levels.len() - 1
    }
    pub fn leaves(&self) -> usize {
        self.n0 << self.height()
    }
    /// N_j, the number of digests that are sorted together
    fn run(&self, j: usize) -> usize {
        (self.n0 << j) >> if j > self.height() - self.f { self.f } else { 0 }
    }
    /// the top bits of a gap, which are sent in unary
    fn top(&self, j: usize) -> u32 {
        self.run(j).ilog2() + 1
    }
}
fn cut(mut x: U, bits: u32) -> U {
    for (i, w) in x.iter_mut().enumerate() {
        let n = bits.saturating_sub(64 * i as u32);
        if n < 64 {
            *w &= !(u64::MAX >> n);
        }
    }
    x
}
fn shift(x: U, b: u32) -> U {
    if b == 0 {
        x
    } else {
        std::array::from_fn(|i| x[i] << b | x.get(i + 1).map_or(0, |y| y >> (64 - b)))
    }
}
fn sub(a: &U, b: &U) -> Option<U> {
    let (mut o, mut c) = ([0; 4], false);
    for i in (0..4).rev() {
        (o[i], c) = a[i].borrowing_sub(b[i], c);
    }
    (!c).then_some(o)
}
fn add(a: &U, b: &U) -> Option<U> {
    let (mut o, mut c) = ([0; 4], false);
    for i in (0..4).rev() {
        (o[i], c) = a[i].carrying_add(b[i], c);
    }
    (!c).then_some(o)
}
fn put(w: &mut BitWriter, x: &U, from: u32, to: u32) {
    for i in from..to {
        w.put((x[i as usize / 64] >> (63 - i % 64) & 1) as u128, 1);
    }
}
fn get(r: &mut BitReader, x: &mut U, from: u32, to: u32) -> Option<()> {
    for i in from..to {
        x[i as usize / 64] |= (r.get(1)? as u64) << (63 - i % 64);
    }
    Some(())
}
fn bytes(cap: &[U]) -> Vec<u8> {
    cap.iter().flatten().flat_map(|w| w.to_be_bytes()).collect()
}

/// the hash calls of one tree
struct Oracle {
    shape: Shape,
    leaf: [u64; 8],
    node: Vec<Midstate>,
}
impl Oracle {
    fn new(shape: &Shape, salt: &Digest) -> Oracle {
        let mut b = [0; 128];
        b[..2].copy_from_slice(&[3, shape.height() as u8]);
        b[2..34].copy_from_slice(salt);
        Oracle {
            shape: shape.clone(),
            leaf: sha512::absorb(None, &b),
            node: (0..shape.height()).map(|j| Midstate::tagged(&[&[4, j as u8][..], salt].concat())).collect(),
        }
    }
    /// what follows a column of this length: zeros, the position and the padding
    fn suffix(len: usize, x: u64) -> Vec<u8> {
        let n = len.next_multiple_of(8);
        [&vec![0; n - len][..], &x.to_le_bytes(), &sha512::padding(128 + n + 8)].concat()
    }
    fn leaf(&self, x: u64, column: &[u8]) -> U {
        let h = sha512::absorb(Some(self.leaf), &[column, &Self::suffix(column.len(), x)].concat());
        cut(h[..4].try_into().unwrap(), self.shape.levels[self.shape.height()].bits)
    }
    /// the digest, if the sum starts with the level's zeros
    fn finish(&self, j: usize, sum: [u32; 8]) -> Option<U> {
        let (l, x) = (self.shape.levels[j], std::array::from_fn(|i| (sum[2 * i] as u64) << 32 | sum[2 * i + 1] as u64));
        (cut(x, l.zeros) == [0; 4]).then(|| cut(shift(x, l.zeros), l.bits))
    }
    /// Ev at level j, with the calls spread over the lanes
    fn node(&self, j: usize, pair: &[U], nonce: u32) -> Option<U> {
        unsafe {
            let mut w: [Z; 16] = std::array::from_fn(|i| _mm512_set1_epi32((pair[i / 8][i % 8 / 2] >> (32 - i % 2 * 32)) as i32));
            w[7] = _mm512_or_si512(w[7], _mm512_set1_epi32(nonce as i32));
            w[15] = _mm512_or_si512(w[15], sha::lane_numbers());
            let calls = self.shape.levels[j].calls;
            let sum = sha::sum16(&self.node[j], w, calls.div_ceil(16), 16, (u16::MAX as u32 >> (15 - (calls - 1) % 16)) as u16);
            self.finish(j, sum.map(|x| std::mem::transmute::<Z, [u32; 16]>(x).into_iter().fold(0, |s, y| s ^ y)))
        }
    }
    /// Ev at level j for up to sixteen pairs, one in each lane
    fn nodes(&self, j: usize, pairs: &[U], nonce: u32) -> [Option<U>; 16] {
        unsafe {
            let at = _mm512_slli_epi32::<4>(sha::lane_numbers());
            let mask = ((1u32 << (pairs.len() / 2)) - 1) as u16;
            let mut w: [Z; 16] = std::array::from_fn(|i| {
                _mm512_mask_i32gather_epi32::<4>(_mm512_setzero_si512(), mask, at, (pairs.as_ptr() as *const i32).add(i ^ 1))
            });
            w[7] = _mm512_or_si512(w[7], _mm512_set1_epi32(nonce as i32));
            let sum: [[u32; 16]; 8] = std::mem::transmute(sha::sum16(&self.node[j], w, self.shape.levels[j].calls, 1, u16::MAX));
            std::array::from_fn(|l| self.finish(j, sum.map(|x| x[l])))
        }
    }
    /// The parents, at level j, of sorted digests, and their least nonces. A search fails with probability below e^-128.
    fn parents(&self, j: usize, below: &[U]) -> (Vec<U>, Vec<u32>) {
        let (l, n) = (self.shape.levels[j], below.len() / 2);
        let mut o = vec![[0; 4]; n];
        if l.zeros == 0 && (l.calls < 64 || n >= 4096) {
            o.par_chunks_mut(16).zip(below.par_chunks(32)).with_min_len(16).for_each(|(o, p)| {
                for (o, x) in o.iter_mut().zip(self.nodes(j, p, 0)) {
                    *o = x.unwrap();
                }
            });
            return (o, vec![]);
        }
        let (mut nonces, mut left, mut from) = (vec![0; n], (0..n).collect::<Vec<_>>(), 0);
        while !left.is_empty() {
            // when few nodes are left, several nonces of each are tried at once
            let step = (2 * rayon::current_num_threads()).div_ceil(left.len()).min(1 << l.zeros) as u32;
            let got: Vec<Option<U>> = (0..left.len() * step as usize)
                .into_par_iter()
                .map(|t| self.node(j, &below[2 * left[t / step as usize]..][..2], from + t as u32 % step))
                .collect();
            left = left
                .iter()
                .zip(got.chunks(step as usize))
                .filter_map(|(i, g)| match g.iter().position(|x| x.is_some()) {
                    Some(t) => {
                        (o[*i], nonces[*i]) = (g[t].unwrap(), from + t as u32);
                        None
                    }
                    None => Some(*i),
                })
                .collect();
            from += step;
            assert!(from <= (128 << l.zeros) + step);
        }
        (o, nonces)
    }
}

/// sorts uniform digests: two counting passes and an insertion pass
fn sort(mut a: Vec<U>) -> Vec<U> {
    let n = a.len();
    if n < 1 << 14 {
        a.sort_unstable();
        return a;
    }
    let (b1, part) = ((n.ilog2() / 2).min(11), n.div_ceil(4 * rayon::current_num_threads()));
    let key = |x: &U| (x[0] >> (64 - b1)) as usize;
    let mut at: Vec<Vec<usize>> = a
        .par_chunks(part)
        .map(|c| {
            let mut h = vec![0; 1 << b1];
            for x in c {
                h[key(x)] += 1;
            }
            h
        })
        .collect();
    let (mut starts, mut s) = (vec![], 0);
    for b in 0..1 << b1 {
        starts.push(s);
        for h in at.iter_mut() {
            s += std::mem::replace(&mut h[b], s);
        }
    }
    starts.push(n);
    let mut t = vec![[0; 4]; n];
    let (tp, ap) = (t.as_mut_ptr() as usize, a.as_mut_ptr() as usize);
    a.par_chunks(part).zip(at).for_each(|(c, mut h)| {
        for x in c {
            let k = &mut h[key(x)];
            unsafe { *(tp as *mut U).add(*k) = *x };
            *k += 1;
        }
    });
    let b2 = n.ilog2() - b1;
    starts.par_windows(2).for_each_init(
        || vec![0u32; 1 << b2],
        |c, w| {
            let (x, o) = (&t[w[0]..w[1]], unsafe { std::slice::from_raw_parts_mut((ap as *mut U).add(w[0]), w[1] - w[0]) });
            let key = |x: &U| (x[0] << b1 >> (64 - b2)) as usize;
            c.fill(0);
            for y in x {
                c[key(y)] += 1;
            }
            let mut s = 0;
            for k in c.iter_mut() {
                s += std::mem::replace(k, s);
            }
            for y in x {
                let k = &mut c[key(y)];
                o[*k as usize] = *y;
                *k += 1;
            }
            for i in 1..o.len() {
                let mut j = i;
                while j > 0 && o[j] < o[j - 1] {
                    o.swap(j, j - 1);
                    j -= 1;
                }
            }
        },
    );
    a
}

/// a sorted run of digests, with the nonces of their parents
type Run = (Vec<U>, Vec<u32>);
pub struct Sorted {
    oracle: Oracle,
    enc: Encoder,
    len: usize,
    upper: Vec<Run>,
}
impl Sorted {
    pub fn build(rows: &Rows, shape: &Shape, salt: &Digest) -> Sorted {
        let (h, len, per) = (shape.height(), column_len(rows.r, rows.f.l), shape.leaves() >> shape.f);
        assert!(shape.leaves() <= 1 << rows.f.l && per % 32 == 0);
        let enc = Encoder::new(rows, &Oracle::suffix(len, 0), per.trailing_zeros() as usize - 3);
        let mut t = Sorted { oracle: Oracle::new(shape, salt), enc, len, upper: vec![] };
        let mut level: Vec<U> = if shape.f == 0 { t.block(0).1 } else { (0..1 << shape.f).flat_map(|b| t.block(b).1).collect() };
        for j in (1..=h - shape.f).rev() {
            let a = sort(level);
            let (up, nonces) = t.oracle.parents(j - 1, &a);
            t.upper.push((a, nonces));
            level = up;
        }
        t.upper.push((sort(level), vec![]));
        t.upper.reverse();
        t
    }
    /// the lowest f levels of block b, from the leaves up, and the unsorted digests above them
    fn block(&self, b: usize) -> (Vec<Run>, Vec<U>) {
        let (shape, e) = (&self.oracle.shape, &self.enc);
        let (h, per, n) = (shape.height(), shape.leaves() >> shape.f, e.chunk_len());
        let (mut level, word, bits) = (vec![[0; 4]; per], self.len.div_ceil(8), shape.levels[h].bits);
        e.each(&mut level, n, |buf, c, o| unsafe {
            let c = c + b * per / n;
            let lanes = _mm512_sll_epi64(_mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7), _mm_cvtsi32_si128(e.c as i32));
            e.encode_with(c, buf, |first, cols| {
                for (j, col) in (first..).zip(cols.chunks(e.words)) {
                    let mut s = self.oracle.leaf.map(|x| _mm512_set1_epi64(x as i64));
                    for (i, block) in col.chunks_exact(16).enumerate() {
                        let mut block: [Z; 16] = block.try_into().unwrap();
                        if i == word / 16 {
                            block[word % 16] = _mm512_add_epi64(lanes, _mm512_set1_epi64((c * n + j) as i64));
                        }
                        sha512::compress8(&mut s, &block);
                    }
                    let d: [[u64; 8]; 4] = std::mem::transmute([s[0], s[1], s[2], s[3]]);
                    for q in 0..8 {
                        o[(q << e.c) + j] = cut(d.map(|x| x[q]), bits);
                    }
                }
            });
        });
        let mut runs = vec![];
        for j in (h - shape.f + 1..=h).rev() {
            let a = sort(level);
            let (up, nonces) = self.oracle.parents(j - 1, &a);
            runs.push((a, nonces));
            level = up;
        }
        (runs, level)
    }
    /// the cap, 32 bytes an entry
    pub fn cap(&self) -> Vec<u8> {
        bytes(&self.upper[0].0)
    }
    /// Writes the paths of distinct positions, given the bytes of their columns. None if a quotient exceeds 255.
    pub fn open(&self, positions: &[u64], columns: &[Vec<u8>], out: &mut BitWriter) -> Option<()> {
        self.write(positions, columns, out, true)
    }
    /// without 'merge' (tests), two computed siblings are always sent as two paths
    fn write(&self, positions: &[u64], columns: &[Vec<u8>], out: &mut BitWriter, merge: bool) -> Option<()> {
        let (o, shape) = (&self.oracle, &self.oracle.shape);
        let (h, per) = (shape.height(), (shape.leaves() >> shape.f) as u64);
        let mut blocks = BTreeMap::new();
        if shape.f > 0 {
            for p in positions {
                blocks.entry(p / per).or_insert_with(|| self.block((p / per) as usize).0);
            }
        }
        let mut cur: Vec<(U, u64)> = positions.iter().zip(columns).map(|(p, c)| (o.leaf(*p, c), p / per)).collect();
        let (mut places, mut w) = (vec![], BitWriter::default());
        for j in (1..=h).rev() {
            cur.sort_unstable();
            cur.dedup();
            let (mut next, mut i, top) = (vec![], 0, shape.top(j));
            while i < cur.len() {
                let (d, b) = cur[i];
                let (run, nonces) = if j > h - shape.f { &blocks[&b][h - j] } else { &self.upper[j] };
                let rank = run.binary_search(&d).ok()?;
                if merge && rank % 2 == 0 && cur.get(i + 1).is_some_and(|x| x.0 == run[rank + 1]) {
                    places.push((j, i));
                    i += 1;
                } else {
                    let gap = sub(&run[rank | 1], &run[rank & !1])?;
                    if gap[0] >> (64 - top) > 255 {
                        return None;
                    }
                    w.put((rank % 2) as u128, 1);
                    w.put_rice(gap[0] >> (64 - top), 0);
                    put(&mut w, &gap, top, shape.levels[j].bits);
                }
                let (zeros, nonce) = (shape.levels[j - 1].zeros, nonces.get(rank / 2).copied().unwrap_or(0));
                if zeros > 0 {
                    w.put_rice(nonce as u64, zeros - 1);
                }
                next.push((rank & !1, run, nonce, b));
                i += 1;
            }
            cur = next.into_par_iter().map(|(r, run, nonce, b)| (o.node(j - 1, &run[r..r + 2], nonce).unwrap(), b)).collect();
        }
        for d in &self.upper[0].0 {
            if cur.iter().all(|x| x.0 != *d) {
                put(&mut w, d, 0, shape.levels[0].bits);
            }
        }
        out.put(places.len() as u128, count_bits(positions.len()));
        for (j, i) in places {
            out.put((j | i << 6) as u128, 11);
        }
        let mut r = BitReader::new(&w.bytes);
        for _ in 0..w.len {
            out.put(r.get(1)?, 1);
        }
        Some(())
    }
}
fn count_bits(q: usize) -> u32 {
    assert!(q <= 32);
    q.next_power_of_two().ilog2().max(3)
}

/// The cap, from the positions, the bytes of their columns and the paths. In sorted order two computed siblings are neighbors,
/// unless they lie in a block and a digest of another block falls between them; they are then sent as two paths to one parent.
/// An opening has one encoding: neighbors that are siblings must be in the header, and the cap's other entries come in order.
pub fn rebuild(shape: &Shape, salt: &Digest, positions: &[u64], columns: &[Vec<u8>], r: &mut BitReader) -> Option<Vec<u8>> {
    let o = Oracle::new(shape, salt);
    let n = r.get(count_bits(positions.len()))?;
    let places = (0..n).map(|_| r.get(11).map(|x| (x as usize % 64, x as usize / 64))).collect::<Option<Vec<_>>>()?;
    let mut places = places.into_iter().peekable();
    let mut cur: Vec<U> = positions.iter().zip(columns).map(|(p, c)| o.leaf(*p, c)).collect();
    for j in (1..=shape.height()).rev() {
        cur.sort_unstable();
        cur.dedup();
        let (mut next, mut i, top) = (vec![], 0, shape.top(j));
        while i < cur.len() {
            let d = cur[i];
            let pair = if places.next_if_eq(&(j, i)).is_some() {
                i += 1;
                [d, *cur.get(i)?]
            } else {
                let (right, hi) = (r.get(1)? == 1, r.get_rice(0, 255)?);
                if hi >> top > 0 {
                    return None;
                }
                let mut gap = [hi << (64 - top), 0, 0, 0];
                get(r, &mut gap, top, shape.levels[j].bits)?;
                let pair = if right { [sub(&d, &gap)?, d] } else { [d, add(&d, &gap)?] };
                if !right && cur.get(i + 1) == Some(&pair[1]) {
                    return None; // the header must list this place
                }
                pair
            };
            let zeros = shape.levels[j - 1].zeros;
            let nonce = if zeros > 0 { r.get_rice(zeros - 1, 255)? } else { 0 };
            next.push(o.node(j - 1, &pair, nonce as u32)?);
            i += 1;
        }
        cur = next;
    }
    cur.sort_unstable();
    cur.dedup();
    if places.next().is_some() || cur.len() > shape.n0 {
        return None;
    }
    let computed = cur.len();
    while cur.len() < shape.n0 {
        let mut d = [0; 4];
        get(r, &mut d, 0, shape.levels[0].bits)?;
        cur.push(d);
    }
    if !cur[computed..].is_sorted() {
        return None;
    }
    cur.sort_unstable();
    Some(bytes(&cur))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{encode::column_bytes, small::Small};
    #[test]
    fn round_trips() {
        let f = Small::new(25);
        let rows = Rows { f: &f, r: 21, k: 30, coef: (0..630u32).map(|i| i.wrapping_mul(2654435761) >> 7).collect() };
        for (n0, blocks, h) in [(5, 3, 12), (4, 0, 15), (7, 1, 6)] {
            let levels: Vec<String> = (0..=h)
                .map(|j| format!("{}/{}/{}", 230 - j, if j == h { 1 } else { [70, 33, 16, 3, 2][j.min(4)] }, [4, 4, 3, 0, 2, 0][j.min(5)]))
                .collect();
            let shape = Shape::parse(n0, blocks, &levels.join(","));
            let (t, mut x, mut bad) = (Sorted::build(&rows, &shape, &[7; 32]), 12345u64, 0);
            for _ in 0..60 {
                let mut pos: Vec<u64> = (0..6)
                    .map(|_| {
                        x = x.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                        (x >> 33) % shape.leaves() as u64
                    })
                    .collect();
                pos.sort();
                pos.dedup();
                let cols: Vec<_> = pos.iter().map(|p| column_bytes(&rows.column(*p as u32), 25)).collect();
                let mut w = BitWriter::default();
                t.open(&pos, &cols, &mut w).unwrap();
                let mut r = BitReader::new(&w.bytes);
                assert_eq!(rebuild(&shape, &[7; 32], &pos, &cols, &mut r), Some(t.cap()));
                assert!(r.at == w.len);
                let i = x as usize % w.len;
                w.bytes[i / 8] ^= 1 << (i % 8);
                bad += (rebuild(&shape, &[7; 32], &pos, &cols, &mut BitReader::new(&w.bytes)) == Some(t.cap())) as usize;
                pos[0] ^= 1;
                w.bytes[i / 8] ^= 1 << (i % 8);
                bad += (rebuild(&shape, &[7; 32], &pos, &cols, &mut BitReader::new(&w.bytes)) == Some(t.cap())) as usize;
            }
            assert_eq!(bad, 0);
        }
    }
    #[test]
    fn one_encoding() {
        let f = Small::new(25);
        let rows = Rows { f: &f, r: 21, k: 30, coef: (0..630u32).map(|i| i.wrapping_mul(2654435761) >> 7).collect() };
        let shape = Shape::parse(7, 0, "224/3/2,223/1/0,222/1/0,221/1/0,220/1/0,219/1/0,218/1/0");
        let t = Sorted::build(&rows, &shape, &[7; 32]);
        let columns = |pos: &[u64]| pos.iter().map(|p| column_bytes(&rows.column(*p as u32), 25)).collect::<Vec<_>>();
        let accepts = |pos: &[u64], w: &BitWriter| rebuild(&shape, &[7; 32], pos, &columns(pos), &mut BitReader::new(&w.bytes)) == Some(t.cap());
        // the last two entries of the cap change places
        let (mut w, mut v) = (BitWriter::default(), BitWriter::default());
        t.open(&[5], &columns(&[5]), &mut w).unwrap();
        for (from, n) in [(0, w.len - 448), (w.len - 224, 224), (w.len - 448, 224)] {
            v.put_bits(&BitReader { bytes: &w.bytes, at: from }.get_bits(n).unwrap(), n);
        }
        assert!(accepts(&[5], &w));
        let swapped = accepts(&[5], &v);
        // paths that meet are sent apart
        let (pos, mut w, mut v) = ((0..8).map(|i| 50 * i).collect::<Vec<u64>>(), BitWriter::default(), BitWriter::default());
        t.open(&pos, &columns(&pos), &mut w).unwrap();
        t.write(&pos, &columns(&pos), &mut v, false).unwrap();
        assert!(accepts(&pos, &w) && w.bytes != v.bytes);
        assert_eq!((swapped, accepts(&pos, &v)), (false, false));
    }
    #[test]
    fn sorting() {
        let a: Vec<U> = (0..100_000u32)
            .map(|i| {
                let d = sha::sha256(&i.to_le_bytes());
                std::array::from_fn(|k| u64::from_le_bytes(d[8 * k..][..8].try_into().unwrap()))
            })
            .collect();
        let mut b = a.clone();
        b.sort();
        assert_eq!(sort(a), b);
    }
}
