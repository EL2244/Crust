//! Rows, caps and Merkle paths of a committed oracle, for the opening of specs/aggregate-inner-proof.md,
//! section 9. A row that is not kept is rebuilt from the message or the stage that the oracle holds. Its
//! group of eight rows is then hashed up to the stored levels of the tree.
use super::*;

/// Returns `u + t v` for a factor `t` of class `F`.
#[inline(always)]
fn add_times<const F: usize>(mut u: V, mut v: V, t: &ntt::Pat) -> V {
    let p = crate::boolean::arr::map(*t, |x| _mm512_set1_epi32(x as i32));
    ntt::bfly::<F>(&mut u, &mut v, &p);
    u
}
/// Folds the top three layers on eight vectors, for each chunk.
/// The `factors` list the lowest of the three layers first.
#[inline(never)]
fn fold_eight<const F0: usize, const F1: usize, const F2: usize>(
    v: &[V; 8],
    factors: &[Vec<ntt::Pat>],
    out: &mut [V],
) {
    for (((o, t0), t1), t2) in out.iter_mut().zip(&factors[0]).zip(&factors[1]).zip(&factors[2]) {
        let four: [V; 4] = crate::boolean::arr::from_fn(|k| add_times::<F2>(v[k], v[k + 4], t2));
        let two: [V; 2] = crate::boolean::arr::from_fn(|k| add_times::<F1>(four[k], four[k + 2], t1));
        *o = add_times::<F0>(two[0], two[1], t0)
    }
}
/// Folds one layer for each chunk: `upper` becomes `lower` plus the chunk's factor times `upper`.
#[inline(never)]
fn fold_pair<const F: usize>(lower: &[V], upper: &mut [V], factors: &[ntt::Pat]) {
    for ((u, v), t) in lower.iter().zip(upper).zip(factors) {
        *v = add_times::<F>(*u, *v, t)
    }
}
/// For each chunk, sums over `h` the eight words at `h << a` times the chunk's factors at the set bits of
/// `h`. Here `factors[j]` holds each chunk's factor for bit `j` of `h`, and `classes[j]` is their class.
/// There must be one layer or more.
fn fold_runs(words: &[u64], a: usize, factors: &[Vec<ntt::Pat>], classes: &[usize]) -> Vec<V> {
    let count = factors[0].len();
    // The top three layers run together in registers, in `fold_eight`.
    let low = if factors.len() >= 3 { factors.len() - 3 } else { factors.len() };
    // SAFETY: the slice has eight words, so `load` reads inside it.
    let run = |h: usize| unsafe { load(words[h << a..][..8].as_ptr()) };
    // Slot j holds the sums over 2^j values of `h` that wait for the next 2^j.
    let mut slots = vec![zero(); count * (low + 1)];
    for h in 0..1usize << low {
        let full = h.trailing_ones() as usize;
        let (waiting, rest) = slots.split_at_mut(count * full);
        let sums = &mut rest[..count];
        if low == factors.len() {
            sums.fill(run(h))
        } else {
            for k in 0..8 {
                if let Some(next) = words.get(((k << low) + h + 2) << a) {
                    _mm_prefetch::<_MM_HINT_T1>(next as *const u64 as *const i8)
                }
            }
            let (v, top) = (crate::boolean::arr::from_fn(|k| run((k << low) + h)), &factors[low..]);
            match classes[low..] {
                [1, 1, 1] => fold_eight::<1, 1, 1>(&v, top, sums),
                [2, 1, 1] => fold_eight::<2, 1, 1>(&v, top, sums),
                [2, 2, 1] => fold_eight::<2, 2, 1>(&v, top, sums),
                [2, 2, 2] => fold_eight::<2, 2, 2>(&v, top, sums),
                _ => fold_eight::<4, 4, 4>(&v, top, sums),
            }
        }
        for (j, lower) in waiting.chunks(count.max(1)).enumerate() {
            match classes[j] {
                1 => fold_pair::<1>(lower, sums, &factors[j]),
                2 => fold_pair::<2>(lower, sums, &factors[j]),
                _ => fold_pair::<4>(lower, sums, &factors[j]),
            }
        }
    }
    slots.split_off(count * low)
}
/// Eight rows from a multiple of eight on, with their digests below the stored levels.
struct Group {
    /// The eight rows, each of `ncols` words, one after another.
    rows: Vec<u64>,
    /// The digests at each height below the stored levels, lowest height first.
    low: Vec<Vec<Digest>>,
}
impl ProverOracle {
    /// The shape under which this oracle was committed.
    pub fn shape(&self) -> OracleShape {
        self.shape
    }
    /// Builds the stage of the chunks that the rows in `idx` read, or on planes the rows of their groups.
    /// Panics on every path if a row lies outside the codeword.
    fn stage(&self, idx: impl Iterator<Item = usize>) -> Stage<'_> {
        let (c, a, ll) = (self.shape.ncols, self.chunk_log, self.shape.log_len());
        let idx = idx.inspect(|&m| {
            assert!(m < 1usize << ll, "ProverOracle: row {m} is outside the codeword's 2^{ll} rows")
        });
        if let Some(plan) = self.planes {
            let mut chunks: Vec<usize> = idx.map(|m| m >> 3).collect();
            chunks.sort_unstable();
            chunks.dedup();
            // SAFETY: the oracle holds its planes under `plan`, and `chunks` rise, are distinct and lie in
            // the codeword (checked as they were collected).
            let store = unsafe { rows_of(&self.inter, &self.shape, plan, &chunks) };
            return Stage { full: None, chunks, store };
        }
        if !self.bands {
            // Run the iterator so that its bound check panics on this path too.
            idx.for_each(drop);
            return Stage { full: Some(&self.inter), chunks: vec![], store: Buf::zeroed(0) };
        }
        let mut chunks: Vec<usize> = idx.map(|m| m >> a).collect();
        chunks.sort_unstable();
        chunks.dedup();
        let mut store = Buf::<u64>::pooled((chunks.len() * c) << a);
        self.rebuild(&chunks, &mut store);
        Stage { full: None, chunks, store }
    }
    /// Writes the stage of each chunk into `out`, from the message.
    /// A job takes eight words at one place of each run of `2^chunk_log` words in a column.
    /// It serves all chunks from them, so the message is read once.
    fn rebuild(&self, chunks: &[usize], out: &mut Buf<u64>) {
        let (c, a, l) = (self.shape.ncols, self.chunk_log, self.shape.log_msg);
        assert!(self.bands && out.len() >= (chunks.len() * c) << a);
        let of_layer = |b: usize| chunks.iter().map(move |g| ntt::pattern((g << a >> b) as u64));
        let factors: Vec<Vec<ntt::Pat>> = (a..l).map(|b| of_layer(b).collect()).collect();
        let classes: Vec<usize> = (a..l).map(|b| ntt::class(self.shape.log_len(), b)).collect();
        let out = SyncPtr(out.as_mut_ptr());
        (0..c << (a - 3)).into_par_iter().for_each(|job| {
            let (col, x) = (job >> (a - 3), 8 * (job % (1 << (a - 3))));
            let message = &self.inter[col << l..][..1 << l];
            let folded = fold_runs(&message[x..], a, &factors, &classes);
            for (i, v) in folded.iter().enumerate() {
                // SAFETY: `i < chunks.len()`, `col < c` and `x + 8 <= 2^a`, so the eight words lie in the
                // part of `out` for chunk `i` and this column, and no other job writes at this `col` and `x`.
                unsafe { store(out.get().add(((i * c + col) << a) + x), *v) }
            }
        })
    }
    /// Returns a pointer from which the `2^chunk_log` words of chunk `m >> chunk_log` of column `col` are
    /// readable. Panics if `col` is not a column or `st` is a stage of another size.
    fn at(&self, st: &Stage, col: usize, m: usize) -> *const u64 {
        let (c, a, mask) = (self.shape.ncols, self.chunk_log, (1usize << self.log_stride) - 1);
        assert!(col < c, "ProverOracle: column {col} of {c}");
        match st.full {
            Some(f) => {
                assert!(f.len() >= c << self.log_stride, "ProverOracle: a stage of another size");
                // SAFETY: `col < c`, and the masked offset is a multiple of `2^a` below `2^log_stride`, with
                // `a <= log_stride`, so the chunk lies in the first `c << log_stride` words of `f` (checked
                // above).
                unsafe { f.as_ptr().add((col << self.log_stride) + ((m >> a << a) & mask)) }
            }
            None => {
                assert!(
                    st.store.len() >= (st.chunks.len() * c) << a,
                    "ProverOracle: a stage of another size"
                );
                let i = st.chunks.binary_search(&(m >> a)).expect("a chunk of the opening");
                // SAFETY: `i < chunks.len()` and `col < c`, so the chunk's `2^a` words lie in `store`
                // (checked above).
                unsafe { st.store.as_ptr().add((i * c + col) << a) }
            }
        }
    }
    /// Returns the group of eight rows that holds row `m`, with its digests below the stored levels.
    fn group(&self, st: &Stage, m: usize) -> Group {
        if self.planes.is_some() {
            let (i, len) =
                (st.chunks.binary_search(&(m >> 3)).expect("a group of the opening"), 8 * self.shape.ncols);
            return self.above(m & !7, st.store[i * len..][..len].to_vec());
        }
        // SAFETY: `at` gives a pointer to the chunk's `2^a` readable words. At layer `b` the reads stay below
        // word `2^(b + 1)`. In the chunk this is at most `2^a`. When they read `scr`, it was written at a
        // higher layer, so `b + 1 <= a - 1`, and `2^(a - 1)` words is the length of `scr`. Each write to
        // `scr` is at a vector below `2^(b - 3) <= 2^(a - 4)`. `scr` is a `Vec<V>`, so `sp` is aligned to 64
        // bytes for the writes and the read through `*V`. `tail_rep` gives a word below `2^a`, and `last3`
        // reads eight vectors of `cur`. Each store into `rows` starts at word `8 c` at most, of `8 c + 8`.
        unsafe {
            let (c, a) = (self.shape.ncols, self.chunk_log);
            if self.kept {
                let (f, ll): (&[u64], _) =
                    (if self.fin.is_empty() { &self.inter } else { &self.fin }, self.shape.log_len());
                let at = (m & !63) + (m >> 3 & 7);
                return self.above(
                    m & !7,
                    (0..8).flat_map(|k| (0..c).map(move |col| f[(col << ll) + at + 8 * k])).collect(),
                );
            }
            let bc = |tau: usize| {
                crate::boolean::arr::map(ntt::pattern(tau as u64), |x| _mm512_set1_epi32(x as i32))
            };
            let tw: Vec<[V; 4]> = (3..a).map(|b| bc((m >> (b + 1)) << 1)).collect();
            let mut cur = vec![zero(); c.next_multiple_of(8)];
            let mut scr = vec![zero(); 1 << (a - 4)];
            // One raw pointer serves every read and write of `scr`, so no reference into it is made between
            // them.
            let sp = scr.as_mut_ptr();
            for col in 0..c {
                let mut src = self.at(st, col, m);
                let chunk = src;
                // Tail words of the chunk are read from their representative word.
                let get = |p: *const u64, x: usize| {
                    if p == chunk {
                        match tail_rep(self.tail, a, 8 * x) {
                            Some(r) => splat(*chunk.add(r)),
                            None => load(p.add(8 * x)),
                        }
                    } else {
                        load(p.add(8 * x))
                    }
                };
                for b in (3..a).rev() {
                    let n = 1usize << (b - 3);
                    for x in 0..n {
                        let (mut u, mut v) = (get(src, x), get(src, x + n));
                        ntt::bfly::<4>(&mut u, &mut v, &tw[b - 3]);
                        *sp.add(x) = if (m >> b) & 1 == 1 { v } else { u };
                    }
                    src = sp as *const u64;
                }
                cur[col] = *sp;
            }
            let g = m >> 3;
            // Eight spare words let a clamped store start at word `8 c`; they are cut off below.
            let mut rows = vec![0u64; 8 * c + 8];
            let p: [[V; 4]; 7] = [
                bc(g << 1),
                bc(g << 2),
                bc((g << 2) + 2),
                bc(g << 3),
                bc((g << 3) + 2),
                bc((g << 3) + 4),
                bc((g << 3) + 6),
            ];
            let mut out = vec![[zero(); 8]; cur.len() / 8];
            for (o, ch) in out.iter_mut().zip(cur.chunks(8)) {
                *o = map64(&PHI_M, ntt::last3::<4, 4, 4>(ch.as_ptr() as *const u64, &p));
            }
            for k in 0..8 {
                for (x, o) in out.iter().enumerate() {
                    store(rows.as_mut_ptr().add(k * c + 8 * x).min(rows.as_mut_ptr().add(8 * c)), o[k]);
                }
            }
            rows.truncate(8 * c);
            self.above(m & !7, rows)
        }
    }
    /// Hashes the eight rows from row `first` into their digests below the stored levels.
    fn above(&self, first: usize, rows: Vec<u64>) -> Group {
        // SAFETY: `load` reads the local array `t` of eight words. `[V; DIG]` and `[[u64; 8]; DIG]` have one
        // size, and any bits are valid for both. `rows` is read with bounds checks.
        unsafe {
            let c = self.shape.ncols;
            let index = _mm512_add_epi64(splat(first as u64), _mm512_setr_epi64(0, 1, 2, 3, 4, 5, 6, 7));
            let leaf = leaves8(self.tag, index, c, |k| {
                let t: [u64; 8] = crate::boolean::arr::from_fn(|i| rows[i * c + k]);
                load(t.as_ptr())
            });
            let leaf: [[u64; 8]; DIG] = core::mem::transmute(leaf);
            let mut low =
                vec![(0..8).map(|i| crate::boolean::arr::from_fn(|k| leaf[k][i])).collect::<Vec<Digest>>()];
            for h in 1..self.levels[0].height {
                let n: Vec<Digest> = low[h - 1]
                    .chunks(2)
                    .enumerate()
                    .map(|(i, x)| node_at(self.tag, h, (first >> h) + i, &x.concat()))
                    .collect();
                low.push(n);
            }
            Group { rows, low }
        }
    }
    /// Returns the digest at height `h` and index `idx`, from the group or from a stored level.
    fn node(&self, g: &Group, h: usize, idx: usize) -> Digest {
        if h < self.levels[0].height {
            g.low[h][idx & ((8 >> h) - 1)]
        } else {
            self.levels.iter().find(|l| l.height == h).unwrap().get(&self.inter, idx)
        }
    }
    /// Returns the digests of the cap for `cap_log`, one after another.
    pub fn cap(&self, cap_log: usize) -> Vec<u64> {
        let t = self.shape.tree();
        let ch = t.cap_height(cap_log);
        if ch >= self.levels[0].height {
            let l = self.levels.iter().find(|l| l.height == ch).unwrap();
            (0..l.len).flat_map(|i| l.get(&self.inter, i)).collect()
        } else {
            let n = 1usize << (t.log_leaves - ch);
            let st = self.stage((0..n).map(|i| i << ch));
            (0..n).flat_map(|i| self.node(&self.group(&st, i << ch), ch, i)).collect()
        }
    }
    /// Writes a row and its path to the cap for each index, as hints, and returns the rows.
    /// Panics for an oracle under the outer hash.
    pub fn open_paths(&self, idx: &[usize], cap_log: usize, tr: &mut Prover) -> Vec<Vec<u64>> {
        let flat = crate::outer::sha_lanes::Tree::of_level(self.shape.level).is_some();
        assert!(!flat, "open_paths is written for the inner hash only");
        let (t, c) = (self.shape.tree(), self.shape.ncols);
        let ch = t.cap_height(cap_log);
        let st = self.stage(idx.iter().copied());
        let parts: Vec<Vec<u64>> = idx
            .par_iter()
            .map(|&m| {
                let g = self.group(&st, m);
                let mut o = g.rows[(m & 7) * c..][..c].to_vec();
                for h in 0..ch {
                    o.extend(self.node(&g, h, (m >> h) ^ 1));
                }
                o
            })
            .collect();
        parts
            .into_iter()
            .map(|mut p| {
                tr.hint(&p);
                p.truncate(c);
                p
            })
            .collect()
    }
    /// Writes the rows of the sorted distinct indices, then the digests that cannot be recomputed, as hints.
    /// Returns the rows in the order of `idx`.
    pub fn open_dedup(&self, idx: &[usize], tr: &mut Prover) -> Vec<Vec<u64>> {
        let c = self.shape.ncols;
        let mut s = idx.to_vec();
        s.sort_unstable();
        s.dedup();
        let st = self.stage(s.iter().copied());
        let gs: Vec<Group> = s.par_iter().map(|&m| self.group(&st, m)).collect();
        let row = |k: usize| &gs[k].rows[(s[k] & 7) * c..][..c];
        for k in 0..s.len() {
            tr.hint(row(k));
        }
        walk_dedup(self.shape.tree(), s.clone(), |h, i| {
            let k = s.partition_point(|m| m >> 3 < (i << h) >> 3).min(s.len() - 1);
            tr.hint(&self.node(&gs[k], h, i)[..digest_words(self.shape.level)]);
        });
        idx.iter().map(|m| row(s.binary_search(m).unwrap()).to_vec()).collect()
    }
}
