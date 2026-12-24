//! Commits up to 128 columns with the encoder on byte planes in `ntt_planes`, with rows as the code of
//! specs/aggregate-proof-system.md, section 4. The message is kept as planes. A band of cosets is encoded
//! down to chunks that fit the second cache, and each chunk is finished and hashed there before the next band
//! takes the memory. An opening rebuilds the rows that it reads from the message.
use super::*;
use crate::boolean::arr::from_fn;
use crate::boolean::ntt_planes as planes;
use crate::boolean::ntt_planes::View;
use core::sync::atomic::AtomicUsize;
use core::sync::atomic::Ordering::Relaxed;

/// The last six layers and the hashes of a block of 64 rows run in the first cache.
const BLOCK_LOG: usize = 6;
/// A chunk has at most 2^10 rows.
const CHUNK_LOG: usize = 10;
/// The blocking of one commitment. It does not change the commitment.
#[derive(Clone, Copy, Debug)]
pub(super) struct Plan {
    /// A chunk has 2^a rows.
    a: usize,
    /// The count of upper layers, above a chunk; a coset has 2^n chunks.
    n: usize,
    /// A row of planes has four pairs for each set of 64 columns.
    pairs: usize,
    /// A tile of the upper layers holds one pair of planes of `wide` neighbouring rows of each chunk.
    wide: usize,
    /// A thread encodes this many neighbouring rows of a pair for one coset before it goes to the next coset.
    group: usize,
    /// A band holds 2^log_cosets cosets.
    log_cosets: usize,
    /// The stage holds a run of 2^log_run rows of a pair of all chunks side by side, so that a tile writes to
    /// few pages.
    log_run: usize,
    /// Bit i of entry j says that rows 8 j to 8 j + 7 are zero in each chunk whose index is i modulo 8.
    dead: [u8; 1 << (CHUNK_LOG - 3)],
    /// The stage holds the first `held` rows of each chunk; the rows after them stay zero in the upper
    /// layers.
    held: usize,
    /// Whether some threads run the upper layers of the next band while the others finish a band.
    pub(super) mixed: bool,
}
impl Plan {
    /// The plan of a shape, or None if `Plan::with` refuses it or its last set holds 32 columns or fewer.
    pub(super) fn of(s: &OracleShape) -> Option<Plan> {
        let threads = rayon::current_num_threads().ilog2() as usize;
        let (sets, two) = (s.ncols.div_ceil(64), (s.ncols > 64) as usize);
        // A small message takes the largest chunk that gives each thread about four chunks. A larger one aims
        // at 10 upper layers, up to chunks of 2^(9 - two) rows. Both rise to what the limits of `with` need.
        let small = s.log_msg.min(s.log_len().saturating_sub(threads + 2));
        let a = if s.log_msg + two <= 10 { small } else { s.log_msg.saturating_sub(10).min(9 - two) };
        let least = s.log_len().saturating_sub(16).max(s.log_msg.saturating_sub(planes::MAX_LAYERS));
        let a = a.max(least).min(s.log_msg).max(BLOCK_LOG);
        // Each band reads the whole message, so a band holds several cosets when the message is small.
        let band = (s.log_msg + two + 8).max((threads + 20).min(25)).clamp(23, 27).max(s.log_msg + two + 7);
        // With 16 threads or more, two smaller bands are in work at once, so that not all threads wait on
        // memory.
        let mixed = threads >= 4;
        let half =
            (s.log_msg + two + 8).clamp(23, 24).max((s.log_msg + two + 7).min(26)).max(s.log_msg + two + 6);
        // The planes of a set cost the same however few columns it has.
        let plan = Plan::with(s, a, if mixed { half } else { band }).filter(|_| s.ncols + 32 > 64 * sets);
        plan.map(|p| Plan { mixed, ..p })
    }
    /// The plan with chunks of 2^a rows and bands of about 2^band words, or None if the shape does not fit.
    ///
    /// It refuses more than 128 columns, too many layers in a tile, and upper layers whose twiddles leave
    /// GF(2^16).
    pub(super) fn with(s: &OracleShape, a: usize, band: usize) -> Option<Plan> {
        let n = s.log_msg.checked_sub(a)?;
        let layers = (BLOCK_LOG..=CHUNK_LOG).contains(&a) && n <= planes::MAX_LAYERS;
        let fits = (1..=128).contains(&s.ncols) && layers && (n == 0 || s.log_len() - a <= 16);
        let wide = if n == 0 { 1 } else { (64 >> n).clamp(1, 8) };
        let pairs = 4 * s.ncols.div_ceil(64);
        let log_cosets = band.saturating_sub(5 + pairs / 4 + s.log_msg).min(s.log_inv_rate);
        fits.then_some(Plan {
            a,
            n,
            pairs,
            wide,
            group: if n > 6 { (2048 >> n).clamp(1, 8) } else { (4 * wide).min(16) },
            log_cosets: if n == 0 { s.log_inv_rate } else { log_cosets },
            log_run: if a > BLOCK_LOG && n <= 10 { 4 } else { 3 },
            dead: [0; 1 << (CHUNK_LOG - 3)],
            held: 1 << a,
            mixed: false,
        })
    }
    /// The tile of the message that holds pair `p` of the rows from `x`, a multiple of `wide`, of each chunk.
    fn message(&self, mem: SyncPtr<u64>, x: usize, p: usize) -> View {
        View::rows(mem.get().wrapping_add((self.pairs * x + p * self.wide) << (4 + self.n)), 16 * self.wide)
    }
    /// Chunk `g` of a band's stage, which holds each coset pair by pair, or the message if there is no upper
    /// layer.
    fn chunk(&self, mem: SyncPtr<u64>, g: usize) -> View {
        if self.n == 0 {
            return View::rows(mem.get(), 16 * self.pairs);
        }
        let (coset, h) = (g >> self.n, g & ((1 << self.n) - 1));
        let ptr = mem.get().wrapping_add(coset * self.pairs * self.pair() + (h << (4 + self.log_run)));
        View { ptr, run: self.run(), log_run: self.log_run, held: self.held, row: 16, pair: self.pair() }
    }
    /// The words of one run of all chunks. Many chunks take a page more, so that the runs do not share a
    /// cache set.
    fn run(&self) -> usize {
        (16 << (self.log_run + self.n)) + if self.n > 4 { 512 } else { 0 }
    }
    /// The words of one pair of a coset in the stage.
    fn pair(&self) -> usize {
        self.run() * (self.held >> self.log_run)
    }
}
/// The twiddles of layers `lo` to `n - 1` of a tile for each `(lo, coset)`, and the memory that holds them.
///
/// # Safety
/// Each pair must be valid arguments of `planes::layers` for `n` layers.
/// `of` must yield exactly `of.len()` pairs, since the buffer holds that many tables.
/// The caller must keep the returned buffer alive while it uses the tables.
unsafe fn tables(
    n: usize,
    of: impl ExactSizeIterator<Item = (usize, usize)>,
) -> (Vec<planes::Layers>, Buf<u64>) {
    let words = planes::table_words(n);
    let mem = Buf::<u64>::pooled(of.len() * words);
    // SAFETY: table k takes words k words to (k + 1) words of mem, enough for any lo, and k is below of.len().
    let table = |(k, (lo, coset))| unsafe { planes::layers(mem.ptr().add(k * words), n, lo, coset) };
    (of.enumerate().map(table).collect(), mem)
}
/// Writes rows `x` to `x + 7` of chunk `h` as planes in the tower basis, and says whether a word is not zero.
///
/// `cols` is one set of columns, whose planes start at pair `first`.
///
/// # Safety
/// `cols` and `vs` must be as for `commit_planes`, `x` a multiple of 8 below 2^a, `h` below 2^n, and
/// `first + 4` at most `plan.pairs`. `mem` must be 64-byte aligned and writable for the message's planes, and
/// only this thread may write these rows. The caller must fence before others read them.
#[inline(never)]
unsafe fn to_planes(
    cols: &[SyncPtr<u64>],
    vs: usize,
    plan: &Plan,
    mem: SyncPtr<u64>,
    [first, h, x]: [usize; 3],
) -> bool {
    let at = vs * ((h << plan.a) + x);
    let get = |c: &SyncPtr<u64>| {
        _mm_prefetch::<_MM_HINT_T1>(c.get().wrapping_add(at + (vs << plan.a)) as *const i8);
        // SAFETY: row h 2^a + x is a multiple of 8 below 2^log_msg, so at starts eight readable words.
        unsafe { load(c.get().add(at)) }
    };
    let t: [[V; 8]; 8] =
        from_fn(|g| transpose8x8_q(from_fn(|e| cols.get(planes::column(8 * g + e)).map_or(zero(), get))));
    let any = t.as_flattened().iter().fold(zero(), |a, x| _mm512_or_si512(a, *x));
    let alive = _mm512_test_epi64_mask(any, any) != 0;
    for i in 0..8 {
        let p = if alive {
            planes::map_planes(&PHI_INV_M, words_to_planes(from_fn(|g| t[g][i])))
        } else {
            [zero(); 8]
        };
        let within = (x + i) & (plan.wide - 1);
        for s in 0..8 {
            // SAFETY: the tile of pair p at rows from x' starts at word (pairs x' + p wide) 16 2^n and has
            // 16 wide 2^n words, so tiles do not meet and end within the 16 pairs 2^(a + n) words of the
            // message. This vector is plane s of row x + i of chunk h, at a multiple of eight words.
            unsafe {
                let to =
                    plan.message(mem, x + i - within, first + s / 2).at(h).add(16 * within + 8 * (s & 1));
                // A large message goes out in streaming stores, so its lines are not read into the cache first.
                if plan.n > 4 { _mm512_stream_si512(to as *mut _, p[s]) } else { store(to, p[s]) }
            }
        }
    }
    alive
}
/// The words of a row from its planes in the tower basis: lane w of vector v is column 8 v + w.
///
/// # Safety
/// `row` must be readable for 64 words.
#[inline(always)]
unsafe fn words(row: *const u64) -> [V; 8] {
    let m = core::hint::black_box(&*PHI_M);
    // SAFETY: the eight vectors are the 64 words of the contract.
    planes::unpack(planes::map_planes(m, from_fn(|s| unsafe { load(row.add(8 * s)) })))
}
/// The words of rows l, 8 + l, up to 56 + l of a block: lane g of vector w of `out[v]` is column `8 v + w` of
/// row `8 g + l`.
///
/// # Safety
/// `block` must be readable for 64 rows of 64 words, and `l` must be below 8.
#[inline(never)]
unsafe fn columns(block: *const u64, l: usize, z: &mut [[V; 8]; 8], out: &mut [[V; 8]]) {
    for g in 0..8 {
        // SAFETY: 8 g + l is below 64.
        z[g] = unsafe { words(block.add(64 * (8 * g + l))) }
    }
    for (v, o) in out.iter_mut().enumerate() {
        *o = transpose8x8_q(from_fn(|g| z[g][v & 7]))
    }
}
/// As `leaves8`, but each call for a word also fetches part of the rows at `next`, so memory works while the
/// hash runs.
#[inline(never)]
fn leaf8_fetching(rows: &[V], tag: Tag, index: V, next: View) -> [V; DIG] {
    leaves8(tag, index, rows.len(), |k| {
        _mm_prefetch::<_MM_HINT_T1>(
            next.ptr.wrapping_add((k & 7) * next.row + (k >> 4) * next.pair + (k & 8)) as *const i8,
        );
        // SAFETY: `leaves8` asks only for `k` below the count it is given, `rows.len()`.
        unsafe { *rows.get_unchecked(k) }
    })
}
/// The numbers below `all` that this thread takes from a counter that all threads share.
///
/// It takes up to `most` neighbours at once, and fewer near the end, so that the threads end together.
pub(super) fn take(
    taken: &AtomicUsize,
    all: usize,
    most: usize,
    threads: usize,
) -> impl Iterator<Item = usize> {
    let next = move || {
        let run = (all.saturating_sub(taken.load(Relaxed)) / (2 * threads)).clamp(1, most);
        let first = taken.fetch_add(run, Relaxed);
        (first < all).then(|| first..all.min(first + run))
    };
    core::iter::from_fn(next).flatten()
}
/// Commits the columns under `plan`, keeps the message as planes, and returns the prover's oracle.
///
/// # Safety
/// `cols` must have `shape.ncols` pointers, each aligned to 8 bytes, since some words are read through them.
/// For each pointer and each k below 2^log_msg / 8, the eight words from `8 * vs * k` words after it must be
/// readable, and unchanged while this runs. The plan must come from `Plan::of` or `Plan::with` for this
/// shape, whose log_len is at most 32.
pub(super) unsafe fn commit_planes(
    cols: &[SyncPtr<u64>],
    vs: usize,
    salted: Salted,
    mut plan: Plan,
) -> ProverOracle {
    let (shape, tag) = (salted.0, salted.tag());
    let (c, l) = (shape.ncols, shape.log_msg);
    // If the first chunk of 2^10 rows ends in a quarter of zero rows, the plan takes chunks of 2^10 rows, so
    // that the stage can skip such rows at the end of each chunk.
    // SAFETY: x is a multiple of 8 below 2^10, and a plan with n above 10 has more rows than that.
    let empty = |x: usize| cols.iter().all(|p| (0..8).all(|i| unsafe { *p.get().add(vs * x + i) } == 0));
    if plan.n > 10 && (3 << (CHUNK_LOG - 2)..1 << CHUNK_LOG).step_by(8).all(empty) {
        let band = 5 + plan.pairs / 4 + l + plan.log_cosets;
        plan = Plan::with(&shape, CHUNK_LOG, band).map_or(plan, |p| Plan { mixed: plan.mixed, ..p })
    }
    let Plan { a, n, pairs, wide, group, log_cosets, .. } = plan;
    let (levels, total) = layout(shape.tree(), BASE_HEIGHT, (16 * pairs) << l);
    let mut inter = Buf::<u64>::pooled(total);
    let mem = SyncPtr(inter.ptr());
    // A task reads from up to 32 chunks, so that its reads and its writes stay on few pages.
    let hs = (1usize << n).min(32);
    let alive: Vec<[u8; 8]> = (0..(1usize << (l - 6)) / hs)
        .into_par_iter()
        .map(|i| {
            let (h0, x0) = ((i * hs) & ((1 << n) - 1), (i * hs) >> n << 6);
            let mut alive = [0; 8];
            for (h, x) in (h0..h0 + hs).flat_map(|h| (x0..x0 + 64).step_by(8).map(move |x| (h, x))) {
                for (k, set) in cols.chunks(64).enumerate() {
                    // SAFETY: i hs runs over the multiples of hs below 2^(n + a - 6), so each chunk h and group
                    // of rows x falls to one task. The message fills inter up to the first level of the tree.
                    let any = unsafe { to_planes(set, vs, &plan, mem, [4 * k, h, x]) };
                    alive[x >> 3 & 7] |= (any as u8) << (h & 7)
                }
            }
            _mm_sfence();
            alive
        })
        .collect();
    for (dead, tasks) in plan.dead.chunks_mut(8).zip(alive.chunks((1 << n) / hs)) {
        (0..8).for_each(|i| dead[i] = !tasks.iter().fold(0, |o, x| o | x[i]))
    }
    // Rows that are zero in all chunks stay zero in the upper layers. So the stage keeps the rows up to the
    // last group of eight that is not zero in some chunk, rounded up.
    let all = ((1u32 << (1 << n.min(3))) - 1) as u8;
    let last = plan.dead[..1 << (a - 3)].iter().rposition(|d| d & all != all).unwrap_or(0);
    let part = if a == BLOCK_LOG + 1 { a - 1 } else { a - 2 };
    plan.held = if n == 0 { 1 << a } else { (8 * (last + 1)).next_multiple_of(1 << part) };
    let done = levels.iter().filter(|l| l.height + 3 <= a).count().max(1);
    let (bands, band) = (1usize << (shape.log_inv_rate - log_cosets), (plan.pair() * pairs) << log_cosets);
    let mixed = plan.mixed && bands > 1;
    let stage = Buf::<u64>::pooled(if n == 0 { 0 } else { band << mixed as usize });
    let stage_of =
        |b: usize| if n == 0 { mem } else { SyncPtr(stage.ptr().wrapping_add((b & mixed as usize) * band)) };
    // A step names the band whose upper layers run and the band that is finished and hashed.
    let steps: Vec<[Option<usize>; 2]> = match (n, mixed) {
        (0, _) => vec![[None, Some(0)]],
        (_, true) => (0..=bands).map(|b| [(b < bands).then_some(b), b.checked_sub(1)]).collect(),
        _ => (0..bands).flat_map(|b| [[Some(b), None], [None, Some(b)]]).collect(),
    };
    let (groups, chunks, threads) =
        (pairs * plan.held / group, 1usize << (n + log_cosets), rayon::current_num_threads());
    let last = plan.chunk(stage_of(bands - 1), chunks - 1);
    let end = last.at(plan.held - 1).wrapping_add((pairs - 1) * last.pair + 16);
    assert!(
        n == 0 || end <= stage_of(bands - 1).get().wrapping_add(band),
        "the last row of a band lies in its stage"
    );
    let [chunk, tile] = [(16 * pairs) << a, (16 * wide) << n];
    for [upper, lower] in steps {
        let cosets = upper.map_or(0..0, |b| b << log_cosets..(b + 1) << log_cosets);
        // SAFETY: a plan with upper layers has n at most MAX_LAYERS and n + log_inv_rate at most 16. The
        // tables live in _held until the step ends.
        let (tw, _held) = unsafe { tables(n, cosets.map(|k| (0, k))) };
        let encode = |b: usize, i: usize, scr: *mut u64| {
            let (p, x0) = (i * group / plan.held, i * group % plan.held);
            for (k, tw) in tw.iter().enumerate() {
                for x in (x0..x0 + group).step_by(wide) {
                    let to = plan.chunk(stage_of(b), k << n);
                    let dst = View::rows(to.at(x).wrapping_add(p * to.pair), 16 << plan.log_run);
                    let views = [plan.message(mem, x, p), View::rows(scr, 16 * wide), dst];
                    // SAFETY: wide divides group, group divides held, and the wide rows from x lie in one
                    // run. So the rows of the three views are the chunks, and their pairs the rows from x.
                    // The message is only read, scr holds a tile, and the stage's rows of pair p from x belong
                    // to group i, within the band by the test above. All offsets are multiples of 16 words,
                    // the twiddles lie in GF(2^16), and encode_all fences.
                    unsafe { planes::tile(views, true, wide, tw, 0..n, plan.dead[x >> 3]) }
                }
            }
        };
        let finish = |b: usize, at: usize, scr: *mut u64| {
            // The scratch holds pairs / 4 sets of 2^a rows of 64 words, then a table for six layers or fewer.
            let (set, tab) =
                (|k: usize| View::rows(scr.wrapping_add(k << (6 + a)), 64), scr.wrapping_add(chunk));
            let (mut z, mut rows) = ([[zero(); 8]; 8], [[zero(); 8]; 16]);
            let (g, src) = ((b << (n + log_cosets)) + at, plan.chunk(stage_of(b), at));
            let src = |k: usize| View { ptr: src.ptr.wrapping_add(4 * k * src.pair), ..src };
            let next = plan.chunk(stage_of(b), (at + 1).min(chunks - 1));
            if a > BLOCK_LOG {
                // SAFETY: a - 6 is at most 4 and (g + 1) 2^a at most 2^log_len. No thread writes chunk at in
                // this step. The first pass goes down to layer 6 if a is 7 or 8, to 6 or 7 if a is 9, and to
                // 8 if a is 10: never below log_run, and held is a multiple of that distance.
                unsafe {
                    let tw = planes::layers(tab, a, BLOCK_LOG, g);
                    (0..pairs / 4)
                        .for_each(|k| planes::tile([src(k), set(k), set(k)], false, 4, &tw, BLOCK_LOG..a, 0))
                }
            }
            for x in (0..1usize << a).step_by(64) {
                let (blk, b) = (((g << a) + x) >> BLOCK_LOG, |k: usize| View::rows(set(k).at(x), 64));
                // SAFETY: blk is below 2^(log_len - 6), and the table before this one is no longer used.
                let tw = unsafe { planes::layers(tab, BLOCK_LOG, 0, blk) };
                for k in 0..pairs / 4 {
                    let from = if a > BLOCK_LOG { b(k) } else { src(k) };
                    // SAFETY: b(k) is 64 rows of this thread's scratch. If a is 6 the source is the chunk,
                    // whose runs have 8 rows and whose held rows are a multiple of 16, and the first pass
                    // goes down to layer 3 or 4.
                    unsafe { planes::tile([from, b(k), b(k)], false, 4, &tw, 0..BLOCK_LOG, 0) }
                }
                let leaf = |l, index| {
                    for (k, out) in rows[..c.div_ceil(8)].chunks_mut(8).enumerate() {
                        // SAFETY: b(k) holds 64 rows of 64 words, and hash_block asks for l below 8.
                        unsafe { columns(b(k).ptr, l, &mut z, out) }
                    }
                    let next =
                        if x + 8 * l < next.held { View { ptr: next.at(x + 8 * l), ..next } } else { b(0) };
                    leaf8_fetching(&rows.as_flattened()[..c], tag, index, next)
                };
                // SAFETY: the levels lie in inter after the message, and block blk belongs to this chunk.
                unsafe { hash_block(mem, &levels, tag, blk, leaf) }
            }
            for w in levels[..done].windows(2) {
                let k = 1usize << (a - w[1].height - 3);
                // SAFETY: the levels follow one another, and these nodes and their children lie over the rows
                // of chunk g alone, which this thread has hashed.
                (g * k..(g + 1) * k).for_each(|x| unsafe { parents8(mem.get(), &w[0], &w[1], x, tag) })
            }
        };
        // The counters give each group and each chunk to one thread. The end of a step orders its writes
        // before the next reads.
        let taken = [AtomicUsize::new(0), AtomicUsize::new(0)];
        (0..threads).into_par_iter().with_max_len(1).for_each(|thread| {
            with_scratch(tile.max(chunk + planes::table_words(BLOCK_LOG)), 0, |scr, _| {
                let encode_all = || {
                    let Some(b) = upper else { return };
                    take(&taken[0], groups, 16 / group, threads).for_each(|i| encode(b, i, scr));
                    _mm_sfence()
                };
                // Some threads start with the upper layers, about three in ten when chunks are full.
                if (10 * thread) << a < 3 * threads * plan.held {
                    encode_all()
                }
                if let Some(b) = lower {
                    take(&taken[1], chunks, 4096 >> a, threads).for_each(|at| finish(b, at, scr))
                }
                encode_all()
            })
        })
    }
    build_up(&mut inter, &levels, done, tag);
    ProverOracle {
        root: levels.last().unwrap().get(&inter, 0),
        shape,
        tag,
        chunk_log: a,
        log_stride: l,
        inter,
        levels,
        tail: None,
        kept: false,
        fin: Buf::zeroed(0),
        bands: false,
        planes: Some(plan),
    }
}
/// The eight rows of each group, one after another, `ncols` words a row. Group g holds rows 8 g to 8 g + 7.
///
/// # Safety
/// `inter` must start with the message's planes as `commit_planes` wrote them under this shape and plan. The
/// groups must rise and lie below 2^(log_len - 3).
pub(super) unsafe fn rows_of(
    inter: &Buf<u64>,
    shape: &OracleShape,
    plan: Plan,
    groups: &[usize],
) -> Buf<u64> {
    let Plan { a, n, pairs, wide, .. } = plan;
    let (c, mem, dense) = (shape.ncols, SyncPtr(inter.ptr()), 16 * pairs);
    // Each group first gets the 2^b rows around it. Down to layer b the twiddles lie in GF(2^16), so pairs
    // stand alone.
    let b =
        if n == 0 { a } else { (a - 3).max(shape.log_len().saturating_sub(16)).max(wide.ilog2() as usize) };
    let held = Buf::<u64>::pooled(if n == 0 { 0 } else { (groups.len() * dense) << b });
    let stage = SyncPtr(held.ptr());
    let mut chunks: Vec<usize> = groups.iter().map(|g| g >> (a - 3)).collect();
    chunks.dedup();
    // A slice holds the chunks whose indices agree in the low s bits. Few chunks take all m layers in one
    // walk.
    let walks = n >= 4 && shape.log_inv_rate <= 4 && chunks.len() <= 8 << shape.log_inv_rate;
    let s = n.saturating_sub(if walks { 10 } else { 7 });
    let (m, e) = (n - s, s + a - b);
    let walk = walks.then(|| planes::Walk::new(&chunks.iter().map(|g| g >> s).collect::<Vec<_>>(), m));
    let cosets: Vec<&[usize]> =
        chunks.chunk_by(|x, y| x >> n == y >> n).filter(|_| n > 0 && !walks).collect();
    let shared = |of: &[usize]| if of.len() == 1 { 0 } else { (of.len().ilog2() as usize + 1).min(m - 1) };
    let path = |x: usize, len: usize| (0..len).map(|l| planes::twiddle(x >> l)).collect::<Vec<_>>();
    let upper: Vec<_> = cosets.iter().copied().flatten().map(|&g| path(g >> s, m)).collect();
    let lower: Vec<_> = groups.iter().map(|&g| path(g >> (b - 3), e)).collect();
    let row = 16 * wide;
    let tile = if walks { planes::Walk::SCRATCH.max(row << e) } else { row << m.max(e) };
    // SAFETY: m is at most 10 and n, and cosets are listed only if n + log_inv_rate is at most 16.
    let (tw, _held) = unsafe { tables(m, cosets.iter().map(|of| (m - shared(of), of[0] >> n))) };
    (0..if n == 0 { 0 } else { (pairs << b) / wide }).into_par_iter().for_each(|item| {
        with_scratch(2 * tile + ((chunks.len() * row) << e), 0, |scr, _| {
            // The scratch holds two tiles, then 2^e rows for each chunk. An item is pair p of the wide rows
            // from x, which the views hold as their pairs.
            let (all, half) = (View::rows(scr, row), View::rows(scr.wrapping_add(tile), row));
            let part = |i: usize, j: usize| {
                View::rows(scr.wrapping_add(2 * tile + (j * chunks.len() + i) * row), chunks.len() * row)
            };
            // Follows the layers of `t` from the top, for the rows whose index above the lowest layer is
            // `tau`.
            let follow = |mut src: View, last: View, t: &[planes::Tw], tau: usize, dead: u8| {
                let mut top = t.len();
                while top > 0 {
                    let l = top.saturating_sub(3);
                    let dst = if l == 0 { last } else { half };
                    let class = planes::class(tau >> l);
                    // SAFETY: both callers give a source of 2^t.len() rows, tau below 2^16 and a last view of
                    // one row that no other item writes. Without a walk a tile has 2^m and 2^e rows; with
                    // one it has 2^e, and t has e twiddles.
                    unsafe { planes::fold(src, dst, 1 << l, wide, class, &t[l..top], dead) };
                    (src, top) = (half, l)
                }
            };
            let (p, x) = (item % pairs, item / pairs * wide);
            let place = |j: usize| (j >> (a - b), ((j & ((1 << (a - b)) - 1)) << b) + x);
            for j in 0..1usize << e {
                let (slice, x) = place(j);
                let (tile, dead, mut i) = (plan.message(mem, x, p), plan.dead[x >> 3], 0);
                if let Some(walk) = &walk {
                    // SAFETY: row j of all parts, which follow one another.
                    unsafe { part(0, j).ptr.write_bytes(0, chunks.len() * row) };
                    let dead = planes::still_dead(dead, n - 4);
                    for h in (0..1usize << (m - 4)).filter(|h| dead >> (((h << s) + slice) & 7) & 1 == 0) {
                        // The rows of four steps later are fetched while these are in work.
                        let (later, h4) = (place(j + ((h + 4) >> (m - 4))), (h + 4) & ((1 << (m - 4)) - 1));
                        let next = plan.message(mem, later.1, p).at((h4 << s) + later.0);
                        for w in (0..row).step_by(16) {
                            let src = View::rows(tile.at((h << s) + slice).wrapping_add(w), row << (n - 4));
                            let dst = View::rows(part(0, j).ptr.wrapping_add(w), row);
                            // SAFETY: h 2^s + slice is below 2^(n - 4), so the 16 rows lie among the tile's
                            // 2^n. The targets are the chunks, and the first tile has SCRATCH words.
                            unsafe { walk.add(src, dst, h, scr, next.wrapping_add(w)) }
                        }
                    }
                    continue;
                }
                if s > 0 && planes::still_dead(dead, s) >> (slice & 7) & 1 == 1 {
                    // SAFETY: row j of each part.
                    (0..chunks.len()).for_each(|i| unsafe { part(i, j).ptr.write_bytes(0, row) });
                    continue;
                }
                let dead = if s > 0 { 0 } else { dead };
                for (of, tw) in cosets.iter().zip(&tw) {
                    let (low, mut from) = (m - shared(of), View::rows(tile.at(slice), row << s));
                    if low < m {
                        // SAFETY: from has the 2^m rows slice + 2^s i of the message's tile, all has room for
                        // as many, and tw was built from layer low on.
                        unsafe { planes::tile([from, all, all], false, wide, tw, low..m, dead) };
                        from = all
                    }
                    for g in of.iter().map(|g| g >> s) {
                        let src = View { ptr: from.at((g & ((1 << m) - 1)) >> low << low), ..from };
                        follow(src, part(i, j), &upper[i][..low], g, dead);
                        i += 1
                    }
                }
            }
            let mut i = 0;
            for (k, t) in lower.iter().enumerate() {
                i += (chunks[i] != groups[k] >> (a - 3)) as usize;
                let first = stage.get().wrapping_add(((k << b) + x) * dense + 16 * p);
                let to = View { pair: dense, ..View::rows(first, 0) };
                if e == 0 {
                    // SAFETY: x + w is below 2^b, so this is pair p of one of group k's rows in the stage,
                    // which this item alone writes.
                    let copy = |w| unsafe { first.add(dense * w).copy_from(part(i, 0).ptr.add(16 * w), 16) };
                    (0..wide).for_each(copy)
                }
                follow(part(i, 0), to, t, groups[k] >> (b - 3), 0)
            }
        })
    });
    let mut out = Buf::<u64>::pooled(groups.len() * 8 * c);
    out.par_chunks_mut(8 * c).zip(groups).enumerate().for_each(|(k, (rows, &g))| {
        with_scratch((dense << b) + planes::table_words(3), 0, |scr, _| {
            let work = View::rows(scr, dense);
            let mut src = View::rows(
                if n == 0 { mem.get() } else { stage.get().wrapping_add((k * dense) << b) },
                dense,
            );
            for l in (3..b).rev() {
                let (class, t) = (planes::class(g >> (l - 3)), [planes::twiddle(g >> (l - 3))]);
                // SAFETY: src has 2^(l + 1) rows or more of all pairs, and work has 2^b.
                unsafe { planes::fold(src, work, 1 << l, pairs, class, &t, 0) };
                src = work
            }
            // SAFETY: b is 3 or more, the table follows the rows in the scratch, and g is below
            // 2^(log_len - 3).
            unsafe {
                planes::tile(
                    [src, work, work],
                    false,
                    pairs,
                    &planes::layers(scr.add(dense << b), 3, 0, g),
                    0..3,
                    0,
                );
            }
            for (i, row) in rows.chunks_mut(c).enumerate() {
                for (k, set) in row.chunks_mut(64).enumerate() {
                    // SAFETY: a row has 64 words for each set of columns, and vectors are plain words.
                    let words =
                        unsafe { core::mem::transmute::<[V; 8], [u64; 64]>(words(work.at(i).add(64 * k))) };
                    set.copy_from_slice(&words[..set.len()])
                }
            }
        })
    });
    out
}
