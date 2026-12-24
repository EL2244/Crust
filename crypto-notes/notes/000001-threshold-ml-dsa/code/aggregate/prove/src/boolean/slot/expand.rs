//! The prover's part of the block circuit of specs/unregistered-keys.md, section 4, which runs ExpandA.
//! It fills the words of many blocks of each slot, eight slots side by side in one vector.
//! The unit states come from Keccak rounds, and the block's steps then define the working and output words.
use crate::boolean::circuit::*;
use crate::boolean::keccak;
use crate::boolean::simd::*;
use crate::boolean::witness::sel8;
pub use circuits::boolean::slot::expand::*;
use rayon::prelude::*;

/// The most slots of one task, so that its stores to one word of the witness fill eight cache lines in a row.
const SLOTS: usize = 64;
/// The most groups of eight slots in one task.
const GROUPS: usize = SLOTS / 8;

/// The block's steps on a short list of words that stays in the cache.
/// The list holds the stream words, then the working words, then the output words.
struct Short {
    /// The block's steps, with each word renamed by its place in the list.
    steps: Vec<Step>,
    /// The block's word at each place of the list.
    words: Vec<usize>,
    /// The count of stream words at the head of the list.
    stream: usize,
}
impl Short {
    /// Renames the block's steps onto the list, and panics on a word or bit that lies outside it.
    fn new(block: &Block) -> Self {
        let stream = (24 * DRAWS).div_ceil(64);
        let words: Vec<usize> = (0..stream)
            .map(stream_word)
            .chain(block.work.iter().copied())
            .chain(OUT..OUT + OUT_WORDS)
            .collect();
        let mut place = vec![u32::MAX; 32 << TL];
        // Only the stream words are state words. The words past the stream get streaming stores, as the
        // states do, so no word may appear twice.
        for (i, j) in words.iter().enumerate() {
            let state = j >> TL < 25 && j % (1 << TL) < 24 * UNITS;
            assert!(place[*j] == u32::MAX && state == (i < stream), "a word of the block is written twice");
            place[*j] = i as u32
        }
        // `solve` runs between streaming stores and their fence, so what could panic there is refused here.
        let at = |j: u32| {
            Some(place[j as usize]).filter(|x| *x != u32::MAX).expect("a step names a word outside the list")
        };
        let bit_of = |b: u8| Some(b).filter(|b| *b < 64).expect("a step names a bit outside its word");
        let expr = |e: &WordExpr| WordExpr {
            konst: e.konst,
            terms: (e.terms.iter())
                .map(|t| match *t {
                    Term::Rot { word, mask, rot } => Term::Rot { word: at(word), mask, rot },
                    Term::Spread { word, bit, mask } => {
                        Term::Spread { word: at(word), bit: bit_of(bit), mask }
                    }
                })
                .collect(),
        };
        let step = |s: &Step| Step {
            a: expr(&s.a),
            b: expr(&s.b),
            r: expr(&s.r),
            defines: match &s.defines {
                Defines::Bits(to) => {
                    Defines::Bits(to.iter().map(|&(w, m, r)| (at(w), m, bit_of(r))).collect())
                }
                &Defines::Sums { word, before, mask } => {
                    Defines::Sums { word: at(word), before: before.map(at), mask }
                }
                Defines::Nothing => Defines::Nothing,
            },
        };
        Self { steps: block.steps.iter().map(step).collect(), words, stream }
    }
    /// Runs the steps on eight slots whose defined words are zero at the start.
    /// Returns the mask of slots in which a check step gave a value other than zero.
    fn solve(&self, z: &mut [V], on: V) -> u8 {
        let and = _mm512_and_si512;
        let eval = |e: &WordExpr, z: &[V]| {
            e.terms.iter().fold(and(splat(e.konst), on), |a, t| match *t {
                Term::Rot { word, mask, rot } => {
                    xor(a, _mm512_rolv_epi64(and(z[word as usize], splat(mask)), splat(rot as u64)))
                }
                Term::Spread { word, bit, mask } => _mm512_mask_xor_epi64(
                    a,
                    _mm512_test_epi64_mask(z[word as usize], splat(1 << bit)),
                    a,
                    splat(mask),
                ),
            })
        };
        let mut failed = 0;
        for s in &self.steps {
            let v = xor(and(eval(&s.a, z), eval(&s.b, z)), eval(&s.r, z));
            match &s.defines {
                Defines::Bits(to) => {
                    for &(w, mask, rot) in to {
                        let back = _mm512_rolv_epi64(v, splat((64 - rot as u64) % 64));
                        z[w as usize] = xor(z[w as usize], and(back, splat(mask)))
                    }
                }
                &Defines::Sums { word, before, mask } => {
                    let first = before.map_or(v, |w| xor(v, _mm512_srlv_epi64(z[w as usize], splat(63))));
                    let sums = (0..6).fold(first, |x, i| xor(x, _mm512_sllv_epi64(x, splat(1 << i))));
                    z[word as usize] = and(sums, splat(mask))
                }
                Defines::Nothing => failed |= _mm512_test_epi64_mask(v, v),
            }
        }
        failed
    }
}

/// The words of a block that `fill_blocks` writes: the unit states, the working words and the output words.
pub fn written(block: &Block) -> impl Iterator<Item = usize> {
    let states = (0..25).flat_map(|l| (0..24 * UNITS).map(move |t| word(l, t)));
    states.chain(block.work.iter().copied()).chain(OUT..OUT + OUT_WORDS)
}
/// Writes the unit states, working words and output words of the first `blocks` blocks of each slot.
/// It covers the slots below `w.span()` and reads rho and the word `D`, which the caller writes first.
/// Word `j` of block `b` is word `(j >> TL) 2^tl + 2^TL b + j mod 2^TL` of the slot.
/// Returns, in rising order, the slots below `w.active` in which a check of some block failed.
pub fn fill_blocks(block: &Block, w: &mut Witness, blocks: usize) -> Vec<usize> {
    crate::boolean::shape::assert_fits(w);
    assert!(
        w.log_words >= TL + 5 && blocks <= 1 << (w.log_words - TL - 5),
        "the blocks lie outside the witness"
    );
    let short = Short::new(block);
    assert!(short.words.iter().all(|j| *j < 32 << TL));
    let (n, tl, active, threads) = (w.n, w.log_words - 5, w.active, rayon::current_num_threads());
    // Where the tasks are few for the pool, each task takes half as many slots.
    let groups = if blocks * w.span() / SLOTS < 4 * threads { GROUPS / 2 } else { GROUPS };
    let parts = w.span() / (8 * groups);
    let p = SyncPtr(w.data.as_mut_ptr());
    let failed: Vec<(usize, u64)> = (0..blocks * parts)
        .into_par_iter()
        .with_max_len((blocks * parts / (8 * threads)).max(1))
        .map_init(
            || Buf::<V>::pooled(groups * short.words.len()),
            |z, task| {
                let (b, first) = (task / parts, task % parts * 8 * groups);
                // SAFETY: `j` is below `32 << TL`. It is a constant of the block, or an entry of the list
                // that is asserted above. `b` is below `2^(tl - TL)`, so the word index is below
                // `2^log_words`. `first + 8 g + 8` is at most `w.span()`, which is at most `2^n`, and
                // `assert_fits` gives the data `2^(n + log_words)` words. Each task touches only its own
                // block in its own slots. The address is a multiple of 64 bytes. The data is page aligned,
                // and `first + 8 g` is a multiple of 8. A task exists only if `w.span()` is at least
                // `8 groups`, which is at least 32. So `n` is at least 5, and the word index times `2^n` is a
                // multiple of 8 too.
                let at = |j: usize, g: usize| unsafe {
                    p.get().add((((j >> TL << tl) + (b << TL) + (j & ((1 << TL) - 1))) << n) + first + 8 * g)
                };
                let on: [V; GROUPS] = core::array::from_fn(|g| sel8(active, first + 8 * g));
                let state = &mut [[zero(); 25]; GROUPS][..groups];
                for (g, s) in state.iter_mut().enumerate() {
                    for l in 0..5 {
                        // SAFETY: as for `at`.
                        s[l] = unsafe { load(at(RHO + l, g)) }
                    }
                    // SHAKE128 padding of the 34 input bytes (rho and two bytes of `D`) at a rate of 168
                    // bytes, in live slots.
                    s[4] = xor(s[4], _mm512_and_si512(splat(0x1f << 16), on[g]));
                    s[20] = _mm512_and_si512(splat(0x80 << 56), on[g]);
                }
                z.fill(zero());
                let len = short.words.len();
                for t in 0..24 * UNITS {
                    for (g, s) in state.iter_mut().enumerate() {
                        *s = keccak::round8m(s, keccak::RC[t % 24], on[g]);
                        for (l, x) in s.iter().enumerate() {
                            // SAFETY: as for `at`.
                            unsafe { _mm512_stream_si512(at(word(l, t), g) as *mut V, *x) }
                        }
                        // After each unit of 24 rounds, its first 21 lanes are the next words of the stream.
                        if t % 24 == 23 {
                            let (from, to) = (21 * (t / 24), short.stream.min(21 * (t / 24 + 1)));
                            z[g * len + from..g * len + to].copy_from_slice(&s[..to - from])
                        }
                    }
                }
                let failed = z
                    .chunks_mut(len)
                    .zip(on)
                    .enumerate()
                    .fold(0, |f, (g, (z, on))| f | (short.solve(z, on) as u64) << (8 * g));
                for (i, j) in short.words.iter().enumerate().skip(short.stream) {
                    for g in 0..groups {
                        // SAFETY: as for `at`.
                        unsafe { _mm512_stream_si512(at(*j, g) as *mut V, z[g * len + i]) }
                    }
                }
                // The fence orders the streamed stores before the caller's reads.
                // SAFETY: `_mm_sfence` has no precondition.
                #[allow(unused_unsafe)]
                unsafe {
                    _mm_sfence()
                };
                (first, failed)
            },
        )
        .collect();
    let mut over = vec![false; 1 << n];
    for (first, f) in failed.into_iter().filter(|x| x.1 != 0) {
        (0..8 * groups).for_each(|i| over[first + i] |= f >> i & 1 == 1)
    }
    (0..active.min(1 << n)).filter(|i| over[*i]).collect()
}
