//! The prover's grinding (aggregate-proof-system.md, section 2, Grind, and section 3, Nonces), with the transcript of
//! the circuits crate's module of the same name.
use crate::outer::field::E;
use crate::outer::keccak::p12;
pub use circuits::outer::transcript::*;

#[cfg(all(feature = "cheat", any(feature = "wide", feature = "small")))]
pub mod cheat;

/// The least nonce below end that passes the grinding value under the outer hash.
#[cfg(any(feature = "wide", feature = "small"))]
fn least_nonce(t: &crate::outer::sha_lanes::Trial, grind: usize, end: u64) -> Option<u64> {
    #[cfg(feature = "cheat")]
    if let Some(n) = cheat::chosen(t, grind) {
        return Some(n);
    }
    grind_trials_eighths(t, grind, end)
}
/// The nonces that the category 3 form's prover tries: 32 times the mean count. The nonce is a whole word, so no check
/// reads this bound; it caps the work of an honest prover.
#[cfg(any(feature = "wide", feature = "small"))]
fn most_trials(grind: usize) -> u64 {
    let all = (1u128 << ((grind & 63) + 13)).div_ceil(EIGHTHS[grind >> 6].into());
    all.try_into().unwrap_or(u64::MAX)
}

/// The prover's grinding.
pub trait ProverGrind {
    /// Pow(deg) before a round's challenges: a whole nonce word in the category 3 form (two-layer-variants.md, section
    /// 2), a nonce packed into the block in the outer proof, and nothing in the inner format.
    fn pow(&mut self, deg: usize);
    /// pow(deg), then a challenge.
    fn chal_d(&mut self, deg: usize) -> E;
    /// Grind: finds and sends the least nonce that passes, and returns it. Under the outer hash it sets failed if none
    /// of the nonces that it tries passes.
    fn grind(&mut self, bits: usize) -> u64;
    /// Nonce of the outer proof: the least nonce of its width that passes is absorbed and packed into the block. If
    /// none passes, failed is set.
    fn nonce(&mut self, grind: usize);
}
#[cfg(any(feature = "wide", feature = "small"))]
impl ProverGrind for Prover {
    fn pow(&mut self, deg: usize) {
        if self.d.is_level3() {
            self.grind(level3_pow_bits(deg));
        } else if self.d.is_outer() {
            self.nonce(outer_pow(deg))
        }
    }
    fn nonce(&mut self, grind: usize) {
        let t = self.d.trial().expect("a keyed transcript");
        let width = nonce_width(grind);
        let found = least_nonce(&t, grind, 1 << width);
        let n = found.unwrap_or(0);
        self.failed |= found.is_none();
        self.pack_nonce(n, width);
        self.d.absorb(n);
        self.d.grind_ok(grind);
    }
    fn chal_d(&mut self, deg: usize) -> E {
        self.pow(deg);
        self.chal()
    }
    fn grind(&mut self, bits: usize) -> u64 {
        if bits == 0 {
            return 0;
        }
        if let Some(t) = self.d.trial() {
            let found = least_nonce(&t, bits, most_trials(bits));
            let n = found.unwrap_or(0);
            self.failed |= found.is_none();
            self.send(&[n]);
            self.d.grind_ok(bits);
            return n;
        }
        let (st, pos) = self.d.grind_input();
        let n = grind_search(&st, pos, bits);
        self.send(&[n]);
        let ok = self.d.grind_ok(bits);
        debug_assert!(ok);
        n
    }
}

/// The least n for which lane 0 of p12 of st, with lane pos set to n, has its low bits zero; eight at a time and in
/// parallel.
pub fn grind_search(st: &[u64; 25], pos: usize, bits: usize) -> u64 {
    let g = crate::outer::keccak8::Grind8::new(st, pos);
    let m = mask(bits & 63);
    let try_batch = move |b: u64| {
        let (mut from, end) = (b * BATCH, (b + 1) * BATCH);
        while from < end {
            let n = g.first(m, from, (end - from).next_multiple_of(8)).filter(|&n| n < end)?;
            let mut s = *st;
            s[pos] = n;
            if bits < 64 || passes(p12(s)[0], bits) {
                return Some(n);
            }
            from = n + 1;
        }
        None
    };
    least_hit(bits & 63, BATCH, try_batch)
}

/// Under the outer hash: the least nonce whose test word ends in bits zero bits, eight at a time and in parallel.
pub fn grind_trials(t: &crate::outer::sha_lanes::Trial, bits: usize) -> u64 {
    grind_trials_on(&crate::outer::sha_lanes::Wide, t, bits)
}
/// The test word of one nonce.
fn trial_word(t: &crate::outer::sha_lanes::Trial, nonce: u64) -> u64 {
    let f = crate::outer::sha_lanes::Single;
    t.word(&f, &t.spread(&f), nonce)
}
/// The least nonce below end whose test word passes the grinding value grind (passes).
pub fn grind_trials_eighths(t: &crate::outer::sha_lanes::Trial, grind: usize, end: u64) -> Option<u64> {
    grind_eighths_on(&crate::outer::sha_lanes::Wide, t, grind, end)
}
/// grind_trials_eighths on a given form of SHA-512. A proof has some two hundred short searches, where each thread's
/// last batch is a large part of the work, so those take small batches.
fn grind_eighths_on<S>(f: &S, t: &crate::outer::sha_lanes::Trial, grind: usize, end: u64) -> Option<u64>
where
    S: crate::outer::sha_lanes::Blocks<V = crate::outer::simd::K8> + Sync,
{
    let bits = grind & 63;
    let batch = if bits <= 20 { SHORT_BATCH } else { BATCH };
    search_trials(f, t, (bits, batch, end), |n| grind < 64 || passes(trial_word(t, n), grind))
}
/// grind_trials on a given form of SHA-512.
pub fn grind_trials_on<S>(f: &S, t: &crate::outer::sha_lanes::Trial, bits: usize) -> u64
where
    S: crate::outer::sha_lanes::Blocks<V = crate::outer::simd::K8> + Sync,
{
    assert!(bits < 64, "grinding under SHA-512 takes whole bits only");
    search_trials(f, t, (bits, BATCH, u64::MAX), |_| true).expect("a nonce among all words")
}
/// The least nonce below end whose test word ends in bits zero bits and that keep accepts, tried in batches of batch.
fn search_trials<S>(
    f: &S,
    t: &crate::outer::sha_lanes::Trial,
    (bits, batch, end): (usize, u64, u64),
    keep: impl Fn(u64) -> bool + Sync,
) -> Option<u64>
where
    S: crate::outer::sha_lanes::Blocks<V = crate::outer::simd::K8> + Sync,
{
    use crate::outer::simd::K8;
    use aggregate_simd::isa::*;
    let (t, spread, m, keep) = (*t, t.spread(f), K8::splat(mask(bits)), &keep);
    least_hit_below(bits, batch, end, move |b| {
        let mut n = K8::from_array(crate::outer::arr::from_fn(|i| b * batch + i as u64));
        for at in (b * batch..(b + 1) * batch).step_by(8) {
            let mut hit = _mm512_testn_epi64_mask(t.word(f, &spread, n).0, m.0);
            while hit != 0 {
                let nonce = at + hit.trailing_zeros() as u64;
                if keep(nonce) {
                    return Some(nonce);
                }
                hit &= hit - 1
            }
            n = K8(_mm512_add_epi64(n.0, _mm512_set1_epi64(8)))
        }
        None
    })
}

/// Nonces in one batch of a long search.
const BATCH: u64 = 1024;
/// Nonces in one batch of a short search.
const SHORT_BATCH: u64 = 64;
/// The least hit of a search for bits zero bits; try_batch(b) gives the least hit among the nonces of batch b.
fn least_hit(bits: usize, batch: u64, try_batch: impl Fn(u64) -> Option<u64> + Sync + Clone) -> u64 {
    least_hit_below(bits, batch, u64::MAX, try_batch).expect("a nonce among all words")
}
/// The least hit if it lies below end. No batch that starts at end or later is tried.
fn least_hit_below(
    bits: usize,
    batch: u64,
    end: u64,
    try_batch: impl Fn(u64) -> Option<u64> + Sync + Clone,
) -> Option<u64> {
    use rayon::prelude::*;
    let batches = end.div_ceil(batch);
    if bits <= 9 {
        return (0..batches).find_map(try_batch).filter(|&n| n < end);
    }
    // Batches are handed out in increasing order and none is started above a hit, so every batch below the least hit is
    // scanned. A task stops at the first batch above the best hit that it has seen.
    use core::sync::atomic::AtomicU64;
    use core::sync::atomic::Ordering::Relaxed;
    /// A word alone on its cache lines, so that the tasks do not contend for it.
    #[repr(align(128))]
    struct Apart(AtomicU64);
    let (Apart(next), Apart(best)) = &(Apart(AtomicU64::new(0)), Apart(AtomicU64::new(u64::MAX)));
    (0..rayon::current_num_threads()).into_par_iter().with_max_len(1).for_each(|_| {
        let (try_batch, mut b) = (try_batch.clone(), next.fetch_add(1, Relaxed));
        while b < batches && b * batch <= best.load(Relaxed) {
            if let Some(n) = try_batch(b) {
                best.fetch_min(n, Relaxed);
            }
            b = next.fetch_add(1, Relaxed)
        }
    });
    Some(best.load(Relaxed)).filter(|&n| n < end)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn least_grinding_nonce() {
        let s: [u64; 25] = core::array::from_fn(|l| (l as u64 + 3).wrapping_mul(0xd6e8_feb8_6659_fd93));
        let low = |n: u64| {
            let mut t = s;
            t[16] = n;
            p12(t)[0] & 0xff
        };
        let n = grind_search(&s, 16, 8);
        assert_eq!(low(n), 0);
        assert!((0..n).all(|m| low(m) != 0));
    }
    /// Searches of more than nine bits run on all threads, and still give the least nonce.
    #[test]
    fn least_nonce_on_any_pool() {
        for seed in 0..12u64 {
            let s: [u64; 25] =
                core::array::from_fn(|l| (l as u64 + 99 * seed).wrapping_mul(0xd6e8_feb8_6659_fd93));
            let hit = |n: &u64| {
                let mut t = s;
                t[16] = *n;
                p12(t)[0] & 0xfff == 0
            };
            let least = (0..).find(hit).unwrap();
            for threads in [1, 5] {
                let pool = rayon::ThreadPoolBuilder::new().num_threads(threads).build().unwrap();
                assert_eq!(pool.install(|| grind_search(&s, 16, 12)), least)
            }
        }
        // The later of two hits is found first, and the search keeps the earlier one.
        let pool = rayon::ThreadPoolBuilder::new().num_threads(4).build().unwrap();
        let slow_first = |b: u64| {
            std::thread::sleep(core::time::Duration::from_millis(if b == 1 { 60 } else { 20 * (b / 3) }));
            (b == 1 || b == 2 || b == 3).then_some(64 * b)
        };
        assert_eq!(pool.install(|| least_hit(12, 64, slow_first)), 64);
        assert_eq!(pool.install(|| least_hit_below(12, 64, 64, slow_first)), None)
    }
}
