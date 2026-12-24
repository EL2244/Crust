//! Nonces at the edge of their test, and the switches of the circuits' build.
use super::*;
use crate::outer::sha_lanes::Trial;
use crate::outer::sha_lanes::Wide;
use crate::outer::simd::K8;
use aggregate_simd::isa::*;
pub use circuits::cheat::*;
use std::sync::Mutex;

/// What the test word of a chosen nonce does.
#[derive(Clone, Copy)]
pub enum Nonce {
    /// It passes, and fails with one more bit.
    Bit,
    /// It passes, and fails with one more eighth of a bit.
    Eighth,
    /// It fails, and passes with one eighth of a bit fewer.
    Short,
}
/// What a run with chosen nonces met.
#[derive(Default)]
pub struct Seen {
    /// For each nonce, the count of words sent before it.
    pub places: Vec<usize>,
    /// Whether a wanted nonce does not exist within its width.
    pub missed: bool,
}
type Want = Box<dyn Fn(usize) -> Option<Nonce> + Send>;
struct Chosen {
    width: fn(usize) -> usize,
    want: Want,
    seen: Seen,
}
static CHOSEN: Mutex<Option<Chosen>> = Mutex::new(None);

/// Runs prove, in which nonce number j under the outer hash is the least of its width that does what want(j) asks.
/// Where want gives nothing, and after a miss, nonces are honest.
pub fn with_nonces<T>(
    width: fn(usize) -> usize,
    want: impl Fn(usize) -> Option<Nonce> + Send + 'static,
    prove: impl FnOnce() -> T,
) -> (T, Seen) {
    *CHOSEN.lock().unwrap() = Some(Chosen { width, want: Box::new(want), seen: Seen::default() });
    let made = prove();
    (made, CHOSEN.lock().unwrap().take().unwrap().seen)
}
pub(super) fn chosen(t: &Trial, grind: usize) -> Option<u64> {
    let mut held = CHOSEN.lock().unwrap();
    let c = held.as_mut()?;
    c.seen.places.push(sent());
    let want = (c.want)(c.seen.places.len() - 1).filter(|_| !c.seen.missed)?;
    let found = search(t, grind, (c.width)(grind), want);
    c.seen.missed = found.is_none();
    found
}

/// The grinding values one eighth of a bit above and below g + 64 e.
fn stricter(grind: usize) -> usize {
    if grind >> 6 == 7 { (grind & 63) + 1 } else { grind + 64 }
}
fn weaker(grind: usize) -> usize {
    if grind < 64 { grind - 1 + 64 * 7 } else { grind - 64 }
}
fn search(t: &Trial, grind: usize, width: usize, want: Nonce) -> Option<u64> {
    let g = grind & 63;
    match want {
        Nonce::Bit => least(t, width, (g + 1, 1 << g), |w| passes(w, grind)),
        Nonce::Eighth => least(t, width, (g, 0), |w| passes(w, grind) && !passes(w, stricter(grind))),
        Nonce::Short if grind < 64 => least(t, width, (g, 1 << (g - 1)), |w| passes(w, weaker(grind))),
        Nonce::Short => least(t, width, (g, 0), |w| !passes(w, grind) && passes(w, weaker(grind))),
    }
}
/// The least nonce below 2^width whose test word holds the pattern in its low bits, and which keep accepts.
fn least(
    t: &Trial,
    width: usize,
    (bits, pattern): (usize, u64),
    keep: impl Fn(u64) -> bool + Sync,
) -> Option<u64> {
    let (spread, m, p) = (t.spread(&Wide), K8::splat(mask(bits)), K8::splat(pattern));
    least_hit_below(bits, BATCH, 1 << width, |b| {
        let mut n = K8::from_array(crate::outer::arr::from_fn(|i| b * BATCH + i as u64));
        for at in (b * BATCH..(b + 1) * BATCH).step_by(8) {
            let mut hit = _mm512_testn_epi64_mask(_mm512_xor_si512(t.word(&Wide, &spread, n).0, p.0), m.0);
            while hit != 0 {
                let nonce = at + hit.trailing_zeros() as u64;
                if keep(trial_word(t, nonce)) {
                    return Some(nonce);
                }
                hit &= hit - 1
            }
            n = K8(_mm512_add_epi64(n.0, _mm512_set1_epi64(8)))
        }
        None
    })
}
