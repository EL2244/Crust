//! Helpers that the tests share.
#![allow(dead_code, reason = "each test file uses a part")]
use flat_verify::Runner;
use flat_verify::e::E;
use flat_verify::fp::Fp;
use flat_verify::fq::F;
use shake::ExtendableOutput;
use shake::Update;
use shake::XofReader;
use std::array::from_fn;

/// A small generator of test values.
pub struct Random(pub u64);
impl Random {
    pub fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
    pub fn eight(&mut self) -> [u64; 8] {
        from_fn(|_| self.word())
    }
    pub fn bytes<const N: usize>(&mut self) -> [u8; N] {
        from_fn(|_| self.word() as u8)
    }
    pub fn e(&mut self) -> E {
        E(from_fn(|_| self.word()))
    }
    pub fn f(&mut self) -> F {
        F::from_draw(&from_fn(|_| self.word()))
    }
    pub fn fp(&mut self) -> Fp {
        Fp::from_words(&from_fn(|_| self.word()))
    }
    pub fn fs(&mut self, n: usize) -> Vec<F> {
        (0..n).map(|_| self.f()).collect()
    }
    pub fn fps(&mut self, n: usize) -> Vec<Fp> {
        (0..n).map(|_| self.fp()).collect()
    }
}
/// A word that depends on x alone.
pub fn mix(x: u64) -> u64 {
    Random(x.wrapping_mul(0x9e37_79b9_7f4a_7c15)).word()
}
/// The first n bytes of SHAKE256, from an outside crate.
pub fn shake256(input: &[u8], n: usize) -> Vec<u8> {
    let (mut x, mut out) = (shake::Shake256::default(), vec![0; n]);
    x.update(input);
    x.finalize_xof().read(&mut out);
    out
}
/// The first n bytes of SHAKE128, from an outside crate.
pub fn shake128(input: &[u8], n: usize) -> Vec<u8> {
    let (mut x, mut out) = (shake::Shake128::default(), vec![0; n]);
    x.update(input);
    x.finalize_xof().read(&mut out);
    out
}
/// Strings of the length of a key. Each decodes as a key.
pub fn keys(n: usize) -> Vec<[u8; 1952]> {
    (0..n).map(|i| Random(i as u64).bytes()).collect()
}
/// The element a + X b of F'.
pub fn pair([a, b]: [u64; 2]) -> Fp {
    Fp(from_fn(|t| [a, b].get(t).copied().unwrap_or(0)))
}
pub fn bytes(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}
pub fn panics<T>(f: impl FnOnce() -> T) -> bool {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).is_err()
}
/// A runner on eight threads, under feature threads.
pub struct Threads;
impl Runner for Threads {
    #[cfg(feature = "threads")]
    fn map<T: Send>(&self, jobs: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
        let part = |t: usize| (t..jobs).step_by(8).map(|i| (i, f(i))).collect::<Vec<_>>();
        let mut all: Vec<(usize, T)> = std::thread::scope(|s| {
            let running: Vec<_> = (0..8).map(|t| s.spawn(move || part(t))).collect();
            running.into_iter().flat_map(|h| h.join().unwrap()).collect()
        });
        all.sort_by_key(|x| x.0);
        all.into_iter().map(|x| x.1).collect()
    }
}
