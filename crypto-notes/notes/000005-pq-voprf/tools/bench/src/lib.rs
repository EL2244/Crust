//! Benchmark registry.
pub use sylvanite_core as sc;

/// One timed call. It returns a checksum of its result, which must be equal on all targets for the first call.
pub type Run = Box<dyn FnMut() -> u64>;
/// A name, and the untimed setup that gives the timed call.
pub type Case = (&'static str, fn() -> Run);

/// Deterministic filler words.
pub fn words(n: usize, seed: u64) -> Vec<u64> {
    let mut s = seed;
    let mut next = || {
        s = s.wrapping_add(0x9e3779b97f4a7c15);
        let z = (s ^ (s >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    };
    (0..n).map(|_| next()).collect()
}

/// A checksum that reads at most 64 words, so that it costs little beside the timed work.
pub fn sum(v: &[u64]) -> u64 {
    let v = std::hint::black_box(v);
    v.iter().step_by(v.len().div_ceil(64).max(1)).fold(0u64, |h, &x| h.rotate_left(7) ^ x)
}

#[path = "../cases/mod.rs"]
mod list;
pub use list::all as cases;

#[cfg(target_arch = "wasm32")]
mod wasm {
    use std::cell::RefCell;
    thread_local!(static RUN: RefCell<Option<crate::Run>> = const { RefCell::new(None) });

    #[unsafe(no_mangle)]
    extern "C" fn count() -> usize {
        crate::cases().len()
    }
    #[unsafe(no_mangle)]
    extern "C" fn name_ptr(i: usize) -> *const u8 {
        crate::cases()[i].0.as_ptr()
    }
    #[unsafe(no_mangle)]
    extern "C" fn name_len(i: usize) -> usize {
        crate::cases()[i].0.len()
    }
    #[unsafe(no_mangle)]
    extern "C" fn setup(i: usize) {
        RUN.set(Some(crate::cases()[i].1()))
    }
    #[unsafe(no_mangle)]
    extern "C" fn run(n: u32) -> u64 {
        RUN.with_borrow_mut(|r| (0..n).fold(0, |_, _| r.as_mut().unwrap()()))
    }
}
