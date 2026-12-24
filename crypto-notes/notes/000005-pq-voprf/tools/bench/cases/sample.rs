use super::sc::{sample, suites::V192};
use crate::{Case, words};

pub const CASES: &[Case] = &[("gauss V192 lad_r x4096", || {
    let lad = V192.lad_r.steps[..V192.lad_r.len].to_vec();
    let coins = words(sample::gauss_words(&lad, 4096), 1);
    let mut out = vec![0i64; 4096];
    Box::new(move || {
        sample::gauss(&lad, &coins, &mut out);
        std::hint::black_box(&out).iter().step_by(64).fold(0, |h, &x| h.rotate_left(7) ^ x as u64)
    })
})];
