//! In builds for benchmarks (`--cfg fastfrodo_bench`) only: the environment variable
//! `FASTFRODO_VARIANT`, a list of words separated by commas, changes the choice of routines.
//!
//! | Word | Effect |
//! |---|---|
//! | `vnni`, `wino`, `vl` | that variant of the x86-64 products with the `A` of AES |
//! | `inner`, `no-inner` | the interleaved Keccak is on, or off |
//! | `mla` | the aarch64 products with `MLA` |

use super::*;
use crate::keccak::{Keccak, LANES};
use std::sync::OnceLock;

const WORDS: [&str; 6] = ["vnni", "wino", "vl", "inner", "no-inner", "mla"];

#[inline(always)]
fn has(word: &str) -> bool {
    static SET: OnceLock<[bool; WORDS.len()]> = OnceLock::new();
    let set = SET.get_or_init(|| {
        let list = std::env::var("FASTFRODO_VARIANT").unwrap_or_default();
        let given = || list.split(',').filter(|w| !w.is_empty());
        assert!(given().all(|w| WORDS.contains(&w)), "FASTFRODO_VARIANT has an unknown word");
        WORDS.map(|w| given().any(|g| g == w))
    });
    WORDS.iter().zip(set).any(|(w, on)| *w == word && *on)
}

/// The detected choice, changed. The wrappers still refuse a variant that the processor lacks.
pub(super) fn changed(mut form: Form) -> Form {
    match &mut form {
        Form::X86 { aes, ride, .. } => {
            let named = [("vnni", AesForm::Vnni), ("wino", AesForm::Wino), ("vl", AesForm::VnniYmm)];
            if let Some(&(_, variant)) = named.iter().find(|row| has(row.0)) {
                *aes = Runs(variant);
            }
            *ride = (*ride || has("inner")) && !has("no-inner");
        }
        Form::Arm { layout, .. } => {
            if has("mla") {
                *layout = Runs(Layout::Mla);
            }
        }
    }
    form
}

/// The states that a tile is to permute. With `no-inner` they are permuted here, and none is left.
#[inline(always)]
pub(super) fn left_for_tile(states: &mut [u64]) -> &mut [u64] {
    if !has("no-inner") {
        return states;
    }
    let keccak = Keccak::detect();
    states.as_chunks_mut::<LANES>().0.iter_mut().for_each(|state| keccak.f1600(state));
    &mut states[..0]
}
