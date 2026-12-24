//! Models of the Keccak routines, and the harnesses that run the permutations of `crate::sha3`
//! against them on any features of the processor.
//!
//! A harness checks that the calls are those of the claims (`kani_calls.rs`), with the words of the
//! tables as FIPS 202 defines them, that their frames are cleared, and that nothing else wrote a
//! state. Two states on aarch64 take two calls. A model checks the extent of the state and the
//! instructions. It has the symbol of its routine, so the call reaches it by that name.

use super::*;
use crate::kernels::kani_model::*;
use crate::sha3::{keccak_detect, permute, permute_pair};
use cpu::Features;

#[cfg(target_arch = "x86_64")]
type Words = [u32; 4];
#[cfg(target_arch = "aarch64")]
type Words = [u32; 1];

/// The capability words of the harness's processor.
static mut WORDS: Words = [0; _];

fn harness_features() -> Features {
    // SAFETY: a harness has one thread.
    Features::from_words(unsafe { WORDS })
}

/// Chooses the features, and gives their words.
fn any_processor() -> Words {
    let words = kani::any();
    // SAFETY: a harness has one thread.
    unsafe { WORDS = words };
    words
}

/// FIPS 202, Algorithms 5 and 6.
pub(crate) const RC: [u64; 24] = {
    let (mut rc, mut register, mut t) = ([0; 24], 1u8, 0);
    while t < 7 * 24 {
        rc[t / 7] |= ((register & 1) as u64) << ((1 << (t % 7)) - 1);
        register = (register << 1) ^ if register & 0x80 == 0 { 0 } else { 0x71 };
        t += 1;
    }
    rc
};

/// The word that a model adds to each lane, so that a harness sees each write.
const MARK: u64 = 1;

fn one(vector: bool, a: *mut u64, rc: *const u64) {
    assert!(!vector || has_vector(harness_features()), "the processor has the routine's instructions");
    mark::<LANES>(a, rc);
}

fn mark<const N: usize>(a: *mut u64, rc: *const u64) {
    assert!(rc == ROUND_CONSTANTS.0.as_ptr(), "the table is the static");
    assert!(writable(a, N as u64), "the state has the extent");
    // SAFETY: the `N` words at `a` are valid.
    let state = unsafe { &mut *a.cast::<[u64; N]>() };
    *state = state.map(|lane| lane.wrapping_add(MARK));
}

/// Checks that the calls were made, and that each lane of `after` was written once.
fn check<const N: usize>(before: &[u64; N], after: &[u64; N]) {
    returned();
    let i: usize = kani::any_where(|i| *i < N);
    assert!(after[i] == before[i].wrapping_add(MARK), "one routine wrote each lane");
}

#[cfg(target_arch = "x86_64")]
fn has_vector(f: Features) -> bool {
    use cpu::x86_64::bit::{W2_AVX512F, W2_AVX512VL};
    f.words()[2] & W2_AVX512F != 0 && f.words()[2] & W2_AVX512VL != 0
}

#[cfg(target_arch = "aarch64")]
fn has_vector(f: Features) -> bool {
    f.sha3()
}

/// The offsets of FIPS 202, Algorithm 2.
#[cfg(target_arch = "x86_64")]
pub(crate) const RHO: [u64; LANES] = {
    let (mut rho, mut x, mut y, mut t) = ([0; LANES], 1, 0, 0);
    while t < 24 {
        rho[x + 5 * y] = (t + 1) * (t + 2) / 2 % 64;
        (x, y, t) = (y, (2 * x + 3 * y) % 5, t + 1);
    }
    rho
};

/// `keccak_pair_counts` of `lean/Spec/X86Statements.lean`.
#[cfg(target_arch = "x86_64")]
const COUNTS: [u64; 80] = {
    let (mut counts, mut i) = ([0; 80], 0);
    while i < 80 {
        let (x, y) = (i / 8 % 5, 1 + 2 * (i / 40) + i / 2 % 2);
        let k = RHO[(x + 3 * y) % 5 + 5 * x];
        counts[i] = if i % 8 < 4 { k } else { 64 - k };
        i += 1;
    }
    counts
};

#[cfg(target_arch = "x86_64")]
mod model {
    use super::*;
    pub(super) use sha3_keccak_f1600_x1_avx512 as vector;

    fn two((): (), a: *mut u64, rc: *const u64, counts: *const u64) {
        assert!(counts == x86_64::pair_counts(), "the table is the static");
        mark::<{ 2 * LANES }>(a, rc);
    }

    models! { "fastfrodo_", one, (a: *mut u64, rc: *const u64):
        sha3_keccak_f1600_x1_scalar = false, sha3_keccak_f1600_x1_avx512 = true
    }
    models! { "fastfrodo_", two, (a: *mut u64, rc: *const u64, counts: *const u64):
        sha3_keccak_f1600_x2_avx2 = ()
    }
}

#[cfg(target_arch = "aarch64")]
mod model {
    use super::*;
    pub(super) use sha3_keccak_f1600_x1_sha3 as vector;

    models! { "fastfrodo_", one, (a: *mut u64, rc: *const u64):
        sha3_keccak_f1600_x1_scalar = false, sha3_keccak_f1600_x1_sha3 = true
    }
}

#[deny(dead_code)]
mod calls {
    use super::*;
    include!("kani_calls.rs");
}

/// Chooses the features, and gives whether the routine for one state is that with vectors.
fn vector_is_chosen() -> bool {
    let words = any_processor();
    #[cfg(target_arch = "x86_64")]
    return has_vector(Features::from_words(words));
    #[cfg(target_arch = "aarch64")]
    return words[0] & cpu::aarch64::bit::SHA3 != 0 && words[0] & cpu::aarch64::bit::NEOVERSE_V == 0;
}

fn model_for(vector: bool) -> *const () {
    if vector { model::vector as *const () } else { model::sha3_keccak_f1600_x1_scalar as *const () }
}

#[kani::proof]
#[kani::unwind(26)]
#[cfg_attr(target_arch = "x86_64", kani::stub(crate::cpu::x86_64::features, harness_features))]
#[cfg_attr(target_arch = "aarch64", kani::stub(crate::cpu::aarch64::features, harness_features))]
fn one_state() {
    let vector = vector_is_chosen();
    let mut a: [u64; LANES] = kani::any();
    let before = a;
    calls::kernel_permute(model_for(vector), &mut a);
    permute(keccak_detect(), &mut a);
    check(&before, &a);
    kani::cover!(vector, "the routine with vectors returns");
    kani::cover!(!vector, "the scalar routine returns");
}

#[cfg(target_arch = "x86_64")]
#[kani::proof]
#[kani::unwind(51)]
#[kani::stub(crate::cpu::x86_64::features, harness_features)]
fn two_states() {
    any_processor();
    let mut a: [u64; 2 * LANES] = kani::any();
    let before = a;
    calls::kernel_permute_pair(&mut a);
    permute_pair(keccak_detect(), &mut a);
    check(&before, &a);
    kani::cover!(true, "the routine returns");
}

#[cfg(target_arch = "aarch64")]
#[kani::proof]
#[kani::unwind(51)]
#[kani::stub(crate::cpu::aarch64::features, harness_features)]
fn two_states() {
    let vector = vector_is_chosen();
    let mut a: [u64; 2 * LANES] = kani::any();
    let before = a;
    a.as_chunks_mut().0.iter_mut().for_each(|state| calls::kernel_permute(model_for(vector), state));
    permute_pair(keccak_detect(), &mut a);
    check(&before, &a);
    kani::cover!(vector, "the routine with vectors returns");
    kani::cover!(!vector, "the scalar routine returns");
}
