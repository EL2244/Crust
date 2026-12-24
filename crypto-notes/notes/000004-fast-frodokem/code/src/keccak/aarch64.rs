//! Keccak-f\[1600\] on one state: in general registers, or in vector registers with the SHA-3
//! instructions.
//!
//! `frodo/asm/gen_frodo_aarch64.py` writes the assembly. `_CORRECT` and `_SAFE` of `lean/Challenge.lean`
//! say of the bytes of each routine: a call leaves in the 200 bytes at `a` what `keccak_f` of
//! `lean/Spec/Keccak.lean` makes of those that were there, and its loads, stores and branches are in
//! bounds and the same for any two states.
//!
//! Each function clears the frame, which holds the caller's registers, and the general registers,
//! which hold lanes. Vector registers are left to the caller's `secret::Operation`.

#![allow(unsafe_code, reason = "the raw routines")]

use super::{LANES, ROUND_CONSTANTS};
use crate::cpu::aarch64::{Features, Sha3};
use crate::kernels::scrub;

/// Bytes of stack that the routines take.
const SCALAR_FRAME: usize = 128;
const SHA3_FRAME: usize = 64;

mod raw {
    crate::kernels::carry!(
        "fastfrodo_sha3_keccak_f1600_x1_scalar",
        "asm/aarch64/sha3_keccak_f1600_x1_scalar.s"
    );
    crate::kernels::carry!(
        "fastfrodo_sha3_keccak_f1600_x1_sha3",
        "asm/aarch64/sha3_keccak_f1600_x1_sha3.s"
    );
    unsafe extern "C" {
        #[cfg_attr(kani, link_name = "fastfrodo_sha3_keccak_f1600_x1_scalar")]
        #[cfg_attr(not(kani), link_name = "fastfrodo_sha3_keccak_f1600_x1_scalar_entry")]
        pub(super) fn scalar(a: *mut u64, rc: *const u64);
        #[cfg_attr(kani, link_name = "fastfrodo_sha3_keccak_f1600_x1_sha3")]
        #[cfg_attr(not(kani), link_name = "fastfrodo_sha3_keccak_f1600_x1_sha3_entry")]
        pub(super) fn sha3(a: *mut u64, rc: *const u64);
    }
}

/// Whether to take the SHA-3 instructions. One port runs them on Neoverse V1 and V2; V3 was not timed.
#[inline]
pub(super) const fn sha3_is_faster(cpu: Features) -> bool {
    cpu.sha3() && !cpu.is_neoverse_v()
}

// SAFETY, of both calls: `a` is an exclusively borrowed array of 25 words, so it is apart from the
// code, the frame and the table, which is a static of the 24 round constants. The routines keep to
// the calling convention.

#[inline(always)]
pub(super) fn keccak_f1600(a: &mut [u64; LANES]) {
    // SAFETY: above. The routine has instructions of the base architecture alone.
    unsafe { raw::scalar(a.as_mut_ptr(), ROUND_CONSTANTS.0.as_ptr()) };
    scrub::below_stack_pointer::<{ scrub::frame_depth(SCALAR_FRAME) }>();
    scrub::scratch_registers();
}

#[inline(always)]
pub(super) fn keccak_f1600_sha3(_cpu: Sha3, a: &mut [u64; LANES]) {
    // SAFETY: above. The token proves that the processor has the instructions.
    unsafe { raw::sha3(a.as_mut_ptr(), ROUND_CONSTANTS.0.as_ptr()) };
    scrub::below_stack_pointer::<{ scrub::frame_depth(SHA3_FRAME) }>();
    scrub::scratch_registers();
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sha3::portable;
    use crate::testkit::child::note_unexercised;
    use crate::testkit::guarded::GuardedRegion;
    use crate::testkit::linked::assert_linked_bytes;
    use crate::testkit::registers::{assert_keeps_convention, general_after};
    use crate::testkit::rng::TestRng;
    use crate::testkit::zeros::zeros_at_deepest;

    type Raw = unsafe extern "C" fn(*mut u64, *const u64);

    /// The routines that this processor runs: the symbol, the function around it, and the frame.
    fn routines() -> Vec<(Raw, fn(&mut [u64; LANES]), usize)> {
        let mut all: Vec<(Raw, fn(&mut _), _)> = vec![(raw::scalar, |a| keccak_f1600(a), SCALAR_FRAME)];
        match Sha3::get() {
            Some(_) => all.push((raw::sha3, |a| keccak_f1600_sha3(Sha3::get().unwrap(), a), SHA3_FRAME)),
            None => note_unexercised("the SHA-3 instructions", "the permutation with them"),
        }
        all
    }

    #[test]
    fn linked_bytes_are_the_proved_ones() {
        let routines = [
            ("fastfrodo_sha3_keccak_f1600_x1_scalar", raw::scalar as *const ()),
            ("fastfrodo_sha3_keccak_f1600_x1_sha3", raw::sha3 as *const ()),
        ];
        // SAFETY: the addresses are those of the routines that this module links.
        unsafe { assert_linked_bytes(&routines, |symbol| symbol.starts_with("fastfrodo_sha3_")) };
    }

    #[test]
    fn agree_with_the_plain_permutation() {
        for (_, permute, _) in routines() {
            let check = |state: [u64; LANES]| {
                let (mut got, mut want) = (state, state);
                permute(&mut got);
                portable::keccak_f1600(&mut want);
                assert_eq!(got, want, "{state:x?}");
            };
            let mut rng = TestRng::from_env_or(1);
            for _ in 0..12_000 {
                check(core::array::from_fn(|_| rng.next_u64()));
            }
            check([0; LANES]);
            check([u64::MAX; LANES]);
            for bit in 0..64 * LANES {
                let mut state = [0; LANES];
                state[bit / 64] = 1 << (bit % 64);
                check(state);
            }
        }
    }

    /// The state and the constants each lie against a guard page, on one side and on the other.
    #[test]
    fn stay_inside_their_arrays() {
        let (mut first, mut second) = (GuardedRegion::with_capacity(200), GuardedRegion::with_capacity(192));
        let mut want = [0; LANES];
        portable::keccak_f1600(&mut want);
        for (routine, _, _) in routines() {
            for before in [false, true] {
                let a = if before { first.before_guard(200) } else { first.after_guard(200) };
                let rc = if before { second.before_guard(192) } else { second.after_guard(192) };
                a.fill(0);
                rc.copy_from_slice(ROUND_CONSTANTS.0.map(u64::to_le_bytes).as_flattened());
                // SAFETY: two separate arrays of the lengths that the routine takes, aligned to 8.
                unsafe { routine(a.as_mut_ptr().cast(), rc.as_ptr().cast()) };
                assert_eq!(a, want.map(u64::to_le_bytes).as_flattened());
            }
        }
    }

    #[test]
    fn keep_the_calling_convention() {
        let mut a = [0x5a5a_3c3c_a5a5_c3c3u64; LANES];
        let args = [a.as_mut_ptr() as u64, ROUND_CONSTANTS.0.as_ptr() as u64, 0, 0, 0, 0, 0, 0];
        for (routine, _, frame) in routines() {
            // SAFETY: as in the functions above.
            unsafe { assert_keeps_convention("keccak", routine as *const (), args, frame) };
        }
    }

    /// The frames hold registers of the caller, so those of the vector file are made nonzero.
    #[test]
    fn the_frames_are_cleared() {
        if cfg!(debug_assertions) {
            return;
        }
        let zeros = |call: &mut dyn FnMut()| {
            zeros_at_deepest(&mut || {
                macro_rules! fill {
                    () => {
                        // SAFETY: register-only; every register written is declared clobbered.
                        unsafe {
                            core::arch::asm!(
                                ".irp r, 8, 9, 10, 11, 12, 13, 14, 15", "movi v\\r\\().16b, #0x5a", ".endr",
                                out("v8") _, out("v9") _, out("v10") _, out("v11") _,
                                out("v12") _, out("v13") _, out("v14") _, out("v15") _,
                            );
                        }
                    };
                }
                fill!();
                call();
                fill!(); // no tail call, which would restore them first
            })
        };
        let mut a = [0x5a5a_3c3c_a5a5_c3c3; LANES];
        for (routine, permute, frame) in routines() {
            // SAFETY: as in the functions above.
            let left = zeros(&mut || unsafe { routine(a.as_mut_ptr(), ROUND_CONSTANTS.0.as_ptr()) });
            assert!(left < 8, "control");
            assert!(zeros(&mut || permute(&mut a)) >= frame);
        }
    }

    #[test]
    fn the_general_registers_do_not_depend_on_the_state() {
        let mut a = [0; LANES];
        let mut twice = |call: &mut dyn FnMut(&mut [u64; LANES])| {
            [(); 2].map(|()| general_after(&mut || call(&mut a)))
        };
        for (routine, mut permute, _) in routines() {
            // SAFETY: as in the functions above.
            let [first, second] =
                twice(&mut |a| unsafe { routine(a.as_mut_ptr(), ROUND_CONSTANTS.0.as_ptr()) });
            assert_ne!(first, second, "control");
            let [first, second] = twice(&mut permute);
            assert_eq!(first, second);
        }
    }
}
