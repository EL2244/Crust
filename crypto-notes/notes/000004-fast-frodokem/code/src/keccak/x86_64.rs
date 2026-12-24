//! Keccak-f\[1600\] at the crate's floor on x86-64: one state in general registers, and two states
//! with AVX2.
//!
//! `keccak/asm/gen_sha3_keccak_x86_64.py` writes the assembly. `_CORRECT` and `_SAFE` of
//! `lean/Challenge.lean` say of the bytes of each routine: a call leaves at `a` what `keccak_f` of
//! `lean/Spec/Keccak.lean` makes of each state that was there, and its loads, stores and branches are
//! in bounds and the same for any states.

#![allow(unsafe_code, reason = "the raw routines")]

use super::{LANES, ROUND_CONSTANTS};
use crate::kernels::{address, call};
use crate::kernels::{Table, scrub};

/// Bytes of stack that the routines take.
const SCALAR_FRAME: usize = 256;
const PAIR_FRAME: usize = 832;

/// `keccak_pair_counts` of `lean/Spec/X86Statements.lean`: for each lane of rows 1 and 3 after pi, the
/// count of its rotation twice and that of the lane of the next row twice, then 64 less each.
static PAIR_COUNTS: Table<u64, 80> = {
    const RHO: [u64; 20] = [28, 20, 3, 45, 61, 1, 6, 25, 8, 18, 27, 36, 10, 15, 56, 62, 55, 39, 41, 2];
    let mut table = [0; 80];
    let mut i = 0;
    while i < 80 {
        let count = RHO[i / 8 % 5 + 5 * (2 * (i / 40) + i / 2 % 2)];
        table[i] = if i % 8 < 4 { count } else { 64 - count };
        i += 1;
    }
    Table(table)
};

mod raw {
    core::arch::global_asm!(
        r#".pushsection .text.fastfrodo_sha3_keccak_f1600_x1_scalar,"ax",@progbits"#,
        include_str!("asm/x86_64/sha3_keccak_f1600_x1_scalar.s"),
        ".popsection",
        r#".pushsection .text.fastfrodo_sha3_keccak_f1600_x2_avx2,"ax",@progbits"#,
        include_str!("asm/x86_64/sha3_keccak_f1600_x2_avx2.s"),
        ".popsection",
        options(att_syntax, raw)
    );
    unsafe extern "C" {
        #[link_name = "fastfrodo_sha3_keccak_f1600_x1_scalar"]
        pub(super) fn scalar(a: *mut u64, rc: *const u64);
        #[link_name = "fastfrodo_sha3_keccak_f1600_x2_avx2"]
        pub(super) fn pair(a: *mut u64, rc: *const u64, counts: *const u64);
    }
}

// SAFETY, of both calls: `a` is an exclusively borrowed array of the length that the theorems name,
// so it is apart from the code, the tables, the slot of the return address and the frame, which is
// dead stack. The tables are statics that hold what the theorems require. The routines keep to the
// calling convention, and BMI1, BMI2 and AVX2 are in the crate's floor.

/// Permutes `a`, then clears the frame and the general registers, which hold lanes.
#[inline(always)]
pub(super) fn keccak_f1600(a: &mut [u64; LANES]) {
    let rc = address!(ROUND_CONSTANTS);
    // SAFETY: above.
    unsafe { call!("", raw::scalar: a.as_mut_ptr(), rc) };
    scrub::below_stack_pointer::<{ scrub::frame_depth(SCALAR_FRAME) }>();
    scrub::scratch_registers();
}

/// Permutes both states of `a`, then clears the frame. No lane reaches a general register. Lanes
/// stay in xmm0 to xmm15, which the calling operation clears ([`crate::secret`]).
#[inline(always)]
pub(super) fn keccak_f1600_pair(a: &mut [u64; 2 * LANES]) {
    let (rc, counts) = (address!(ROUND_CONSTANTS), address!(PAIR_COUNTS));
    // SAFETY: above.
    unsafe { call!("", raw::pair: a.as_mut_ptr(), rc, counts) };
    scrub::below_stack_pointer::<{ scrub::frame_depth(PAIR_FRAME) }>();
}

#[cfg(kani)]
pub(super) fn pair_counts() -> *const u64 {
    PAIR_COUNTS.0.as_ptr()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sha3::portable;
    use crate::testkit::guarded::GuardedRegion;
    use crate::testkit::linked::assert_linked_bytes;
    use crate::testkit::registers;
    use crate::testkit::rng::TestRng;
    use crate::testkit::zeros::zeros_at_deepest;

    const TEXTS: [(&str, usize); 2] = [
        (include_str!("asm/x86_64/sha3_keccak_f1600_x1_scalar.s"), SCALAR_FRAME),
        (include_str!("asm/x86_64/sha3_keccak_f1600_x2_avx2.s"), PAIR_FRAME),
    ];

    fn plain<const N: usize>(mut a: [u64; N]) -> [u64; N] {
        a.as_chunks_mut::<LANES>().0.iter_mut().for_each(portable::keccak_f1600);
        a
    }

    fn check(states: [u64; 2 * LANES]) {
        let (want, mut got) = (plain(states), states);
        keccak_f1600_pair(&mut got);
        assert_eq!(got, want, "pair {states:x?}");
        got = states;
        got.as_chunks_mut::<LANES>().0.iter_mut().for_each(keccak_f1600);
        assert_eq!(got, want, "scalar {states:x?}");
    }

    #[test]
    fn linked_bytes_are_the_proved_ones() {
        let routines = [
            ("fastfrodo_sha3_keccak_f1600_x1_scalar", raw::scalar as *const ()),
            ("fastfrodo_sha3_keccak_f1600_x2_avx2", raw::pair as *const ()),
        ];
        // SAFETY: the addresses are those of the routines that this module links.
        unsafe {
            assert_linked_bytes(&routines, |s| s.starts_with("fastfrodo_sha3_") && !s.ends_with("avx512"));
        }
    }

    /// The counts from the walk of FIPS 202, 3.2.2, and pi, and as Lean evaluates the theorem's table.
    #[test]
    fn the_table_holds_the_offsets_of_rho() {
        let (mut after_pi, mut x, mut y) = ([0; LANES], 1, 0);
        for t in 0..24 {
            (x, y) = (y, (2 * x + 3 * y) % 5);
            after_pi[x + 5 * y] = (t + 1) * (t + 2) / 2 % 64;
        }
        let mut want = std::vec::Vec::new();
        for lane in (5..10).chain(15..20) {
            let (low, high) = (after_pi[lane], after_pi[lane + 5]);
            want.extend([low, low, high, high, 64 - low, 64 - low, 64 - high, 64 - high]);
        }
        assert_eq!(PAIR_COUNTS.0[..], want);
        let witness = include_str!("../../../lean/Witness/X86Keccak.lean");
        let (_, listed) = witness.split_once("keccak_pair_counts =").expect("the example");
        let listed = listed.split([']', '[']).nth(1).expect("a list").split(',');
        assert!(listed.map(|n| n.trim().parse::<u64>().expect("a count")).eq(want));
    }

    #[test]
    fn agree_with_the_plain_permutation() {
        let mut rng = TestRng::from_env_or(1);
        for _ in 0..6_000 {
            check(core::array::from_fn(|_| rng.next_u64()));
        }
        check([0; 2 * LANES]);
        check([u64::MAX; 2 * LANES]);
        for bit in 0..128 * LANES {
            let mut states = [0; 2 * LANES];
            states[bit / 64] = 1 << (bit % 64);
            check(states);
        }
    }

    /// The states and the tables each lie against a guard page, on one side and on the other.
    #[test]
    fn stay_inside_their_arrays() {
        let mut regions = [400, 192, 640].map(GuardedRegion::with_capacity);
        let want = plain([0; 2 * LANES]).map(u64::to_le_bytes);
        for (before, len) in [(false, 200), (true, 200), (false, 400), (true, 400)] {
            let [a, rc, counts] = &mut regions;
            let [a, rc, counts] = [(a, len), (rc, 192), (counts, 640)]
                .map(|(r, n)| if before { r.before_guard(n) } else { r.after_guard(n) });
            a.fill(0);
            rc.copy_from_slice(ROUND_CONSTANTS.0.map(u64::to_le_bytes).as_flattened());
            counts.copy_from_slice(PAIR_COUNTS.0.map(u64::to_le_bytes).as_flattened());
            let (at, rc, counts) = (a.as_mut_ptr().cast(), rc.as_ptr().cast(), counts.as_ptr().cast());
            // SAFETY: separate arrays of the lengths that the routine takes, aligned to 8.
            unsafe { if len == 200 { raw::scalar(at, rc) } else { raw::pair(at, rc, counts) } };
            assert_eq!(a, &want.as_flattened()[..len]);
        }
    }

    /// What a call left: rbx, rbp and r12 to r15, the move of the stack pointer, the upper halves of
    /// ymm0 to ymm15 or-ed together, and the 128 words below the stack pointer.
    #[repr(C)]
    struct After {
        kept: [u64; 7],
        upper: [u64; 2],
        below: [u64; 128],
    }

    /// Calls `routine` from a stack pointer of `shift` modulo 32, with 1 to 6 in the registers that a
    /// call keeps, ones in the vector registers and ones below the stack pointer.
    fn observe(routine: *const (), a: &mut [u64; 2 * LANES], shift: usize) -> After {
        let mut after = After { kept: [0; 7], upper: [0; 2], below: [0; 128] };
        // SAFETY: the block saves and restores rbx, rbp and the stack pointer, declares the other
        // registers, and writes `after` and the dead stack alone. The arguments meet the hypotheses of
        // both routines, and `shift` is 0 or 16.
        unsafe {
            core::arch::asm!(
                "push rbx", "push rbp", "mov rbx, rsp",
                "and rsp, -32", "sub rsp, r8", "push rbx", "push rcx", "push rsp", "push rsp",
                "mov rcx, -128", "2:", "mov qword ptr [rsp + 8 * rcx], -1", "inc rcx", "jne 2b",
                ".irp n, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15", "vpcmpeqd ymm\\n, ymm\\n, ymm\\n", ".endr",
                "mov ebx, 1", "mov ebp, 2", "mov r12d, 3", "mov r13d, 4", "mov r14d, 5", "mov r15d, 6",
                "call rax",
                "mov rax, [rsp + 16]",
                "mov [rax], rbx", "mov [rax + 8], rbp", "mov [rax + 16], r12", "mov [rax + 24], r13",
                "mov [rax + 32], r14", "mov [rax + 40], r15",
                "mov rcx, [rsp]", "sub rcx, rsp", "mov [rax + 48], rcx",
                ".irp n, 1,2,3,4,5,6,7,8,9,10,11,12,13,14,15", "vpor ymm0, ymm0, ymm\\n", ".endr",
                "vextracti128 [rax + 56], ymm0, 1",
                "mov rcx, -128", "2:", "mov rdx, [rsp + 8 * rcx]", "mov [rax + 8 * rcx + 1096], rdx",
                "inc rcx", "jne 2b",
                "vzeroupper", "mov rsp, [rsp + 24]", "pop rbp", "pop rbx",
                in("rax") routine, in("rcx") &raw mut after, in("r8") shift,
                in("rdi") a.as_mut_ptr(), in("rsi") ROUND_CONSTANTS.0.as_ptr(),
                in("rdx") PAIR_COUNTS.0.as_ptr(),
                out("r12") _, out("r13") _, out("r14") _, out("r15") _,
                clobber_abi("sysv64"),
            );
        }
        after
    }

    #[test]
    fn a_call_keeps_the_convention_and_its_frame() {
        for (routine, frame, upper) in
            [(raw::scalar as *const (), SCALAR_FRAME, u64::MAX), (raw::pair as *const (), PAIR_FRAME, 0)]
        {
            for shift in [0, 16] {
                let after = observe(routine, &mut [0; 2 * LANES], shift);
                assert_eq!((after.kept, after.upper), ([1, 2, 3, 4, 5, 6, 8], [upper; 2]));
                assert!(after.below[..127 - frame / 8].iter().all(|&w| w == u64::MAX), "{frame}");
            }
        }
    }

    #[test]
    fn the_instructions_are_at_the_floor() {
        const FLOOR: &str = " add andn cmp endbr64 jne lea mov ret rorx shl shr sub xor vextracti128 \
            vinserti128 vmovdqu vmovq vpandn vpblendd vpbroadcastq vperm2i128 vpor vpsllq vpsllvq vpsrlq \
            vpsrlvq vpunpckhqdq vpunpcklqdq vpxor vzeroupper ";
        for line in TEXTS.iter().flat_map(|text| text.0.lines()).map(str::trim) {
            if !line.is_empty() && !line.starts_with(['/', '.']) && !line.ends_with(':') {
                let name = line.split(' ').next().unwrap_or(line);
                let high = (16..32).any(|n| line.contains(&std::format!("mm{n}")));
                assert!(FLOOR.contains(&std::format!(" {name} ")) && !high && !line.contains("zmm"), "{line}");
            }
        }
    }

    #[test]
    fn the_frames_are_cleared() {
        for (text, frame) in TEXTS {
            assert!(text.lines().any(|line| line.trim() == std::format!("sub ${frame}, %rsp")));
            let statements = include_str!("../../../lean/Spec/X86Statements.lean");
            assert!(statements.contains(&std::format!("(sp - {frame}#64, {frame})")));
        }
        if cfg!(debug_assertions) {
            return;
        }
        let (mut one, mut two) = ([0x5a5a_3c3c_a5a5_c3c3; LANES], [0x5a5a_3c3c_a5a5_c3c3; 2 * LANES]);
        let (rc, counts) = (ROUND_CONSTANTS.0.as_ptr(), PAIR_COUNTS.0.as_ptr());
        // SAFETY: as in `keccak_f1600`.
        let left = zeros_at_deepest(&mut || unsafe { raw::scalar(one.as_mut_ptr(), rc) });
        assert!(left < 64, "control");
        // SAFETY: as in `keccak_f1600_pair`.
        let left = zeros_at_deepest(&mut || unsafe { raw::pair(two.as_mut_ptr(), rc, counts) });
        assert!(left < 64, "control");
        assert!(zeros_at_deepest(&mut || keccak_f1600(&mut one)) >= SCALAR_FRAME);
        assert!(zeros_at_deepest(&mut || keccak_f1600_pair(&mut two)) >= PAIR_FRAME);
    }

    #[test]
    fn the_general_registers_do_not_depend_on_the_state() {
        extern "C" fn bare(a: &mut [u64; LANES]) {
            // SAFETY: as in `keccak_f1600`.
            unsafe { raw::scalar(a.as_mut_ptr(), ROUND_CONSTANTS.0.as_ptr()) };
        }
        extern "C" fn one(a: &mut [u64; LANES]) {
            keccak_f1600(a);
        }
        extern "C" fn two(a: &mut [u64; 2 * LANES]) {
            keccak_f1600_pair(a);
        }
        let (mut a, mut b) = ([0; LANES], [0; 2 * LANES]);
        assert_ne!(registers::after(bare, &mut a), registers::after(bare, &mut a), "control");
        assert_eq!(registers::after(one, &mut a), registers::after(one, &mut a));
        assert_eq!(registers::after(two, &mut b), registers::after(two, &mut b));
    }
}
