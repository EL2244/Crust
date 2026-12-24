//! A one-state Keccak-f\[1600\] routine for AVX-512VL, one lane in each of 25 vector registers.
//!
//! `keccak/asm/gen_sha3_keccak_x86_64.py` writes the assembly. It needs AVX512F and AVX512VL
//! alone, and spills nothing to the stack.
//!
//! # The theorems
//!
//! `lean/Challenge.lean` states four theorems on its bytes.
//! `SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_CORRECT` says that a call leaves in the 200 bytes at
//! `a` what `keccak_f` of `lean/Spec/Keccak.lean` makes of those that were there, and leaves
//! vector registers 16 to 31 zero. `_SAFE` says that its loads, stores and branches are the same
//! for any two states. Both assume that the state is apart from the code and from the slot of the
//! return address, which an exclusively borrowed array is. Neither is about time or CPU features;
//! that the processor has the features is the `Avx512Vl` token's to prove.
//!
//! `_CONTRACT` gives both for the contract in `sha3/mod.rs`. The tests check that
//! [`ROUND_CONSTANTS`] holds the round constants and that the linked bytes of
//! [`keccak_f1600`] are those pinned in `lean/kernels.toml`.

#![allow(unsafe_code, reason = "the raw routine")]

use super::{LANES, ROUND_CONSTANTS};
use crate::cpu;

mod raw {
    core::arch::global_asm!(
        include_str!("asm/x86_64/sha3_keccak_f1600_x1_avx512.s"),
        options(att_syntax, raw)
    );
    unsafe extern "C" {
        #[link_name = "fastfrodo_sha3_keccak_f1600_x1_avx512"]
        pub(super) fn keccak(a: *mut u64, rc: *const u64);
    }
}

/// Keccak-f\[1600\] on the state `a`.
///
/// It leaves zmm16 to zmm31 zero (proved) and lanes of the result in xmm0 to xmm15 with zeros
/// above (tested), which the calling operation clears ([`crate::secret`]). Every write of a vector
/// register is of 128 bits, so it needs no `vzeroupper`.
#[inline(always)]
pub(crate) fn keccak_f1600(_cpu: cpu::x86_64::Avx512Vl, a: &mut [u64; LANES]) {
    let rc = crate::kernels::address!(ROUND_CONSTANTS);
    // SAFETY: the routine keeps to the calling convention and, by `_SAFE`, loads the 200 bytes at
    // `a`, the 192 at `ROUND_CONSTANTS` and its return address, and stores the 200 at `a` alone.
    // `a` is a live, exclusively borrowed array of 25 words, so it is apart from the code and from
    // the slot of the return address, and the table is a static of 24 words. `_cpu` proves
    // AVX512F and AVX512VL present.
    unsafe { crate::kernels::call!("", raw::keccak: a.as_mut_ptr(), rc) };
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sha3::portable;
    use crate::testkit::linked::assert_linked_bytes;
    use crate::testkit::rng::TestRng;

    const TEXT: &str = include_str!("asm/x86_64/sha3_keccak_f1600_x1_avx512.s");

    /// The token of this CPU. Without it a test prints a note and does nothing.
    fn token() -> Option<cpu::x86_64::Avx512Vl> {
        let t = cpu::x86_64::Avx512Vl::get();
        if t.is_none() {
            std::eprintln!("no AVX512VL: not run");
        }
        t
    }

    /// The table holds FIPS 202's round constants, as the theorem assumes.
    #[test]
    fn the_table_is_the_round_constants() {
        // The shift register of Algorithm 5 and the placement of Algorithm 6.
        let mut register = 1u8;
        let mut rc = [0u64; 24];
        for constant in &mut rc {
            for j in 0..7 {
                *constant |= u64::from(register & 1) << ((1 << j) - 1);
                register = (register << 1) ^ if register & 0x80 == 0 { 0 } else { 0x71 };
            }
        }
        assert_eq!(ROUND_CONSTANTS.0, rc);
    }

    /// The bytes that the linker placed are the bytes that the Lean theorems are about.
    #[test]
    fn linked_bytes_are_the_proved_ones() {
        // SAFETY: the address is that of the routine that this module links.
        unsafe {
            assert_linked_bytes(
                &[("fastfrodo_sha3_keccak_f1600_x1_avx512", raw::keccak as *const ())],
                |symbol| symbol.ends_with("_avx512"),
            );
        }
    }

    fn state(rng: &mut TestRng) -> [u64; LANES] {
        core::array::from_fn(|_| rng.next_u64())
    }

    fn expected(state: &[u64; LANES]) -> [u64; LANES] {
        let mut want = *state;
        portable::keccak_f1600(&mut want);
        want
    }

    /// Compares this routine with the portable permutation, which it returns.
    fn check(
        state: &[u64; LANES],
        cpu: cpu::x86_64::Avx512Vl,
        what: core::fmt::Arguments<'_>,
    ) -> [u64; LANES] {
        let want = expected(state);
        let mut got = *state;
        keccak_f1600(cpu, &mut got);
        assert_eq!(got, want, "{what}");
        want
    }

    #[test]
    fn random_states() {
        let Some(cpu) = token() else { return };
        let mut rng = TestRng::from_env_or(1);
        for i in 0..12_000 {
            check(&state(&mut rng), cpu, format_args!("random {i}"));
        }
    }

    #[test]
    fn zero_ones_and_single_lanes() {
        let Some(cpu) = token() else { return };
        check(&[0; LANES], cpu, format_args!("zero"));
        check(&[u64::MAX; LANES], cpu, format_args!("ones"));
        for lane in 0..LANES {
            for word in [u64::MAX, 0x0123_4567_89ab_cdef] {
                let mut s = [0; LANES];
                s[lane] = word;
                check(&s, cpu, format_args!("lane {lane} of {word:#x}"));
            }
        }
    }

    /// Every one-bit state, and that each input bit reaches about half of the output bits.
    #[test]
    fn every_single_bit_state_avalanches() {
        let Some(cpu) = token() else { return };
        let zero = expected(&[0; LANES]);
        for bit in 0..LANES * 64 {
            let mut s = [0; LANES];
            s[bit / 64] = 1 << (bit % 64);
            let got = check(&s, cpu, format_args!("bit {bit}"));
            let flipped: u32 = got.iter().zip(&zero).map(|(a, b)| (a ^ b).count_ones()).sum();
            assert!((640..=960).contains(&flipped), "bit {bit} flips {flipped}");
        }
    }

    /// The routine writes the 25 words and no neighbour, wherever the state stands.
    #[test]
    fn the_neighbours_of_the_state_are_unwritten() {
        const GUARD: usize = 16;
        let Some(cpu) = token() else { return };
        let mut rng = TestRng::from_env_or(2);
        for at in 0..8 {
            let before: [u64; LANES + 2 * GUARD + 8] = core::array::from_fn(|_| rng.next_u64());
            let start = GUARD + at;
            let mut buf = before;
            let state: &mut [u64; LANES] =
                (&mut buf[start..start + LANES]).try_into().expect("25 lanes");
            keccak_f1600(cpu, state);
            assert_eq!(buf[..start], before[..start], "below, at {at}");
            assert_eq!(buf[start + LANES..], before[start + LANES..], "above, at {at}");
            let was: [u64; LANES] = before[start..start + LANES].try_into().expect("25 lanes");
            assert_eq!(buf[start..start + LANES], expected(&was), "at {at}");
        }
    }

    /// The 32 vector registers after a call on `a`, from ones in all of them before it.
    fn registers_after(_cpu: cpu::x86_64::Avx512Vl, a: &mut [u64; LANES]) -> [[u64; 8]; 32] {
        let mut file = [[0u64; 8]; 32];
        let moved: u64;
        // SAFETY: `_cpu` proves AVX512F, which the registers and the asm need. `a` and the table meet
        // the routine's contract (`keccak_f1600`), and it is called with the ABI's registers marked:
        // r12 to r14 are callee-saved, and the block does not declare `nostack`, so the stack is
        // aligned at the call. The asm stores 32 registers of 64 bytes in `file`, whose size that
        // is, and restores the stack pointer if the routine moved it.
        unsafe {
            core::arch::asm!(
                ".irp n, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31",
                "vpternlogd zmm\\n, zmm\\n, zmm\\n, 0xff",
                ".endr",
                "mov r12, rsp",
                "call r13",
                "sub r12, rsp",
                "add rsp, r12",
                ".irp n, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31",
                "vmovdqu64 [r14 + 64*\\n], zmm\\n",
                ".endr",
                "vzeroall",
                in("r13") raw::keccak as *const (),
                in("r14") file.as_mut_ptr(),
                out("r12") moved,
                inout("rdi") a.as_mut_ptr() => _,
                inout("rsi") ROUND_CONSTANTS.0.as_ptr() => _,
                clobber_abi("sysv64"),
            );
        }
        assert_eq!(moved, 0, "the stack pointer moved");
        file
    }

    /// What the header of the assembly says a call leaves: lanes of the result in the low 64 bits of
    /// xmm0 to xmm15, zero above them, and zero in 16 to 31.
    #[test]
    fn the_registers_hold_no_secret_above_xmm15() {
        let Some(cpu) = token() else { return };
        let mut rng = TestRng::from_env_or(3);
        let mut s = state(&mut rng);
        let want = expected(&s);
        let file = registers_after(cpu, &mut s);
        assert_eq!(s, want);
        for (n, reg) in file.iter().enumerate() {
            let low = match n {
                0..15 => want[n],
                15 => want[24],
                _ => 0,
            };
            assert_eq!(reg[0], low, "register {n}");
            assert_eq!(reg[1..], [0; 7], "the upper part of {n}");
        }
    }

    /// The number of a vector register named `%xmmN`.
    fn xmm(operand: &str) -> Option<u32> {
        let n: u32 = operand.strip_prefix("%xmm")?.parse().ok()?;
        (n < 32).then_some(n)
    }

    /// The offset of a memory operand `N(base)`, for `base` either of the two pointers.
    fn offset(operand: &str, base: &str) -> Option<usize> {
        let disp = operand.strip_suffix(base)?;
        if disp.is_empty() { Some(0) } else { disp.parse().ok() }
    }

    /// Whether a line is a label, a directive that has no bytes, or a listed instruction within
    /// the 25 words and the 24 constants.
    fn is_expected_line(line: &str) -> bool {
        if let Some(directive) = line.strip_prefix('.') {
            if line.ends_with(':') {
                return true;
            }
            let name = directive.split_whitespace().next().unwrap_or("");
            return ["text", "balign", "globl", "hidden", "type", "cfi_startproc", "cfi_endproc", "size"]
                .contains(&name);
        }
        if line.ends_with(':') {
            return line.starts_with("fastfrodo_sha3_keccak_f1600_x1_avx512");
        }
        let (name, rest) = line.split_once(char::is_whitespace).unwrap_or((line, ""));
        let ops: std::vec::Vec<&str> = rest.split(',').map(str::trim).collect();
        let word = |o: &str, base, words| offset(o, base).is_some_and(|d| d % 8 == 0 && d / 8 < words);
        match (name, ops.as_slice()) {
            ("endbr64" | "ret", [""]) => true,
            ("movl", ["$24", "%eax"]) | ("addq", ["$8", "%rsi"]) | ("subl", ["$1", "%eax"]) => true,
            ("jne", [label]) => label.starts_with(".Lfastfrodo_"),
            ("vmovq", [src, dst]) => {
                (xmm(dst).is_some() && (word(src, "(%rdi)", 25) || word(src, "(%rsi)", 24)))
                    || (xmm(src).is_some() && word(dst, "(%rdi)", 25))
            }
            ("vmovdqa" | "vmovdqa64", [a, b]) => xmm(a).is_some() && xmm(b).is_some(),
            ("vpxor" | "vpxorq", regs @ [_, _, _]) => regs.iter().all(|r| xmm(r).is_some()),
            ("vprolq", [_, a, b]) => xmm(a).is_some() && xmm(b).is_some(),
            ("vpternlogq", ["$0x96" | "$0xd2", regs @ ..]) => {
                regs.len() == 3 && regs.iter().all(|r| xmm(r).is_some())
            }
            _ => false,
        }
    }

    #[test]
    fn the_file_has_only_the_listed_instructions_and_operands() {
        for line in TEXT.lines().map(str::trim) {
            if !line.is_empty() && !line.starts_with("//") {
                assert!(is_expected_line(line), "{line}");
            }
        }
        for refused in [
            "vmovq        %xmm15, (%rsi)",
            "vmovq        200(%rdi), %xmm1",
            "vmovq        %xmm1, 192(%rsi)",
            "addq         $8, %rbx",
            "pushq        %rbx",
            ".byte 0x62",
            "vpxorq       %ymm1, %ymm1, %ymm1",
        ] {
            assert!(!is_expected_line(refused), "{refused}");
        }
    }
}
