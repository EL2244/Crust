use super::super::Form;
use super::*;
use crate::cpu::aarch64::{Features, bit};
use crate::testkit::child::{self, note_unexercised};
use crate::testkit::linked::assert_linked_bytes;
use crate::testkit::registers::{assert_keeps_convention, general_after};
use crate::testkit::rng::TestRng;
use crate::testkit::stack::{PrivateStack, current_stack_pointer};
use std::vec;
use std::vec::Vec;

/// The bytes that the linker placed are the bytes that the Lean theorems are about.
#[test]
fn linked_bytes_are_the_proved_ones() {
    macro_rules! linked {
        ($($symbol:ident),*) => { [$((stringify!($symbol), raw::$symbol as *const ())),*] };
    }
    let routines = linked![
        fastfrodo_frodo_as_dot,
        fastfrodo_frodo_as_mla,
        fastfrodo_frodo_prep_dot,
        fastfrodo_frodo_prep_mla,
        fastfrodo_frodo_rows_as_dot,
        fastfrodo_frodo_rows_as_mla,
        fastfrodo_frodo_rows_sa_dot,
        fastfrodo_frodo_rows_sa_mla,
        fastfrodo_frodo_sa_dot,
        fastfrodo_frodo_sa_mla,
        fastfrodo_frodo_sample,
        fastfrodo_frodo_squeeze2,
        fastfrodo_frodo_squeeze3,
        fastfrodo_frodo_squeeze4
    ];
    // SAFETY: each address is that of a routine that this module links.
    unsafe { assert_linked_bytes(&routines, |symbol| symbol.starts_with("fastfrodo_frodo_")) };
}

/// The table that the routines are given holds the round constants of FIPS 202's rules.
#[test]
fn the_table_is_the_round_constants() {
    // Algorithm 5's register, a bit of it a step, and Algorithm 6's placement.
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

#[test]
fn the_forms_follow_the_core() {
    let (n1, sha3) = (bit::NEOVERSE_N1, bit::SHA3);
    let form = |bits| choose(Features::from_words([bits]), true);
    let arm = Form::arm;
    assert_eq!(form(n1), arm(Layout::Dot, Squeeze::Four));
    let no_dot = choose(Features::from_words([n1]), false);
    assert_eq!(no_dot, arm(Layout::Mla, Squeeze::Four));
    assert_eq!(form(n1 | bit::DIT), no_dot);
    assert_eq!(form(0), no_dot);
    assert_eq!(form(bit::NEOVERSE_V), no_dot);
    assert_eq!(form(sha3), arm(Layout::Mla, Squeeze::Two));
    assert_eq!(form(bit::NEOVERSE_V | sha3), arm(Layout::Mla, Squeeze::Three));
    assert!(all().contains(&detect()));
}

fn word(m: &[u8], i: usize) -> u16 {
    u16::from_le_bytes([m[2 * i], m[2 * i + 1]])
}

fn input(i: usize, j: usize) -> [u8; 16] {
    ((i | j << 16) as u128).to_le_bytes()
}

fn two_rounds(rk: &[u8; 176], block: [u8; 16]) -> u128 {
    use core::arch::aarch64::{vaeseq_u8, vaesmcq_u8, vld1q_u8, vst1q_u8};
    let mut out = [0; 16];
    // SAFETY: AES is part of the floor, and each access is of sixteen bytes inside its array.
    unsafe {
        let x = vaesmcq_u8(vaeseq_u8(vld1q_u8(block.as_ptr()), vld1q_u8(rk.as_ptr())));
        vst1q_u8(out.as_mut_ptr(), vaesmcq_u8(vaeseq_u8(x, vld1q_u8(rk[16..].as_ptr()))));
    }
    u128::from_le_bytes(out)
}

/// `holds_operand` and `holds_terms` of `frodo::spec::kernels`.
fn assert_table(layout: Layout, table: &[u8], s: &[u8], rk: &[u8; 176], n: usize, by_column: bool) {
    for i in 0..n {
        let block = if by_column { input(0, i) } else { input(i, 0) };
        let term = two_rounds(rk, block) ^ two_rounds(rk, [0; 16]);
        let at = match layout {
            Layout::Mla => 32 * i,
            Layout::Dot => 128 * (i / 4) + 16 * (i % 4),
        };
        assert_eq!(table[at..at + 16], term.to_le_bytes(), "term {i}");
        for k in 0..8 {
            match layout {
                Layout::Mla => assert_eq!(word(table, 16 * i + 8 + k), word(s, k * n + i)),
                Layout::Dot => {
                    assert_eq!(table[128 * (i / 4) + 64 + 4 * k + i % 4], s[2 * (k * n + i)]);
                }
            }
        }
    }
    if layout == Layout::Dot {
        for k in 0..8 {
            let sum = (0..n).fold(0u16, |a, i| a.wrapping_add(word(s, k * n + i) << 7));
            assert_eq!(word(table, 16 * n + 120 + k), sum);
        }
    }
}

/// The table is as the contracts say, and a tile of `S A` leaves it so. `frodo::tests` checks
/// the products.
#[test]
fn the_table_meets_its_statement() {
    let mut rng = TestRng::from_env_or(1);
    for (n, layout) in [640, 976, 1344].into_iter().flat_map(|n| layouts().map(move |l| (n, l))) {
        let small = |_| (rng.below(25) as u16).wrapping_sub(12).to_le_bytes();
        let s: Vec<u8> = (0..8 * n).flat_map(small).collect();
        let (rk, mut table) = (rng.array(), rng.bytes(32 * n + 256));
        for by_column in [true, false] {
            prepare(layout, &mut table, &s, &rk, n, by_column);
            assert_table(layout, &table, &s, &rk, n, by_column);
        }
        sa_tile(layout, &mut [0; 128], &mut table, &rk, n, n - 8, &mut [0; 50]);
        assert_table(layout, &table, &s, &rk, n, false);
    }
}

/// The layouts that this build runs.
fn layouts() -> impl Iterator<Item = Layout> {
    if !has_dot() {
        note_unexercised("a build with dotprod", "the products with SDOT");
    }
    [Layout::Mla].into_iter().chain(has_dot().then_some(Layout::Dot))
}

/// The variants of [`squeeze_rows`] that this processor runs, with their numbers of states.
fn squeezes() -> Vec<(Squeeze, usize)> {
    if has_sha3() {
        return vec![(Squeeze::Four, 4), (Squeeze::Three, 3), (Squeeze::Two, 2)];
    }
    note_unexercised("the SHA-3 instructions", "the squeezes of two and three states");
    vec![(Squeeze::Four, 4)]
}

#[test]
fn forms_are_refused_without_their_instructions() {
    let (n, rk) = (640, [0; 176]);
    let call = || prepare(Layout::Dot, &mut vec![0; 32 * n + 256], &vec![0; 16 * n], &rk, n, false);
    assert_eq!(std::panic::catch_unwind(call).is_ok(), cfg!(target_feature = "dotprod"));
    let call = || squeeze_rows(Squeeze::Two, &mut [0; 336], 168, &[0; 50], 1);
    assert_eq!(std::panic::catch_unwind(call).is_ok(), has_sha3());
    let call = || squeeze_rows(Squeeze::Three, &mut [0; 504], 168, &[0; 75], 1);
    assert_eq!(std::panic::catch_unwind(call).is_ok(), has_sha3());
}

#[test]
#[ignore = "run in a child process by the test below"]
fn masked_child() {
    if child::is_child() {
        forms_are_refused_without_their_instructions();
        child::child_done();
    }
}

#[test]
fn a_mask_withholds_the_sha3_routines() {
    child::assert_child_passed(&child::run_masked_child(concat!(module_path!(), "::masked_child"), "sha3", &[]));
}

/// Whether `call` takes slices of the lengths `lens`, in bytes, and `lanes` words. If it does, it
/// has to refuse each slice with an element fewer and with one more.
fn takes<const N: usize>(lens: [usize; N], lanes: usize, call: impl Fn(&mut [Vec<u8>; N], &mut [u64])) -> bool {
    let with = |lens: [usize; N], lanes: usize| {
        let call = || call(&mut lens.map(|len| vec![0; len]), &mut vec![0; lanes]);
        std::panic::catch_unwind(core::panic::AssertUnwindSafe(call)).is_ok()
    };
    let taken = with(lens, lanes);
    for step in [-1, 1].into_iter().filter(|_| taken) {
        assert!(lanes == 0 || !with(lens, lanes.saturating_add_signed(step)));
        for i in 0..N {
            let mut other = lens;
            other[i] = lens[i].saturating_add_signed(step);
            assert!(!with(other, lanes), "{other:?}");
        }
    }
    taken
}

#[test]
fn each_range_ends_where_the_theorems_say() {
    let (rk, dimensions) = ([0; 176], [640, 976, 1344]);
    for len in [0, 64, 128, 192, 256] {
        assert_eq!(takes([len], 0, |[x], _| sample(x, &[0; 24])), len == 128 || len == 256);
    }
    for (layout, height) in layouts().zip([8, 4]) {
        let table = |n: usize| 32 * n + 256;
        let prep = |n: usize| takes([table(n), 16 * n], 0, |[t, s], _| prepare(layout, t, s, &rk, n, false));
        let sa = |n: usize, first: usize, count: usize| {
            takes([128, table(n)], 25 * count, |[o, t], x| sa_tile(layout, o, t, &rk, n, first, x))
        };
        let r#as = |n: usize, first: usize, count: usize| {
            takes([16 * height, table(n)], 25 * count, |[o, t], x| as_tile(layout, o, t, &rk, n, first, x))
        };
        let left = |n: usize, stride: usize| {
            takes([64, 4 * stride, table(n)], 0, |[o, r, t], _| table_rows_as(layout, o, r, stride, t, n))
        };
        let right = |n: usize, stride: usize, first: usize, count: usize| {
            takes([16 * n, count * stride, table(n)], 0, |[o, r, t], _| {
                table_rows_sa(layout, o, r, stride, t, first, n, count);
            })
        };
        for n in dimensions {
            assert!(prep(n) && sa(n, n - 8, 2) && r#as(n, n - height, height / 4));
            assert!(!sa(n, n, 0) && !sa(n, 4, 0) && !sa(n, 0, 3));
            assert!(!r#as(n, n - height + 1, 0) && !r#as(n, 0, height / 4 + 1));
            assert!(left(n, 2 * n) && left(n, 4096) && !left(n, 2 * n - 1) && !left(n, 4097));
            assert!(right(n, 2 * n, n - 4, 4) && right(n, 4096, n - 24, 24) && !right(n, 2 * n, n - 20, 24));
            assert!(!right(n, 2 * n - 1, 0, 4) && !right(n, 4097, 0, 4) && !right(n, 2 * n, 2, 4));
            assert!([0, 6, 28].into_iter().all(|count| !right(n, 2 * n, 0, count)));
            for n in [n - 1, n + 1] {
                assert!(!prep(n) && !sa(n, 0, 0) && !r#as(n, 0, 0) && !left(n, 4096) && !right(n, 4096, 0, 4));
            }
        }
    }
    for (form, lanes) in squeezes() {
        let rows = |blocks: usize, stride: usize| {
            takes([lanes * stride], 25 * lanes, |[o], x| squeeze_rows(form, o, stride, x, blocks))
        };
        assert!(rows(1, 168) && rows(16, 2688) && rows(1, 4096));
        assert!(!rows(0, 168) && !rows(17, 4096) && !rows(1, 167) && !rows(16, 2687) && !rows(1, 4097));
    }
}

/// What [`on_private_stack`] puts in the first and the last vector register that a routine saves.
const MARK: u64 = u64::from_le_bytes(*b"d8 & d15");

/// A call for [`on_private_stack`], and the stack pointer that it was made at.
struct Probe<'a> {
    call: &'a mut dyn FnMut(),
    sp: usize,
}

extern "C" fn on_private_stack(probe: *mut Probe<'_>) {
    // SAFETY: `PrivateStack::run` passes a pointer to a live probe.
    let probe = unsafe { &mut *probe };
    // SAFETY: writes two registers, which are declared.
    unsafe {
        core::arch::asm!(
            "dup v8.2d, {0}", "dup v15.2d, {0}",
            in(reg) MARK, out("v8") _, out("v15") _,
            options(nomem, nostack, preserves_flags),
        );
    }
    (probe.call)();
    probe.sp = current_stack_pointer();
}

/// The bytes of stack that `call` writes, from the lowest that it changes.
fn stack_after(mut call: impl FnMut()) -> Vec<u8> {
    const CANARY: u8 = 0x5c;
    let mut stack = PrivateStack::new(64 * 1024);
    stack.fill(CANARY);
    let mut probe = Probe { call: &mut call, sp: 0 };
    // SAFETY: far more than the frames of the call take.
    unsafe { stack.run(on_private_stack, &raw mut probe) };
    let below = &stack.bytes()[..probe.sp - stack.base()];
    below.iter().copied().skip_while(|b| *b == CANARY).collect()
}

/// Each depth is the frame of its routine, and a routine without one names no stack pointer. A call
/// leaves that many zeros on the stack, and not the registers that the routine saved.
#[test]
fn the_frames_are_cleared() {
    macro_rules! frames {
        ($($name:literal: $bytes:expr),*) => {
            [$(($name, include_str!(concat!("../../../frodo/asm/aarch64/", $name, ".s")), $bytes)),*]
        };
    }
    for (name, text, bytes) in frames![
        "as_dot": TILE_FRAME,
        "as_mla": TILE_FRAME,
        "prep_dot": 0,
        "prep_mla": 0,
        "rows_as_dot": ROWS_AS_DOT_FRAME,
        "rows_as_mla": 0,
        "rows_sa_dot": 0,
        "rows_sa_mla": 0,
        "sa_dot": TILE_FRAME,
        "sa_mla": TILE_FRAME,
        "sample": 0,
        "squeeze2": SQUEEZE2_FRAME,
        "squeeze3": SQUEEZE3_FRAME,
        "squeeze4": SQUEEZE4_FRAME
    ] {
        let mut code = text.lines().map(str::trim).filter(|line| !line.starts_with("//"));
        let first = code.find(|line| line.split([' ', ',', '[', ']']).any(|part| part == "sp"));
        let frame = std::format!("sub sp, sp, #{bytes}");
        assert_eq!(first, (bytes > 0).then_some(frame.as_str()), "{name}");
    }

    let cleared = |frame: usize, call: &mut dyn FnMut()| {
        let stack = stack_after(call);
        let zeros = stack.windows(frame).rposition(|w| w.iter().all(|b| *b == 0));
        // Above the zeros is the frame of `call`, which may save the registers too.
        let below = &stack[..zeros.expect("the frame is cleared") + frame];
        assert!(!below.windows(8).any(|w| w == MARK.to_le_bytes()), "{stack:02x?}");
    };
    let mut rng = TestRng::from_env_or(8);
    let (n, rk) = (640, rng.array());
    let (mut table, rows) = (rng.bytes(32 * n + 256), rng.bytes(8 * n));
    let (mut out, mut states) = (vec![0; 4 * 168], rng.limbs(100));
    for (layout, height) in layouts().zip([8, 4]) {
        cleared(TILE_FRAME, &mut || {
            sa_tile(layout, &mut out[..128], &mut table, &rk, n, 0, &mut states[..50]);
        });
        cleared(TILE_FRAME, &mut || {
            as_tile(layout, &mut out[..16 * height], &table, &rk, n, 0, &mut states[..25]);
        });
    }
    if has_dot() {
        cleared(ROWS_AS_DOT_FRAME, &mut || {
            table_rows_as(Layout::Dot, &mut out[..64], &rows, 2 * n, &table, n);
        });
    }
    for (form, lanes) in squeezes() {
        let frame = [SQUEEZE2_FRAME, SQUEEZE3_FRAME, SQUEEZE4_FRAME][lanes - 2];
        cleared(frame, &mut || {
            squeeze_rows(form, &mut out[..168 * lanes], 168, &states[..25 * lanes], 1);
        });
    }
}

/// The routines that permute states in general registers leave no lane there.
#[test]
fn the_general_registers_do_not_depend_on_the_states() {
    let mut rng = TestRng::from_env_or(9);
    let (n, rk) = (640, rng.array());
    let (mut table, mut out, mut states) = (vec![0; 32 * n + 256], vec![0; 4 * 168], vec![0; 100]);
    let mut same = |call: &mut dyn FnMut(&mut [u64])| {
        let [first, second] = [(); 2].map(|()| {
            states.copy_from_slice(&rng.limbs(100));
            general_after(&mut || call(&mut states))
        });
        assert_eq!(first, second);
    };
    for (layout, height) in layouts().zip([8, 4]) {
        same(&mut |s| sa_tile(layout, &mut out[..128], &mut table, &rk, n, 0, &mut s[..50]));
        same(&mut |s| as_tile(layout, &mut out[..16 * height], &table, &rk, n, 0, &mut s[..25]));
    }
    for (form, lanes) in squeezes() {
        same(&mut |s| squeeze_rows(form, &mut out[..168 * lanes], 168, &s[..25 * lanes], 1));
    }
}

#[test]
fn the_routines_keep_the_calling_convention() {
    let mut rng = TestRng::from_env_or(10);
    let (n, rk, cdf): (usize, [u8; 176], [u8; 24]) = (640, rng.array(), [1; 24]);
    let rows = rng.bytes(16 * n);
    let mut written = [4 * n + 32, 2 * n, 100].map(|len| rng.limbs(len));
    let [tab, out, states] = written.each_mut().map(|b| b.as_mut_ptr().expose_provenance() as u64);
    let (rows, rk, cdf) = (rows.as_ptr() as u64, rk.as_ptr() as u64, cdf.as_ptr() as u64);
    let (rc, n) = (ROUND_CONSTANTS.0.as_ptr() as u64, n as u64);
    macro_rules! keeps {
        ($($runs:expr => $symbol:ident($args:expr), $frame:expr;)*) => {$(
            if $runs {
                let (inputs, routine, a) = (written.clone(), raw::$symbol as *const (), $args);
                // SAFETY: the arrays have the extents that the routine's theorems name, and the
                // processor has its instructions.
                unsafe { assert_keeps_convention(stringify!($symbol), routine, a, $frame) };
                // The results are the same from zeros in the vector registers and the dead stack.
                let results = written.clone();
                written.iter_mut().zip(&inputs).for_each(|(b, input)| b.copy_from_slice(input));
                // SAFETY: as above, for a routine of at most eight arguments in registers.
                unsafe {
                    let call: unsafe extern "C" fn(u64, u64, u64, u64, u64, u64, u64, u64) = core::mem::transmute(routine);
                    scrub::vector_registers();
                    scrub::below_stack_pointer::<1024>();
                    call(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]);
                }
                assert!(written == results, stringify!($symbol));
            }
        )*};
    }
    let (prep, tile) = ([tab, rows, rk, n, 1, 0, 0, 0], [out, tab, rk, n, 8, states, 1, rc]);
    let (product, squeeze) = ([out, rows, 2 * n, tab, n, 4, 0, 0], [out, 336, states, 2, rc, 0, 0, 0]);
    keeps! {
        true => fastfrodo_frodo_sample([out, 256, cdf, 0, 0, 0, 0, 0]), 0;
        true => fastfrodo_frodo_prep_mla(prep), 0;
        has_dot() => fastfrodo_frodo_prep_dot(prep), 0;
        true => fastfrodo_frodo_sa_mla(tile), TILE_FRAME;
        true => fastfrodo_frodo_as_mla(tile), TILE_FRAME;
        has_dot() => fastfrodo_frodo_sa_dot(tile), TILE_FRAME;
        has_dot() => fastfrodo_frodo_as_dot(tile), TILE_FRAME;
        true => fastfrodo_frodo_rows_as_mla(product), 0;
        true => fastfrodo_frodo_rows_sa_mla(product), 0;
        has_dot() => fastfrodo_frodo_rows_as_dot(product), ROWS_AS_DOT_FRAME;
        has_dot() => fastfrodo_frodo_rows_sa_dot(product), 0;
        has_sha3() => fastfrodo_frodo_squeeze2(squeeze), SQUEEZE2_FRAME;
        has_sha3() => fastfrodo_frodo_squeeze3(squeeze), SQUEEZE3_FRAME;
        true => fastfrodo_frodo_squeeze4(squeeze), SQUEEZE4_FRAME;
    }
}
