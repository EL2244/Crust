//! What the tests of `frodo`, which compare the values and guard the extents, do not see: the
//! bytes, the table, the choice of variants, the refusals, and the registers and the stack.

use super::*;
use crate::cpu::x86_64::bit;
use crate::testkit::child;
use crate::testkit::linked::assert_linked_bytes;
use crate::testkit::rng::TestRng;
use crate::testkit::stack::optimized;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::vec;
use std::vec::Vec;

const AES_FORMS: [(AesForm, &str); 5] = [
    (AesForm::Vnni, "vnni"),
    (AesForm::Wino, "wino"),
    (AesForm::VnniYmm, "vl"),
    (AesForm::Vaes, "vaes"),
    (AesForm::Aesni, "aesni"),
];
const ROWS_FORMS: [(RowsForm, &str); 3] = [
    (RowsForm::Vnni, "vnni"),
    (RowsForm::VnniYmm, "vl"),
    (RowsForm::Avx2, "avx2"),
];
const SHAKE_FORMS: [(ShakeRows, &str, usize); 3] = [
    (ShakeRows::Zmm, "rows8", 8),
    (ShakeRows::Vl, "rows4_vl", 4),
    (ShakeRows::Avx2, "rows4_avx2", 4),
];

/// Whether the function of the routine `symbol` calls it on a processor with the features `f`.
fn allowed(symbol: &str, f: &Features) -> bool {
    let name = symbol.strip_prefix("fastfrodo_frodo_").unwrap();
    let form = name.rsplit('_').next().unwrap();
    match name {
        "sample" => true,
        "sponge2" => Avx512Vl::available_in(f),
        _ if name.starts_with("shake_") => {
            SHAKE_FORMS.iter().find(|x| name.ends_with(x.1)).unwrap().0.runs_on(f)
        }
        _ if name.starts_with("aes_") => {
            AES_FORMS.iter().find(|x| x.1 == form).unwrap().0.runs_on(f)
        }
        _ => ROWS_FORMS.iter().find(|x| x.1 == form).unwrap().0.runs_on(f),
    }
}

#[test]
fn linked_bytes_are_the_proved_ones() {
    let routines: Vec<_> = raw::all().into_iter().map(|r| (r.0, r.1)).collect();
    // SAFETY: the addresses are those of the routines that this module links.
    unsafe { assert_linked_bytes(&routines, |symbol| symbol.starts_with("fastfrodo_frodo_")) };
}

/// The table against `sponge2_table`, with the offsets and the constants from FIPS 202's rules, and
/// both tables as Lean lists them.
#[test]
fn the_table_follows_its_rule() {
    let (mut rho, mut x, mut y) = ([0; 25], 1, 0);
    for t in 0..24 {
        rho[x + 5 * y] = (t + 1) * (t + 2) / 2 % 64;
        (x, y) = (y, (2 * x + 3 * y) % 5);
    }
    let (mut rc, mut register) = ([0u64; 24], 1u8);
    for (round, j) in (0..24).flat_map(|round| (0..7).map(move |j| (round, j))) {
        rc[round] |= u64::from(register & 1) << ((1 << j) - 1);
        register = (register << 1) ^ if register & 0x80 == 0 { 0 } else { 0x71 };
    }
    let source = |i: usize| (i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5);
    let counts = (0..40).map(|i| rho[source(i / 4 % 5 + 5 * (2 * (i / 20) + i % 2))]);
    let rounds = (0..96).map(|i| if i % 2 == 0 { rc[i / 4] } else { 0 });
    assert!(counts.chain(rounds).eq(SPONGE_TABLE.0));
    assert_eq!(SPONGE_TABLE.0.as_ptr().addr() % 64, 0);
    let listed = |text: &'static str, name: &str| {
        let list = text.split_once(name).expect("the table").1.split([']', '[']).nth(1).expect("a list");
        list.split(',').map(|n| u64::from_str_radix(n.trim().trim_start_matches("0x"), 16).expect("a word"))
    };
    let witness = include_str!("../../../../../lean/Witness/X86Instances.lean");
    assert!(listed(witness, "sponge2_table =").eq(SPONGE_TABLE.0));
    let spec = include_str!("../../../../../lean/Spec/Keccak.lean");
    assert!(listed(spec, "def round_constants").eq(ROUND_CONSTANTS.0));
}

/// The features above the floor that a line of assembly needs, as bits `W2_*` and `W3_*`.
/// `vpdpwssd` has a VEX encoding of another feature, which the decoder of the theorems refuses.
fn needs(line: &str) -> [u32; 2] {
    let (name, operands) = line.split_once(' ').unwrap_or((line, ""));
    let zmm = operands.contains("%zmm");
    let high = (16..32).any(|n| operands.contains(&std::format!("mm{n}")));
    let general = name.starts_with("vpbroadcast") && operands.as_bytes()[2..4] != *b"mm";
    let general = general && operands.starts_with('%');
    assert!(!line.contains('{'), "{line}");
    let (short, words) = match name {
        "vaesenc" | "vaesenclast" | "vmovd" | "vmovq" | "vpbroadcastd" | "vpbroadcastq"
        | "vpshufd" | "vpslld" | "vpsrld" | "vpunpckhdq" | "vpunpckhqdq"
        | "vpunpckldq" | "vpunpcklqdq" => (true, false),
        "vpaddw" | "vpsubw" | "vpmullw" | "vpunpckhwd" | "vpunpcklwd" => (true, true),
        "vbroadcasti32x4" | "vextracti32x4" | "vmovdqa64" | "vmovdqu64" | "vpdpwssd"
        | "vpmovdw" | "vprolq" | "vprolvq" | "vpternlogq" | "vpxorq" | "vshufi64x2" => (false, false),
        "vpermi2w" => (false, true),
        _ => {
            assert!(!zmm && !high && !general, "{line}");
            const FLOOR: &str = " add and andn cmp endbr64 imul je jne lea mov movabs ret rorx sar \
                shl shr sub xor vbroadcasti128 vextracti128 vinserti128 vmovdqu vpandn vpbroadcastw \
                vpcmpgtw vpinsrq vpor vpshufb vpsllq vpsllw vpsraw vpsrlq vpsrlw vpxor vzeroupper ";
            assert!(FLOOR.contains(&std::format!(" {name} ")), "{line}");
            return [0, 0];
        }
    };
    let evex = !short || zmm || high || general;
    let vaes = name.starts_with("vaes") && (evex || operands.contains("%ymm"));
    let on = |holds: bool, mask: u32| if holds { mask } else { 0 };
    [
        on(evex, bit::W2_AVX512F) | on(evex && !zmm, bit::W2_AVX512VL)
            | on(evex && words, bit::W2_AVX512BW),
        on(vaes, bit::W3_VAES) | on(name == "vpdpwssd", bit::W3_VNNI),
    ]
}

fn instructions(text: &str) -> impl Iterator<Item = &str> {
    let lines = text.lines().map(str::trim);
    lines.filter(|l| !l.is_empty() && !l.starts_with(['/', '.']) && !l.ends_with(':'))
}

/// Every feature word that matters to the choice, at the floor.
fn feature_words() -> impl Iterator<Item = Features> {
    let bits = [
        (0, bit::W0_INTEL_CPU),
        (2, bit::W2_AVX512F),
        (2, bit::W2_AVX512VL),
        (2, bit::W2_AVX512BW),
        (2, bit::W2_AVOID_ZMM),
        (3, bit::W3_VAES),
        (3, bit::W3_VNNI),
    ];
    (0..1 << bits.len()).map(move |set: u32| {
        let mut words = [0, 0, bit::W2_AVX2 | bit::W2_BMI1 | bit::W2_BMI2, 0];
        for (i, (word, mask)) in bits.into_iter().enumerate() {
            words[word] |= mask * (set >> i & 1);
        }
        Features::from_words(words)
    })
}

#[test]
fn a_routine_is_called_only_with_the_features_of_its_text() {
    for (symbol, _, text) in raw::all() {
        let need = instructions(text).map(needs).fold([0, 0], |a, b| [a[0] | b[0], a[1] | b[1]]);
        for f in feature_words().filter(|f| allowed(symbol, f)) {
            let [.., w2, w3] = f.words();
            assert_eq!([w2 & need[0], w3 & need[1]], need, "{symbol} {f:?}");
        }
    }
}

#[test]
fn the_choice_runs_and_follows_the_hint() {
    for f in feature_words() {
        let Form::X86 { aes, rows, shake, sponge2, .. } = select(&f, Microarch::Other) else {
            panic!("{f:?}")
        };
        let (aes, rows, shake) = (aes.get(), rows.get(), shake.get());
        assert!(aes.runs_on(&f) && rows.runs_on(&f) && shake.runs_on(&f), "{f:?}");
        assert_eq!(sponge2.is_some(), Avx512Vl::available_in(&f), "{f:?}");
        assert!(rows == RowsForm::Avx2 || Vaes256::available_in(&f), "{f:?}");
        if f.avoid_zmm_registers() {
            assert!(matches!(aes, AesForm::VnniYmm | AesForm::Vaes | AesForm::Aesni), "{f:?}");
            assert!(matches!(rows, RowsForm::VnniYmm | RowsForm::Avx2), "{f:?}");
            assert_ne!(shake, ShakeRows::Zmm, "{f:?}");
        }
    }
    let evex = bit::W2_AVX512F | bit::W2_AVX512VL | bit::W2_AVX512BW;
    let (intel, vaes, vnni) = (bit::W0_INTEL_CPU, bit::W3_VAES, bit::W3_VNNI);
    let (hinted, both) = (evex | bit::W2_AVOID_ZMM, vaes | vnni);
    use {AesForm as A, RowsForm as R, ShakeRows as S};
    for (part, w0, w2, w3, aes, rows, shake) in [
        ("Sapphire Rapids", intel, evex, both, A::Vnni, R::Vnni, S::Zmm),
        ("Zen 4", 0, evex, both, A::Wino, R::Vnni, S::Zmm),
        ("no VNNI", intel, evex, vaes, A::Vaes, R::Avx2, S::Zmm),
        ("Ice Lake", intel, hinted, both, A::VnniYmm, R::VnniYmm, S::Vl),
        ("Cascade Lake", intel, hinted, vnni, A::Aesni, R::Avx2, S::Vl),
        ("Skylake", intel, hinted, 0, A::Aesni, R::Avx2, S::Vl),
        ("Zen 3", 0, 0, vaes, A::Vaes, R::Avx2, S::Avx2),
        ("Haswell", intel, 0, 0, A::Aesni, R::Avx2, S::Avx2),
    ] {
        let f = Features::from_words([w0, 0, w2 | bit::W2_AVX2, w3]);
        for (core, ride) in [(Microarch::Intel, true), (Microarch::GraniteRapids, false)] {
            assert_eq!(select(&f, core), Form::x86(aes, rows, shake, w2 != 0, ride), "{part}");
        }
    }
}

/// The variants chosen where 512-bit registers are avoided name none.
#[test]
fn only_the_wide_forms_name_zmm() {
    for (symbol, _, text) in raw::all() {
        let wide = ["vnni", "wino", "rows8"].iter().any(|form| symbol.ends_with(form));
        assert_eq!(instructions(text).any(|line| line.contains("%zmm")), wide, "{symbol}");
    }
}

fn refused(call: impl FnOnce()) -> bool {
    let Err(panic) = catch_unwind(AssertUnwindSafe(call)) else { return false };
    assert!(panic.downcast_ref::<std::string::String>().unwrap().contains("kernels::frodo"));
    true
}

/// Whether each function, in each variant, refuses valid arguments with one slice cut by `short`.
fn refusals(short: usize) -> Vec<(std::string::String, bool)> {
    let _ = features();
    let bytes = |len: usize| vec![0u8; len - short];
    let (n, mut found) = (640, Vec::new());
    let mut note = |name: &str, form: &str, refused| {
        found.push((std::format!("fastfrodo_frodo_{name}{form}"), refused));
    };
    note("sample", "", refused(|| sample(&mut bytes(128), &[0; 24])));
    note("sponge2", "", refused(|| sponge2(&mut [0; 50], &[], &mut bytes(136), 1, 0, 136)));
    for (form, name, lanes) in SHAKE_FORMS {
        let out = &mut bytes(lanes * 176);
        note("shake_", name, refused(|| shake_rows(form, out, &[0; 16], 0, 1, 176)));
    }
    let s = vec![0; 16 * n];
    for (form, name) in ROWS_FORMS {
        let count = if form == RowsForm::Avx2 { 4 } else { 8 };
        let rows = bytes(count * 2 * n);
        let product = || rows_as(form, &mut vec![0; 16 * count], &s, &rows, n, 2 * n, count);
        note("rows_as_", name, refused(product));
        note("rows_sa_", name, refused(|| rows_sa(form, &mut s.clone(), &s, 0, &rows, n, 2 * n)));
    }
    for (form, name) in AES_FORMS {
        let (o, t) = (&mut s.clone(), &mut bytes(30_976 + 16 * n));
        note("aes_as_", name, refused(|| aes_as(form, o, &s, &[0; 176], &mut [], t, n, 0, 136)));
        note("aes_sa_", name, refused(|| aes_sa(form, o, &s, &[0; 176], &mut [], t, n, 0, 136)));
    }
    found
}

#[test]
fn a_short_slice_is_refused() {
    assert!(refusals(1).iter().all(|r| r.1));
}

/// Whether `call` takes slices of the lengths `lens`. If it does, it has to refuse each of them a
/// byte shorter and a byte longer.
fn takes<const N: usize>(lens: [usize; N], call: impl Fn(&mut [Vec<u8>; N])) -> bool {
    let with = |lens: [usize; N]| !refused(|| call(&mut lens.map(|len| vec![0; len])));
    let taken = with(lens);
    for (i, step) in (0..N).flat_map(|i| [(i, -1), (i, 1)]).filter(|_| taken) {
        let mut other = lens;
        other[i] = lens[i].saturating_add_signed(step);
        assert!(other == lens || !with(other), "{other:?}");
    }
    taken
}

#[test]
fn each_range_ends_where_the_theorems_say() {
    let beside = |values: &[usize]| values.iter().flat_map(|v| [v - 1, v + 1]).collect::<Vec<_>>();
    let (f, dimensions) = (features(), [640, 976, 1344]);
    for len in [0, 64, 128, 192, 256] {
        assert_eq!(takes([len], |[x]| sample(x, &[0; 24])), len == 128 || len == 256);
    }
    for product in [aes_as, aes_sa] {
        let aes = |n: usize, blocks: usize, rate: usize| {
            takes([16 * n, 16 * n, blocks * rate, 30_976 + 16 * n], |[o, s, x, t]| {
                product(AesForm::Aesni, o, s, &[0; 176], x, t, n, blocks, rate);
            })
        };
        for (n, most) in dimensions.into_iter().zip([46, 116, 159]) {
            assert!(aes(n, most, 136) && aes(n, most, 168) && !aes(n, most + 1, 136));
        }
        assert!(beside(&dimensions).into_iter().all(|n| !aes(n, 0, 136)));
        assert!(beside(&[136, 168]).into_iter().all(|rate| !aes(640, 1, rate)));
    }
    if Avx512Vl::available_in(&f) {
        let pair = |blocks: usize, a: usize, b: usize| {
            takes([blocks * a, blocks * b], |[i, o]| sponge2(&mut [0; 50], i, o, blocks, a, b))
        };
        assert!(pair(1, 136, 168) && pair(1024, 168, 136) && pair(1, 0, 0));
        assert!(!pair(0, 136, 136) && !pair(1025, 136, 136) && !pair(1, 1, 0) && !pair(1, 0, 1));
        assert!(beside(&[136, 168]).into_iter().all(|rate| !pair(1, rate, 0) && !pair(1, 0, rate)));
    }
    for (form, _, lanes) in SHAKE_FORMS.into_iter().filter(|x| x.0.runs_on(&f)) {
        let rows = |first: usize, blocks: usize, stride: usize| {
            takes([lanes * stride], |[o]| shake_rows(form, o, &[0; 16], first, blocks, stride))
        };
        assert!(rows(0x1_0000 - lanes, 1, 176) && rows(0, 16, 2696) && rows(0, 1, 4096));
        assert!(!rows(0x1_0001 - lanes, 1, 176) && !rows(0, 0, 176) && !rows(0, 17, 4096));
        assert!(!rows(0, 1, 175) && !rows(0, 16, 2695) && !rows(0, 1, 4097));
    }
    for (form, _) in ROWS_FORMS.into_iter().filter(|x| x.0.runs_on(&f)) {
        let left = |n: usize, stride: usize, count: usize| {
            takes([16 * count, 16 * n, count * stride], |[o, s, r]| rows_as(form, o, s, r, n, stride, count))
        };
        let count = if form == RowsForm::Avx2 { 4 } else { 8 };
        let right = |n: usize, stride: usize, first: usize| {
            takes([16 * n, 16 * n, count * stride], |[o, s, r]| rows_sa(form, o, s, first, r, n, stride))
        };
        for n in dimensions {
            assert!(left(n, 2 * n, 4) && left(n, 4096, 8) && right(n, 2 * n, n - count) && right(n, 4096, 0));
            assert!(!left(n, 2 * n - 1, 4) && !left(n, 4097, 4) && !right(n, 2 * n, n - count + 1));
            assert!(!right(n, 2 * n - 1, 0) && !right(n, 4097, 0));
        }
        assert!(beside(&dimensions).into_iter().all(|n| !left(n, 4096, 4) && !right(n, 4096, 0)));
        assert!(beside(&[4, 8]).into_iter().all(|count| !left(640, 4096, count)));
    }
}

#[test]
fn a_routine_that_the_processor_lacks_is_refused() {
    let found = refusals(0);
    assert_eq!(found.len(), raw::all().len());
    for (symbol, refused) in found {
        assert_eq!(refused, !allowed(&symbol, &features()), "{symbol}");
    }
}

#[test]
#[ignore = "run in a child process by the test below"]
fn masked_child() {
    if child::is_child() {
        a_routine_that_the_processor_lacks_is_refused();
        child::child_done();
    }
}

#[test]
fn each_mask_withholds_its_routines() {
    for mask in ["avx512", "avx512f", "avx512vl", "avx512bw", "vaes", "vnni"] {
        let path = concat!(module_path!(), "::masked_child");
        child::assert_child_passed(&child::run_masked_child(path, mask, &[]));
    }
}

fn mxcsr() -> u32 {
    let mut value = 0u32;
    // SAFETY: stores four bytes to `value`.
    unsafe { core::arch::asm!("vstmxcsr [{}]", in(reg) &raw mut value, options(nostack)) };
    value
}

#[test]
fn the_guard_sets_and_restores_the_register() {
    // A new thread's flags are its parent's, so the test clears them.
    // SAFETY: loads the default value of the register.
    unsafe { core::arch::asm!("vldmxcsr [{}]", in(reg) &0x1f80u32, options(nostack)) };
    {
        let _outer = SteadyMultiply::begin();
        assert_eq!(mxcsr(), 0x1fbf);
        drop(SteadyMultiply::begin());
        assert_eq!(mxcsr(), 0x1fbf);
    }
    assert_eq!(mxcsr(), 0x1f80);
    assert!(refused(|| {
        let _steady = SteadyMultiply::begin();
        sample(&mut [], &[0; 24]);
    }));
    assert_eq!(mxcsr() & !0x3f, 0x1f80);
    assert_ne!(mxcsr(), 0x1fbf);
}

#[test]
fn the_guard_fences_its_loads_of_the_register() {
    use crate::testkit::step::{Op::*, trace};
    let (guard, begin) = trace(SteadyMultiply::begin);
    let ((), end) = trace(|| drop(guard));
    assert_eq!((begin, end), (vec![Vldmxcsr, Lfence], vec![Lfence, Vldmxcsr]));
}

/// Whether an `LFENCE` and the call are the last two instructions before the entry of `routine`.
fn fenced_call(routine: &str, call: impl FnOnce()) -> bool {
    use crate::testkit::step::{Op, RFLAGS, RIP, stepped};
    let entry = raw::all().into_iter().find(|row| row.0.ends_with(routine)).unwrap().1 as u64;
    let (mut last, mut fenced) = ([Op::Other; 2], None);
    stepped(call, &mut |op, registers| {
        if registers[RIP] == entry {
            fenced = Some(last[0] == Op::Lfence);
            registers[RFLAGS] &= !0x100; // no further steps
        }
        last = [last[1], op];
        false
    });
    fenced.unwrap()
}

#[test]
fn the_calls_outside_the_long_loops_are_fenced() {
    let (f, n) = (features(), 640);
    let (s, mut o, mut t) = (vec![0; 16 * n], vec![0; 16 * n], vec![0; 30_976 + 16 * n]);
    assert!(fenced_call("sample", || sample(&mut o, &[0; 24])));
    if Avx512Vl::available_in(&f) {
        assert!(fenced_call("sponge2", || sponge2(&mut [0; 50], &[], &mut o[..136], 1, 0, 136)));
    }
    for (form, name) in AES_FORMS.into_iter().filter(|row| row.0.runs_on(&f)) {
        let (first, second) = (std::format!("aes_as_{name}"), std::format!("aes_sa_{name}"));
        assert!(fenced_call(&first, || aes_as(form, &mut o, &s, &[0; 176], &mut [], &mut t, n, 0, 136)));
        assert!(fenced_call(&second, || aes_sa(form, &mut o, &s, &[0; 176], &mut [], &mut t, n, 0, 136)));
    }
    let product = || rows_as(RowsForm::Avx2, &mut o[..64], &s, &t[..8 * n], n, 2 * n, 4);
    assert!(!fenced_call("rows_as_avx2", product), "control");
}

/// The words below the stack pointer that [`observe`] marks.
const BELOW: usize = 256;
const MARK: u64 = 0x5a5a_5a5a_5a5a_5a5a;

/// What a call left.
#[repr(C)]
struct After {
    vectors: [[u64; 8]; 32],
    /// rbx, rbp and r12 to r15, and 8 if the call restored the stack pointer.
    kept: [u64; 7],
    flags: u64,
    below: [u64; BELOW],
    /// rax, rcx, rdx, rsi, rdi and r8 to r11.
    scratch: [u64; 9],
}

/// Calls `routine` with `u64::MAX << i` in each lane of vector register `i`, [`MARK`] below the
/// stack pointer, and a different mark in each register that a call keeps.
///
/// # Safety
///
/// The processor has AVX512F and runs the routine, and `args` meet its hypotheses.
unsafe fn observe(routine: *const (), args: [usize; 6]) -> After {
    let (vectors, below) = ([[0; 8]; 32], [0; BELOW]);
    let mut after = After { vectors, kept: [0; 7], flags: 0, below, scratch: [0; 9] };
    // SAFETY: the block saves and restores rbx and rbp, which cannot be named, declares the other
    // registers, and keeps the stack aligned at the call. It finds `after` in a slot above the
    // stack pointer of the call, which the routine restores. It writes `after` and the dead stack
    // alone.
    unsafe {
        core::arch::asm!(
            "push rbx",
            "push rbp",
            "push r12",
            "push rsp",
            "lea r11, [rsp - 8 * {below}]",
            "2:",
            "mov [r11], r13",
            "add r11, 8",
            "cmp r11, rsp",
            "jne 2b",
            ".irp n, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31",
            "vpternlogd zmm\\n, zmm\\n, zmm\\n, 0xff",
            "vpsllq zmm\\n, zmm\\n, \\n",
            ".endr",
            "xor r10d, r10d",
            "lea rbx, [r13 + 1]",
            "lea rbp, [r13 + 2]",
            "lea r12, [r13 + 3]",
            "lea r14, [r13 + 5]",
            "lea r15, [r13 + 6]",
            "add r13, 4",
            "call rax",
            "xchg rax, [rsp + 8]",
            "mov [rax + {scratch} + 8], rcx",
            "mov [rax + {scratch} + 16], rdx",
            "mov [rax + {scratch} + 24], rsi",
            "mov [rax + {scratch} + 32], rdi",
            "mov [rax + {scratch} + 40], r8",
            "mov [rax + {scratch} + 48], r9",
            "mov [rax + {scratch} + 56], r10",
            "mov [rax + {scratch} + 64], r11",
            "mov rcx, [rsp + 8]",
            "mov [rax + {scratch}], rcx",
            ".irp n, 0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31",
            "vmovdqu64 [rax + 64 * \\n], zmm\\n",
            ".endr",
            "mov [rax + 2048], rbx",
            "mov [rax + 2056], rbp",
            "mov [rax + 2064], r12",
            "mov [rax + 2072], r13",
            "mov [rax + 2080], r14",
            "mov [rax + 2088], r15",
            "mov rcx, [rsp]",
            "sub rcx, rsp",
            "mov [rax + 2096], rcx",
            "xor ecx, ecx",
            "2:",
            "mov rdx, [rsp + 8 * rcx - 8 * {below}]",
            "mov [rax + 8 * rcx + 2112], rdx",
            "inc rcx",
            "cmp rcx, {below}",
            "jne 2b",
            "pushfq",
            "pop qword ptr [rax + 2104]",
            "vzeroall",
            "add rsp, 16",
            "pop rbp",
            "pop rbx",
            below = const BELOW,
            scratch = const core::mem::offset_of!(After, scratch),
            inout("rax") routine => _,
            inout("r12") &raw mut after => _,
            inout("r13") MARK => _,
            out("r14") _,
            out("r15") _,
            inout("rdi") args[0] => _,
            inout("rsi") args[1] => _,
            inout("rdx") args[2] => _,
            inout("rcx") args[3] => _,
            inout("r8") args[4] => _,
            inout("r9") args[5] => _,
            clobber_abi("sysv64"),
        );
    }
    after
}

#[test]
fn a_call_keeps_the_convention_and_its_frame() {
    if !features().avx512f() {
        child::note_unexercised("AVX512F", "the registers after a call");
        return;
    }
    let mut rng = TestRng::from_env_or(1);
    let n = 976;
    for (symbol, routine, text) in raw::all() {
        if !allowed(symbol, &features()) {
            continue;
        }
        // Each buffer is as long as the longest argument.
        let mut buffers: [Vec<u8>; 5] = core::array::from_fn(|_| rng.bytes(30_976 + 16 * n));
        let [a, b, c, d, e] = buffers.each_mut().map(|b| b.as_mut_ptr().expose_provenance());
        let (table, rc) = (SPONGE_TABLE.0.as_ptr(), ROUND_CONSTANTS.0.as_ptr());
        let args = match &symbol["fastfrodo_frodo_".len()..][..6] {
            "sample" => [a, b, 256, 0, 0, 0],
            "sponge" => [a, table.expose_provenance(), b, c, 3, 168 | 136 << 16],
            "shake_" => [a, b, rc.expose_provenance(), 8, 12, 2112],
            "rows_a" | "rows_s" => [a, b, c, n, 2112, 8],
            _ => [a, b, c, d, e, n | 116 << 16 | 136 << 32],
        };
        let (before, inputs) = (mxcsr(), buffers.clone());
        // SAFETY: the processor has AVX512F and the routine's features, the counts are in range,
        // and the buffers are apart and long enough.
        let after = unsafe { observe(routine, args) };
        // The results are the same from zeros in the vector registers and the dead stack.
        let results = buffers.clone();
        buffers.iter_mut().zip(&inputs).for_each(|(b, input)| b.copy_from_slice(input));
        // SAFETY: as above, for a routine of at most six arguments in registers.
        unsafe {
            let call: unsafe extern "C" fn(usize, usize, usize, usize, usize, usize) = core::mem::transmute(routine);
            scrub::vector_registers();
            scrub::below_stack_pointer::<{ 8 * BELOW }>();
            call(args[0], args[1], args[2], args[3], args[4], args[5]);
        }
        assert!(buffers == results, "{symbol}");
        if !symbol.contains("aes_") && !symbol.contains("shake_") {
            buffers.iter_mut().for_each(|b| b.copy_from_slice(&rng.bytes(30_976 + 16 * n)));
            // SAFETY: as above.
            assert_eq!(unsafe { observe(routine, args) }.scratch, after.scratch, "{symbol}");
        }
        assert_eq!(after.kept, [MARK + 1, MARK + 2, MARK + 3, MARK + 4, MARK + 5, MARK + 6, 8], "{symbol}");
        assert_eq!((after.flags >> 10 & 1, mxcsr()), (0, before), "{symbol}");
        let evex = instructions(text).any(|line| needs(line)[0] != 0);
        for (i, vector) in after.vectors.iter().enumerate() {
            let (from, left) = if i < 16 { (2, 0) } else { (0, if evex { 0 } else { u64::MAX << i }) };
            assert!(vector[from..].iter().all(|&w| w == left), "{symbol}: register {i}");
        }
        let frame = match symbol {
            "fastfrodo_frodo_shake_rows4_avx2" => 1696,
            _ if symbol.contains("aes_") => AES_FRAME,
            _ => 0,
        };
        let untouched = BELOW - 1 - frame / 8;
        assert!(after.below[..untouched].iter().all(|&w| w == MARK), "{symbol}");
        assert!(scrub::frame_depth(frame) >= 8 * (BELOW - untouched));
    }
}

/// After the function of a product, the general registers are the same for two secrets, and the
/// frame of the routine is zero.
#[test]
fn the_products_with_aes_clear_their_registers_and_frames() {
    extern "C" fn enter(call: &mut &mut dyn FnMut()) {
        call();
    }
    if !features().avx512f() {
        child::note_unexercised("AVX512F", "the registers after a call");
        return;
    }
    let (mut rng, n) = (TestRng::from_env_or(2), 640);
    let (mut out, mut s, mut stream) = (vec![0; 16 * n], vec![0; 16 * n], vec![0; 46 * 136]);
    let mut scratch = vec![0; 30_976 + 16 * n];
    for (form, name) in AES_FORMS.into_iter().filter(|f| f.0.runs_on(&features())) {
        for left in [false, true] {
            let seen = [(); 2].map(|()| {
                s.copy_from_slice(&rng.bytes(16 * n));
                scratch.copy_from_slice(&rng.bytes(30_976 + 16 * n));
                let product = if left { aes_sa } else { aes_as };
                let mut call: &mut dyn FnMut() =
                    &mut || product(form, &mut out, &s, &[9; 176], &mut stream, &mut scratch, n, 46, 136);
                let call = (&raw mut call).expose_provenance();
                // SAFETY: the processor has AVX512F, and `enter` is given its argument.
                let after = unsafe { observe(enter as *const (), [call, 0, 0, 0, 0, 0]) };
                let frame = 1 + AES_FRAME / 8;
                assert!(after.below.windows(frame).any(|w| w.iter().all(|&x| x == 0)), "{name}");
                after.scratch
            });
            assert_eq!(seen[0], seen[1], "{name}");
            // An optimized build only pops, maybe into rax or rcx, after the function clears them.
            assert!(!optimized() || seen[0][2..] == [0; 7], "{name}: {seen:x?}");
        }
    }
}
