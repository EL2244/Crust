//! cpu.rs, guard.rs and wiping.rs on processors that report other features. This crate takes the place of core, answering the
//! questions put to the processor and noting which assembly runs. Because the files ask once, each report gets a separate
//! process.
#![cfg(all(target_os = "linux", target_env = "gnu", any(target_arch = "x86_64", target_arch = "aarch64"), not(miri)))]
extern crate self as core;
pub use std::*;

thread_local!(static RAN: cell::Cell<([&'static str; 16], usize)> = const { cell::Cell::new(([""; 16], 0)) });

fn note(block: &'static str) {
    let (mut all, n) = RAN.get();
    all[n % 16] = block;
    RAN.set((all, n + 1));
}

/// The instructions of the blocks that f runs, most of them without operands.
fn ran(f: impl FnOnce()) -> String {
    word(0);
    RAN.take();
    f();
    let (all, n) = RAN.get();
    let lines = all[..n].iter().flat_map(|b| b.split('"').collect::<Vec<_>>().chunks(2).take_while(|c| c[0].trim().len() < 2 && c.len() == 2).map(|c| c[1]).collect::<Vec<_>>());
    let lines = lines.filter(|l| !l.starts_with(".irp") && *l != ".endr");
    lines.map(|l| if l.starts_with(['.', 'v']) { l } else { l.split(' ').next().unwrap() }).collect::<Vec<_>>().join("; ")
}

static REPORT: sync::OnceLock<Vec<u32>> = sync::OnceLock::new();

fn word(i: usize) -> u32 {
    REPORT.get_or_init(|| env::var("REPORT").map_or(vec![0; 6], |r| r.split(' ').map(|w| w.parse().unwrap()).collect())).get(i).map_or(0, |w| *w)
}

pub mod arch {
    macro_rules! asm {
        ("xgetbv", in("ecx") $at:expr, out("eax") $x:ident, $($rest:tt)*) => { $x = crate::arch::x86_64::_xgetbv($at) as u32 };
        ($($all:tt)*) => {{ crate::note(stringify!($($all)*)); std::arch::asm!($($all)*) }};
    }
    pub(crate) use asm;

    #[cfg(target_arch = "x86_64")]
    pub mod x86_64 {
        use crate::word;
        pub use std::arch::x86_64::CpuidResult;

        pub fn __cpuid(leaf: u32) -> CpuidResult {
            __cpuid_count(leaf, 0)
        }
        pub fn __cpuid_count(leaf: u32, sub: u32) -> CpuidResult {
            let [eax, ebx, ecx] = match (leaf, sub) {
                (0, _) => [word(0), word(6), 0],
                (0x8000_0000, _) => [word(1), 0, 0],
                (1, _) => [word(7), 0, word(2)],
                (7, 0) => [0, word(3), 0],
                (0x8000_0001, _) => [0, 0, word(4)],
                _ => [0; 3],
            };
            CpuidResult { eax, ebx, ecx, edx: 0 }
        }
        pub unsafe fn _xgetbv(at: u32) -> u64 {
            if at == 0 { word(5) as u64 } else { 0 }
        }
    }
}

#[path = "../src/cpu.rs"]
#[allow(unused)]
mod cpu;
#[path = "../src/guard.rs"]
#[allow(unused)]
mod guard;
#[path = "../src/wiping.rs"]
mod wiping;

fn asked(test: &str, report: &[u32]) -> String {
    let report = report.iter().map(u32::to_string).collect::<Vec<_>>().join(" ");
    let out = process::Command::new(env::current_exe().unwrap()).args([test, "--exact", "--ignored", "--nocapture"]).env("REPORT", report).output().unwrap();
    String::from_utf8(out.stderr).unwrap()
}

#[test]
#[ignore = "runs under a report"]
fn blocks() {
    eprint!("{}", ran(|| (guard::guarded(|| note("\"f\"")), assert!(!guard::dit_is_on())).1));
}

/// Replaces the C library's function. The report is the state of store bypass and the answer to a change.
#[unsafe(no_mangle)]
extern "C" fn prctl(option: i32, which: u64, state: u64, a: u64, b: u64) -> i32 {
    match (option, which | a | b, state) {
        (52, 0, 0) => return word(0) as i32,
        (53, 0, 2) => note("\"enable\""),
        (53, 0, 4) => note("\"disable\""),
        _ => note("\"wrong\""),
    }
    word(1) as i32
}

#[test]
#[ignore = "runs under a report"]
fn bypass() {
    let unwound = ran(|| drop(panic::catch_unwind(|| guard::ssbd(|| panic::resume_unwind(Box::new(())))))).contains("enable");
    eprint!("{} {} {unwound}", ran(|| guard::ssbd(|| note("\"f\""))), guard::ssbd_is_on());
}

#[test]
fn ssbd_changes_only_what_the_thread_may_choose() {
    let on = |state, answer, maker, model| asked("bypass", &[state, answer, 0, 0, 0, 0, maker, model]);
    // An error, no bypass, enabled or disabled for all, and the four states of a thread.
    let all = [!0, 0, 2, 4, 3, 5, 9, 17].map(|state| on(state, 0, u32::from_le_bytes(*b"Genu"), 0x6_06a6));
    assert_eq!(all, ["f false false", "f false false", "f false false", "f true false", "disable; f; enable false true", "f true false", "f true false", "f true false"]);
    assert_eq!(on(3, !0, u32::from_le_bytes(*b"Genu"), 0x6_06a6), all[4]);
    // Cascade Lake, Sapphire Rapids and Zen 4; then each bit of the first model changed, of which the stepping and the type do not count.
    let apart = [(b"Genu", 0x5_0657), (b"Genu", 0x8_06f8), (b"Auth", 0xa1_0f11)].map(|(maker, model)| (maker, model, false));
    for (maker, model, gains) in apart.into_iter().chain((0..32).map(|bit| (b"Genu", 0x5_0657 ^ 1 << bit, 0x0fff_0ff0 >> bit & 1 == 1))) {
        assert_eq!(on(3, 0, u32::from_le_bytes(*maker), model), all[if gains || cfg!(target_arch = "aarch64") { 4 } else { 0 }], "{model:x}");
    }
}

#[cfg(target_arch = "aarch64")]
mod aarch64 {
    use super::*;

    unsafe extern "C" {
        safe fn __getauxval(kind: u64) -> u64;
    }

    /// Takes the place of the C library's function once the test has begun.
    #[unsafe(no_mangle)]
    extern "C" fn getauxval(kind: u64) -> u64 {
        REPORT.get().filter(|_| kind == 16).map_or_else(|| __getauxval(kind), |r| r[0] as u64)
    }

    #[test]
    fn dit_and_its_barriers_follow_the_report() {
        if !std::arch::is_aarch64_feature_detected!("dit") || !std::arch::is_aarch64_feature_detected!("sb") {
            return;
        }
        for report in [0, 1 << 24, 1 << 29, !(1 << 24), !(1 << 29), !0] {
            let asked = asked("blocks", &[report]);
            let report = report | (cfg!(target_feature = "dit") as u32) << 24 | (cfg!(target_feature = "sb") as u32) << 29;
            let barrier = if report >> 29 & 1 == 1 { ".inst 0xd50330ff" } else { "dsb; isb" };
            let with = format!("mrs; .inst 0xd503415f; {barrier}; f; mov; movi; mov; {barrier}; .inst 0xd503405f; mrs");
            assert_eq!(asked, if report >> 24 & 1 == 1 { &with } else { "f; mov; movi; mov" }, "{report:x}");
        }
    }
}

#[cfg(target_arch = "x86_64")]
mod x86_64 {
    use super::*;

    fn bits(of: &[u32]) -> u32 {
        of.iter().map(|b| 1 << b).sum()
    }

    /// The highest leaves, the feature words of leaves 1, 7 and 0x8000_0001, and XCR0.
    const ALL: [u32; 6] = [7, 0x8000_0001, !0, !0, !0, !0];

    /// Each report in which one bit is missing, with the word and the bit.
    fn but_one() -> impl Iterator<Item = ([u32; 6], usize, u32)> {
        (0..6).flat_map(|i| (0..if i < 2 { 1 } else { 32 }).map(move |bit| (array::from_fn(|j| ALL[j] ^ ((i == j) as u32) << bit), i, bit)))
    }

    #[test]
    #[ignore = "runs under a report"]
    fn level() {
        eprint!("{:?} {:?}", cpu::level(), cpu::level());
    }

    #[test]
    fn the_level_needs_each_feature_and_no_other() {
        let v3 = [7, 0x8000_0001, bits(&[0, 9, 12, 19, 20, 22, 23, 26, 27, 28, 29]), bits(&[3, 5, 8]), bits(&[5]), bits(&[1, 2])];
        let v4 = [v3[0], v3[1], v3[2], v3[3] | bits(&[16, 17, 28, 30, 31]), v3[4], v3[5] | bits(&[5, 6, 7])];
        assert_eq!([asked("x86_64::level", &v3), asked("x86_64::level", &v4)], ["V3 V3", "V4 V4"]);
        for (report, i, bit) in but_one() {
            let want = if v3[i] >> bit & 1 == 1 { "Base Base" } else if v4[i] >> bit & 1 == 1 { "V3 V3" } else { "V4 V4" };
            assert_eq!(asked("x86_64::level", &report), want, "word {i}, bit {bit}");
        }
    }

    #[test]
    fn the_guard_erases_the_registers_that_are_reported() {
        if !is_x86_feature_detected!("avx512vl") {
            return;
        }
        let with = |erase: &str| format!(".rept 64; mov; stmxcsr; ldmxcsr; lfence; f; {erase}; xor; lfence; ldmxcsr; lfence");
        let wide = |r| format!("vpxord %{r}mm\\\\r,%{r}mm\\\\r,%{r}mm\\\\r; kxorw; vzeroall");
        assert_eq!(asked("blocks", &[7, 0, bits(&[27, 28]), bits(&[16, 31]), 0, bits(&[1, 2, 5, 6, 7])]), with(&wide('x')));
        for (report, i, bit) in but_one() {
            let erase = match (i, bit) {
                (2, 27 | 28) | (5, 1 | 2) => "pxor".into(),
                (0, _) | (3, 16) | (5, 5..=7) => "vzeroall".into(),
                (3, 31) => wide('z'),
                _ => wide('x'),
            };
            assert_eq!(asked("blocks", &report), with(&erase), "word {i}, bit {bit}");
        }
    }

    /// Fills the scratch registers under the guard and says which kinds retain the pattern.
    #[test]
    #[ignore = "runs under a report"]
    fn left() {
        use std::arch::asm;
        #[repr(align(64))]
        struct Area([u64; 32 * 8 + 12]);
        let mut x = Area([0; 32 * 8 + 12]);
        guard::guarded(|| ());
        unsafe {
            guard::guarded(|| {
                asm!(".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31", "vpternlogd $255,%zmm\\r,%zmm\\r,%zmm\\r", ".endr",
                    ".irp r,0,1,2,3,4,5,6,7", "kxnorw %k\\r,%k\\r,%k\\r", ".endr", ".irp r,8,9,10,11", "mov $-1,%r\\r", ".endr",
                    clobber_abi("sysv64"), options(att_syntax))
            });
            asm!(".irp r,8,9,10,11", "mov %r\\r,1984+8*\\r(%rdi)", ".endr", ".irp r,0,1,2,3,4,5,6,7", "kmovw %k\\r,2080+8*\\r(%rdi)", ".endr",
                ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31", "vmovdqa64 %zmm\\r,64*\\r(%rdi)", ".endr",
                in("rdi") x.0.as_mut_ptr(), options(att_syntax));
        }
        let any = |part: fn(usize) -> bool, of| (0..x.0.len()).any(|i| part(i) && x.0[i] == of);
        let kinds = [("low", any(|i| i < 128 && i % 8 < 2, !0)), ("upper", any(|i| i < 128 && i % 8 >= 2, !0)), ("wide", any(|i| (128..256).contains(&i), !0)),
            ("general", any(|i| (256..260).contains(&i), !0)), ("masks", any(|i| i >= 260, 0xffff))];
        eprint!("{:?}", kinds.iter().filter(|k| k.1).map(|k| k.0).collect::<Vec<_>>());
    }

    #[test]
    fn erased_registers_are_zero() {
        if !is_x86_feature_detected!("avx512vl") {
            return;
        }
        let left = |one, seven| asked("x86_64::left", &[7, 0, one, seven, 0, !0]);
        assert_eq!([left(!0, !0), left(!0, 1 << 16), left(!0, 0), left(0, 0)], ["[]", "[]", r#"["wide", "masks"]"#, r#"["upper", "wide", "masks"]"#]);
    }

    #[test]
    fn the_allocator_drains_before_each_call() {
        use alloc::{GlobalAlloc, Layout, System};
        let (a, one) = (wiping::Wiping(System), Layout::new::<u8>());
        let all = ran(|| unsafe {
            a.dealloc(a.alloc(one), one);
            a.dealloc(a.alloc_zeroed(one), one);
        });
        assert_eq!(all, [".rept 64; mov"; 4].join("; "));
    }
}
