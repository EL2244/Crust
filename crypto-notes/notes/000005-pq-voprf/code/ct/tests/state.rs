//! Effects of the guard on the stack and, on aarch64, on registers and DIT; which vector instructions get chosen.
#![cfg(not(miri))]
use std::hint::black_box;
use sylvanite_ct::cpu::{Level, level, limit};
use sylvanite_ct::guard::{WIPED_STACK, dit_is_on, guarded, ssbd, ssbd_is_on};

/// The function of cpu.rs that runs the caller.
#[inline(never)]
fn form() -> Option<&'static str> {
    let trace = std::backtrace::Backtrace::force_capture().to_string();
    ["on_avx512", "on_avx2", "on_base"].into_iter().find(|f| trace.contains(f))
}
fn doubled(a: &mut [u32]) -> Option<&'static str> {
    sylvanite_ct::avx512! { a => let f = form(); a.iter_mut().for_each(|x| *x *= 2); f }
}
fn summed(a: &[u32]) -> (Option<&'static str>, u32) {
    sylvanite_ct::avx2! { _ => (form(), a.iter().sum()) }
}

#[test]
fn the_limit_caps_the_level_and_the_level_picks_the_form() {
    let best = level();
    for l in [Level::Base, Level::V3, Level::V4] {
        limit(l);
        assert_eq!(level(), best.min(l));
        let mut a = [1; 100];
        let forms = [["on_base"; 2], ["on_avx2"; 2], ["on_avx512", "on_avx2"]][level() as usize - 1].map(|f| cfg!(target_arch = "x86_64").then_some(f));
        assert_eq!((doubled(&mut a), summed(&a)), (forms[0], (forms[1], 200)));
    }
    assert!(cfg!(target_arch = "x86_64") || best == Level::Base);
}

#[cfg(target_arch = "x86_64")]
#[test]
fn drain_stores_zero_below_its_frame() {
    extern "C" fn call() {
        sylvanite_ct::guard::drain()
    }
    let zeros: u64;
    // Paints eight words below the stack pointer and, after the call, counts the zeros among them.
    unsafe {
        std::arch::asm!(".irp i,8,16,24,32,40,48,56,64", "mov qword ptr [rsp - \\i], 1", ".endr", "call {}", "xor eax, eax",
            ".irp i,8,16,24,32,40,48,56,64", "cmp qword ptr [rsp - \\i], 1", "adc eax, 0", ".endr", sym call, out("rax") zeros, clobber_abi("C"))
    };
    assert_eq!(zeros, 1);
}

#[test]
fn the_stack_is_wiped_to_the_stated_depth() {
    const PAINT: u64 = 0xa5a5_a5a5_a5a5_a5a5;
    const WORDS: usize = 1 << 15;
    #[inline(never)]
    fn paint() -> *const u64 {
        let mut pad = [PAINT; WORDS];
        black_box(&mut pad).as_ptr()
    }
    assert_eq!(WIPED_STACK, if cfg!(debug_assertions) { 1 << 17 } else { 1 << 16 });
    let low = paint();
    guarded(|| ());
    // Reads dead stack, which is mapped.
    let zero = (0..WORDS).filter(|&i| unsafe { low.add(i).read_volatile() } == 0).count();
    assert!((WIPED_STACK / 8 - 64..WIPED_STACK / 8 + 64).contains(&zero), "{zero}");
}

#[test]
fn dit_is_on_under_the_guard_where_it_exists() {
    #[cfg(target_arch = "aarch64")]
    let has = std::arch::is_aarch64_feature_detected!("dit");
    #[cfg(not(target_arch = "aarch64"))]
    let has = false;
    assert_eq!((dit_is_on(), guarded(|| (guarded(dit_is_on), dit_is_on())), dit_is_on()), (false, (has, has), false));
}

/// Where the system leaves the choice to the thread, as its own report in /proc shows; elsewhere nothing changes.
#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
#[test]
fn ssbd_is_on_for_the_call_and_this_thread() {
    fn seen() -> (bool, String) {
        let status = std::fs::read_to_string("/proc/thread-self/status").unwrap();
        (ssbd_is_on(), status.lines().find_map(|l| l.strip_prefix("Speculation_Store_Bypass:")).unwrap_or("unknown").trim().into())
    }
    let before = seen();
    let cpu = std::fs::read_to_string("/proc/cpuinfo").unwrap();
    let gains = cfg!(target_arch = "aarch64") || cpu.contains("GenuineIntel") && !["model\t\t: 85\n", "model\t\t: 143\n"].iter().any(|m| cpu.contains(m));
    let on = if gains && before.1 == "thread vulnerable" { (true, "thread mitigated".into()) } else { before.clone() };
    assert_eq!(before.0, before.1.ends_with(" mitigated"));
    let (ask, asked) = std::sync::mpsc::channel();
    let other = std::thread::spawn(move || asked.recv().map(|()| seen()).unwrap());
    let inside = ssbd(|| (ssbd(seen), seen(), ask.send(()).map(|()| other.join().unwrap()).unwrap()));
    assert_eq!((inside, seen()), ((on.clone(), on, before.clone()), before.clone()));
    assert!(std::panic::catch_unwind(|| ssbd(|| panic!())).is_err());
    assert_eq!(seen(), before);
}

#[cfg(all(target_arch = "aarch64", target_os = "linux"))]
#[test]
fn scratch_registers_are_erased() {
    use std::arch::asm;
    let mut x = [0u64; 64 + 19];
    guarded(|| ());
    unsafe {
        guarded(|| {
            asm!(".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31", "movi v\\r\\().16b, #255", ".endr",
                ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18", "mov x\\r, #-1", ".endr", out("x18") _,
                out("v8") _, out("v9") _, out("v10") _, out("v11") _, out("v12") _, out("v13") _, out("v14") _, out("v15") _, clobber_abi("C"))
        });
        asm!(".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31", "str q\\r, [x20, #16*\\r]", ".endr",
            ".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18", "str x\\r, [x20, #512+8*\\r]", ".endr", in("x20") x.as_mut_ptr());
    }
    // Apart, so that the compiler does not load the pattern before the registers are read.
    #[inline(never)]
    fn clean(x: &[u64]) -> bool {
        !x.contains(&!0)
    }
    assert!(clean(&x), "{x:x?}");
}

/// A register that keeps a short result across the wipe has nothing else of the word that it was cut from.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[test]
fn a_short_result_brings_no_other_bits() {
    static WORD: u32 = 0x5a5a_5a01;
    #[inline(always)]
    fn kept() -> bool {
        let mut kept = [0u32; 10];
        #[cfg(target_arch = "x86_64")]
        unsafe { std::arch::asm!("mov [rdi], ebx", "mov [rdi + 4], ebp", ".irp r,12,13,14,15", "mov [rdi + 4*\\r - 40], r\\r\\()d", ".endr", in("rdi") kept.as_mut_ptr()) };
        #[cfg(target_arch = "aarch64")]
        unsafe { std::arch::asm!(".irp r,19,20,21,22,23,24,25,26,27,28", "str w\\r, [x0, #4*\\r - 76]", ".endr", in("x0") kept.as_mut_ptr()) };
        kept.contains(black_box(&WORD))
    }
    let (one, seen) = (guarded(|| black_box(*black_box(&WORD)) as u8), kept());
    assert!(one == 1 && !seen);
}

#[test]
fn the_codes_are_those_of_valgrind() {
    let base = (b'M' as u64) << 24 | (b'C' as u64) << 16;
    assert_eq!([sylvanite_ct::check::SECRET, sylvanite_ct::check::PUBLIC], [base + 1, base + 2]);
}

/// The compiler treats free as ending a block's life and would drop the zeros.
#[cfg(target_env = "gnu")]
#[test]
fn zeros_before_free_are_kept() {
    use std::alloc::{GlobalAlloc, Layout, System};
    let (a, layout) = (sylvanite_ct::Wiping(System), Layout::new::<[u8; 256]>());
    unsafe {
        let p = a.alloc(layout);
        p.write_bytes(7, 256);
        let seen = black_box(p);
        a.dealloc(p, layout);
        // Reads a freed block, whose first words the C library uses.
        assert!((32..256).all(|i| seen.add(i).read_volatile() == 0));
    }
}

/// The erasing functions leave some bytes of their own frames unwritten, so the work begins below them.
#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
#[test]
fn the_work_begins_128_bytes_down() {
    #[inline(always)]
    fn sp() -> usize {
        let x;
        #[cfg(target_arch = "x86_64")]
        unsafe { std::arch::asm!("mov {}, rsp", out(reg) x, options(nostack)) };
        #[cfg(target_arch = "aarch64")]
        unsafe { std::arch::asm!("mov {}, sp", out(reg) x, options(nostack)) };
        x
    }
    assert!(sp() - guarded(sp) >= 128 && sp() - guarded(|| [sp(); 3])[0] >= 128);
}
