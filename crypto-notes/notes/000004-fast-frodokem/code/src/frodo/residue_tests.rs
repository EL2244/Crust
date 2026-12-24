//! What an operation leaves in registers and on the stack, under each mask of features.

use super::tests::ALGORITHMS;
use super::tests::EPHEMERAL;
use super::tests::is_heap_address;
use super::tests::key_of;
use super::tests::out_of_range;
use super::tests::settle_allocator;
use super::tests::wrong_hash;
use super::*;
use crate::secret::test_hooks::set_register_scrub;
use crate::testkit::child;
use std::vec;

struct Call<'a>(&'a mut dyn FnMut());

extern "C" fn enter(call: &mut Call<'_>) {
    (call.0)();
}

#[repr(C, align(64))]
struct Dump([u64; 528]);

/// The vector registers and the general registers that a call may change, as `f` leaves them.
#[inline(never)]
fn registers_after(f: &mut dyn FnMut()) -> Vec<u64> {
    let mut dump = Box::new(Dump([0; 528]));
    let mut call = Call(f);
    // SAFETY: an ordinary call, then stores inside `dump`. XSAVE of the SSE, AVX and AVX-512 state
    // (mask 0xe6) writes less than 4096 bytes at an address that is a multiple of 64.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        core::arch::asm!(
            "call r13",
            "mov [r12 + 4096], rax", "mov [r12 + 4104], rcx", "mov [r12 + 4112], rdx",
            "mov [r12 + 4120], rsi", "mov [r12 + 4128], rdi", "mov [r12 + 4136], r8",
            "mov [r12 + 4144], r9", "mov [r12 + 4152], r10", "mov [r12 + 4160], r11",
            "mov eax, 0xe6", "xor edx, edx", "xsave [r12]",
            in("r13") enter as *const (), in("r12") dump.0.as_mut_ptr(), in("rdi") &mut call,
            clobber_abi("C"),
        );
    }
    // SAFETY: an ordinary call, then 656 bytes of stores inside `dump`.
    #[cfg(target_arch = "aarch64")]
    unsafe {
        core::arch::asm!(
            "blr x21",
            "stp x0, x1, [x20], #16", "stp x2, x3, [x20], #16", "stp x4, x5, [x20], #16",
            "stp x6, x7, [x20], #16", "stp x8, x9, [x20], #16", "stp x10, x11, [x20], #16",
            "stp x12, x13, [x20], #16", "stp x14, x15, [x20], #16", "stp x16, x17, [x20], #16",
            "st1 {{v0.2d-v3.2d}}, [x20], #64", "st1 {{v4.2d-v7.2d}}, [x20], #64",
            "st1 {{v8.2d-v11.2d}}, [x20], #64", "st1 {{v12.2d-v15.2d}}, [x20], #64",
            "st1 {{v16.2d-v19.2d}}, [x20], #64", "st1 {{v20.2d-v23.2d}}, [x20], #64",
            "st1 {{v24.2d-v27.2d}}, [x20], #64", "st1 {{v28.2d-v31.2d}}, [x20], #64",
            in("x21") enter as *const (), inout("x20") dump.0.as_mut_ptr() => _,
            in("x0") &mut call,
            clobber_abi("C"),
        );
    }
    // The first word of the header of XSAVE says which parts the processor tracks as in use, which
    // a switch of tasks can change while the registers are zero.
    #[cfg(target_arch = "x86_64")]
    {
        dump.0[64] = 0;
    }
    dump.0.to_vec()
}

/// The words of the registers that differ after `f(1)` and `f(2)`, addresses of the heap aside.
/// Where `f` ends by freeing a key, the general registers hold what the allocator left, so only the
/// vector registers are compared.
fn differing(frees: bool, f: &mut dyn FnMut(u8)) -> Vec<usize> {
    settle_allocator();
    let heap = vec![0u8; 1 << 12];
    let address = |word: u64| is_heap_address(word, &heap);
    let general = if cfg!(target_arch = "x86_64") {
        512..528
    } else {
        0..18
    };
    // The first call settles the allocator and the one-time initializations.
    let [_, a, b] = [0, 1, 2].map(|i| registers_after(&mut || f(i)));
    (0..a.len())
        .filter(|i| !(frees && general.contains(i)))
        .filter(|&i| a[i] != b[i] && !(address(a[i]) && address(b[i])))
        .collect()
}

/// `rng::fill` clears no register, so the bytes that it scans must not reach a vector register.
#[test]
#[cfg_attr(debug_assertions, ignore = "unoptimized code is not vectorized")]
fn a_read_of_the_source_stays_out_of_the_vector_registers() {
    let mut bytes = [0; 256];
    let read = &mut |_| {
        crate::secret::clear_vector_registers();
        crate::rng::fill(&mut bytes).unwrap();
    };
    assert_eq!(differing(true, read), []);
}

#[expect(
    clippy::mem_forget,
    reason = "test keys and secrets, left so that no release follows"
)]
fn the_registers_do_not_depend_on_secrets() {
    for (alg, eph) in ALGORITHMS.into_iter().zip(EPHEMERAL) {
        let dk = DecapsulationKey::generate(alg).unwrap();
        let ek = dk.encapsulation_key();
        let fresh = || ek.encapsulate().unwrap().0.as_ref().to_vec();
        let mut inputs = [fresh(), fresh(), fresh()];
        inputs[2][0] ^= 1;
        let check = |name: &str, f: &mut dyn FnMut(u8)| {
            let frees = name.starts_with("ephemeral") && !name.ends_with("generate");
            assert_eq!(differing(frees, f), [], "{} {name}", alg.name());
            set_register_scrub(false);
            let control = differing(frees, f);
            set_register_scrub(true);
            // Unoptimized code overwrites the registers after the work in some builds.
            let seen = cfg!(debug_assertions) || !control.is_empty();
            assert!(seen, "{} {name}, control", alg.name());
        };
        // Leaves the secret in a register that only the entry point's own clear overwrites.
        // SAFETY: reads 16 bytes of `k`, which has that many, into a declared register.
        let load = |k: &[u8]| unsafe {
            #[cfg(target_arch = "x86_64")]
            core::arch::asm!("vmovdqu xmm11, [{}]", in(reg) k.as_ptr(), out("xmm11") _);
            #[cfg(target_arch = "aarch64")]
            core::arch::asm!("ldr q27, [{}]", in(reg) k.as_ptr(), out("v27") _);
        };
        let keys = [0, 1, 2].map(|i| key_of(alg, i));
        check("from_bytes", &mut |i| {
            let bytes = keys[usize::from(i)].expose_bytes();
            core::mem::forget(DecapsulationKey::from_bytes(alg, bytes));
        });
        check("from_bytes, ephemeral", &mut |i| {
            let bytes = keys[usize::from(i)].expose_bytes();
            core::mem::forget(ephemeral::DecapsulationKey::from_bytes(eph, bytes));
        });
        for damage in [out_of_range, wrong_hash] {
            let refused = keys.each_ref().map(damage);
            check("from_bytes, refused", &mut |i| {
                core::mem::forget(DecapsulationKey::from_bytes(alg, &refused[usize::from(i)]));
            });
            check("from_bytes, ephemeral, refused", &mut |i| {
                let bytes = &refused[usize::from(i)];
                core::mem::forget(ephemeral::DecapsulationKey::from_bytes(eph, bytes));
            });
        }
        check("from_seed", &mut |i| {
            let seed = keys[usize::from(i)].expose_seed().unwrap();
            core::mem::forget(DecapsulationKey::from_seed(alg, seed));
        });
        check("from_seed, refused", &mut |i| {
            let bytes = &inputs[usize::from(i)][..alg.seed_form_len()];
            core::mem::forget(DecapsulationKey::from_seed(alg, bytes));
        });
        check("generate", &mut |_| {
            core::mem::forget(DecapsulationKey::generate(alg));
        });
        check("ephemeral generate", &mut |_| {
            core::mem::forget(ephemeral::DecapsulationKey::generate(eph));
        });
        check("encapsulate_with", &mut |_| {
            core::mem::forget(ek.encapsulate_with(load));
        });
        check("decapsulate_with", &mut |i| {
            dk.decapsulate_with(&inputs[usize::from(i)], load).unwrap();
        });
        // Each check makes six calls, and each call takes a key that was made before it.
        let mut senders: Vec<_> = (0..12)
            .map(|_| ephemeral::EncapsulationKey::from_bytes(eph, ek.bytes()).unwrap())
            .collect();
        let mut receivers: Vec<_> = (0..12)
            .map(|_| ephemeral::DecapsulationKey::generate(eph).unwrap())
            .collect();
        let unsalted = &inputs[0][..eph.ciphertext_len()];
        check("ephemeral encapsulate_with", &mut |_| {
            core::mem::forget(senders.pop().unwrap().encapsulate_with(load));
        });
        check("ephemeral decapsulate_with", &mut |_| {
            let dk = receivers.pop().unwrap();
            dk.decapsulate_with(unsalted, load).unwrap();
        });
        check("ephemeral encapsulate", &mut |_| {
            core::mem::forget(senders.pop().unwrap().encapsulate());
        });
        check("ephemeral decapsulate", &mut |_| {
            core::mem::forget(receivers.pop().unwrap().decapsulate(unsalted));
        });
        check("encapsulate", &mut |_| {
            let r = ek.encapsulate();
            core::hint::black_box(&r);
            core::mem::forget(r);
        });
        check("decapsulate", &mut |i| {
            let r = dk.decapsulate(&inputs[usize::from(i)]);
            core::hint::black_box(&r);
            core::mem::forget(r);
        });
    }
}

/// The clear of an entry point follows its scrub of the stack, which leaves addresses in registers.
#[test]
#[cfg_attr(debug_assertions, ignore = "an unoptimized epilogue writes a register")]
#[expect(clippy::mem_forget, reason = "test keys and secrets, left so that no release follows")]
fn the_entry_points_clear_the_registers_last() {
    let (alg, key) = (ALGORITHMS[0], key_of(ALGORITHMS[0], 1));
    let (set, ct) = (alg.param_set(), vec![0; alg.ciphertext_len()]);
    let cleared = |name: &str, f: &mut dyn FnMut()| {
        let seen = crate::testkit::registers::after(enter, &mut Call(f));
        // The result and the epilogue may go through the first three, and one may hold the flag of
        // `test_hooks`.
        assert!(seen[3..].iter().all(|&r| r <= 1), "{name} {seen:x?}");
    };
    cleared("generate", &mut || core::mem::forget(generate(set)));
    cleared("load", &mut || core::mem::forget(load(set, key.expose_bytes())));
    cleared("from_seed", &mut || core::mem::forget(DecapsulationKey::from_seed(alg, key.expose_seed().unwrap())));
    cleared("encapsulate", &mut || core::mem::forget(encapsulate(set, key.key.public())));
    cleared("decapsulate", &mut || core::mem::forget(decapsulate(set, &key.key, &ct)));
}

#[test]
#[ignore = "run in a child process by the test below"]
fn masked_child() {
    if child::is_child() {
        the_registers_do_not_depend_on_secrets();
        super::tests::the_dead_stack_does_not_depend_on_secrets();
        child::child_done();
    }
}

/// The entry points choose their routines by the processor. Withholding features reaches some of
/// the others, and none that only another model of processor selects.
#[test]
fn nothing_depends_on_secrets_under_any_mask() {
    #[cfg(target_arch = "x86_64")]
    let masks = [
        "",
        "zmm-hint",
        "zmm-hint,intel",
        "zmm-hint,vnni",
        "vnni",
        "avx512f",
        "avx512",
    ];
    #[cfg(target_arch = "aarch64")]
    let masks = ["", "sha3", "neoverse-n1", "neoverse-v", "dit"];
    for mask in masks {
        let path = concat!(module_path!(), "::masked_child");
        child::assert_child_passed(&child::run_masked_child(path, mask, &[]));
    }
}
