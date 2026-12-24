//! What follows secrets in the compiled code, on x86-64 and AArch64 Linux in optimised builds.
#![cfg(all(any(target_arch = "x86_64", target_arch = "aarch64"), target_os = "linux", not(debug_assertions), not(miri)))]
use fastp::*;
use std::arch::asm;

/// An operation on secrets, as a function of d and k that returns what is public in its result.
type Call<'a, const L: usize> = dyn FnMut(&Secret<L>, &Secret<L>, &mut Secret<L>) -> Result<[[u8; L]; 2], Error> + 'a;

/// Calls f with each operation.
fn each<const L: usize>(mut f: impl FnMut(&str, &mut Call<L>)) {
    let w = &mut *Box::new(Work::new());
    let all = Cpu::detect();
    for cpu in [
        all.only(0),
        all.only(!(Cpu::IFMA | Cpu::AVX2 | Cpu::SVE2)),
        all.only(!Cpu::IFMA).prefer(Cpu::AVX2),
        all.only(31),
        all.only(!Cpu::TUNED),
        all,
    ] {
        let c = Curve::<L>::new(vec![0; CURVE_WORDS].leak(), w, cpu).unwrap();
        let q = c.public_key(w, &Secret([1; L])).unwrap();
        let (mut off, mut seed) = (q, Box::new(Secret([7; 32])));
        valgrind([UNDEFINED, seed.0.as_ptr() as usize, 32, 0, 0, 0]);
        let peer = c.prepare_peer(w, vec![0; PEER_WORDS], &q, &seed).unwrap();
        off.0[0][9] ^= 1;
        f("ecdh", &mut |d, _, x| c.ecdh(w, x, d, &q, &Secret([7; 32])).map(|_| [[0; L]; 2]));
        for (name, point) in [("ecdh, another seed", &q), ("ecdh refused", &off)] {
            f(name, &mut |d, _, x| {
                seed.0.iter_mut().zip(&d.0).for_each(|(s, d)| unsafe { std::ptr::write_volatile(s, *d) });
                c.ecdh(w, x, d, point, &seed).map(|_| [[0; L]; 2])
            });
        }
        let mut words = vec![0; PEER_WORDS];
        for (name, point) in [("prepare_peer", &q), ("prepare_peer refused", &off)] {
            f(name, &mut |d, _, _| {
                seed.0.iter_mut().zip(&d.0).for_each(|(s, d)| unsafe { std::ptr::write_volatile(s, *d) });
                std::hint::black_box(c.prepare_peer(w, &mut words[..], point, &seed)).map(|_| [[0; L]; 2])
            });
        }
        f("ecdh_prepared", &mut |d, _, x| c.ecdh_prepared(w, x, d, &peer).map(|_| [[0; L]; 2]));
        f("ecdh_prepared, another seed", &mut |d, _, x| {
            seed.0.iter_mut().zip(&d.0).for_each(|(s, d)| unsafe { std::ptr::write_volatile(s, *d) });
            let peer = c.prepare_peer(w, &mut words[..], &q, &seed)?;
            c.ecdh_prepared(w, x, d, &peer).map(|_| [[0; L]; 2])
        });
        let e = Box::leak(Box::new(Curve::<L>::new(vec![0; CURVE_WORDS].leak(), w, cpu).unwrap()));
        let e = e.extend(vec![0; EXTRA_WORDS].leak(), w).unwrap();
        let (mut product, mut eight) = (Box::new(Secrets([[0; L]; 2])), Box::new(Secrets([[1; L]; 8])));
        f("multiply", &mut |d, _, _| e.multiply(w, &mut product, d, &q, &Secret([7; 32])).map(|_| [[0; L]; 2]));
        f("multiply, another seed", &mut |d, _, _| {
            seed.0.iter_mut().zip(&d.0).for_each(|(s, d)| unsafe { std::ptr::write_volatile(s, *d) });
            e.multiply(w, &mut product, d, &q, &seed).map(|_| [[0; L]; 2])
        });
        let (mut digests, mut out) = (Box::new([1; 8 * 48]), Box::new([[[0; L]; 2]; 8])); // secrets go to place 3 alone, whose result is returned
        for name in ["public_keys8", "sign8"] {
            f(name, &mut |d, _, _| {
                eight.0[3].iter_mut().zip(&d.0).for_each(|(s, d)| unsafe { std::ptr::write_volatile(s, *d) });
                digests[3 * 48..4 * 48].iter_mut().zip(&d.0).for_each(|(s, d)| unsafe { std::ptr::write_volatile(s, *d) });
                if name == "sign8" {
                    e.sign8(w, &mut out, &eight, &eight, &digests[..]).map(|_| out[3])
                } else {
                    e.public_keys8(w, &mut out, &eight).map(|_| out[3])
                }
            });
        }
        f("public_key", &mut |d, _, _| c.public_key(w, d).map(|q| q.0));
        f("sign", &mut |d, k, _| c.sign(w, d, k, &d.0[..48]).map(|rs| rs.0));
    }
}

#[cfg(target_arch = "x86_64")]
fn valgrind(request: [usize; 6]) -> usize {
    let mut r = 0;
    unsafe {
        asm!("rol rdi, 3; rol rdi, 13; rol rdi, 61; rol rdi, 51; xchg rbx, rbx", in("rax") &request, inout("rdx") r, out("rdi") _);
    };
    r
}

#[cfg(target_arch = "aarch64")]
fn valgrind(request: [usize; 6]) -> usize {
    let mut r = 0;
    unsafe {
        asm!("ror x12, x12, 3; ror x12, x12, 13; ror x12, x12, 51; ror x12, x12, 61; orr x10, x10, x10", in("x4") &request, inout("x3") r);
    };
    r
}

/// Branches on x by way of flags alone, which an instruction passes on across a jump. A stock Valgrind does not see
/// this (tools/valgrind.sh).
fn through_flags(x: u64) {
    #[cfg(target_arch = "x86_64")]
    unsafe {
        asm!("lea {t}, [rip + 2f]; cmp {x}, 128; inc rax; jmp {t}; 2: jc 3f; nop; 3:", x = in(reg) x, t = out(reg) _, inout("rax") 0u64 => _);
    };
    #[cfg(target_arch = "aarch64")]
    unsafe {
        asm!("cmp {x}, 128; adcs xzr, xzr, xzr; bl 2f; b.eq 3f; nop; b 3f; 2: ret; 3:", x = in(reg) x, out("lr") _);
    };
}

/// Branches on x, and on a public number to the same place. A stock Valgrind joins the two.
fn joined(x: u64, public: u64) {
    #[cfg(target_arch = "x86_64")]
    unsafe {
        asm!("test {0}, {0}; jnz 3f; 2: nop; jmp 4f; 3: test {1}, {1}; jnz 2b; nop; 4:", in(reg) x, in(reg) public);
    };
    #[cfg(target_arch = "aarch64")]
    unsafe {
        asm!("cbnz {0}, 3f; 2: nop; b 4f; 3: cbnz {1}, 2b; nop; 4:", in(reg) x, in(reg) public);
    };
}

const UNDEFINED: usize = 0x4d430001;

/// Nothing but the status decides a branch or an address. On x86-64 valgrind hides the features that the assembly
/// needs, so there this reads the portable code.
fn taint_on<const L: usize>() {
    each::<L>(|name, call| {
        let (d, k, errors) = (Secret([1; L]), Secret([1; L]), valgrind([0x1201, 0, 0, 0, 0, 0]));
        let _ = [&d, &k].map(|x| valgrind([UNDEFINED, x.0.as_ptr() as usize, L, 0, 0, 0]));
        if std::hint::black_box(call(&d, &k, &mut Secret::zero()).is_err()) {
            std::hint::black_box(valgrind([0x1001, 0, 0, 0, 0, 0]));
        }
        let seen = valgrind([0x1201, 0, 0, 0, 0, 0]);
        let public = name.starts_with("prepare_peer") || name == "ecdh refused"; // else the status decides one branch
        assert_eq!(seen - errors, !public as usize, "{name}");
        if d.0[1] == 1 {
            std::hint::black_box(valgrind([0x1001, 0, 0, 0, 0, 0]));
        }
        let control = valgrind([0x1201, 0, 0, 0, 0, 0]);
        assert!(control > seen, "the control: a branch on d is not seen");
        through_flags(d.0[1] as u64);
        let flags = valgrind([0x1201, 0, 0, 0, 0, 0]);
        assert!(flags > control, "the control: flags are not followed (tools/valgrind.sh)");
        joined(d.0[1] as u64, control as u64);
        assert!(valgrind([0x1201, 0, 0, 0, 0, 0]) > flags, "the control: branches are joined (tools/valgrind.sh)");
    })
}

#[test]
#[ignore = "needs valgrind: make check-rust-taint"]
fn taint() {
    taint_on::<48>();
    taint_on::<66>();
}

const DEPTH: usize = 1 << 17;
#[repr(align(64))]
struct Saved([u8; 4096]);

/// Returns the vector registers (on AArch64 their low 128 bits) and the stack after the call.
#[inline(never)]
fn left(call: &mut dyn FnMut()) -> Vec<u8> {
    #[inline(never)]
    fn paint() {
        std::hint::black_box(&mut [0u8; DEPTH + 4096]);
    }
    let (mut saved, mut stack) = (Box::new(Saved([0; 4096])), vec![0; DEPTH]);
    paint();
    call();
    unsafe {
        #[cfg(target_arch = "x86_64")]
        asm!("xsave [r8]", "lea rsi, [rsp - {n}]", "rep movsb", n = const DEPTH, in("r8") &mut *saved, in("eax") 0xe6, in("edx") 0,
            inout("rdi") stack.as_mut_ptr() => _, inout("rcx") DEPTH => _, out("rsi") _);
        #[cfg(target_arch = "aarch64")]
        asm!(".irp r,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31", "str q\\r, [x0], 16", ".endr",
            "sub x3, sp, x2", "2:", "ldr x0, [x3], 8", "str x0, [x1], 8", "subs x2, x2, 8", "b.ne 2b",
            inout("x0") &mut *saved => _, inout("x1") stack.as_mut_ptr() => _, inout("x2") DEPTH => _, out("x3") _);
    };
    [&saved.0[..], &stack].concat()
}

/// Finds the last byte left by the call that goes back and forth with the key and is no copy of its public result.
fn found<const L: usize>(call: &mut Call<L>) -> Option<usize> {
    let (mut d, mut x, mut public) = (Box::new(Secret([1; L])), Box::new(Secret::zero()), Box::new([[0; L]; 2]));
    let [_, a, b, c, e] = [(); 5].map(|_| {
        d.0[1..].iter_mut().for_each(|x| *x ^= 0x55);
        (left(&mut || *public = call(&d, &d, &mut x).unwrap_or([[0; L]; 2])), *public)
    });
    let copy = |i: usize| a.1.as_flattened().iter().zip(b.1.as_flattened()).any(|pair| pair == (&a.0[i], &b.0[i]));
    (0..a.0.len()).rfind(|&i| a.0[i] != b.0[i] && a.0[i] == c.0[i] && b.0[i] == e.0[i] && !copy(i))
}

fn residue_on<const L: usize>() {
    each::<L>(|name, call| assert_eq!(found(call), None, "{name}"));
    let on_stack = found::<L>(&mut |d, _, _| {
        let mut below = [0; 1024];
        below[9] = unsafe { std::ptr::read_volatile(&d.0[9]) };
        std::hint::black_box(&mut below);
        Ok([[0; L]; 2])
    });
    assert!(on_stack >= Some(size_of::<Saved>()), "the control: a byte of d on the stack is not seen");
}

#[test]
fn residue() {
    residue_on::<48>();
    residue_on::<66>();
}
