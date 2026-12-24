//! Planted leaks. Each check must report the cases named leak_* that it can see, and pass the ok_* ones.
use crate::{Case, Env};
use std::hint::black_box;
use sylvanite_ct::check::{PUBLIC, mark};

fn branch(e: &mut Env) {
    let mut a = e.secrets(256, |x| x);
    e.run(|| {
        let mut i = 0;
        while i < a.len() && a[i] & 3 == 0 {
            a[i] = black_box(a[i] + 4);
            i += 1
        }
    });
    e.show(&a)
}

/// One branch after a hash that takes some thousands of cycles.
fn once(e: &mut Env) {
    let (m, mut out) = (e.secrets(300, |x| x as u8), [0u8; 32]);
    e.run(|| {
        sylvanite_core::xof::shake256(&m, &mut out);
        if out[0] & 1 == 1 {
            out[1] = black_box(out[2])
        }
    });
    e.show(&out)
}

/// Memcheck trusts the mark; count.py does not.
fn marked(e: &mut Env) {
    let a = e.secrets(8, |x| x);
    mark::<PUBLIC, _>(&a[..]);
    e.run(|| if a.iter().any(|&x| x != 0) { black_box(1) } else { 0 });
}

fn index(e: &mut Env) {
    let (a, t) = (e.secrets(256, |x| x), e.kept("table", |e| e.publics(1 << 16, |x| x)));
    let t: &[u64; 1 << 16] = t[..].try_into().unwrap();
    e.shown(|| [a.iter().fold(0, |s, &x| s ^ t[x as usize & 0xffff])]);
}

fn divide(e: &mut Env) {
    let (a, d) = (e.secrets(256, |x| x), e.publics(1, |x| x >> 40 | 1));
    e.shown(|| [a.iter().fold(0, |s, &x| s ^ (x % d[0]))]);
}

/// A case that compares a secret with 128, runs some instructions, leaves the block by an indirect jump and then takes a conditional jump.
/// Instructions and jump are given for x86-64, then for aarch64; `{p}` is a public register.
macro_rules! flags {
    ($name:ident, $x86:literal, $jcc:literal, $a64:literal, $bcc:literal) => {
        fn $name(e: &mut Env) {
            let a = e.secrets(1, |x| x & 255);
            // SAFETY: both jumps stay inside the text, which changes only its operands and the flags.
            e.run(|| unsafe {
                #[cfg(target_arch = "x86_64")]
                std::arch::asm!("lea {t}, [rip + 2f]", "cmp {s}, 128", $x86, "jmp {t}", "2:", concat!($jcc, " 3f"), "nop", "3:",
                    s = in(reg) a[0], p = inout(reg) 5u64 => _, t = out(reg) _, options(nomem, nostack));
                #[cfg(target_arch = "aarch64")]
                std::arch::asm!("adr {t}, 2f", "cmp {s}, #128", $a64, "br {t}", "2:", concat!($bcc, " 3f"), "nop", "3:",
                    s = in(reg) a[0], p = in(reg) 5u64, t = out(reg) _, options(nomem, nostack));
            });
            e.show(&a)
        }
    };
}

// The secret reaches the jump only through the carry that inc keeps or sbcs reads.
flags!(carry, "inc {p}", "jc", "sbcs xzr, {p}, {p}", "b.lo");
// Only through the zero flag that a rotation keeps, or through the choice of ccmp between equal operands.
flags!(choice, "rol {p}, 1", "jz", "ccmp xzr, #0, #0, lo /* {p} */", "b.eq");
// The jump reads a flag that public operands have set since.
flags!(reset, "dec {p}", "jz", "sbcs xzr, {p}, {p}; cmp {p}, #5", "b.lo");

/// A jump on a secret, then a jump on a public value to the same place. Both ways lead there.
fn joined(e: &mut Env) {
    let a = e.secrets(1, |x| x & 1);
    // SAFETY: both jumps stay inside the text, which changes only the flags.
    e.run(|| unsafe {
        #[cfg(target_arch = "x86_64")]
        std::arch::asm!("test {s}, {s}", "jz 2f", "test {p}, {p}", "jz 2f", "nop", "2:", s = in(reg) a[0], p = in(reg) 0u64, options(nomem, nostack));
        #[cfg(target_arch = "aarch64")]
        std::arch::asm!("cbz {s}, 2f", "cbz {p}, 2f", "nop", "2:", s = in(reg) a[0], p = in(reg) 0u64, options(nomem, nostack));
    })
}

fn public(e: &mut Env) {
    let (a, t) = (e.secrets(3, |x| x), e.publics(256, |x| x));
    e.run(|| {
        sylvanite_ct::public_slice(&a[2..]);
        let x = t[sylvanite_ct::public64(a[0] & 255) as usize] ^ t[a[2] as usize & 255];
        if sylvanite_ct::public_bool(a[1] & 1 == 1) { black_box(x) } else { 0 }
    });
}

fn mask(e: &mut Env) {
    let a = e.secrets(3, |x| x);
    e.shown(|| [a[2] ^ (sylvanite_ct::barrier64(0u64.wrapping_sub(a[0] & 1)) & (a[1] ^ a[2]))]);
}

/// A copy of 256 KiB. What differs here comes from the memory system.
fn copy(e: &mut Env) {
    let (a, mut b) = (e.secrets(1 << 15, |x| x), vec![1; 1 << 15]);
    e.run(|| black_box(&mut b).copy_from_slice(&a));
    e.show(&b)
}

pub fn cases() -> Vec<Case> {
    let c = |name, run, timed| Case { name, run, timed };
    vec![
        c("leak_branch", branch as fn(&mut Env), true),
        c("leak_once", once, true),
        c("leak_marked", marked, true),
        c("leak_index", index, true),
        c("leak_divide", divide, false),
        c("leak_carry", carry, false),
        c("leak_choice", choice, false),
        c("leak_joined", joined, false),
        c("ok_reset", reset, false),
        c("ok_public", public, false),
        c("ok_mask", mask, true),
        c("ok_copy", copy, true),
    ]
}
