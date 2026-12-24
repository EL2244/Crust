//! The operations at all twelve parameter sets, for the taint tools and the scan. The argument is CONFIGURATION[,all][,OFFSET,OFFSET].
//! With all, public keys, ciphertexts and salts count as secrets too. An operation returns 1 if it takes the other outcome.
use super::ct::{self, Lib, Op};
use super::{DRAW, NEXT, configuration, draw, source, with_draw};
use core::slice::{from_raw_parts, from_raw_parts_mut};
use fastfrodo::frodo::{self, ephemeral};
use std::ffi::{CStr, CString};

static mut ALL: u8 = 0;

fn text(s: String) -> &'static CStr {
    Box::leak(CString::new(s).unwrap().into_boxed_c_str())
}
/// Copies and leaves nothing in a register, so that what is left after an operation is the crate's.
#[inline(never)]
fn give(out: &mut [u8], from: &[u8]) {
    assert!(out.len() == from.len() && !out.is_empty());
    let (to, from, n) = (out.as_mut_ptr(), from.as_ptr(), out.len());
    #[cfg(target_arch = "x86_64")]
    unsafe {
        core::arch::asm!("rep movsb", inout("rdi") to => _, inout("rsi") from => _, inout("rcx") n => _)
    };
    #[cfg(target_arch = "aarch64")]
    unsafe {
        core::arch::asm!("2: ldrb {b:w}, [{from}], #1", "strb {b:w}, [{to}], #1", "subs {n}, {n}, #1", "b.ne 2b", "mov {b}, #0",
            b = out(reg) _, to = inout(reg) to => _, from = inout(reg) from => _, n = inout(reg) n => _)
    };
}
fn publish(bytes: &[u8]) {
    unsafe { ct::ct_public(bytes.as_ptr().cast_mut(), bytes.len()) }
}

macro_rules! family {
    ($family:ident, $m:ident, $public:expr, $($set:ident),*) => {
        pub mod $family {
            use super::*;
            use $m::{Algorithm, DecapsulationKey as Private, EncapsulationKey as Public};
            pub static SETS: [&Algorithm; 6] = [$(&$m::$set),*];
            type Prepare = fn(&'static Algorithm, &mut [u8], &mut [u8], &[u8]);
            type Run = fn(&'static Algorithm, &mut [u8], &[u8]) -> Option<()>;
            struct Case(&'static Algorithm, Prepare, Run);

            unsafe extern "C" fn prepare(op: &Op, work: *mut u8, secret: *mut u8, inputs: *const u8) {
                let (case, n) = (unsafe { &*op.arg.cast::<Case>() }, op.work_len);
                let (w, s) = unsafe { (from_raw_parts_mut(work, n), from_raw_parts_mut(secret, n)) };
                s.fill(unsafe { ALL });
                case.1(case.0, w, s, unsafe { from_raw_parts(inputs, op.len) })
            }
            unsafe extern "C" fn run(op: &Op, out: *mut u8, work: *const u8) -> i32 {
                let case = unsafe { &*op.arg.cast::<Case>() };
                let (o, w) = unsafe { (from_raw_parts_mut(out, op.out_len), from_raw_parts(work, op.work_len)) };
                case.2(case.0, o, w).is_none().into()
            }
            /// An operation whose inputs are two draws: for a key, and for an encapsulation.
            pub fn op(a: &'static Algorithm, name: &'static CStr, work: usize, p: Prepare, r: Run) -> Op {
                let set = text(a.name().replace("FrodoKEM-", ""));
                let mut op = Op::new(set, name, c"Key:112,Coins:112", a.shared_secret_len(), run).prepared(work, prepare).len(2 * DRAW);
                op.arg = (&raw const *Box::leak(Box::new(Case(a, p, r)))).cast();
                op
            }
            pub fn key(a: &'static Algorithm, i: &[u8]) -> Private {
                with_draw(&i[..DRAW], || Private::generate(a).unwrap())
            }
            fn public(key: &Private) -> Vec<u8> {
                $public(key)
            }
            /// The key in the draft's encoding, in which s and S^T are secret.
            fn stored(a: &'static Algorithm, w: &mut [u8], s: &mut [u8], i: &[u8]) {
                let (sec, sk) = (a.shared_secret_len(), a.decapsulation_key_len());
                w[..sk].copy_from_slice(key(a, i).expose_bytes());
                s[..sec].fill(1);
                s[sec + a.encapsulation_key_len()..sk - sec].fill(1)
            }
            fn coins(a: &'static Algorithm, w: &mut [u8], s: &mut [u8], i: &[u8]) {
                w[..DRAW].copy_from_slice(&draw(&i[DRAW..]));
                w[DRAW..].copy_from_slice(&public(&key(a, i)));
                s[..DRAW].fill(1)
            }
            fn ciphertext(a: &'static Algorithm, w: &mut [u8], s: &mut [u8], i: &[u8]) {
                stored(a, w, s, i);
                let to = Public::from_bytes(a, &public(&key(a, i))).unwrap();
                w[a.decapsulation_key_len()..].copy_from_slice(with_draw(&i[DRAW..], || to.encapsulate().unwrap()).0.as_ref())
            }
            fn refused(a: &'static Algorithm, o: &mut [u8], w: &[u8]) -> Option<()> {
                give(o, &w[..o.len()]);
                Private::from_bytes(a, w).err().map(drop)
            }

            pub fn ops(ops: &mut Vec<Op>) {
                for a in SETS {
                    let (pk, sk, ct) = (a.encapsulation_key_len(), a.decapsulation_key_len(), a.ciphertext_len());
                    ops.push(op(a, c"generate", DRAW, |_, w, s, i| { w.copy_from_slice(&draw(&i[..DRAW])); s.fill(1) }, |a, o, w| {
                        unsafe { NEXT = w.as_ptr() };
                        let key = Private::generate(a).ok()?;
                        Some(give(o, &key.expose_bytes()[..o.len()]))
                    }));
                    ops.push(op(a, c"load", sk, stored, |a, o, w| {
                        let key = Private::from_bytes(a, w).ok()?;
                        Some(give(o, &key.expose_bytes()[..o.len()]))
                    }));
                    ops.push(op(a, c"refuse-range", sk, |a, w, s, i| { stored(a, w, s, i); w[w.len() - a.shared_secret_len() - 1] = 64 }, refused));
                    ops.push(op(a, c"refuse-hash", sk, |a, w, s, i| { stored(a, w, s, i); w[w.len() - 1] ^= 1 }, refused));
                    ops.push(op(a, c"encapsulate-with", DRAW + pk, coins, |a, o, w| {
                        unsafe { NEXT = w.as_ptr() };
                        let (c, ()) = Public::from_bytes(a, &w[DRAW..]).ok()?.encapsulate_with(|k| give(o, k)).ok()?;
                        Some(publish(c.as_ref()))
                    }));
                    ops.push(op(a, c"decapsulate-with", sk + ct, ciphertext, |a, o, w| {
                        let (sk, ct) = w.split_at(a.decapsulation_key_len());
                        Private::from_bytes(a, sk).ok()?.decapsulate_with(ct, |k| give(o, k)).ok()
                    }));
                    ops.push(op(a, c"encapsulate", DRAW + pk, coins, |a, o, w| {
                        unsafe { NEXT = w.as_ptr() };
                        let (c, k) = Public::from_bytes(a, &w[DRAW..]).ok()?.encapsulate().ok()?;
                        publish(c.as_ref());
                        Some(give(o, k.expose()))
                    }));
                    ops.push(op(a, c"decapsulate", sk + ct, ciphertext, |a, o, w| {
                        let (sk, ct) = w.split_at(a.decapsulation_key_len());
                        let k = Private::from_bytes(a, sk).ok()?.decapsulate(ct).ok()?;
                        Some(give(o, k.expose()))
                    }));
                }
            }
        }
    };
}
family!(plain, frodo, |k: &Private| k.encapsulation_key().bytes().to_vec(),
    FRODO_640_AES, FRODO_976_AES, FRODO_1344_AES, FRODO_640_SHAKE, FRODO_976_SHAKE, FRODO_1344_SHAKE);
family!(once, ephemeral, |k: &Private| k.encapsulation_key_bytes().to_vec(),
    EFRODO_640_AES, EFRODO_976_AES, EFRODO_1344_AES, EFRODO_640_SHAKE, EFRODO_976_SHAKE, EFRODO_1344_SHAKE);

fn seed_form(a: &'static frodo::Algorithm, w: &mut [u8], s: &mut [u8], i: &[u8]) {
    w.copy_from_slice(plain::key(a, i).expose_seed().unwrap());
    s.fill(1)
}

pub fn open(arg: &str) -> Option<&'static Lib> {
    let mut words = arg.split(',');
    let name = words.next()?;
    let (all, offsets): (Vec<_>, Vec<_>) = words.partition(|&w| w == "all");
    unsafe { ALL = all.len() as u8 };
    let offsets: Vec<isize> = offsets.iter().map(|w| w.parse().unwrap()).collect();
    if name != "native" {
        configuration::choose(name, &offsets)?;
    }
    fastfrodo::rng::install_entropy_source(source).ok()?;
    let mut ops = Vec::new();
    plain::ops(&mut ops);
    for a in plain::SETS {
        ops.push(plain::op(a, c"seed", a.seed_form_len(), seed_form, |a, o, w| {
            let key = frodo::DecapsulationKey::from_seed(a, w).ok()?;
            Some(give(o, &key.expose_bytes()[..o.len()]))
        }));
        ops.push(plain::op(a, c"refuse-seed", a.seed_form_len(), |a, w, s, i| { seed_form(a, w, s, i); w[w.len() - 1] ^= 1 }, |a, o, w| {
            give(o, &w[..o.len()]);
            frodo::DecapsulationKey::from_seed(a, w).err().map(drop)
        }));
    }
    once::ops(&mut ops);
    Some(Box::leak(Box::new(Lib::new(text(name.into()), ops.leak()))))
}
