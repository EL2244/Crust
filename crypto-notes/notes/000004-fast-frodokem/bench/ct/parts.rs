//! The routines and the short functions on secrets, as an adapter for tools/ct at the root of the repository. build.sh
//! adds this file to a copy of the crate, as a child of frodo. Each call runs in the modes of an operation (MXCSR, DIT),
//! with the routine that the crate chooses for the processor.
use super::hash::{self, Engine};
use super::kernel::{self, Form};
use super::params::{Level, ParamSet, Prg};
use super::product::{self, Generator};
use super::codec;
use crate::keccak::Keccak;
use core::slice::from_raw_parts_mut;
use std::ffi::{CStr, CString, c_char};

mod ct;
use ct::{Lib, Op};

/// The engine, the set, the output and the inputs. It calls mark before the part that is timed.
type Body = fn(Engine, ParamSet, &mut [u8], &mut [u8]);
struct Part {
    level: Level,
    body: Body,
}

const N: usize = 640;
const WIDE: usize = 16 * N;
const TABLE: usize = 32 * N + 256;
const STRIDE: usize = 1472;
const RATE: usize = 168;

unsafe extern "C" fn run(op: &Op, out: *mut u8, work: *const u8) -> i32 {
    // SAFETY: the tools give buffers of these lengths, and fill work anew before each call.
    let (part, o, w) = unsafe {
        (&*op.arg.cast::<Part>(), from_raw_parts_mut(out, op.out_len), from_raw_parts_mut(work.cast_mut(), op.work_len))
    };
    let _dit = crate::cpu::DitGuard::new();
    let _steady = kernel::SteadyMultiply::begin();
    let set = ParamSet { level: part.level, prg: Prg::Aes, ephemeral: false };
    (part.body)(Engine::new(kernel::detect()), set, o, w);
    0
}

/// The inputs as they are, all taken as secret.
unsafe extern "C" fn copy(op: &Op, work: *mut u8, secret: *mut u8, inputs: *const u8) {
    unsafe { (work.copy_from(inputs, op.work_len), secret.write_bytes(1, op.work_len)) };
}

/// The table of the aarch64 products for S^T and seedA, its key schedule in 192 bytes, and the other inputs.
unsafe extern "C" fn table(op: &Op, work: *mut u8, secret: *mut u8, inputs: *const u8) {
    let rest = op.work_len - TABLE - 192;
    let (w, i) = unsafe { (from_raw_parts_mut(work, op.work_len), core::slice::from_raw_parts(inputs, WIDE + 16 + rest)) };
    let Form::Arm { layout, .. } = kernel::detect() else { unreachable!() };
    let rk = schedule(&i[WIDE..WIDE + 16]);
    kernel::prepare(layout, &mut w[..TABLE], &i[..WIDE], &rk, N, op.len == 1);
    w[TABLE..TABLE + 176].copy_from_slice(&rk);
    w[TABLE + 192..].copy_from_slice(&i[WIDE + 16..]);
    unsafe { secret.write_bytes(1, op.work_len) };
}

/// S^T, the key schedule of seedA in 192 bytes, and a Keccak state.
unsafe extern "C" fn keyed(op: &Op, work: *mut u8, secret: *mut u8, inputs: *const u8) {
    let rest = op.work_len - WIDE - 192;
    let (w, i) = unsafe { (from_raw_parts_mut(work, op.work_len), core::slice::from_raw_parts(inputs, WIDE + 16 + rest)) };
    w[..WIDE].copy_from_slice(&i[..WIDE]);
    w[WIDE..WIDE + 176].copy_from_slice(&schedule(&i[WIDE..WIDE + 16]));
    w[WIDE + 192..].copy_from_slice(&i[WIDE + 16..]);
    unsafe { secret.write_bytes(1, op.work_len) };
}

fn schedule(seed: &[u8]) -> [u8; 176] {
    Generator::new(ParamSet { level: Level::N640, prg: Prg::Aes, ephemeral: false }, seed).schedule
}
fn mark() {
    unsafe { ct::ct_mark() }
}
fn lanes<const K: usize>(bytes: &mut [u8]) -> &mut [u64; K] {
    assert!(bytes.len() >= 8 * K && bytes.as_ptr().cast::<u64>().is_aligned());
    unsafe { &mut *bytes.as_mut_ptr().cast() }
}
/// Copies the front of w to o, for a function that works in place.
fn start<'a>(o: &mut [u8], w: &'a mut [u8]) -> &'a mut [u8] {
    let (front, rest) = w.split_at_mut(o.len());
    o.copy_from_slice(front);
    mark();
    rest
}
fn word(o: &mut [u8], value: u64) {
    o.copy_from_slice(&((value | value >> 32) as u32).to_le_bytes())
}

static mut NEXT: *const u8 = core::ptr::null();
fn source(dest: &mut [u8]) -> Result<(), crate::error::OpaqueError> {
    dest.copy_from_slice(unsafe { core::slice::from_raw_parts(NEXT, dest.len()) });
    Ok(())
}

fn aes(e: Engine, left: bool, o: &mut [u8], w: &mut [u8]) {
    let Form::X86 { aes, ride, .. } = e.form else { unreachable!() };
    let blocks = if ride { 46 } else { 0 };
    let (out, rest) = o.split_at_mut(WIDE);
    let (scratch, stream) = rest.split_at_mut(30_976 + WIDE);
    scratch[..200].copy_from_slice(&w[WIDE + 192..]);
    let (s, rk, stream) = (&w[..WIDE], w[WIDE..WIDE + 176].try_into().unwrap(), &mut stream[..blocks * RATE]);
    mark();
    (if left { kernel::aes_sa } else { kernel::aes_as })(aes, out, s, rk, stream, scratch, N, blocks, RATE)
}

fn parts(w: &mut [u8]) -> (&mut [u8], &[u8; 176], &mut [u8]) {
    let (table, rest) = w.split_at_mut(TABLE);
    let (rk, rest) = rest.split_at_mut(192);
    (table, rk[..176].try_into().unwrap(), rest)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn ct_open(arg: *const c_char) -> Option<&'static Lib> {
    unsafe { *arg == 0 }.then_some(())?;
    crate::rng::install_entropy_source(source).ok()?;
    let mut ops = Vec::new();
    let mut add = |level, name: &'static CStr, inputs: &str, out, body: Body| {
        let set = match level {
            Level::N640 => c"640",
            Level::N976 => c"976",
            Level::N1344 => c"1344",
        };
        let given: usize = inputs.split(',').map(|x| x.split([':', '=']).nth(1).unwrap().parse::<usize>().unwrap()).sum();
        let text: &'static CStr = Box::leak(CString::new(inputs).unwrap().into_boxed_c_str());
        let op = Op::new(set, name, text, out, run);
        let mut op = match name.to_bytes() {
            b"aes_as" | b"aes_sa" | b"prepare" | b"prepare_by_column" => op.prepared(given + 176, keyed),
            b"as_tile" => op.prepared(given - WIDE + TABLE + 176, table).len(1),
            b"sa_tile" | b"table_rows_as" | b"table_rows_sa" => op.prepared(given - WIDE + TABLE + 176, table),
            _ => op.prepared(given, copy),
        };
        op.arg = (&raw const *Box::leak(Box::new(Part { level, body }))).cast();
        ops.push(op)
    };
    let (low, high) = (Level::N640, Level::N1344);
    add(low, c"sample", "R:128", 128, |_, s, o, w| { let t = s.table(); start(o, w); kernel::sample(o, &t) });
    for (level, sec) in [(low, 16), (Level::N976, 24), (high, 32)] {
        add(level, c"decode", "C:128,M:128", sec, |_, s, o, w| { mark(); codec::decode_difference(s, o, &w[..128], &w[128..]) });
        add(level, c"add_message", &format!("V:128,E:128,Mu:{sec}"), 128, |_, s, o, w| {
            mark();
            codec::add_message(s, o, &w[..128], &w[128..256], &w[256..])
        });
    }
    let difference: Body = |_, s, o, w| { let (x, y) = w.split_at(w.len() / 2); mark(); word(o, codec::difference(s, x, y)) };
    add(low, c"difference", "X:128,Y:128", 4, difference);
    add(high, c"difference", "X:128,Y:128", 4, difference);
    add(low, c"difference_long", "X:10240,Y:10240", 4, difference);
    for (level, sec) in [(low, 16), (high, 32)] {
        add(level, c"select", &format!("Diff:8,Same:{sec},Other:{sec}"), sec, |_, _, o, w| {
            let (same, other) = w[8..].split_at(o.len());
            mark();
            codec::select(u64::from_le_bytes(w[..8].try_into().unwrap()), o, same, other)
        });
        add(level, c"derive", &format!("pkh:{sec},Mu:{sec},salt:{}", 2 * sec), 3 * sec, |e, s, o, w| {
            let n = s.sec_len();
            mark();
            hash::short(e.perm, s, &w[..n], &w[n..2 * n], &w[2 * n..], o)
        });
        add(level, c"pack", "C:128", if sec == 16 { 120 } else { 128 }, |_, s, o, w| { mark(); codec::pack(s, o, w) });
    }
    add(high, c"bytes_eq", "X:32,Y:32", 1, |_, _, o, w| { mark(); o[0] = crate::ct::bytes_eq(&w[..32], &w[32..]).declassify().into() });
    add(low, c"excess", "St:10240", 4, |_, s, o, w| { mark(); word(o, codec::excess(s, w)) });
    // A control: the same function on fixed data. The input is copied by the tools, and not read.
    add(low, c"unread", "St:10240", 4, |_, s, o, _| { static FIXED: [u8; WIDE] = [0; WIDE]; mark(); word(o, codec::excess(s, core::hint::black_box(&FIXED))) });
    add(low, c"add_noise", "E:10240,P:10240", WIDE, |e, s, o, w| { let p = start(o, w); product::add_sa(e.form, s, o, p) });
    add(low, c"draw", "Draw:112", 112, |_, _, o, w| {
        unsafe { NEXT = w.as_ptr() };
        mark();
        super::draw(o.try_into().unwrap()).unwrap_or(())
    });
    add(low, c"keccak", "State:200", 200, |_, _, o, w| { let k = Keccak::detect(); start(o, w); k.f1600(lanes(o)) });
    add(low, c"absorb_and_squeeze", "A:200,B:200,In:336", 400 + 336, |e, _, o, w| {
        let (states, out) = o.split_at_mut(400);
        let input = start(states, w);
        let (a, b) = states.split_at_mut(200);
        hash::absorb_and_squeeze(e, RATE, lanes(a), input, lanes(b), out)
    });
    match kernel::detect() {
        Form::X86 { sponge2, rows, .. } => {
            if sponge2.is_some() {
                add(low, c"sponge2", "A:200,B:200,In:168", 400 + RATE, |_, _, o, w| {
                    let (states, out) = o.split_at_mut(400);
                    let input = start(states, w);
                    crate::kernels::frodo::sponge2(lanes(states), input, out, 1, RATE, RATE)
                });
            } else {
                add(low, c"keccak_pair", "A:200,B:200", 400, |_, _, o, w| { let k = Keccak::detect(); start(o, w); k.f1600_pair(lanes(o)) });
            }
            add(low, c"rows_as", "St:10240,rows:10240", 128, |e, s, o, w| { mark(); product::dot8(e.form, s, o, &w[WIDE..], &w[..WIDE], &[]) });
            #[cfg(target_arch = "x86_64")]
            // A control: the product under the MXCSR of a fresh thread.
            add(low, c"rows_as_without_mxcsr", "St:10240,rows:10240", 128, |e, s, o, w| {
                unsafe { core::arch::asm!("vldmxcsr [{}]", "lfence", in(reg) &0x1f80u32, options(nostack)) };
                mark();
                product::dot8(e.form, s, o, &w[WIDE..], &w[..WIDE], &[])
            });
            let count = if rows.get() == kernel::RowsForm::Avx2 { 4 } else { 8 };
            add(low, c"rows_sa", &format!("Sum:10240,St:10240,rows:{}", count * STRIDE), WIDE, |e, _, o, w| {
                let Form::X86 { rows, .. } = e.form else { unreachable!() };
                let w = start(o, w);
                kernel::rows_sa(rows, o, &w[..WIDE], 8, &w[WIDE..], N, STRIDE)
            });
            let out = 2 * WIDE + 30_976 + 46 * RATE;
            add(low, c"aes_as", "St:10240,seed:16,State:200", out, |e, _, o, w| aes(e, false, o, w));
            add(low, c"aes_sa", "St:10240,seed:16,State:200", out, |e, _, o, w| aes(e, true, o, w));
        }
        Form::Arm { .. } => {
            macro_rules! arm {
                ($name:literal, $inputs:literal, $out:expr, |$l:ident, $o:ident, $w:ident| $body:block) => {
                    add(low, $name, $inputs, $out, |e, _, $o, $w| {
                        let Form::Arm { layout: $l, .. } = e.form else { unreachable!() };
                        $body
                    })
                };
            }
            #[cfg(target_arch = "aarch64")]
            if crate::cpu::aarch64::Sha3::get().is_some() {
                // The crate does not choose this routine on Neoverse V1 and V2, which run it.
                add(low, c"keccak_sha3", "State:200", 200, |_, _, o, w| {
                    unsafe extern "C" {
                        fn fastfrodo_sha3_keccak_f1600_x1_sha3(a: *mut u64, rc: *const u64);
                    }
                    start(o, w);
                    unsafe { fastfrodo_sha3_keccak_f1600_x1_sha3(o.as_mut_ptr().cast(), crate::keccak::ROUND_CONSTANTS.0.as_ptr()) }
                });
            }
            arm!(c"prepare", "St:10240,seed:16", TABLE, |l, o, w| {
                mark();
                kernel::prepare(l, o, &w[..WIDE], w[WIDE..WIDE + 176].try_into().unwrap(), N, false)
            });
            arm!(c"prepare_by_column", "St:10240,seed:16", TABLE, |l, o, w| {
                mark();
                kernel::prepare(l, o, &w[..WIDE], w[WIDE..WIDE + 176].try_into().unwrap(), N, true)
            });
            add(low, c"add_words", "E:10240,P:10240", WIDE, |_, _, o, w| { let p = start(o, w); codec::add_words(o, p) });
            arm!(c"sa_tile", "St:10240,seed:16,A:200,B:200", 128, |l, o, w| {
                let (table, rk, states) = parts(w);
                mark();
                kernel::sa_tile(l, o, table, rk, N, 8, lanes::<50>(states))
            });
            arm!(c"as_tile", "St:10240,seed:16,A:200,B:200", 128, |l, o, w| {
                let ((table, rk, states), k) = (parts(w), if l.get() == kernel::Layout::Dot { 1 } else { 2 });
                mark();
                kernel::as_tile(l, &mut o[..64 * k], table, rk, N, 8, &mut lanes::<50>(states)[..25 * k])
            });
            arm!(c"table_rows_as", "St:10240,seed:16,rows:5120", 64, |l, o, w| {
                let (table, _, rows) = parts(w);
                mark();
                kernel::table_rows_as(l, o, rows, 2 * N, table, N)
            });
            arm!(c"table_rows_sa", "St:10240,seed:16,Sum:10240,rows:10240", WIDE, |l, o, w| {
                let (table, _, rest) = parts(w);
                let rows = start(o, rest);
                kernel::table_rows_sa(l, o, rows, 2 * N, table, 8, N, 8)
            });
        }
    }
    Some(Box::leak(Box::new(Lib::new(c"parts", ops.leak()))))
}
