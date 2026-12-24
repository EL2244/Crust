//! The cases of tools/ct as operations of ct.h. The argument of `ct_open` is LEVEL or LEVEL,NAME,...: base, v3 or best
//! (with +left for scan, see marks.rs), and the timed cases or the named ones. A name that ends in _ stands for all that begin with it.

#[path = "../../../../../tools/ct/ct.rs"]
mod ct;
#[cfg(sylvanite_ct_check)]
mod marks;
mod mode;

use ct::{Lib, Op};
use ctcheck::{Case, Env, Tape, cases};
use std::cell::Cell;
use std::ffi::{CStr, CString, c_char};
use std::slice::{from_raw_parts, from_raw_parts_mut};
use std::sync::OnceLock;
use sylvanite_ct::cpu::{Level, level, limit};

#[cfg(sylvanite_ct_check)]
use marks::Pool as System;
#[cfg(not(sylvanite_ct_check))]
use std::alloc::System;

#[global_allocator]
static ALLOCATOR: sylvanite_ct::Wiping<System> = sylvanite_ct::Wiping(System);

/// The system's random bytes are constant, so that calls can be repeated.
#[unsafe(no_mangle)]
unsafe extern "Rust" fn __getrandom_v03_custom(to: *mut u8, n: usize) -> Result<(), getrandom::Error> {
    Ok(unsafe { to.write_bytes(7, n) })
}

thread_local!(static OUT: Cell<&'static mut [u8]> = const { Cell::new(&mut []) });

/// What does not fit is dropped.
fn show(x: &[u8]) {
    let mut out = OUT.take();
    let n = x.len().min(out.len());
    out.split_off_mut(..n).unwrap().copy_from_slice(&x[..n]);
    OUT.set(out);
}

/// Whether the case calls the library's interface, which sets the processor's mode and cleans up after itself.
fn interface(case: &Case) -> bool {
    ["api_", "app_", "x86_"].iter().any(|p| case.name.starts_with(p)) && case.name != "api_mixed"
}

unsafe extern "C" fn run(op: &Op, out: *mut u8, work: *const u8) -> i32 {
    // SAFETY: the tools pass buffers of these lengths; the references do not outlive the call.
    let (case, bytes): (&Case, _) = unsafe { (&*op.arg.cast(), from_raw_parts(work, op.len)) };
    OUT.set(unsafe { from_raw_parts_mut(out, op.out_len) });
    #[cfg(not(sylvanite_ct_check))]
    let around = [|| unsafe { ct::ct_mark() }, || (), || ()];
    #[cfg(sylvanite_ct_check)]
    let around = marks::around(interface(case));
    let saved = (!interface(case)).then(mode::enter);
    (case.run)(&mut Env::new(case.name, 0, Some(Tape { bytes, show, around })));
    saved.map(mode::leave);
    #[cfg(sylvanite_ct_check)]
    marks::end();
    0
}

/// All inputs are secret. A word that begins with add5 becomes an address in this process, below the modulus of 48 bits.
unsafe extern "C" fn prepare(op: &Op, work: *mut u8, secret: *mut u8, inputs: *const u8) {
    unsafe extern "C" {
        fn mmap(at: usize, len: usize, access: i32, flags: i32, file: i32, offset: i64) -> *mut u8;
    }
    const ROOM: usize = 1 << 25;
    static AT: OnceLock<usize> = OnceLock::new();
    // SAFETY: a new private mapping and buffers of this length.
    let (work, at) = unsafe {
        work.copy_from(inputs, op.len);
        secret.write_bytes(1, op.len);
        let map = || mmap(1 << 45, ROOM, 3, if cfg!(target_os = "linux") { 0x8022 } else { 0x1002 }, -1, 0) as usize;
        (from_raw_parts_mut(work, op.len), *AT.get_or_init(map))
    };
    for w in work.as_chunks_mut().0 {
        let x = u64::from_le_bytes(*w);
        *w = if x >> 48 == 0xadd5 { (at + x as usize % ROOM) as u64 & !7 } else { x }.to_le_bytes();
    }
}

fn text(s: &str) -> &'static CStr {
    Box::leak(CString::new(s).unwrap().into_boxed_c_str())
}

/// A first run finds the inputs. They are named A, B, ... and by their kind.
fn operation(set: &'static CStr, case: &'static Case) -> Op {
    let mut e = Env::new(case.name, 1, None);
    e.asked = Some(Vec::new());
    (case.run)(&mut e);
    let asked = e.asked.unwrap();
    assert!(asked.len() <= 26);
    let list: Vec<_> = asked.iter().zip('A'..='Z').map(|((kind, n), letter)| format!("{letter}{kind}:{n}")).collect();
    let len = asked.iter().map(|a| a.1).sum();
    let mut op = Op::new(set, text(case.name), text(&list.join(",")), e.seen.clamp(1, 256), run).len(len).prepared(len, prepare);
    op.arg = (case as *const Case).cast();
    if case.timed { op } else { op.varies() }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn ct_open(arg: *const c_char) -> Option<&'static Lib> {
    let mut arg = unsafe { CStr::from_ptr(arg) }.to_str().ok()?.split(',');
    let most = arg.next()?;
    #[cfg(sylvanite_ct_check)]
    let most = most.strip_suffix("+left").inspect(|_| marks::LEFT.store(true, std::sync::atomic::Ordering::Relaxed)).unwrap_or(most);
    let most = match most {
        "base" => Level::Base,
        "v3" => Level::V3,
        "best" => Level::V4,
        _ => return None,
    };
    limit(most);
    let set = match level() {
        _ if cfg!(target_arch = "aarch64") => c"a64",
        _ if cfg!(target_feature = "avx2") => c"whole",
        Level::Base => c"base",
        Level::V3 => c"v3",
        Level::V4 => c"v4",
    };
    let prefixes: Vec<_> = arg.collect();
    let chosen = |c: &&Case| if prefixes.is_empty() { c.timed } else { prefixes.iter().any(|p| c.name == *p || p.ends_with('_') && c.name.starts_with(p)) };
    let all = cases::all().into_iter();
    #[cfg(sylvanite_ct_check)]
    let all = all.chain([marks::PLANTED]);
    let ops: Vec<_> = all.collect::<Vec<_>>().leak().iter().filter(chosen).map(|c| operation(set, c)).collect();
    if ops.len() < prefixes.len().max(1) {
        return None;
    }
    Some(Box::leak(Box::new(Lib::new(c"sylvanite", ops.leak()))))
}
