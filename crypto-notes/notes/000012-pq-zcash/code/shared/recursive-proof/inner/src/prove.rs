//! The prover, which is the C++ one of code/sets/pruned-epoch-nonspend/child/fast.
use crate::format::{Format, Kind};
use crate::table::Table;
use crate::verify::verify;
use prover::hash::kh;
use std::ffi::{c_char, c_int, CString};
use std::sync::mpsc::{channel, Sender};
use std::sync::{Mutex, OnceLock};

type Entry = unsafe extern "C" fn(
    *const c_char,
    c_int,
    u64,
    *const u64,
    *const u64,
    *const u64,
    *const u64,
    usize,
    *mut u64,
    usize,
) -> usize;
extern "C" {
    fn history_prove(
        s: *const c_char,
        lr: c_int,
        tag: u64,
        pk: *const u64,
        fd: *const u64,
        st: *const u64,
        rows: *const u64,
        n: usize,
        out: *mut u64,
        cap: usize,
    ) -> usize;
    fn service_prove(
        s: *const c_char,
        lr: c_int,
        tag: u64,
        pk: *const u64,
        fd: *const u64,
        st: *const u64,
        rows: *const u64,
        n: usize,
        out: *mut u64,
        cap: usize,
    ) -> usize;
    fn list_prove(
        s: *const c_char,
        lr: c_int,
        tag: u64,
        pk: *const u64,
        fd: *const u64,
        st: *const u64,
        rows: *const u64,
        n: usize,
        out: *mut u64,
        cap: usize,
    ) -> usize;
    fn history_plant(fault: c_int, solve: c_int);
    fn service_plant(fault: c_int, solve: c_int);
    fn list_plant(fault: c_int, solve: c_int);
}
type Job = Box<dyn FnOnce() + Send>;

/// The prover keeps tables in static memory and large arrays on the stack, so all proofs are made on one thread with a large stack.
fn worker() -> &'static Mutex<Sender<Job>> {
    static W: OnceLock<Mutex<Sender<Job>>> = OnceLock::new();
    W.get_or_init(|| {
        let (tx, rx) = channel::<Job>();
        std::thread::Builder::new().stack_size(64 << 20).spawn(move || rx.iter().for_each(|job| job())).unwrap();
        Mutex::new(tx)
    })
}

/// The proof for the table's statement. None if a challenge is degenerate or a search runs out; other free words then serve.
pub fn prove(f: &Format, t: &Table) -> Option<Vec<u64>> {
    prove_planted(f, t, 0, false)
}

/// For tests of a verifier: the same with a fault planted in the opening (the numbers of pcs_cheat in fast/commit.h),
/// and, if `solve`, with the unhashed value w chosen to pass the check that ends step 3.
pub fn prove_planted(f: &Format, t: &Table, fault: i32, solve: bool) -> Option<Vec<u64>> {
    assert!(t.width == f.words() && t.words.len() % (16 * t.width) == 0 && t.lines() <= 4 << f.lr);
    let shape = CString::new(format!("{}:{},{}", f.shape(), f.grind.0, f.grind.1)).unwrap();
    let (entry, plant): (Entry, unsafe extern "C" fn(c_int, c_int)) = match f.kind {
        Kind::History => (history_prove, history_plant),
        Kind::Service => (service_prove, service_plant),
        Kind::List => (list_prove, list_plant),
    };
    let (lr, tag, pk, fd, st, rows, lines) = (f.lr, f.tag, f.pk, f.fd, t.statement.words(), t.words.as_ptr() as usize, t.lines());
    let (tx, rx) = channel();
    let job = move || {
        let mut out = vec![0u64; 1 << 16];
        // the caller waits for the reply, so the rows outlive this call
        let n = unsafe {
            plant(fault, solve as c_int);
            entry(
                shape.as_ptr(),
                lr as c_int,
                tag,
                pk.as_ptr(),
                fd.as_ptr(),
                st.as_ptr(),
                rows as _,
                lines,
                out.as_mut_ptr(),
                out.len(),
            )
        };
        out.truncate(n);
        tx.send(out).unwrap();
    };
    worker().lock().unwrap().send(Box::new(job)).unwrap();
    Some(rx.recv().unwrap()).filter(|p| !p.is_empty())
}

/// The salted prover of notes/systems/honest-prover-completeness.md, except that it keeps the fast prover's public trial bases.
/// It sets the statement's free words to a keyed hash of the format, the statement and the number of the try,
/// under `key`, which must be fresh randomness. It tests each proof, and makes three tries.
pub fn prove_salted(f: &Format, t: &mut Table, key: &[u64; 4]) -> Option<Vec<u64>> {
    t.statement.free = [0; 2];
    let input = [&f.fd[..], &[f.tag], &t.statement.words()].concat();
    (0..3).find_map(|attempt| {
        let salt = kh(key, &[&input[..], &[attempt]].concat());
        t.statement.free = [salt[0], salt[1]];
        prove(f, t).filter(|p| verify(f, &t.statement, p))
    })
}
