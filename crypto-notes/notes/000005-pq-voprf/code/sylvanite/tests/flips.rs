//! One flip in the data of a loaded key. In the matrix of the proof check or in a slot table an undetected one gives the key.
use sylvanite_core::params::DIGEST_BYTES;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use sylvanite::scheme::{Dispatch, Scheme, Schemes};
use sylvanite::{B192, Error, Evaluator, P192T, PublicKey, Server};
use sylvanite_core::{api, keygen, params_ctx::Ctx, server};
use sylvanite_ct::cpu::{Level, limit};

static ON: AtomicBool = AtomicBool::new(false);
static LIVE: [[AtomicUsize; 2]; 4096] = [const { [const { AtomicUsize::new(0) }; 2] }; 4096];
static BYTE: AtomicUsize = AtomicUsize::new(0);
static LEFT: AtomicUsize = AtomicUsize::new(0);
static BACK: AtomicUsize = AtomicUsize::new(0);

static TABLES: AtomicUsize = AtomicUsize::new(0);
static SPOIL: AtomicUsize = AtomicUsize::new(0);
static LAST: AtomicUsize = AtomicUsize::new(0);

thread_local! {
    /// The thread of the test; the harness allocates on another when a test is slow.
    static MINE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Flips a bit in context number SPOIL. Notes the live blocks that were allocated while ON. Flips a bit at BYTE when LEFT runs out,
/// and again when BACK does.
struct Spy;

unsafe impl GlobalAlloc for Spy {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let p = unsafe { System.alloc_zeroed(l) };
        if !MINE.get() {
            return p;
        }
        for count in [&LEFT, &BACK] {
            if count.try_update(SeqCst, SeqCst, |n| n.checked_sub(1)) == Ok(1) {
                unsafe { *(BYTE.load(SeqCst) as *mut u8) ^= 4 };
            }
        }
        // The allocation after a context's comes when the context is written.
        let last = LAST.swap(0, SeqCst);
        if last != 0 {
            unsafe { *(last as *mut u8).add(std::mem::offset_of!(Ctx, sl.off)) ^= 1 };
        }
        if l.size() == size_of::<Ctx>() && TABLES.fetch_add(1, SeqCst) + 1 == SPOIL.load(SeqCst) {
            LAST.store(p as usize, SeqCst);
        }
        if ON.load(SeqCst) {
            let free = LIVE.iter().find(|s| s[0].load(SeqCst) == 0).unwrap();
            (free[0].store(p as usize, SeqCst), free[1].store(l.size(), SeqCst));
        }
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        if ON.load(SeqCst) {
            LIVE.iter().for_each(|s| _ = s[0].compare_exchange(p as usize, 0, SeqCst, SeqCst));
        }
        unsafe { System.dealloc(p, l) }
    }
}

#[global_allocator]
static A: Spy = Spy;

type Block = &'static mut [u8];

/// The key and its blocks, in an order that each load repeats.
fn load<K>(f: &impl Fn() -> K) -> (K, Vec<Block>) {
    ON.store(true, SeqCst);
    let k = f();
    ON.store(false, SeqCst);
    let live = LIVE.iter().map(|s| (s[0].swap(0, SeqCst), s[1].load(SeqCst))).filter(|b| b.0 != 0);
    (k, live.map(|(p, n)| unsafe { std::slice::from_raw_parts_mut(p as *mut u8, n) }).collect())
}

fn bytes(x: &[u64]) -> Vec<u8> {
    x.iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// Whether byte i belongs to a pointer or to the words next to one.
fn pointer(all: &[Block], b: &[u8], i: usize) -> bool {
    let word = |w: usize| b.get(8 * w..8 * w + 8).map(|x| usize::from_le_bytes(x.try_into().unwrap()));
    let points = |w| word(w).is_some_and(|x| all.iter().any(|a| a.as_ptr() as usize == x));
    let empty = |w: usize| w > 0 && [word(w - 1), word(w), word(w + 1)] == [Some(0), Some(8), Some(0)];
    ((i / 8).max(1) - 1..i / 8 + 2).any(|w| points(w) || empty(w))
}

/// Flips a bit in every block but those of `unread`: three bytes of a long vector, every step-th byte of a structure
/// of over 600 bytes, and every (1 + step / 29)-th byte of a smaller one.
/// The call gives Fault. At most `spare` bytes of structures (padding, the seed of A) may leave it right.
fn everywhere<K>(f: impl Fn() -> K, call: impl Fn(&K) -> Result<Vec<u8>, Error>, unread: &[Vec<u8>], step: usize, spare: usize) {
    let (k, all) = load(&f);
    let right = call(&k);
    assert!(right.is_ok());
    let (mut tried, mut missed) = (0, vec![]);
    for (j, b) in all.iter().enumerate().filter(|(_, b)| !unread.iter().any(|u| b.starts_with(u))) {
        // Spare capacity is zero.
        let used = b.iter().rposition(|&x| x != 0).unwrap_or(0) + 1;
        let vector = !(0..used).step_by(8).any(|i| pointer(&all, b, i)) && b.len() % 16 == 0 && b.len() > 1000;
        // The key itself starts with the tag of an enum.
        let tagged = used < 1000 && (0..used).step_by(8).any(|i| pointer(&all, b, i));
        let at: Vec<_> = if vector { vec![0, used / 2, used - 1] } else { (0..used).step_by(if used > 600 { step } else { 1 + step / 29 }).collect() };
        for i in at.into_iter().filter(|&i| !pointer(&all, b, i) && (i >= 8 || !tagged)) {
            let (k, mut blocks) = load(&f);
            assert_eq!(blocks[j].len(), b.len());
            blocks[j][i] ^= 1;
            let r = call(&k);
            blocks[j][i] ^= 1;
            tried += 1;
            if r != Err(Error::Fault) {
                assert!(!vector && r == right, "{j} {i} {}", b.len());
                missed.push((b.len(), i));
            } else {
                assert_eq!(call(&k), Err(Error::Fault));
            }
        }
    }
    assert!(tried > 50 && missed.len() <= spare, "{tried} {} {missed:?}", missed.len());
}

fn unread(id: u8, pk: &[u8]) -> Vec<Vec<u8>> {
    let key = keygen::validate(&api::context(id).unwrap(), pk).unwrap();
    [&key.a, &key.body.b, &key.body.u, &key.body.v].map(|x| bytes(x)).into()
}

fn out(r: Result<sylvanite::Output, Error>) -> Result<Vec<u8>, Error> {
    r.map(|x| x.as_bytes().to_vec())
}

/// The flips in the matrix and in the slot tables, before a call and during it, for a valid request and for others.
fn matrix_and_table() {
    let (first, pk) = Server::<P192T>::from_seed(&[7; DIGEST_BYTES]).unwrap();
    let sk = first.to_bytes();
    let cx = api::context(2).unwrap();
    let key = keygen::validate(&cx, &pk).unwrap();
    let limbs = |x: &[sylvanite_core::params_ctx::F]| x.iter().flat_map(|e| e.v).flat_map(u32::to_le_bytes).collect::<Vec<_>>();
    let valid = PublicKey::<P192T>::validate_any(&pk).unwrap().blind(b"x", b"", &mut getrandom::SysRng).unwrap().0;
    let mut spoilt = valid.clone();
    *spoilt.last_mut().unwrap() ^= 1;
    let calls = |request: &[u8]| {
        LEFT.store(1 << 30, SeqCst);
        _ = first.blind_evaluate(request, b"");
        (1 << 30) - LEFT.swap(0, SeqCst)
    };
    for (data, at) in [(bytes(&key.mx[6][6]), 8 * 145 + 1), (limbs(&cx.sl.lo), 84 * 143 + 61), (limbs(&cx.sl.hi), 84 * 10 + 16)] {
        for request in [&valid, &spoilt, &vec![0; valid.len()], &vec![]] {
            let n = calls(request);
            for when in [0, 1, n / 2, n].into_iter().filter(|&w| w <= n) {
                let (s, mut blocks) = load(&|| Server::<P192T>::from_bytes(&sk).unwrap());
                let byte = &mut blocks.iter_mut().find(|b| b.starts_with(&data)).unwrap()[at];
                BYTE.store(byte as *mut u8 as usize, SeqCst);
                *byte ^= if when == 0 { 4 } else { 0 };
                LEFT.store(when, SeqCst);
                let r = s.blind_evaluate(request, b"");
                assert_eq!(LEFT.swap(0, SeqCst), 0);
                assert!(r == Err(Error::Fault) && s.faulted());
            }
        }
    }
}

/// A flip in one copy of S^T that lasts for the first decryption, so that no check value sees it. The library refuses
/// when that copy is read. The control is the core with its flag cleared, which decrypts once and releases a wrong reply.
fn passing() {
    let (first, pk) = Server::<P192T>::from_seed(&[7; DIGEST_BYTES]).unwrap();
    let request = PublicKey::<P192T>::validate_any(&pk).unwrap().blind(b"x", b"", &mut getrandom::SysRng).unwrap().0;
    let (sk, right) = (first.to_bytes(), first.blind_evaluate(&request, b""));
    let st = bytes(&server::load_sk(&api::context(2).unwrap(), &sk).unwrap().st);
    let once = || {
        let mut s = api::Server::load(2, &sk).unwrap();
        s.skip_fault_check();
        s
    };
    let s = once();
    LEFT.store(1 << 30, SeqCst);
    assert_eq!(s.blind_evaluate(&request, b""), right);
    let n = (1 << 30) - LEFT.swap(0, SeqCst);
    let arm = |blocks: &mut Vec<Block>, copy| {
        BYTE.store(blocks.iter_mut().filter(|b| b.starts_with(&st)).nth(copy).unwrap().as_mut_ptr() as usize, SeqCst);
        (LEFT.store(1, SeqCst), BACK.store(n, SeqCst));
    };
    let seen = [0, 1].map(|copy| {
        let ((twice, mut a), (single, mut b)) = (load(&|| Server::<P192T>::from_bytes(&sk).unwrap()), load(&once));
        arm(&mut a, copy);
        let refused = twice.blind_evaluate(&request, b"");
        arm(&mut b, copy);
        let released = single.blind_evaluate(&request, b"");
        assert!(released.is_ok() && refused == if released == right { released } else { Err(Error::Fault) });
        refused != right
    });
    assert_ne!(seen[0], seen[1]);
}

/// A flip of a length during a call ends the call in a panic. The latch closes as it unwinds; a release build aborts.
fn panics() {
    let (first, pk) = Server::<P192T>::from_seed(&[7; DIGEST_BYTES]).unwrap();
    let request = PublicKey::<P192T>::validate_any(&pk).unwrap().blind(b"x", b"", &mut getrandom::SysRng).unwrap().0;
    let sk = first.to_bytes();
    let (s, mut blocks) = load(&|| Server::<P192T>::from_bytes(&sk).unwrap());
    let cx = blocks.iter_mut().find(|b| b.len() == size_of::<Ctx>()).unwrap();
    BYTE.store(&raw mut cx[std::mem::offset_of!(Ctx, s.n_main)] as usize, SeqCst);
    LEFT.store(1, SeqCst);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| s.blind_evaluate(&request, b"")));
    assert!(r.is_err() && s.faulted());
    assert_eq!(s.blind_evaluate(&request, b""), Err(Error::Fault));
}

/// Two entries that change places leave the plain sums as they are. The weighted sums, which have no theorem, see it.
fn swaps() {
    let (first, pk) = Server::<P192T>::from_seed(&[7; DIGEST_BYTES]).unwrap();
    let sk = first.to_bytes();
    let row = bytes(&keygen::validate(&api::context(2).unwrap(), &pk).unwrap().mx[6][6]);
    for (data, size, at) in (40..44).map(|i| (&row[..], 8, i)).chain([(&sk[..], 1, 60)]) {
        let (s, mut blocks) = load(&|| Server::<P192T>::from_bytes(&sk).unwrap());
        let (a, b) = blocks.iter_mut().find(|b| b.starts_with(data)).unwrap().split_at_mut(size * (at + 4));
        assert_ne!(a[size * at..][..size], b[..size]);
        a[size * at..][..size].swap_with_slice(&mut b[..size]);
        assert_eq!(s.evaluate(b"x", b"").err(), Some(Error::Fault));
    }
}

/// A flip in one of the two loads.
fn loading() {
    let first = Server::<P192T>::from_seed(&[7; DIGEST_BYTES]).unwrap().0;
    let (sk, ek) = (first.to_bytes(), first.evaluation_key());
    let code = Scheme::from_name("P192T").unwrap();
    let all: [&dyn Fn() -> Option<Error>; 6] = [
        &|| Server::<P192T>::from_bytes(&sk).err(),
        &|| Server::<P192T>::generate(&mut getrandom::SysRng).err(),
        &|| Evaluator::<P192T>::from_bytes(&ek).err(),
        &|| Dispatch::load(code.code(), &sk).err(),
        &|| code.generate(&mut getrandom::SysRng).err(),
        &|| Dispatch::evaluator(code.code(), &ek).err(),
    ];
    for f in all {
        assert_eq!(f(), None);
        // The last three contexts are those of the kept key, of the second load and of field_ok.
        for nth in [2, 3] {
            TABLES.store(0, SeqCst);
            assert_eq!(f(), None);
            SPOIL.store(TABLES.load(SeqCst) + 1 - nth, SeqCst);
            TABLES.store(0, SeqCst);
            assert_eq!(f(), Some(Error::Fault));
            SPOIL.store(0, SeqCst);
        }
    }
}

fn verify_is_false() {
    let (s, _) = Server::<P192T>::from_seed(&[8; DIGEST_BYTES]).unwrap();
    let (ek, y) = (s.evaluation_key(), s.evaluate(b"x", b"t").unwrap());
    let (e, mut blocks) = load(&|| Evaluator::<P192T>::from_bytes(&ek).unwrap());
    assert!(e.verify(b"x", b"t", y.as_bytes()) && !e.verify(b"y", b"t", y.as_bytes()) && !e.faulted());
    let stored = blocks.iter_mut().find(|b| b.len() == 64).unwrap();
    stored[63] ^= 128;
    assert!(!e.verify(b"x", b"t", y.as_bytes()) && e.faulted());
    stored[63] ^= 128;
    assert!(!e.verify(b"x", b"t", y.as_bytes()));
}

/// The tests run serially, since the spy has one state.
fn at_both_levels(f: impl Fn(Level)) {
    static TURN: std::sync::Mutex<()> = std::sync::Mutex::new(());
    let _turn = TURN.lock();
    MINE.set(true);
    for level in [Level::V4, Level::Base] {
        limit(level);
        f(level);
    }
    MINE.set(false);
}

#[test]
fn chosen_flips_stop_the_key() {
    at_both_levels(|_| [matrix_and_table, passing, panics, swaps, verify_is_false, loading].iter().for_each(|f| f()))
}

#[test]
fn one_flip_stops_the_key() {
    at_both_levels(|level| {
        let rng = &mut getrandom::SysRng;
        let (s, pk) = Server::<P192T>::generate(rng).unwrap();
        let (sk, ek) = (s.to_bytes(), s.evaluation_key());
        everywhere(|| Server::<P192T>::from_bytes(&sk).unwrap(), |k| out(k.evaluate(b"x", b"t")), &unread(2, &pk), 59, 20);
        everywhere(|| Evaluator::<P192T>::from_bytes(&ek).unwrap(), |k| out(k.evaluate(b"x", b"t")), &[], if level == Level::Base { 7 } else { 1 }, 81);
        let ek = Server::<B192>::generate(rng).unwrap().0.evaluation_key();
        everywhere(|| Evaluator::<B192>::from_bytes(&ek).unwrap(), |k| out(k.evaluate(b"x", b"")), &[], 59, 3);
        let (s, pk) = Server::<P192T>::generate(rng).unwrap();
        let (sk, ek, code) = (s.to_bytes(), s.evaluation_key(), Scheme::from_name("P192T").unwrap());
        let request = PublicKey::<P192T>::validate_any(&pk).unwrap().blind(b"x", b"", rng).unwrap().0;
        everywhere(|| Dispatch::load(code.code(), &sk).unwrap(), |k| k.blind_evaluate(&request, b""), &unread(2, &pk), 101, 32);
        everywhere(|| Dispatch::evaluator(code.code(), &ek).unwrap(), |k| out(k.evaluate(b"x", b"")), &[], 29, 16);
    })
}
