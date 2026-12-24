//! The cases of writeup/BENCH.md: the public API of each suite, RFC 9497 for reference, and the applications.
extern crate alloc;
mod apps;
#[allow(dead_code)]
mod ec;
mod ristretto;

use sylvanite_core::params::DIGEST_BYTES;
use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, AtomicIsize, Ordering::Relaxed};
use sylvanite::*;

static ON: AtomicBool = AtomicBool::new(false);
static LIVE: AtomicIsize = AtomicIsize::new(0);
static PEAK: AtomicIsize = AtomicIsize::new(0);

struct Counting;

// SAFETY: every call goes to the system allocator unchanged.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        if ON.load(Relaxed) {
            PEAK.fetch_max(LIVE.fetch_add(l.size() as isize, Relaxed) + l.size() as isize, Relaxed);
        }
        unsafe { System.alloc(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        if ON.load(Relaxed) {
            LIVE.fetch_sub(l.size() as isize, Relaxed);
        }
        unsafe { System.dealloc(p, l) }
    }
}

#[global_allocator]
static ALLOCATOR: Wiping<Counting> = Wiping(Counting);

/// Reproducible coins, for benchmarks only.
pub struct Rng(u64);

impl Rng {
    fn word(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }
    fn fill(&mut self, b: &mut [u8]) {
        b.iter_mut().for_each(|x| *x = self.word() as u8)
    }
}

impl sylvanite::vectors::Unmixed for Rng {}
impl Coins for Rng {
    fn coins(&mut self, b: &mut [u8]) -> Result<(), Error> {
        Ok(self.fill(b))
    }
}

fn sum(b: &[u8]) -> u64 {
    b.iter().step_by(b.len().div_ceil(64).max(1)).fold(b.len() as u64, |h, &x| h.rotate_left(7) ^ x as u64)
}

/// One timed call; it returns a checksum that is equal on all targets.
pub type Call = Box<dyn FnOnce() -> u64>;
/// A name, the number of samples, the calls per sample, and the untimed preparation of the call with seed k.
pub struct Case {
    pub name: String,
    pub samples: u32,
    pub reps: u32,
    pub prepare: Box<dyn Fn(u64) -> Call>,
}

fn case(name: String, samples: u32, reps: u32, prepare: impl Fn(u64) -> Call + 'static) -> Case {
    Case { name, samples, reps, prepare: Box::new(prepare) }
}

fn tag<S: Suite>() -> &'static [u8] {
    if S::TAGGED { b"tag" } else { b"" }
}

fn blind<S: Suite>(key: &PublicKey<S>, k: u64) -> (Vec<u8>, ClientState<S>) {
    key.blind_batch(&vec![&b"input"[..]; S::OUTPUTS], tag::<S>(), &mut Rng(k)).unwrap()
}

/// Lines "name size bytes", and the public key.
fn suite<S: Suite>(out: &mut Vec<Case>) -> (String, Vec<u8>) {
    let n = |x: &str| format!("{} {x}", S::NAME);
    let (server, pk) = Server::<S>::from_seed(&[1; DIGEST_BYTES]).unwrap();
    let (kref, sk) = (server.key_ref(), server.to_bytes());
    let (server, key) = (Rc::new(server), Rc::new(PublicKey::<S>::validate(&pk, &kref).unwrap()));
    let requests: Rc<Vec<_>> = Rc::new((0..8).map(|k| blind(&key, k).0).collect());
    let (pk, short) = (Rc::new(pk.clone()), Rc::new(PublicKey::<S>::shorten(&pk).unwrap()));
    let mean = requests.iter().map(Vec::len).sum::<usize>() / requests.len();
    let sizes = [
        ("public key", pk.len()),
        ("short key", short.len()),
        ("secret key", sk.len()),
        ("request", mean),
        ("request max", S::MAX_REQUEST_LEN),
        ("response", S::RESPONSE_LEN),
        ("outputs", S::OUTPUTS),
    ];
    out.push(case(n("keygen"), 9, 1, |k| Box::new(move || sum(&Server::<S>::generate(&mut Rng(k)).unwrap().1))));
    let p = pk.clone();
    out.push(case(n("validate"), 5, 1, move |_| {
        let p = p.clone();
        Box::new(move || sum(PublicKey::<S>::validate(&p, &kref).unwrap().key_ref().as_bytes()))
    }));
    out.push(case(n("load short key"), 5, 4, move |_| {
        let p = short.clone();
        Box::new(move || sum(PublicKey::<S>::from_short(&p, &Validated::from_protected_storage(kref)).unwrap().key_ref().as_bytes()))
    }));
    let c = key.clone();
    out.push(case(n("blind"), 41, 1, move |k| {
        let c = c.clone();
        Box::new(move || sum(&blind(&c, k).0))
    }));
    let (s, r) = (server.clone(), requests.clone());
    out.push(case(n("blind_evaluate"), 7, 2, move |k| {
        let (s, r) = (s.clone(), r.clone());
        Box::new(move || sum(&s.blind_evaluate(&r[k as usize % 8], tag::<S>()).unwrap()))
    }));
    let s = server.clone();
    out.push(case(n("finalize"), 5, 2, move |k| {
        let (request, state) = blind(&key, k);
        let response = s.blind_evaluate(&request, tag::<S>()).unwrap();
        Box::new(move || sum(state.finalize_batch(&response).unwrap()[0].as_bytes()))
    }));
    out.push(case(n("evaluate"), 7, 32, move |k| {
        let s = server.clone();
        Box::new(move || sum(s.evaluate(&k.to_le_bytes(), tag::<S>()).unwrap().as_bytes()))
    }));
    (sizes.iter().map(|(a, b)| format!("{} size {a}\t{b}\n", S::NAME)).collect(), pk.to_vec())
}

/// RFC 9497 with one element per request. Messages are parsed and encoded inside the timed calls.
fn rfc(out: &mut Vec<Case>) {
    use crate::ec::{Context, Curve, Mode, P384, Secret};
    let x = &b"input"[..];
    let secret = |k: u64| {
        let mut b = [0u8; 72];
        Rng(k).fill(&mut b);
        Secret::<P384>::from_random(&b[..P384::NWIDE]).unwrap()
    };
    for (mode, name, info) in [(Mode::Oprf, "OPRF", &b""[..]), (Mode::Voprf, "VOPRF", b""), (Mode::Poprf, "POPRF", b"tag")] {
        let n = |op: &str| format!("P-384 {name} {op}");
        let (c, pk) = (Context::<P384>::new(mode), Rc::new(secret(1).public_key()));
        out.push(case(n("keygen"), 7, 4, move |k| Box::new(move || sum(&secret(k).public_key()))));
        let p = pk.clone();
        out.push(case(n("blind"), 7, 4, move |k| {
            let p = p.clone();
            Box::new(move || sum(&c.blind(x, info, &p, &secret(k)).unwrap()))
        }));
        let p = pk.clone();
        out.push(case(n("blind_evaluate"), 7, 4, move |k| {
            let (sk, m) = (secret(1), c.blind(x, info, &p, &secret(k)).unwrap());
            Box::new(move || sum(&c.blind_evaluate(&sk, &[&m], info, &secret(!k)).unwrap().0[0]))
        }));
        out.push(case(n("finalize"), 7, 4, move |k| {
            let (p, r) = (pk.clone(), secret(k));
            let m = c.blind(x, info, &p, &r).unwrap();
            let (e, proof) = c.blind_evaluate(&secret(1), &[&m], info, &secret(!k)).unwrap();
            Box::new(move || sum(&c.finalize(&[x], info, &[&r], &[&m], &[&e[0]], &proof, &p).unwrap()[0]))
        }));
        out.push(case(n("evaluate"), 7, 4, move |k| {
            let sk = secret(1);
            Box::new(move || sum(&c.evaluate(&sk, &k.to_le_bytes(), info).unwrap()))
        }));
    }
    ristretto::self_test();
    let scalar = |k: u64| {
        let mut b = [0u8; 64];
        Rng(k).fill(&mut b);
        ristretto::Scalar::from_bytes_mod_order_wide(&b)
    };
    for (mode, name) in [(0, "OPRF"), (1, "VOPRF")] {
        use ristretto::*;
        let n = |op: &str| format!("ristretto255 {name} {op}");
        let (sk, pk) = (scalar(1), public_key(&scalar(1)));
        out.push(case(n("keygen"), 7, 32, move |k| Box::new(move || sum(&public_key(&scalar(k))))));
        out.push(case(n("blind"), 7, 32, move |k| Box::new(move || sum(&blind(mode, x, &scalar(k))))));
        out.push(case(n("blind_evaluate"), 7, 16, move |k| {
            let m = blind(mode, x, &scalar(k));
            Box::new(move || sum(&blind_evaluate(mode, &sk, &pk, &m, &scalar(!k)).0))
        }));
        out.push(case(n("finalize"), 7, 16, move |k| {
            let (r, m) = (scalar(k), blind(mode, x, &scalar(k)));
            let (e, proof) = blind_evaluate(mode, &sk, &pk, &m, &scalar(!k));
            Box::new(move || sum(&finalize(mode, x, &r, &m, &e, &proof, &pk).unwrap()))
        }));
        out.push(case(n("evaluate"), 7, 32, move |k| Box::new(move || sum(&evaluate(mode, &sk, &k.to_le_bytes())))));
    }
}

pub const GROUPS: [&str; 15] = [
    "P192T", "V192", "V192T", "B192", "RFC", "primitives", "tokens V192", "tokens V192T", "tokens B192",
    "passwords P192T", "passwords V192T", "keys P192T", "keys V192", "keys V192T", "keys B192",
];

/// Whether group g belongs to the part: core, primitives, tokens, passwords, keys, or the name of a group.
pub fn wanted(g: usize, part: &str) -> bool {
    GROUPS[g] == part || part == ["core", "primitives", "tokens", "passwords", "keys"][[5, 6, 9, 11].iter().filter(|&&x| g >= x).count()]
}

/// Key generation on 150 other seeds.
fn keys<S: Suite>(out: &mut Vec<Case>) -> String {
    out.push(case(format!("{} keygen, 150 keys", S::NAME), 150, 1, |k| Box::new(move || sum(&Server::<S>::generate(&mut Rng(k + 1000)).unwrap().1))));
    String::new()
}

/// The cases of one group, its size lines and, for a suite, its public key.
pub fn group(g: usize) -> (Vec<Case>, String, Vec<u8>) {
    let (mut out, name) = (Vec::new(), GROUPS[g]);
    let o = &mut out;
    let (sizes, pk) = match g {
        0 => suite::<P192T>(o),
        1 => suite::<V192>(o),
        2 => suite::<V192T>(o),
        3 => suite::<B192>(o),
        _ => (match g {
            4 => { rfc(o); String::new() }
            5 => apps::primitives(o),
            6..9 => apps::tokens(o, &name[7..]),
            9 => apps::passwords::<P192T>(o),
            10 => apps::passwords::<V192T>(o),
            11 => keys::<P192T>(o),
            12 => keys::<V192>(o),
            13 => keys::<V192T>(o),
            _ => keys::<B192>(o),
        }, Vec::new()),
    };
    (out, sizes, pk)
}

/// The calls of sample i.
pub fn calls(c: &Case, i: u32) -> Vec<Call> {
    (0..c.reps).map(|r| (c.prepare)((i * c.reps + r) as u64 + 100)).collect()
}

pub fn run(calls: Vec<Call>) -> u64 {
    calls.into_iter().fold(0, |h, f| h.rotate_left(9) ^ f())
}

/// The checksum of one call and the peak of the heap bytes that it adds.
pub fn heap(c: &Case) -> (u64, isize) {
    let f = (c.prepare)(7);
    LIVE.store(0, Relaxed);
    PEAK.store(0, Relaxed);
    ON.store(true, Relaxed);
    let h = f();
    ON.store(false, Relaxed);
    (h, PEAK.load(Relaxed))
}

/// Fixed work of under a millisecond, to see how busy the machine is.
#[inline(never)]
pub fn calibrate() -> u64 {
    let mut v = [1u64; 512];
    for r in 0..600 {
        let mut g = Rng(black_box(r));
        v.iter_mut().for_each(|x| *x = x.rotate_left(5) ^ g.word());
    }
    black_box(v)[0]
}

#[cfg(target_arch = "wasm32")]
mod wasm {
    use super::*;
    use std::cell::RefCell;
    thread_local! {
        static G: RefCell<(Vec<Case>, String, Vec<u8>)> = Default::default();
        static CALLS: RefCell<Vec<Call>> = Default::default();
    }
    macro_rules! export {
        ($($name:ident($($a:ident: $t:ty),*) -> $r:ty $body:block)*) => {$(
            #[unsafe(no_mangle)]
            extern "C" fn $name($($a: $t),*) -> $r $body
        )*};
    }
    fn client<S: Suite>(pk: &[u8]) -> usize {
        blind(&PublicKey::<S>::validate_any(pk).unwrap(), 7).0.len()
    }
    export! {
        groups() -> usize { GROUPS.len() }
        // SAFETY: the host passes what buffer returned, filled with ASCII.
        part(g: usize, p: *const u8, n: usize) -> bool { wanted(g, unsafe { std::str::from_utf8_unchecked(std::slice::from_raw_parts(p, n)) }) }
        load(g: usize) -> usize { G.set(group(g)); G.with_borrow(|g| g.0.len()) }
        name_ptr(i: usize) -> *const u8 { G.with_borrow(|g| g.0[i].name.as_ptr()) }
        name_len(i: usize) -> usize { G.with_borrow(|g| g.0[i].name.len()) }
        sizes_ptr() -> *const u8 { G.with_borrow(|g| g.1.as_ptr()) }
        sizes_len() -> usize { G.with_borrow(|g| g.1.len()) }
        pk_ptr() -> *const u8 { G.with_borrow(|g| g.2.as_ptr()) }
        pk_len() -> usize { G.with_borrow(|g| g.2.len()) }
        samples(i: usize) -> u32 { G.with_borrow(|g| g.0[i].samples) }
        reps(i: usize) -> u32 { G.with_borrow(|g| g.0[i].reps) }
        prepare(i: usize, k: u32) -> () { CALLS.set(G.with_borrow(|g| calls(&g.0[i], k))) }
        go() -> u64 { run(CALLS.take()) }
        check(i: usize) -> u64 { G.with_borrow(|g| heap(&g.0[i]).0) }
        peak() -> isize { PEAK.load(Relaxed) }
        calib() -> u64 { calibrate() }
        buffer(n: usize) -> *mut u8 { vec![0u8; n].leak().as_mut_ptr() }
        session(g: usize, p: *const u8, n: usize) -> usize {
            // SAFETY: the host passes what buffer returned.
            let pk = unsafe { std::slice::from_raw_parts(p, n) };
            [client::<P192T>, client::<V192>, client::<V192T>, client::<B192>][g](pk)
        }
    }
}
