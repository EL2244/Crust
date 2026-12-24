//! The secrets that the API erases are zero when they are freed, without the erasing allocator.
mod common;
use sylvanite_core::params::DIGEST_BYTES;
use common::Rng;
use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use sylvanite::{Evaluator, P192T, PublicKey, Server};

static ON: AtomicBool = AtomicBool::new(false);
static SEEN: AtomicUsize = AtomicUsize::new(0);
static NEEDLE: Mutex<[u8; 16]> = Mutex::new([0; 16]);

struct Spy;
unsafe impl GlobalAlloc for Spy {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        if ON.load(SeqCst) {
            let needle = *NEEDLE.lock().unwrap();
            let block = unsafe { std::slice::from_raw_parts(p, l.size()) };
            SEEN.fetch_add(block.windows(16).any(|w| w == needle) as usize, SeqCst);
        }
        unsafe { System.dealloc(p, l) }
    }
}
#[global_allocator]
static A: Spy = Spy;

/// The number of blocks that hold the first 16 bytes of `secret` when `f` frees them.
fn freed(secret: &[u8], f: impl FnOnce()) -> usize {
    *NEEDLE.lock().unwrap() = secret[..16].try_into().unwrap();
    SEEN.store(0, SeqCst);
    ON.store(true, SeqCst);
    f();
    ON.store(false, SeqCst);
    SEEN.load(SeqCst)
}

#[test]
fn erased_before_free() {
    run_time_schemes();
    let seed: [u8; DIGEST_BYTES] = std::array::from_fn(|i| (i * 29 + 3) as u8);
    let input: Vec<u8> = (0..40).map(|i| (i * 53 + 7) as u8).collect();
    assert_eq!(freed(&input, || drop(std::hint::black_box(input.clone()))), 1);
    let (server, pk) = Server::<P192T>::from_seed(&seed).unwrap();
    let key = PublicKey::<P192T>::validate_any(&pk).unwrap();
    let blind = |tag: &[u8]| key.blind(&input, tag, &mut Rng::new(1));
    let (request, state) = blind(b"").unwrap();
    let response = server.blind_evaluate(&request, b"").unwrap();
    let output = server.evaluate(&input, b"").unwrap();
    assert_eq!(freed(&input, || assert!(blind(&[0; 1 << 17]).is_err())), 0, "refused inputs");
    assert_eq!(freed(&input, || drop(state)), 0, "dropped state");
    let state = blind(b"").unwrap().1;
    assert_eq!(freed(&input, || assert!(state.finalize(&response[1..]).is_err())), 0, "refused response");
    let state = blind(b"").unwrap().1;
    assert_eq!(freed(output.as_bytes(), || drop(state.finalize(&response).unwrap())), 0, "output");
    let state = blind(b"").unwrap().1;
    assert_eq!(freed(output.as_bytes(), || drop(state.finalize_batch(&response).unwrap())), 0, "outputs");
    let sk = server.to_bytes();
    assert_eq!(freed(&seed, || drop(sk)), 0, "encoded key");
    let ek = server.evaluation_key();
    let evaluator = Evaluator::<P192T>::from_bytes(&ek).unwrap();
    let k = ek[2 + DIGEST_BYTES..].to_vec();
    assert_eq!(freed(&k, || drop((ek, evaluator))), 0, "evaluation key");
    assert_eq!(freed(&seed, || drop(server)), 0, "server");
}

fn run_time_schemes() {
    use sylvanite::scheme::{Dispatch, Entropy, Scheme, Schemes};
    struct Fixed(u8);
    impl sylvanite::vectors::Unmixed for Fixed {}
    impl Entropy for Fixed {
        fn fill(&mut self, out: &mut [u8]) -> Result<(), sylvanite::Error> {
            Ok(out.iter_mut().enumerate().for_each(|(i, b)| *b = (i as u8).wrapping_mul(37).wrapping_add(self.0)))
        }
    }
    let coins = |k: u8, at: usize| [0; 16].map({ let mut i = at; move |_| (i += 1, ((i - 1) as u8).wrapping_mul(37).wrapping_add(k)).1 });
    let input: Vec<u8> = (0..40).map(|i| (i * 53 + 7) as u8).collect();
    for name in ["P192T", "V192"] {
        let s = Scheme::from_name(name).unwrap();
        let (server, pk) = s.generate(&mut Fixed(11)).unwrap();
        let key = Dispatch::validate(s.code(), &pk, &server.key_ref()).unwrap();
        let blind = || key.blind(&[&input], b"", &mut Fixed(5)).unwrap();
        for (secret, what) in [(&coins(5, 0)[..], "coin"), (&input, "input")] {
            assert_eq!(freed(secret, || drop(blind())), 0, "{what}");
        }
        assert_eq!(freed(&input, || assert!(key.blind(&[&input, &input], b"", &mut Fixed(5)).is_err())), 0);
        let (request, state) = blind();
        let answer = || server.blind_evaluate(&request, b"").unwrap();
        let out = state.finalize(&answer()).unwrap();
        let (state, response) = (blind().1, answer());
        assert_eq!(freed(out[0].as_bytes(), || drop(state.finalize(&response).unwrap())), 0, "output");
        let ek = server.evaluation_key();
        let evaluator = Dispatch::evaluator(s.code(), &ek).unwrap();
        assert_eq!(freed(&ek[2 + DIGEST_BYTES..], || drop(evaluator)), 0, "evaluator");
        assert_eq!(freed(&coins(11, 0), || drop(server)), 0, "server");
    }
}
