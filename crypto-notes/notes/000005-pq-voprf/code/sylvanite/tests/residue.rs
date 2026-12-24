//! What the operations leave on the stack and in vector registers, and the processor state they run in.
mod common;
use sylvanite_core::params::DIGEST_BYTES;
use common::{Rng, refs};
use std::hint::black_box;
use sylvanite::{Evaluator, PublicKey, Server, Suite};
use sylvanite_ct::guard::{WIPED_STACK, dit_is_on, guarded};

const SPAN: usize = 1 << 20;
const PAINT: u64 = 0xa5a5_a5a5_a5a5_a5a5;

#[inline(never)]
fn paint() -> *const u64 {
    let mut pad = [PAINT; SPAN / 8];
    black_box(&mut pad);
    pad.as_ptr()
}

/// Runs f and checks that it wrote no deeper than the part of the stack that is overwritten afterwards.
#[inline(never)]
fn shallow<R>(name: &str, f: impl FnOnce() -> R) -> R {
    let low = paint();
    let r = black_box(f)();
    // Reads dead stack, which is mapped.
    let word = |i: usize| unsafe { low.add(i).read_volatile() };
    let dirty = (0..SPAN / 8).filter(|&i| word(i) != PAINT && word(i) != 0);
    let deep: Vec<usize> = dirty.map(|i| SPAN - 8 * i).filter(|&depth| depth > 2048).collect();
    // The wipe calls memset, which leaves a return address and saved registers just below the wiped part.
    assert!(deep.len() <= 8 && deep.iter().all(|&d| d > WIPED_STACK), "{name}: {} words, depths {:?}", deep.len(), &deep[..deep.len().min(20)]);
    r
}

fn on_big_stack(f: fn()) {
    std::thread::Builder::new().stack_size(8 << 20).spawn(f).unwrap().join().unwrap()
}

fn stack<S: Suite>() {
    on_big_stack(|| {
        let tag: &[u8] = if S::TAGGED { b"tag" } else { b"" };
        let inputs = vec![vec![7u8; 40]; S::OUTPUTS];
        let (server, pk) = shallow("generate", || Server::<S>::from_seed(&[3; DIGEST_BYTES]).unwrap());
        shallow("generate fresh", || Server::<S>::generate(&mut Rng::new(2)).unwrap());
        assert_eq!(shallow("public_key", || server.public_key().unwrap()), pk);
        let key = PublicKey::<S>::validate(&pk, &server.key_ref()).unwrap();
        let refused = key.blind_batch(&refs(&inputs), tag, &mut Rng::new(1)).unwrap().1;
        assert!(shallow("finalize refused", || refused.finalize_batch(&vec![0; S::RESPONSE_LEN - 1])).is_err());
        let (request, state) = shallow("blind", || key.blind_batch(&refs(&inputs), tag, &mut Rng::new(1)).unwrap());
        let response = shallow("blind_evaluate", || server.blind_evaluate(&request, tag).unwrap());
        let out = shallow("finalize", || state.finalize_batch(&response).unwrap());
        let ek = shallow("evaluation_key", || server.evaluation_key());
        let ev = shallow("load ek", || Evaluator::<S>::from_bytes(&ek).unwrap());
        assert!(shallow("verify", || ev.verify(&inputs[0], tag, out[0].as_bytes())));
    })
}

each_suite!(stack);

#[test]
fn stack_single() {
    on_big_stack(|| {
        let (server, pk) = Server::<sylvanite::V192>::from_seed(&[3; DIGEST_BYTES]).unwrap();
        let key = PublicKey::<sylvanite::V192>::validate_any(&pk).unwrap();
        let (request, state) = key.blind(b"x", b"", &mut Rng::new(1)).unwrap();
        let response = server.blind_evaluate(&request, b"").unwrap();
        shallow("finalize one", || state.finalize(&response).unwrap());
    })
}

#[test]
#[should_panic]
fn the_check_sees_residue() {
    #[inline(never)]
    fn leave() {
        black_box(&mut [1u64; 1024]);
    }
    on_big_stack(|| shallow("leave", leave))
}

#[cfg(target_arch = "x86_64")]
#[test]
fn vector_registers_hold_no_key() {
    #[repr(align(64))]
    struct Area([u8; 4096]);
    let seed: [u8; DIGEST_BYTES] = core::array::from_fn(|i| (i * 37 + 11) as u8);
    let clean = |f: &dyn Fn()| {
        let mut x = Area([0; 4096]);
        guarded(|| ());
        f();
        unsafe { std::arch::asm!("xsave [{}]", in(reg) x.0.as_mut_ptr(), in("eax") 0xe7u32, in("edx") 0u32) };
        !seed.windows(8).any(|s| x.0.windows(8).any(|w| w == s))
    };
    if !std::is_x86_feature_detected!("xsave") {
        return;
    }
    let server = Server::<sylvanite::P192T>::from_seed(&seed).unwrap().0;
    let sk = server.to_bytes();
    assert!(!clean(&|| drop(black_box(black_box(&sk[..]).to_vec()))));
    assert!(clean(&|| std::mem::forget(server.to_bytes())));
    assert!(clean(&|| std::mem::forget(Server::<sylvanite::P192T>::from_bytes(&sk))));
    assert!(clean(&|| std::mem::forget(Server::<sylvanite::P192T>::from_seed(&seed))));
}

/// EXPECT_DIT=1 on a processor that has DIT.
#[test]
fn dit_is_set_and_restored() {
    let expect = std::env::var("EXPECT_DIT").map(|x| x == "1");
    assert!(!dit_is_on());
    let (on, still) = guarded(|| (guarded(dit_is_on), dit_is_on()));
    assert_eq!(on, still);
    assert_eq!(on, expect.unwrap_or(on));
    assert!(!dit_is_on());
    assert!(std::panic::catch_unwind(|| guarded(|| panic!())).is_err());
    assert!(!dit_is_on());
}

/// Outputs and seeds that are returned, moved and dropped leave no copy in the frames of the callers.
#[test]
fn results_leave_no_copy() {
    #[inline(never)]
    fn copies(f: &dyn Fn() -> Vec<u8>) -> usize {
        let top = 0u64;
        let low = paint();
        let secret = black_box(f)();
        let words = (black_box(&raw const top) as usize - low as usize) / 8;
        let word = |i: usize| unsafe { low.add(i).read_volatile() }.to_le_bytes();
        (0..words).filter(|&i| secret.windows(8).any(|w| w == word(i))).count()
    }
    /// Copies to the heap without leaving the bytes on the stack.
    fn keep(x: &[u8]) -> Vec<u8> {
        guarded(|| x.to_vec())
    }
    on_big_stack(|| {
        type S = sylvanite::P192T;
        let (server, pk) = Server::<S>::from_seed(&[3; DIGEST_BYTES]).unwrap();
        let key = PublicKey::<S>::validate_any(&pk).unwrap();
        assert!(copies(&|| black_box(*server.evaluate(b"x", b"").unwrap().as_bytes()).to_vec()) > 0);
        assert_eq!(copies(&|| keep(server.evaluate(b"x", b"").unwrap().as_bytes())), 0);
        assert_eq!(copies(&|| keep(server.evaluate(b"x", b"").unwrap().clone().as_bytes())), 0);
        assert_eq!(copies(&|| keep(&**sylvanite::derive_seed::<S>(&[5; DIGEST_BYTES], b"x").unwrap())), 0);
        let session = || {
            let (request, state) = key.blind(b"x", b"", &mut Rng::new(1)).unwrap();
            keep(state.finalize(&server.blind_evaluate(&request, b"").unwrap()).unwrap().as_bytes())
        };
        assert_eq!(copies(&session), 0);
    })
}

/// tools/bench/dispatch-check.sh also runs this on a processor that has AVX but not AVX2.
#[cfg(target_arch = "x86_64")]
#[test]
fn upper_halves_are_erased() {
    if !std::is_x86_feature_detected!("avx") {
        return;
    }
    let mut seen = [1u64; 4];
    guarded(|| unsafe { std::arch::asm!("vcmptrueps ymm15, ymm15, ymm15", out("xmm15") _) });
    unsafe { std::arch::asm!("vmovups [{}], ymm15", in(reg) seen.as_mut_ptr()) };
    assert_eq!(seen, [0; 4]);
}

#[cfg(target_arch = "x86_64")]
#[test]
fn mxcsr_is_set_and_restored() {
    let get = || {
        let mut x = 0u32;
        unsafe { std::arch::asm!("stmxcsr [{}]", in(reg) &mut x) };
        x
    };
    let before = get();
    assert_eq!(guarded(|| (guarded(get), get())), (0x1fbf, 0x1fbf));
    assert_eq!(get(), before);
    assert!(std::panic::catch_unwind(|| guarded(|| panic!())).is_err());
    assert_eq!(get(), before);
}
