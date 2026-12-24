//! The crate over a shell of fastp, which runs the portable code, notes key and seed, fills the stack that fastp may
//! take, and fails on demand.
#![cfg(target_os = "linux")]
extern crate alloc;
extern crate fastp as real;
extern crate self as fastp;
#[path = "../src/composite.rs"]
mod composite;
#[path = "../src/ext.rs"]
mod ext;
#[allow(dead_code)]
#[path = "../src/hash.rs"]
mod hash;
#[path = "../../../code/common/ct/tests/support/left.rs"]
mod left;
#[allow(dead_code)]
#[path = "../src/steps.rs"]
mod steps;
use harness::{seed::fixed, unhex, vectors};
use real::Error;
pub use real::{CURVE_WORDS, Cpu, Point, Secret, Seed, Work};
use std::{cell::Cell, fs::File, hint::black_box, os::unix::fs::FileExt};
use steps::{Draw, Identity, Refusal, dial_end, dial_start, listen_start};

thread_local!(static SEEN: Cell<([u8; 66], [u8; 32])> = const { Cell::new(([0; 66], [0; 32])) });
thread_local!(static CALLS: Cell<usize> = const { Cell::new(0) });
thread_local!(static FAULT: Cell<bool> = const { Cell::new(false) });

/// Runs f while ecdh fails, after it has written its result.
fn faulty<T>(f: impl FnOnce() -> T) -> T {
    FAULT.set(true);
    let result = f();
    FAULT.set(false);
    result
}

#[inline(never)]
fn deep() {
    black_box(&mut [1u8; 56 << 10]);
}

pub struct P521<'a>(real::P521<'a>);

impl<'a> P521<'a> {
    fn new(words: &'a mut [u64], work: &mut Work, cpu: Cpu) -> Result<Self, Error> {
        assert_eq!(cpu.bits(), Cpu::detect().bits());
        real::P521::new(words, work, cpu.only(0)).map(Self)
    }
    fn check_point(&self, work: &mut Work, point: &Point<66>) -> Result<(), Error> {
        self.0.check_point(work, point)
    }
    fn public_key(&self, work: &mut Work, key: &Secret<66>) -> Result<Point<66>, Error> {
        deep();
        self.0.public_key(work, key)
    }
    fn ecdh(
        &self,
        work: &mut Work,
        out: &mut Secret<66>,
        key: &Secret<66>,
        point: &Point<66>,
        seed: &Seed,
    ) -> Result<(), Error> {
        deep();
        SEEN.set((key.0, seed.0));
        CALLS.set(CALLS.get() + 1);
        self.0.ecdh(work, out, key, point, seed)?;
        if FAULT.get() { Err(Error) } else { Ok(()) }
    }
}

#[test]
fn the_draw_splits_into_scalar_and_seed() {
    let (mut draw, other): ([u8; 98], _) = (fixed("draw", 0), fixed("draw", 1));
    (draw[0], draw[65]) = (2, 7);
    let shared = ext::p521(&draw, &ext::p521_base(&other));
    let (key, seed) = SEEN.get();
    assert!((key[0], key[65]) == (0, 8) && key[1..65] == draw[1..65] && seed == draw[66..]);
    assert!(
        shared.is_some_and(|shared| shared != [0; 66]) && shared == ext::p521(&other, &ext::p521_base(&draw))
    );
}

#[test]
fn ecdh_gets_the_scalar_of_the_reading_in_lean() {
    let point = ext::p521_base(&fixed("draw", 1));
    for (draw, scalar) in vectors::read("vectors/scalar.txt") {
        assert!(ext::p521(&unhex(&draw).try_into().unwrap(), &point).is_some());
        assert_eq!(SEEN.get().0[..], unhex(&scalar), "{draw}");
    }
}

#[test]
fn a_point_that_fails_the_test_gives_no_coordinate() {
    let (draw, point) = (fixed("draw", 0), ext::p521_base(&fixed("draw", 1)));
    assert!(ext::p521_valid(&point));
    for (place, bit) in [(0, 1), (1, 2), (66, 1), (67, 2), (132, 1)] {
        let mut changed = point;
        changed[place] ^= bit;
        assert!(!ext::p521_valid(&changed) && ext::p521(&draw, &changed).is_none(), "place {place}");
    }
}

#[test]
fn a_point_is_tested_before_ecdh_reads_it() {
    let (dk, mut off) = composite::generate(&fixed("seed", 0));
    off[composite::EK - 1] ^= 1;
    CALLS.set(0);
    assert!(composite::encapsulate(&off, &fixed("coins", 0)).is_none());
    assert!(composite::decapsulate(&dk, &off).is_none());
    assert_eq!(CALLS.get(), 0);
}

#[test]
fn a_failure_of_ecdh_is_a_refusal() {
    let (dk, ek) = composite::generate(&fixed("seed", 0));
    let (ct, shared) = composite::encapsulate(&ek, &fixed("coins", 0)).unwrap();
    assert_eq!(composite::decapsulate(&dk, &ct), Some(shared));
    CALLS.set(0);
    assert!(faulty(|| composite::encapsulate(&ek, &fixed("coins", 0))).is_none());
    assert!(faulty(|| composite::decapsulate(&dk, &ct)).is_none());
    assert_eq!(CALLS.get(), 2);
}

/// An identity with an empty name, whose empty signatures pass.
struct Bare;

impl Identity for Bare {
    fn name(&self) -> Vec<u8> {
        Vec::new()
    }
    fn signature_len(&self) -> usize {
        0
    }
    fn sign(&self, _: &[u8], _: &[u8]) -> Vec<u8> {
        assert!(!FAULT.get(), "a step that refuses signs nothing");
        Vec::new()
    }
    fn verify(&self, _: &[u8], _: &[u8], _: &[u8], _: &[u8]) -> bool {
        true
    }
}

/// Whether eight bytes of one of these secrets stay below the caller of f.
fn stays(secrets: &[&[u8]], mut f: impl FnMut() + Send) -> bool {
    #[inline(never)]
    fn below(f: &mut dyn FnMut()) {
        let room = [0u8; 4096];
        black_box(&room);
        black_box(f)();
        black_box(&room);
    }
    let mut found = false;
    left::left(|| {
        let (memory, mut stack) = (File::open("/proc/self/mem").unwrap(), vec![0; 1 << 20]);
        below(&mut f);
        memory.read_exact_at(&mut stack, &raw const memory as u64 - (1 << 20)).unwrap();
        let sought = |bytes: &[u8]| secrets.iter().any(|secret| secret.chunks(8).any(|part| part == bytes));
        found = stack.windows(8).any(sought);
    });
    found
}

#[test]
fn the_steps_refuse_and_wipe_when_ecdh_fails() {
    let draw = |i| Draw { entropy: [i; 32].into(), hedge: [i; 32].into(), time: 0 };
    let (dial, mut refused) = (|| dial_start(b"test", &[], draw(1)), None);
    let syn = dial().1;
    let listen = || listen_start(&Bare, b"test", &[], &syn, draw(2));
    let syn_ack = listen().unwrap().1;
    let coins = hash::listener_coins(&[2; 32], &[&[2; 32][..], &[0; 8], &syn, b"test"].concat());
    assert_eq!(SEEN.get().1, coins[98..]);
    assert!(dial_end(&Bare, dial().0, &syn_ack).is_ok());
    let dk = hash::composite_expand(&hash::dialer_seed(&[1; 32], &[&[1; 32][..], &[0; 8], b"test"].concat()));
    assert_eq!(SEEN.get().1, dk[130..]);
    let first = ext::mlkem_encaps(syn.first_chunk().unwrap(), coins.first_chunk().unwrap()).unwrap().1;
    let second = ext::p521(coins.last_chunk().unwrap(), syn.last_chunk().unwrap()).unwrap();
    let secrets = [&coins[..], &dk, &first, &second];

    assert!(!stays(&secrets, || refused = faulty(listen).err()));
    assert_eq!(refused, Some(Refusal::EncapsulationKey));
    let mut dialing = vec![dial().0];
    let end = || refused = faulty(|| dial_end(&Bare, dialing.pop().unwrap(), &syn_ack)).err();
    assert!(!stays(&secrets, end));
    assert_eq!(refused, Some(Refusal::Ciphertext));
    // The control: a copy in a dead frame is seen.
    assert!(stays(&secrets, || _ = black_box(&{ first })));
}

#[test]
fn calls_on_a_draw_wipe_the_stack_that_fastp_may_take() {
    let (draw, point) = (fixed("draw", 0), ext::p521_base(&fixed("draw", 1)));
    let base = left::left(|| _ = black_box(ext::p521_base(&draw)));
    let shared = left::left(|| _ = black_box(ext::p521(&draw, &point)));
    let failed = left::left(|| assert!(faulty(|| ext::p521(&draw, &point)).is_none()));
    for left in [base, shared, failed] {
        assert!(left.wiped() && left.bytes < 256, "{left:?}");
    }
    assert!(left::left(deep).bytes > 48 << 10);
}
