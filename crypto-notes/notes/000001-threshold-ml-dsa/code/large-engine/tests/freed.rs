//! What the calls of a holder leave in blocks that they free.
#![allow(unsafe_code)]
mod common;

use common::{Inputs, grouped, honest, mixed, set_up};
use harness::{Meter, seed::Seeds};
use large_engine::base::{Base, Bit, Data, Huge, Matrix, Planes, Q, Wide};
use large_engine::keys::{Keys, Request, Salt};
use large_engine::points::Terms;
use large_engine::relay::Relay;
use large_engine::run::Run;
use large_engine::setup::{self, Setup};
use large_engine::{groups, hash};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};

const SEEDS: Seeds = Seeds::Fixed("freed");

thread_local! {
    static SOUGHT: RefCell<Vec<[u8; 8]>> = const { RefCell::new(Vec::new()) };
    static FOUND: Cell<usize> = const { Cell::new(0) };
}

/// It counts the sought words, at any offset, in blocks that this thread frees.
struct Seeking;
// SAFETY: each call goes to the system's allocator. Unset bytes are read as they lie.
unsafe impl GlobalAlloc for Seeking {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        let block = unsafe { std::slice::from_raw_parts(at, layout.size()) };
        let count = |sought: &RefCell<Vec<[u8; 8]>>| match sought.try_borrow() {
            Ok(s) if !s.is_empty() => {
                block.windows(8).filter(|&w| s.binary_search(w.try_into().unwrap()).is_ok()).count()
            }
            _ => 0,
        };
        FOUND.set(FOUND.get() + SOUGHT.try_with(count).unwrap_or(0));
        unsafe { System.dealloc(at, layout) }
    }
}
#[global_allocator]
static HEAP: Seeking = Seeking;

/// How often words of these bytes lie in blocks that the call frees. A control frees one of them first.
fn freed(bytes: &[u8], call: impl FnOnce()) -> usize {
    let mut words: Vec<[u8; 8]> = bytes.as_chunks().0.to_vec();
    words.retain(|w| w.iter().filter(|b| **b == 0).count() < 3);
    words.sort_unstable();
    let control = words[0].to_vec();
    FOUND.set(0);
    SOUGHT.with_borrow_mut(|s| *s = words);
    drop(std::hint::black_box(control));
    call();
    SOUGHT.with_borrow_mut(Vec::clear);
    FOUND.get() - 1
}

/// The words of points as they lie in memory.
fn raw(x: &Data) -> Vec<u8> {
    match x {
        Data::Bit(x) => x.data.iter().flat_map(|w| w.to_le_bytes()).collect(),
        Data::Wide(x) => x.data.iter().flat_map(|w| w.to_le_bytes()).collect(),
        Data::Small(x) => x.data.as_chunks::<2>().0.iter().flatten().flat_map(|w| w.to_le_bytes()).collect(),
        Data::Q(x) => x.data.as_chunks::<2>().0.iter().flatten().flat_map(|w| w.to_le_bytes()).collect(),
        _ => Vec::new(),
    }
}

#[test]
fn readers_of_points_free_no_copy() {
    let bytes: [u8; 256] = SEEDS.get("bits", 0, 0);
    assert_eq!(freed(&bytes, || drop(Planes::<Bit>::decode(&bytes, 2, 1024, 1).unwrap())), 0);
    let (mut x, mut stored) = (Planes::<Q>::new(2, 64), Vec::new());
    hash::residues(&mut hash::oracle("large-engine/test", &[]), &mut x.data);
    x.encode(&mut stored, 23);
    let words = raw(&Data::Q(x));
    assert_eq!(freed(&words, || drop(Planes::<Q>::decode(&stored, 2, 64, 23).unwrap())), 0);
    stored[365..].fill(0xff);
    assert_eq!(freed(&words, || assert!(Planes::<Q>::decode(&stored, 2, 64, 23).is_err())), 0);
}

/// Plays a set-up among five, and gives how often these words lie in blocks that holder 1 frees.
fn played<S>(
    words: &[u8],
    start: impl Fn(usize) -> (S, Vec<u8>),
    relay: impl Fn(usize, &[Vec<u8>]) -> Vec<Vec<u8>>,
    step: impl Fn(S, &[u8]) -> (S, Vec<u8>),
    finish: impl Fn(S, &[u8]) -> Keys,
) -> usize {
    let mut found = freed(words, || drop(start(1)));
    let (mut states, mut sent): (Vec<_>, Vec<_>) = (0..5).map(start).map(|x| (Some(x.0), x.1)).unzip();
    for round in 1..setup::ROUNDS {
        for (j, reply) in relay(round, &sent).iter().enumerate() {
            let mut next = None;
            found += freed(words, || next = Some(step(states[j].take().unwrap(), reply))) * (j == 1) as usize;
            (states[j], sent[j]) = next.map(|x| (Some(x.0), x.1)).unwrap();
        }
    }
    let reply = relay(setup::ROUNDS, &sent).swap_remove(1);
    found + freed(words, || drop(finish(states[1].take().unwrap(), &reply)))
}

/// Draws, a product with the unit matrix and a drop.
fn worked<B: Base>(count: usize, bits: usize) -> usize {
    let (stream, mut bytes) = (|| hash::oracle("large-engine/test", &[]), [0; 104]);
    stream().squeeze(&mut bytes);
    freed(&bytes, || {
        let (mut x, mut unit) = (Planes::<B>::new(1, count), Matrix::new(1, 1));
        B::draw(&mut stream(), &mut x.data, count, bits);
        unit.at[0] = 1;
        assert!(unit.times(&x).data == x.data);
    })
}

#[test]
fn draws_and_products_free_no_copy() {
    assert_eq!([worked::<Bit>(832, 1), worked::<Wide>(13, 64), worked::<Huge>(8, 104)], [0; 3]);
}

#[test]
fn set_ups_and_stores_free_no_key() {
    let t = Terms::most(5, 1);
    let pairs = set_up(&mut Meter::new(t.n), &t, SEEDS).unwrap();
    let stored = grouped(&mut Meter::new(t.n), &pairs, SEEDS).unwrap()[1].encode();
    let secret: Vec<[u8; 64]> = (0..t.n).map(|j| SEEDS.get("kem", j, 0)).collect();
    let (kems, fresh): (Vec<_>, _) =
        (secret.iter().map(setup::kem_key).collect(), |name, j| SEEDS.get::<64>(name, j, 0));
    let words = [&stored[132..], &secret[1], &fresh("set-up", 1), &fresh("groups", 1)].concat();
    let first = played(
        &words,
        |j| Setup::new(&t, j, &kems, &secret[j], &fresh("set-up", j)).unwrap(),
        |round, sent| setup::relay(&t, round, sent).unwrap(),
        |s, b| s.step(b).unwrap(),
        |s, b| s.finish(b).unwrap(),
    );
    let second = played(
        &words,
        |j| groups::Setup::new(&pairs[j], &fresh("groups", j)).unwrap(),
        |round, sent| groups::relay(&t, round, sent).unwrap(),
        |s, b| s.step(b).unwrap(),
        |s, b| s.finish(b).unwrap(),
    );
    let part = t.among(&[0, 1, 3], 1);
    let third = freed(&words, || drop(Keys::decode(&stored).unwrap().among(&part).unwrap().encode()));
    assert_eq!((first, second, third), (0, 0, 0));
}

/// A plan and its copies fill padding from the stack, where the test has left words of its own. So the stack below is
/// cleared before they are made.
fn cleared<T>(make: impl FnOnce() -> T) -> T {
    #[inline(never)]
    fn clear() {
        std::hint::black_box(&mut [0u8; 1 << 16]);
    }
    #[inline(never)]
    fn below<T>(make: impl FnOnce() -> T) -> T {
        make()
    }
    clear();
    below(make)
}

/// The points that holder 0 has at the pass, its keys and its fresh bytes, sought in a second run on the same bytes.
#[test]
fn a_batch_frees_no_point() {
    let t = Terms::new(8, 1, 3);
    let keys =
        grouped(&mut Meter::new(t.n), &set_up(&mut Meter::new(t.n), &t, SEEDS).unwrap(), SEEDS).unwrap();
    for (groups, stop) in [(false, 99), (true, 99), (false, 3), (true, 9)] {
        let (plan, inputs, wires) = cleared(|| mixed(&t, groups, SEEDS));
        let mut plans = cleared(|| vec![plan.clone(); t.n]);
        let runs = honest(&mut Meter::new(t.n), &keys, &plan, inputs.clone(), SEEDS);
        let salts: Vec<_> =
            (0..t.n).map(|j| Salt::draw(&keys[j], &[3; 64], &SEEDS.get("salt", j, 0))).collect();
        let names = salts.iter().map(Salt::bytes).collect();
        let request = Request { kid: [3; 64], setup: keys[0].name(), body: vec![1], salts: names };
        let (stored, own) = (keys[0].encode(), SEEDS.get("own", 0, 0));
        let parts: [&[u8]; 4] = [&t.encode(), &[0], &keys[0].name(), &stored[132..132 + 32 * t.n]];
        let kept = hash::digest("large-engine/stored", &parts);
        let key = hash::short(&own, "large-engine/own", &[&request.name(&plan), &[0], &kept]);
        let mut words = [&stored[132..], &kept, &key, &own, &SEEDS.get::<32>("note", 0, 0)].concat();
        words.extend(wires.iter().flat_map(|w| raw(runs[0].output(*w).unwrap())));
        words.extend(raw(&inputs[0].1[0]));
        let (mut again, mut sent, mut found) = (Vec::new(), Vec::new(), 0);
        for (j, x) in salts.into_iter().zip(inputs).enumerate() {
            let mut start = |(salt, x): (Salt, Inputs)| {
                Run::start(&keys[j], plans.remove(0), &request, salt, x, &SEEDS.get("own", j, 0)).unwrap()
            };
            let mut made = None;
            found += freed(&words, || made = Some(start(x))) * (j == 0) as usize;
            let (run, out) = made.unwrap();
            again.push(run);
            sent.push(out);
        }
        let mut relay = Relay::new(plan.clone(), &request).unwrap();
        for round in 1..=plan.rounds().min(stop) {
            let mut replies = relay.round(&sent).unwrap();
            replies[0].extend((round == stop).then_some(0));
            let mut step = |j: usize| again[j].step(&keys[j], &replies[j], &SEEDS.get("note", j, 0));
            found += freed(&words, || sent[0] = step(0).ok().flatten().unwrap_or_default());
            (1..t.n).for_each(|j| sent[j] = step(j).unwrap().unwrap_or_default());
        }
        let last = again.swap_remove(0);
        assert_eq!(last.digest().ok(), runs[0].digest().ok().filter(|_| stop == 99));
        assert_eq!(found + freed(&words, || drop(last)), 0);
    }
}
