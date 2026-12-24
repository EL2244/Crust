//! What the steps leave in blocks that they free.
#![cfg(all(feature = "lab", target_os = "linux"))]
#![allow(unsafe_code)]
mod common;

use common::programs::Adder;
use common::{Play, ask, dealt, parties, terms};
use harness::{Meter, seed::Seeds};
use seed_engine::hash;
use seed_engine::lab::Data;
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::{Cell, RefCell};
use std::os::unix::fs::FileExt;

thread_local! {
    static SOUGHT: RefCell<Vec<[u8; 8]>> = const { RefCell::new(Vec::new()) };
    static FOUND: Cell<usize> = const { Cell::new(0) };
}

/// It counts the sought words in blocks that this thread frees.
struct Seeking;
// SAFETY: each call goes to the system's allocator. Unset bytes are read as they lie.
unsafe impl GlobalAlloc for Seeking {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe { System.alloc_zeroed(layout) }
    }
    unsafe fn dealloc(&self, at: *mut u8, layout: Layout) {
        let words = unsafe { std::slice::from_raw_parts(at, layout.size()) }.as_chunks().0;
        let count = |sought: &RefCell<Vec<_>>| {
            sought.try_borrow().map_or(0, |s| words.iter().filter(|&w| s.contains(w)).count())
        };
        FOUND.set(FOUND.get() + SOUGHT.try_with(count).unwrap_or(0));
        unsafe { System.dealloc(at, layout) }
    }
}
#[global_allocator]
static HEAP: Seeking = Seeking;

/// How often these words lie in blocks that the call frees.
fn freed(words: &[[u8; 8]], call: impl FnOnce()) -> usize {
    SOUGHT.with_borrow_mut(|s| s.extend_from_slice(words));
    FOUND.set(0);
    call();
    SOUGHT.with_borrow_mut(Vec::clear);
    FOUND.get()
}

/// A batch up to the round of the lists. It gives the digest before it, the list of the first dealer, and how often the
/// words lie in blocks that this dealer frees while it forms the list.
fn lists(words: &[[u8; 8]]) -> (Vec<u8>, Vec<u8>, usize) {
    let (t, seeds) = (terms(3, 1), Seeds::Fixed("freed"));
    let (keys, a) = (dealt(&t, seeds), Adder::new(&t, parties(1, 3, 3), 600).unwrap());
    let (salts, request) = ask(&mut Meter::new(3), &keys, &a.plan, seeds, 0).unwrap();
    let start = |(j, salt)| Run::start(&keys[j], salt, &request, b"", a.plan.clone()).unwrap();
    let (mut runs, mut sent): (Vec<_>, Vec<_>) = salts.into_iter().enumerate().map(start).unzip();
    let (mut relay, d, mut found) =
        (Relay::new(a.plan.clone(), &request.name(b"")), a.plan.dealers().remove(0), 0);
    for round in 1..=a.plan.round(d.list) {
        let replies = relay.round(&sent).unwrap();
        for j in 0..3 {
            runs[j].take(&keys[j], &replies[j]).unwrap();
            a.before(j, &mut runs[j]).unwrap();
            let sought = if (round, j) == (a.plan.round(d.list), d.owner) { words } else { &[] };
            found += freed(sought, || sent[j] = runs[j].send(&keys[j]).unwrap());
        }
    }
    let head = [&relay.digest()[..], &[d.owner as u8]].concat();
    (head, sent[d.owner][a.plan.sent_at(d.list, d.owner)].to_vec(), found)
}

/// Under a seal the list of a dealer is secret, and so are the coins that hash it.
#[test]
fn a_dealer_frees_no_coin_of_its_list() {
    let (head, list, _) = lists(&[]);
    let (mut h, mut words): ([u8; 64], Vec<[u8; 8]>) = (head[..64].try_into().unwrap(), Vec::new());
    for (i, part) in list.chunks(64).enumerate() {
        let number = (i as u16 + 1).to_le_bytes();
        let (mut s, mut coin) = (hash::oracle("seed-engine/link", &[&head, &number, &h, part]), [0; 32]);
        s.squeeze(&mut h);
        s.squeeze(&mut coin);
        let one_more = [coin[0] ^ 1, coin[1], coin[2], coin[3], coin[4], coin[5], coin[6], coin[7]];
        words.extend([coin[8..16].try_into().unwrap(), one_more, h[..8].try_into().unwrap()]);
        #[cfg(feature = "sealed")]
        words.push(part[8..16].try_into().unwrap());
    }
    assert!(words.len() > 100);
    assert_eq!(lists(&words).2, 0);
    let control = words.clone();
    assert!(freed(&words, || drop(control)) > 100);
}

/// An answer on the pad under one lane reads the pads of the lanes before it, and these stay secret.
#[test]
#[cfg(feature = "firm")]
fn an_answer_frees_no_pad() {
    use common::dead::{At, Cheat, Group, Play, batch};
    use common::firm::{Batch, crews, some, terms};
    use seed_engine::program::Ring;
    let t = terms(1);
    let (mut g, p) = (Group::new(dealt(&t, Seeds::Fixed("freed"))), some(&t, 4));
    let play = Play::First(Batch::new(&t, p, 100));
    let Play::First(b) = &play else { unreachable!() };
    let (alter, answer) = (&mut |_, _, _: &mut Run| {}, &mut |_, _: &[u8], _: &mut Run, x| Some(x));
    let sent = &mut |step, _, _: &mut Run, m: &mut Vec<u8>| {
        m.iter_mut().take(1).for_each(|x| *x ^= (step == 3) as u8)
    };
    let mut cheat = Cheat { who: 8, rules: 0, carried: 0, points: 0, alter, sent, answer };
    let (mut runs, j) = (batch(&g, &crews(&g.keys, p), &play, &mut cheat).0, b.gate.owners[0].0);
    runs[j].open_batch().unwrap();
    let test = b.plan.last_tally().1.iter().position(|&r| r == Ring::F).unwrap() as u8;
    let mut ask = |place: u32, lane: u32| {
        let question = [&[5, test][..], &place.to_le_bytes(), &lane.to_le_bytes(), &[0; 12]].concat();
        runs[j].ask_again();
        runs[j].claim(&g.keys[j], (&mut g.signers[j], &common::KID), &At(&play, j, 0), &question)
    };
    // The sum place has two senders, so an answer is one residue.
    let place = (0..200).find(|&place| ask(place, 19).is_ok_and(|x| x.len() == 3)).unwrap();
    let pads: Vec<_> = (0..8).map(|lane| [ask(place, lane).unwrap(), vec![0]].concat()).collect();
    let words: Vec<[u8; 8]> = pads.windows(2).map(|x| x.concat().try_into().unwrap()).collect();
    assert_eq!(freed(&words, || drop(ask(place, 19))), 0);
    let control = pads.concat();
    assert!(freed(&words, || drop(control)) > 3);
}

/// An entry with no vector leaves bytes unset, which a copy fills from the stack.
#[test]
fn a_stop_frees_no_unset_byte() {
    let memory = std::fs::File::options().read(true).write(true).open("/proc/self/mem").unwrap();
    let raw = |x: &Data| {
        let mut out = [0; size_of::<Data>()];
        memory.read_exact_at(&mut out, &raw const *x as u64).unwrap();
        out
    };
    let (words, wide) = (raw(&Data::Words(Vec::new())), raw(&Data::Wide(Vec::new())));
    let tag = (0..words.len()).find(|&i| words[i] != wide[i]).unwrap() / 8;
    let (t, seeds, mark) = (terms(3, 1), Seeds::Fixed("freed"), [0x5a; 8]);
    let (keys, a) = (dealt(&t, seeds), Adder::new(&t, parties(1, 3, 3), 64).unwrap());
    let (mut salts, request) = ask(&mut Meter::new(3), &keys, &a.plan, seeds, 0).unwrap();
    let mut run = Run::start(&keys[0], salts.remove(0), &request, b"", a.plan.clone()).unwrap().0;
    let entry = &raw mut *run.points_mut(a.digits[0]) as u64;
    for word in (0..words.len() / 8).filter(|&i| i != tag) {
        memory.write_all_at(&mark, entry + 8 * word as u64).unwrap();
    }
    assert!(raw(run.points_mut(a.digits[0])).as_chunks().0.contains(&mark));
    assert_eq!(freed(&[mark], || run.stop()), 0);
}
