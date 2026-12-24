//! Whole blocks on the lattice engine at two signers: the memory of a party in an honest block, and seven lies, five of
//! which the sums of the final check meet at their full length. Each block takes four minutes and 3 GB, so these tests
//! run by name, and the default run tells the same lies in a small block.
#![allow(unsafe_code)]
mod common;

use std::alloc::{GlobalAlloc, Layout as Room, System};
use std::cell::Cell;

use common::block;
use common::unaided::lies::{MOD_P, add, replace};
use common::unaided::{Ended, Group, keygen, lucky};
use harness::seed::Seeds;
use harness::{Hop, Meter};
use moulin_block::suite::Ten;
use moulin_block::{BLOCKS, Block, Eighteen, Suite, Tables};
use moulin_core::field::{Fp, P};
use moulin_mpc::layout::{Layout, SLOTS};
use moulin_mpc::ring::PRIMES;
use moulin_mpc::wire::len;
use moulin_unaided::engine::long::Lattice;
use moulin_unaided::engine::{Engine, Plain, Step as Move};
use moulin_unaided::{Abort, Crs, Step};

const SEEDS: Seeds = Seeds::Fixed("whole");

thread_local! {
    /// The bytes that the thread holds, from a given start, and their peak.
    static HELD: Cell<(isize, isize)> = const { Cell::new((0, 0)) };
}

fn count(bytes: isize) {
    let _ = HELD.try_with(|held| {
        let now = held.get().0 + bytes;
        held.set((now, held.get().1.max(now)));
    });
}

struct Counting;

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, room: Room) -> *mut u8 {
        count(room.size() as isize);
        unsafe { System.alloc(room) }
    }

    unsafe fn alloc_zeroed(&self, room: Room) -> *mut u8 {
        count(room.size() as isize);
        unsafe { System.alloc_zeroed(room) }
    }

    unsafe fn realloc(&self, block: *mut u8, room: Room, size: usize) -> *mut u8 {
        count(size as isize - room.size() as isize);
        unsafe { System.realloc(block, room, size) }
    }

    unsafe fn dealloc(&self, block: *mut u8, room: Room) {
        count(-(room.size() as isize));
        unsafe { System.dealloc(block, room) }
    }
}

#[global_allocator]
static COUNTING: Counting = Counting;

/// Runs a call of a party that holds this many bytes. It gives the bytes held after the call, and their peak.
fn counted<T>(before: isize, call: impl FnOnce() -> T) -> (T, isize, isize) {
    HELD.set((before, before));
    let out = call();
    let (after, peak) = HELD.get();
    (out, after, peak)
}

fn keyed<S: Suite>() -> (Tables<S>, Group) {
    let mut crs = Crs::new();
    let group = lucky(|n| keygen::<Plain>(&mut Meter::new(2), &mut crs, (2, 2), BLOCKS, SEEDS, n)).unwrap();
    let mut tables = Tables::new(crs);
    tables.prepare(&group.committee, &group.key, &[1, 2]).unwrap();
    (tables, group)
}

/// For each round from 1 on, the most that a party holds once its message has left, and its peak in the call that forms
/// the message, with the reply that it reads and the message. The block has the seeds of those below.
fn memory<S: Suite>() -> Vec<[isize; 2]> {
    let (tables, group) = keyed::<S>();
    let opened = Block::<Lattice, S>::coordinator(&tables, &group.committee, &group.key, &[1, 2]);
    let (mut coordinator, task) = opened.unwrap();
    let mut parties = Vec::from_iter((0..2).map(|i| {
        let (identity, share, seed) = (&group.identities[i], &group.shares[i], SEEDS.get("block", i, 0));
        let ((party, message), held, _) =
            counted(0, || Block::<Lattice, S>::party(&tables, identity, share, &task, seed).unwrap());
        (party, held - message.capacity() as isize, message)
    }));
    let mut rounds = Vec::new();
    loop {
        (0..2).for_each(|i| coordinator.take(i, &parties[i].2).unwrap());
        let turn = coordinator.close(&tables).unwrap();
        let (replies, tables) = (&turn.replies, &tables);
        let both = std::thread::scope(|scope| {
            let calls = Vec::from_iter(parties.iter_mut().enumerate().map(|(i, (party, held, message))| {
                let call = move || {
                    let (step, after, peak) = counted(*held, || party.round(tables, &replies.to(i)).unwrap());
                    if let Step::Send(next) = step {
                        (*held, *message) = (after - next.capacity() as isize, next);
                    }
                    [*held, peak]
                };
                std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(scope, call).unwrap()
            }));
            Vec::from_iter(calls.into_iter().map(|call| call.join().unwrap()))
        });
        if turn.done.is_some() {
            return rounds;
        }
        rounds.push([both[0][0].max(both[1][0]), both[0][1].max(both[1][1])]);
    }
}

/// A party holds 1.1 GB between rounds, and 1.5 GB in the call that forms round 13.
#[test]
#[ignore = "four minutes and 3 GB"]
fn a_party_holds_the_printed_memory() {
    let rounds = memory::<Eighteen>();
    println!("bytes after and within the rounds from 1 on: {rounds:?}");
    let most = |k: usize| (1..).zip(&rounds).map(|(round, bytes)| (bytes[k], round)).max().unwrap();
    let tenths = |bytes: isize| (bytes + 50_000_000) / 100_000_000;
    assert_eq!([tenths(most(0).0), tenths(most(1).0), most(1).1], [11, 15, 13]);
}

type Lie = Box<dyn Fn(Hop, &mut Vec<u8>)>;

/// A change of the second party's message in this round.
fn said(round: usize, change: impl Fn(&mut Vec<u8>) + 'static) -> Lie {
    Box::new(move |hop, message| {
        if hop.from_party && hop.party == 1 && hop.step == round {
            change(message);
        }
    })
}

/// The same change of the replies to this round.
fn told(round: usize, change: impl Fn(&mut Vec<u8>) + 'static) -> Lie {
    Box::new(move |hop, message| {
        if !hop.from_party && hop.step == round + 1 {
            change(message);
        }
    })
}

/// The bytes of the three projections at the end of a message of round 3.
const PROJECTIONS: usize = 3_616;

/// The rows of a ciphertext by prime: the first byte, counted from the start of the ciphertext, the bits and the prime.
fn rows() -> [(usize, (usize, u64)); 3] {
    let start = |g: usize| (1..g).map(|before| PRIMES[before].bits as usize * SLOTS / 8).sum();
    [1, 2, 3].map(|g| (start(g), (PRIMES[g].bits as usize, PRIMES[g].value)))
}

/// The bytes of Ua, of a ciphertext and of the fields after the ciphertexts, and the bits of a share of a product.
fn sizes() -> ([usize; 3], usize) {
    let one = Layout::new(1, &[[0, 0]], &[], 3, 0);
    let upload = Vec::from_iter(Lattice::fields(Move::Upload, &one, 2).iter().map(|field| len(&field.entry)));
    let bits = Lattice::fields(Move::Multiply, &one, 2)[0].entry[0].bits;
    ([upload[0], upload[1], upload[2..].iter().sum()], bits as usize)
}

/// The last ciphertext moves by prime 0 times P, which keeps its slots. Its square then moves by the square of this
/// number, which the liar takes out of its share of the last pair. So each opened value stays true.
fn last_ciphertext(mended: bool) -> Lie {
    let ([_, ciphertext, after], bits) = sizes();
    let moved = said(1, move |message| {
        let at = message.len() - after - ciphertext;
        rows().into_iter().for_each(|(row, form)| add(message, at + row, form, 0, P % form.1));
    });
    let rest = (1..4).map(|g| PRIMES[g].value as u128).product::<u128>() >> 16;
    let share = (((PRIMES[0].value as u128 * P as u128) << (bits - 16)) + rest / 2) / rest;
    let kept = said(3, move |message| {
        let last = 8 * (message.len() - PROJECTIONS) / bits - SLOTS;
        add(message, 0, (bits, 1 << bits), last, (1 << bits) - share as u64 * mended as u64);
    });
    Box::new(move |hop, message| [&moved, &kept].into_iter().for_each(|lie| lie(hop, message)))
}

/// The sums of ciphertexts that are not squared take the longest centred value mod primes 1 to 3 at each coefficient.
/// The reply to round 1 lists commitments and Ua before them.
fn longest_ciphertexts(unsquared: Vec<usize>) -> Lie {
    let ([ua, ciphertext, _], _) = sizes();
    told(1, move |reply| {
        for (row, (bits, prime)) in rows() {
            // A ciphertext travels over prime 0, so the value is minus one half over this prime.
            let times = |x: u64, y: u64| (x as u128 * y as u128 % prime as u128) as u64;
            let power = (0..64).rev().fold(1, |x, bit| {
                let square = times(x, x);
                if (prime - 2) >> bit & 1 == 1 { times(square, PRIMES[0].value % prime) } else { square }
            });
            for k in &unsquared {
                let start = 2 * (3 * 128 + ua) + ciphertext * k + row;
                (0..SLOTS).for_each(|i| replace(reply, start, bits, i, |_| times(power, prime / 2)));
            }
        }
    })
}

const LIES: usize = 7;

/// Each lie with its end, for a suite with these ciphertexts that are not squared and this count of copy slots.
fn lies<S: Suite>(unsquared: Vec<usize>, copies: usize) -> [(&'static str, Lie, Ended); LIES] {
    let (profile, first) = (S::PROFILE, |message: &Vec<u8>| message.len() - PROJECTIONS);
    let long = said(3, move |message| {
        let at = first(message);
        message[at..].fill(0xff);
    });
    let short = said(3, move |message| {
        let at = first(message);
        message[at] ^= 1;
    });
    // Opened squares rise by slot. Those of the attempts' bits come last, and the last own sign of a line before them.
    let sign = profile.outer() + profile.coordinates() - 1;
    let square =
        told(3, move |reply| replace(reply, 0, 44, sign, |x| (Fp::reduce(x) * Fp::reduce(4)).value()));
    let sum = 8_835 + 3_315 * profile.attempts + 2 * 2_946 + copies + 2 * profile.lines() - 1;
    let both = |abort| Ended::all(2, abort);
    [
        ("long projections", long, both(Abort::Projection)),
        ("a false projection", short, both(Abort::Link)),
        ("the last square of a sign", square, both(Abort::Openings)),
        ("the last sum", said(4, move |message| add(message, 0, MOD_P, sum, 1)), both(Abort::Openings)),
        ("the last ciphertext alone", last_ciphertext(false), Ended::Coordinator(Abort::OpenedValue)),
        ("the last ciphertext", last_ciphertext(true), both(Abort::Claim)),
        ("the longest ciphertexts", longest_ciphertexts(unsquared), both(Abort::Claim)),
    ]
}

/// Block number k of the list ends as due. The block after the list hears no lie and passes.
fn ends<S: Suite>((tables, group): &(Tables<S>, Group), unsquared: Vec<usize>, copies: usize, k: usize) {
    let mut meter = Meter::new(2);
    let due = lies::<S>(unsquared, copies).into_iter().nth(k).map(|(name, lie, due)| {
        meter.tamper(move |hop, mut message| {
            lie(hop, &mut message);
            Some(message)
        });
        (name, due)
    });
    let end = block::<Lattice, S>(&mut meter, tables, group, &[1, 2], SEEDS, 0).err();
    let (name, due) = due.unzip();
    println!("{}: {end:?}", name.unwrap_or("no lie"));
    assert_eq!(end, due, "{name:?}");
}

/// The layout squares four ciphertexts of stacks, each second one from 242 on, and all from 324 on.
#[test]
#[ignore = "half an hour and 3 GB"]
fn a_whole_block_refuses_each_lie() {
    let keyed = keyed::<Eighteen>();
    let unsquared = |k: &usize| ![124, 125, 147, 148].contains(k) && (*k < 242 || k % 2 == 1);
    (0..=LIES).for_each(|k| ends(&keyed, (0..324).filter(unsquared).collect(), 135_168, k));
}

#[test]
fn so_does_a_small_block() {
    let keyed = &keyed::<Ten>();
    std::thread::scope(|scope| {
        (0..=LIES).for_each(|k| {
            drop(scope.spawn(move || ends(keyed, (0..10).chain([19, 21]).collect(), 28_160, k)))
        })
    });
}
