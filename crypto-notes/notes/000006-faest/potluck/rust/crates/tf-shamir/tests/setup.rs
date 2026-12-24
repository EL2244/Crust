//! The agreement on seeds, with rushing peers and with a system generator that repeats.

use std::cell::RefCell;
use std::collections::HashSet;
use tf_core::Prg;
use tf_mpc::{Abb, Security::SemiHonest};
use tf_net::{Net, Result, memory};
use tf_shamir::Randomness::{self, Dealt, Seeded};
use tf_shamir::{Shamir, Tuning};

const PARTIES: usize = 5;
const SEED: usize = 32;
/// The seeds that only two parties hold.
const PAIR_SEEDS: usize = 5;
/// The length of one party's shares in a batch of dealt bits.
const DEALING: usize = 3 * 3 * 136 * 8;

thread_local! {
    static ENTROPY: RefCell<Prg> = RefCell::new(Prg::new([0; SEED]));
}

/// Takes the place of the system's generator in this file. Every thread starts in the same state.
#[unsafe(no_mangle)]
unsafe extern "C" fn getentropy(buffer: *mut u8, length: usize) -> i32 {
    // SAFETY: the caller passes a writable buffer of this length.
    let buffer = unsafe { std::slice::from_raw_parts_mut(buffer, length) };
    ENTROPY.with_borrow_mut(|entropy| entropy.fill(buffer));
    0
}

/// Stops the time of day, on which every draw also depends. Other clocks keep running.
#[unsafe(no_mangle)]
unsafe extern "C" fn clock_gettime(clock: i32, time: *mut [i64; 2]) -> i32 {
    unsafe extern "C" {
        fn syscall(number: i64, ...) -> i64;
    }
    const CLOCK_REALTIME: i32 = 0;
    const SYS_CLOCK_GETTIME: i64 = 228;
    // SAFETY: the caller passes a writable `struct timespec`.
    unsafe {
        time.write([0; 2]);
        if clock == CLOCK_REALTIME { 0 } else { syscall(SYS_CLOCK_GETTIME, i64::from(clock), time) as i32 }
    }
}

fn start(net: Net, randomness: Randomness) -> Result<Shamir> {
    Shamir::with_tuning(net, SemiHonest, Tuning { randomness, ..Tuning::new(PARTIES) })
}

/// If a party contributed the same to two seeds, the holders of one would learn a part of the other.
/// If two parties did, their contributions could cancel out.
#[test]
fn no_contribution_repeats_even_with_equal_generators() {
    // A party is in six majorities, and has three of them in common with each peer.
    for (randomness, majorities, in_common) in [(Seeded, 6, 3), (Dealt, 0, 0)] {
        let sent_by = |sender| {
            memory::run(PARTIES, |mut net| {
                if net.me() == sender {
                    return start(net, randomness).map(|_| Vec::new()).unwrap();
                }
                let message = net.recv(sender, (in_common + PAIR_SEEDS) * SEED).unwrap();
                net.send(sender, &message).map(|()| message).unwrap()
            })
        };
        let sent: Vec<_> = (0..PARTIES).flat_map(sent_by).flatten().collect();
        let distinct: HashSet<_> = sent.chunks(SEED).collect();
        assert_eq!(distinct.len(), PARTIES * (majorities + (PARTIES - 1) * PAIR_SEEDS));
    }
}

/// The first dealing of `dealer` when every peer waits for its contributions and sends them back.
/// That makes all common seeds zero, except the last one of the peer `odd`.
fn dealing(dealer: usize, entropy: u8, odd: Option<usize>) -> Vec<u8> {
    let received = memory::run(PARTIES, |mut net| {
        if net.me() == dealer {
            ENTROPY.set(Prg::new([entropy; SEED]));
            assert!(start(net, Dealt).unwrap().random(1, 1).is_err());
            return Vec::new();
        }
        let mut message = net.recv(dealer, PAIR_SEEDS * SEED).unwrap();
        message[(PAIR_SEEDS - 1) * SEED] ^= u8::from(odd == Some(net.me()));
        net.send(dealer, &message).unwrap();
        let in_court = (net.me() + PARTIES - dealer) % PARTIES <= PARTIES / 2;
        if in_court { net.recv(dealer, DEALING).unwrap() } else { Vec::new() }
    });
    received.concat()
}

/// Without the private seed, a cheater among three could make the other two deal the same bits.
/// Without the others, a dealer with a bad generator would deal known bits.
#[test]
fn dealt_bits_depend_on_a_private_seed_and_on_every_peer() {
    for dealer in 0..PARTIES {
        let first = dealing(dealer, 0, None);
        assert!(dealing(dealer, 0, None) == first && dealing(dealer, 1, None) != first);
        assert!((0..PARTIES).all(|peer| peer == dealer || dealing(dealer, 0, Some(peer)) != first));
    }
}

#[test]
fn nobody_starts_unless_all_have_the_same_source_of_masks() {
    for parties in 3..=PARTIES {
        for dealt in 1..(1 << parties) - 1 {
            let started = memory::run(parties, |net| {
                let randomness = if dealt >> net.me() & 1 == 1 { Dealt } else { Seeded };
                start(net, randomness).is_ok()
            });
            assert!(!started.contains(&true));
        }
    }
}
