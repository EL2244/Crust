//! What is withheld or ended is wiped. Each search has a control, in which it finds what it seeks.

use super::net::{Change, Net};
use super::{Faults, Four, MOVES, SLIPS, alone, faulty, passes, salted, votes};
use crate::desk::Request;
use crate::prepare::wire::{HEAD, Head, OPEN, PARCEL, Pipe, REPLY, SHOW, SPARES};
use crate::{Certificate, Outbox, Rule, locks::message, mocks::Always};
use bytes::Bytes;
use chain_scheme::{Backend, Plain};
use commonware_consensus::simplex::types::Subject;
use commonware_runtime::{Clock as _, Runner as _, deterministic::Runner};
use commonware_utils::channel::oneshot;
use freshet::{Claim, Holding, stored};
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::{fs::File, io::Read, os::unix::fs::FileExt, time::Duration};
use zeroize::Zeroizing;

/// A copy of all writable memory, in room that it takes first.
struct Memory(Vec<u8>, String);

impl Memory {
    fn room() -> Self {
        Memory(vec![0u8; 1 << 28], String::with_capacity(1 << 16))
    }

    fn copy(self) -> Vec<u8> {
        let (memory, mut list) =
            (File::open("/proc/self/mem").unwrap(), File::open("/proc/self/maps").unwrap());
        let (Memory(mut copy, mut maps), mut end) = (self, 0);
        list.read_to_string(&mut maps).unwrap();
        let own = copy.as_ptr() as u64;
        for line in maps.lines().filter(|line| line.contains(" rw-p ")) {
            let mut ends = line.split([' ', '-']).map(|end| u64::from_str_radix(end, 16).unwrap_or(0));
            let (from, to) = (ends.next().unwrap(), ends.next().unwrap());
            // The kernel may join the copy's mapping with a neighbour, so only the copy itself is left out.
            for (from, to) in [(from, to.min(own)), (from.max(own + (1 << 28)), to)] {
                if from < to {
                    end += memory.read_at(&mut copy[end..][..(to - from) as usize], from).unwrap_or(0);
                }
            }
        }
        copy.truncate(end);
        copy
    }
}

fn memory_after(f: impl FnOnce()) -> Vec<u8> {
    let room = Memory::room();
    f();
    room.copy()
}

/// Whether the memory holds these bytes, which are given with all bits flipped, so that the search leaves no copy.
fn holds(memory: &[u8], flipped: &[u8]) -> bool {
    memory.windows(flipped.len()).any(|bytes| bytes.iter().zip(flipped).all(|(a, b)| *a == !*b))
}

fn flip(bytes: &[u8]) -> Vec<u8> {
    bytes.iter().map(|byte| !byte).collect()
}

/// The holding of validator 3 and the message of the view.
fn own(four: &Four) -> (Holding, Vec<u8>) {
    let payload = four.proposal.payload.0.to_vec();
    let proposal = chain_core::vote::Proposal { epoch: 7, view: 3, parent: 2, payload };
    let holding = stored::load(&four.dealt.table, 4, &four.dealt.holdings[3]).unwrap();
    (holding, message(four.parties[3].voters().domain(), &proposal))
}

/// Whether validator 3 votes, and whether a part of the share that it computed first stays in memory. The search is for
/// each polynomial, packed and as 32-bit values.
fn share_stays(four: &Four, faults: Faults) -> (bool, bool) {
    let proposal = &four.proposal;
    let scheme = faulty(four, 3, faults, Arc::<Always>::default(), Outbox::new(false).0);
    assert!(passes(&scheme, Subject::Notarize { proposal }, &salted(four)));
    let mut cast = false;
    let memory = memory_after(|| cast = votes(&scheme, Subject::Finalize { proposal }));

    // The share is formed again only now, so that the copy holds it only if the vote left it.
    let Certificate::Salted(_, opened) = salted(four) else { panic!("a notarization") };
    let (table, setting) = (&four.dealt.table, &four.dealt.setting);
    let mut head = [&table.tab[..], &opened].concat();
    head[64] ^= u8::from(faults.missalts);
    let (mut holding, signed) = own(four);
    let opened = Claim::read(setting, &signed, &head).unwrap().accept();
    let share = Zeroizing::new(holding.finalize(table, &signed, &opened).unwrap());
    let stays = share[share.len() - setting.share_len()..].chunks(736).any(|packed| {
        // Eight values of 23 bits from the middle of the polynomial.
        let part = &packed[368..391];
        let bit = |at: usize| u32::from(part[at / 8] >> (at % 8) & 1);
        let value = |k: usize| (0..23).fold(0, |sum, j| sum | bit(23 * k + j) << j);
        let words: Vec<u8> = (0..8).flat_map(|k| (!value(k)).to_le_bytes()).collect();
        holds(&memory, &flip(part)) || holds(&memory, &words)
    });
    (cast, stays)
}

#[test]
fn withheld_shares_are_wiped() {
    alone("memory::withheld_shares_are_wiped", String::new, |_| {
        let (four, none) = (Four::new(), Faults::default());
        assert_eq!(share_stays(&four, Faults { slips: true, ..none }), (false, false));
        assert_eq!(share_stays(&four, Faults { missalts: true, ..none }), (false, false));
        assert_eq!(share_stays(&four, Faults { panics: true, ..none }), (false, false));
        // The control runs last, since a share that leaves is not wiped.
        assert_eq!(share_stays(&four, none), (true, true));
    });
}

/// Locks each block, and may set the mark of a fault just before the row is formed.
struct Marks(bool);

impl Rule for Marks {
    fn locked(&self, _: &[u8]) -> bool {
        Plain::faulted().store(self.0, SeqCst);
        true
    }

    fn stalled(&self, _: u64) {}

    fn now(&self) -> Duration {
        Duration::ZERO
    }

    fn patience(&self) -> Duration {
        Duration::ZERO
    }
}

#[test]
fn withheld_rows_are_wiped() {
    alone("memory::withheld_rows_are_wiped", String::new, |_| {
        let four = Four::new();
        // The second turn shows that the test's own row leaves no copy.
        for (marks, slips) in [(true, false), (true, false), (false, true), (false, false)] {
            SLIPS.store(slips, SeqCst);
            let scheme = faulty(&four, 3, Faults::default(), Arc::new(Marks(marks)), Outbox::new(false).0);
            let mut cast = false;
            let memory =
                memory_after(|| cast = votes(&scheme, Subject::Notarize { proposal: &four.proposal }));
            let (mut holding, signed) = own(&four);
            let vote = Zeroizing::new(holding.notarize(&four.dealt.table, &signed).unwrap());
            assert_eq!((cast, holds(&memory, &flip(&vote[48..100]))), (!marks && !slips, !marks && !slips));
        }
    });
}

#[test]
fn an_ended_holding_is_wiped_while_work_on_votes_waits() {
    alone("memory::an_ended_holding_is_wiped_while_work_on_votes_waits", String::new, |_| {
        let four = Four::new();
        let [ended, live] = [true, false].map(|ends| {
            let (outbox, _inbox) = Outbox::new(false);
            let scheme = faulty(&four, 3, Faults::default(), Arc::<Always>::default(), outbox);
            assert!(votes(&scheme, Subject::Notarize { proposal: &four.proposal }));
            let voter = scheme.locks.as_ref().unwrap().voter.clone();
            drop(scheme);
            if ends {
                voter.end();
            }
            // The first copy holds none of what is sought, so it may stand in the second.
            let mut memory = Memory::room().copy();
            memory.shrink_to_fit();
            memory
        });
        // The transform of the share of the key, which a loaded holding alone keeps.
        let mut key = mldsa::encode::unpack(&four.dealt.holdings[3], 97, 23);
        mldsa::ring::ntt(&mut key);
        let sought: Vec<u8> = key[100..108].iter().flat_map(|value| (!value).to_le_bytes()).collect();
        assert!(!holds(&ended, &sought) && holds(&live, &sought));
    });
}

#[test]
fn a_piece_that_waits_for_credit_is_wiped() {
    alone("memory::a_piece_that_waits_for_credit_is_wiped", String::new, |_| {
        let flipped: Vec<u8> = (0..2000u32).map(|i| (i * i / 7) as u8).collect();
        let head = Head { term: [1; 8], epoch: 2, attempt: 3, kind: PARCEL, about: 0 };
        for leaves in [false, true] {
            let (mut pipe, mut sent) = (Pipe::default(), Vec::new());
            let memory = memory_after(|| {
                pipe.put(0, head, Bytes::from_owner(Zeroizing::new(flip(&flipped))));
                pipe.pump(if leaves { 3 } else { 1 }, 1000, 50, |_, piece| {
                    sent.push(piece);
                    true
                });
                pipe.clear();
            });
            assert_eq!((sent.len() == 1, holds(&memory, &flipped[1000..1032])), (leaves, leaves));
        }
    });
}

/// What ends the part of member 0, some milliseconds after the request has left the coordinator.
#[derive(Clone, Copy, PartialEq)]
enum End {
    Nothing,
    Fault,
    Halt(u64),
}

/// The reply of member 0 to the request of this kind, with its bits flipped, if it leaves, and the memory once the halt
/// is done or the reply is due. All runs are alike up to the request.
fn reply(kind: u8, end: End) -> (Option<Vec<u8>>, Vec<u8>) {
    Plain::faulted().store(false, SeqCst);
    // Showings are asked only for a dealer that cheats.
    MOVES.set(if kind == SHOW { 0b10 } else { 0 });
    let room = Memory::room();
    Runner::timed(Duration::from_secs(60)).start(|context| async move {
        let (asked, left) = (Arc::new(AtomicBool::new(false)), Arc::new(Mutex::new(None)));
        let (told, kept) = (asked.clone(), left.clone());
        let lead: Change = Arc::new(move |to, head, _| {
            let now = head.kind == kind && to == 0;
            Plain::faulted().fetch_or(now && end == End::Fault, SeqCst);
            told.fetch_or(now, SeqCst);
            // Members 1 and 2 do not take this step, since their replies could fill the same freed memory.
            now || head.kind != kind
        });
        let member: Change = Arc::new(move |_, head, bytes| {
            if head.kind == REPLY + kind {
                *kept.lock().unwrap() = Some(flip(&bytes[HEAD..]));
            }
            true
        });
        let net = Net::new(context, 4).await.begin(&[], &[(3, lead), (0, member)]).await;
        for waited in 0.. {
            assert!(waited < 5000, "the request leaves");
            if asked.load(SeqCst) {
                break;
            }
            net.context.sleep(Duration::from_millis(1)).await;
        }
        if let End::Halt(after) = end {
            net.context.sleep(Duration::from_millis(after)).await;
            let (reply, done) = oneshot::channel();
            net.tell(0, Request::Halt(reply));
            done.await.unwrap();
        } else {
            net.context.sleep(Duration::from_millis(100)).await;
        }
        let left = left.lock().unwrap().take();
        (left, if end == End::Nothing { Vec::new() } else { room.copy() })
    })
}

fn withheld(name: &str, kind: u8) {
    // A showing begins with digests, so the search takes bytes from the end.
    let part = || {
        let left = reply(kind, End::Nothing).0.unwrap();
        left[left.len() - 92..][..32].iter().map(|byte| format!("{byte:02x}")).collect()
    };
    alone(name, part, |given| {
        let byte = |at: usize| u8::from_str_radix(&given[2 * at..2 * at + 2], 16).unwrap();
        let sought: Vec<u8> = (0..32).map(byte).collect();
        let (left, memory) = reply(kind, End::Fault);
        assert!(left.is_none() && !holds(&memory, &sought));
        drop(memory);
        // A halt at each time up to the one at which the reply leaves, which is the control.
        let leaves = (0..60).find(|after| {
            let (left, memory) = reply(kind, End::Halt(*after));
            assert_eq!(holds(&memory, &sought), left.is_some(), "{after}");
            left.is_some()
        });
        assert!(leaves.is_some_and(|after| after > 0));
    });
}

#[test]
fn shares_of_spares_that_do_not_leave_are_wiped() {
    withheld("memory::shares_of_spares_that_do_not_leave_are_wiped", SPARES);
}

#[test]
fn shares_of_openings_that_do_not_leave_are_wiped() {
    withheld("memory::shares_of_openings_that_do_not_leave_are_wiped", OPEN);
}

#[test]
fn showings_that_do_not_leave_are_wiped() {
    withheld("memory::showings_that_do_not_leave_are_wiped", SHOW);
}
