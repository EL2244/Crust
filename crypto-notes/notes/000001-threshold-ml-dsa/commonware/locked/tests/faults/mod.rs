//! Faults of the machine, which only the crate's own tests can plant, and searches of memory for what is withheld.
//! The mark of a fault and the memory are common to a process, so each test runs in a process of its own.

#[path = "../four/mod.rs"]
mod four;
#[cfg(target_os = "linux")]
mod memory;
#[path = "../net/mod.rs"]
pub(crate) mod net;

use crate::desk::Request;
use crate::prepare::wire::PARCEL;
use crate::{Certificate, Deliver, Locks, Outbox, Session, mocks::Always};
use chain_scheme::{Backend, Plain};
use commonware_codec::Decode;
use commonware_consensus::simplex::types::Subject;
use commonware_cryptography::certificate::Scheme as _;
use commonware_p2p::Receiver;
use commonware_parallel::Sequential;
use commonware_runtime::{Clock as _, Runner as _, deterministic::Runner};
use commonware_utils::test_rng;
use four::{Four, Queue, Scheme, passes};
use freshet::prepare::Group;
use freshet::prepare::party::{Deal, Drawn};
use freshet::{Claim, Opened};
use futures::FutureExt;
use net::{Change, EPOCH, Net};
use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::time::Duration;
use zeroize::Zeroizing;

/// The faults of one session.
#[derive(Clone, Copy, Default)]
pub(crate) struct Faults {
    /// The second computation of a share differs.
    pub slips: bool,
    /// The node panics between the two computations.
    pub panics: bool,
    /// The first hash of a salt goes wrong.
    pub missalts: bool,
    /// The head that votes give is spoiled.
    pub garbles: u8,
}

impl Faults {
    pub fn slip(&self, mut again: Option<Zeroizing<Vec<u8>>>) -> Option<Zeroizing<Vec<u8>>> {
        again.iter_mut().for_each(|again| again[0] ^= u8::from(self.slips));
        again
    }

    pub fn missalt(
        &self,
        session: &Session,
        message: &[u8],
        known: Option<(Vec<u8>, Opened)>,
    ) -> Option<(Vec<u8>, Opened)> {
        let (head, opened) = known?;
        if !self.missalts {
            return Some((head, opened));
        }
        let spoiled = [&head[..64], &[head[64] ^ 1], &head[65..]].concat();
        let claim = Claim::read(&session.setting, message, &spoiled).expect("the value stays in range");
        Some((head, claim.accept()))
    }

    pub fn garble(&self, mut head: Vec<u8>) -> Vec<u8> {
        head[89] ^= self.garbles;
        head
    }
}

static SLIPS: AtomicBool = AtomicBool::new(false);

/// Changes the check in the first computation of a row.
pub(crate) fn slip(row: Option<Zeroizing<Vec<u8>>>) -> Option<Zeroizing<Vec<u8>>> {
    Faults { slips: SLIPS.load(SeqCst), ..Faults::default() }.slip(row)
}

static SPOILS: AtomicBool = AtomicBool::new(false);

/// Changes the signature in the seal of a dealing.
pub(crate) fn spoil<T>(group: &Group, mut made: (T, Deal)) -> (T, Deal) {
    made.1.front[group.header_len() + 3000] ^= u8::from(SPOILS.load(SeqCst));
    made
}

thread_local!(static MOVES: Cell<usize> = const { Cell::new(0) });

/// The members whose bits are set cheat, once: each moves a slot of each lot, so that its points and all sums stay true.
pub(crate) fn move_slots(group: &Group, me: usize, mut drawn: Drawn) -> Drawn {
    if MOVES.replace(MOVES.get() & !(1 << me)) >> me & 1 == 1 {
        let row = &mut drawn.dealing.high[0];
        let lots = (row.len() - 10) / group.width();
        (0..lots).for_each(|a| row[group.width() * a] = mldsa::ring::add(row[group.width() * a], 1));
    }
    drawn
}

/// Runs the test with this name in a new process, on a text that this process makes.
fn alone(name: &str, given: impl FnOnce() -> String, test: impl FnOnce(String)) {
    const GIVEN: &str = "CHAIN_LOCKED_GIVEN";
    if let Ok(given) = std::env::var(GIVEN) {
        return test(given);
    }
    let mut again = std::process::Command::new(std::env::current_exe().unwrap());
    let done = again.args(["--exact", &format!("faults::{name}")]).env(GIVEN, given()).output().unwrap();
    let said = String::from_utf8_lossy(&done.stdout);
    assert!(done.status.success() && said.contains(" 1 passed"), "{said}");
}

/// Validator i with these faults and no mark.
fn faulty(four: &Four, i: usize, faults: Faults, rule: Arc<dyn crate::Rule>, outbox: Outbox) -> Scheme {
    Plain::faulted().store(false, SeqCst);
    let session = Arc::new(Session { faults, ..four.dealt.session(Some(i)) });
    let locks = Locks::new(session, four.parties[i].voters().domain(), 7, rule, Some(outbox), [3; 32].into());
    Scheme::new(four.parties[i].clone(), locks)
}

fn salted(four: &Four) -> Certificate {
    Certificate::decode_cfg(four.certificates[0].clone(), &4).unwrap()
}

/// Whether the node casts this vote. A panic counts as no vote.
fn votes(scheme: &Scheme, subject: Subject<'_, chain_scheme::Digest48>) -> bool {
    catch_unwind(AssertUnwindSafe(|| scheme.sign(subject).is_some())).unwrap_or(false)
}

#[test]
fn a_fault_in_a_share_ends_all_signing() {
    alone("a_fault_in_a_share_ends_all_signing", String::new, |_| {
        let (four, none) = (Four::new(), Faults::default());
        let proposal = &four.proposal;
        for (faults, fault) in [
            (none, false),
            (Faults { slips: true, ..none }, true),
            (Faults { missalts: true, ..none }, true),
            (Faults { panics: true, ..none }, true),
        ] {
            let scheme = faulty(&four, 3, faults, Arc::<Always>::default(), Outbox::new(false).0);
            assert!(passes(&scheme, Subject::Notarize { proposal }, &salted(&four)));
            let cast = votes(&scheme, Subject::Finalize { proposal });
            assert_eq!((cast, Plain::faulted().load(SeqCst)), (!fault, fault));
        }
    });
}

#[test]
fn a_fault_in_a_row_ends_all_signing() {
    alone("a_fault_in_a_row_ends_all_signing", String::new, |_| {
        let four = Four::new();
        for slips in [false, true] {
            SLIPS.store(slips, SeqCst);
            let scheme = faulty(&four, 3, Faults::default(), Arc::<Always>::default(), Outbox::new(false).0);
            let cast = votes(&scheme, Subject::Notarize { proposal: &four.proposal });
            assert_eq!((cast, Plain::faulted().load(SeqCst)), (!slips, slips));
        }
    });
}

#[test]
fn a_spoiled_head_forms_no_notarization() {
    alone("a_spoiled_head_forms_no_notarization", String::new, |_| {
        let four = Four::new();
        let subject = Subject::Notarize { proposal: &four.proposal };
        // The second change leaves a value in range, and the third does not.
        for garbles in [0, 1, 0x80] {
            let (outbox, inbox) = Outbox::new(false);
            let mut formed = Deliver::new(Queue(four.who[0].clone(), Vec::new()), four.who[0].clone(), inbox);
            let faults = Faults { garbles, ..Faults::default() };
            let scheme = faulty(&four, 0, faults, Arc::<Always>::default(), outbox);
            let cast = (1..4).map(|i| four.scheme(i, Outbox::new(false).0).sign(subject).unwrap());
            let cast: Vec<_> = cast.collect();
            assert!(
                scheme.verify_attestations(&mut test_rng(), subject, cast, &Sequential).invalid.is_empty()
            );
            let none = formed.recv().now_or_never().is_none();
            assert_eq!((none, Plain::faulted().load(SeqCst)), (garbles > 0, garbles > 0));
        }
    });
}

#[test]
fn a_spoiled_seal_does_not_leave_and_sets_the_mark() {
    alone("a_spoiled_seal_does_not_leave_and_sets_the_mark", String::new, |_| {
        for spoils in [false, true] {
            SPOILS.store(spoils, SeqCst);
            let parcels = Runner::default().start(|context| async move {
                let count = Arc::new(AtomicUsize::new(0));
                let seen = count.clone();
                let watch: Change = Arc::new(move |_, head, _| {
                    seen.fetch_add(usize::from(head.kind == PARCEL), SeqCst) < usize::MAX
                });
                let all: Vec<_> = (0..4).map(|i| (i, watch.clone())).collect();
                Net::new(context, 4).await.begin(&[], &all).await.carded(5).await;
                count.load(SeqCst)
            });
            assert_eq!((parcels == 0, Plain::faulted().load(SeqCst)), (spoils, spoils));
        }
    });
}

#[test]
fn dealers_that_move_slots_are_not_counted_in_later_epochs() {
    alone("dealers_that_move_slots_are_not_counted_in_later_epochs", String::new, |_| {
        // At the low rate the showings take longer than two waits.
        for (cheaters, rate, base) in
            [(0, 5_000, [1, 2, 3, 4, 5]), (0b10, 5_000, [1, 3, 4, 5, 6]), (0b110, 16, [1, 4, 5, 6, 7])]
        {
            MOVES.set(cheaters);
            Runner::default().start(|context| async move {
                let mut net = Net::new(context, 7).await;
                (net.config.rate, net.config.spares) = (rate, (8, 3));
                net.config.patience = Duration::from_secs(400);
                let net = net.begin(&[], &[]).await;
                assert!(net.carded(200).await.is_some());
                for i in 0..7 {
                    net.tell(i, Request::Erase { below: EPOCH + 7, above: EPOCH + 7 });
                    net.tell(i, Request::Begin { party: net.parties[i].clone(), epoch: EPOCH + 7 });
                }
                net.context.sleep(Duration::from_secs(200)).await;
                assert_eq!(net.desk(3).lock().kept[&(EPOCH + 7)][0].0.base, base);
            });
        }
    });
}
