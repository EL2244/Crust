//! A fault in signing ends a preparation. The mark is common to the process, so these tests have a program of their
//! own and run in turn.

mod net;

use chain_locked::prepare::wire::{DEAL, Head, PARCEL};
use chain_scheme::{Backend, Plain};
use commonware_runtime::{Clock as _, Runner as _, deterministic::Runner};
use net::{Change, Net};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Mutex, MutexGuard};
use std::time::Duration;

/// The turn of one test, which begins with no mark.
fn turn() -> MutexGuard<'static, ()> {
    static TURN: Mutex<()> = Mutex::new(());
    let turn = TURN.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
    Plain::faulted().store(false, SeqCst);
    turn
}

#[test]
fn nothing_leaves_after_a_fault() {
    let _turn = turn();
    Runner::default().start(|context| async move {
        let late = Arc::new(AtomicUsize::new(0));
        let watch = |late: Arc<AtomicUsize>| -> Change {
            Arc::new(move |_, head: Head, _| {
                late.fetch_add(usize::from(Plain::faulted().load(SeqCst)), SeqCst);
                Plain::faulted().fetch_or(head.kind == PARCEL, SeqCst);
                true
            })
        };
        let all: Vec<_> = (0..4).map(|i| (i, watch(late.clone()))).collect();
        let net = Net::new(context, 4).await.begin(&[], &all).await;
        assert!(net.carded(9).await.is_none());
        assert!(Plain::faulted().load(SeqCst) && late.load(SeqCst) == 0);
    });
}

/// The pieces of parcels that member 0 sends from 40 ms after its request of round 3 has left. If `faults`, the mark
/// stands in these 40 ms, and the test then lifts it to see whether the member has sealed a dealing.
fn parcels(faults: bool) -> usize {
    let _turn = turn();
    Runner::default().start(|context| async move {
        let (asked, late) = (Arc::new(AtomicBool::new(false)), Arc::new(AtomicUsize::new(0)));
        let (told, seen) = (asked.clone(), late.clone());
        let lead: Change = Arc::new(move |to, head: Head, bytes| {
            let (_, total, at, data) = Head::read(bytes).unwrap();
            let last = head.kind == DEAL && to == 0 && at + data.len() == total;
            Plain::faulted().fetch_or(last && faults, SeqCst);
            told.fetch_or(last, SeqCst);
            true
        });
        let member: Change = Arc::new(move |_, head: Head, _| {
            seen.fetch_add(usize::from(head.kind == PARCEL), SeqCst);
            true
        });
        let mut net = Net::new(context, 4).await;
        // At this pace the parcels take far longer than 40 ms to leave.
        net.config.rate = 200;
        let net = net.begin(&[], &[(3, lead), (0, member)]).await;
        while !asked.load(SeqCst) {
            net.context.sleep(Duration::from_millis(1)).await;
        }
        net.context.sleep(Duration::from_millis(40)).await;
        late.store(0, SeqCst);
        Plain::faulted().store(false, SeqCst);
        net.context.sleep(Duration::from_secs(5)).await;
        late.load(SeqCst)
    })
}

#[test]
fn no_dealing_is_sealed_after_a_fault() {
    assert!(parcels(false) > 0);
    assert_eq!(parcels(true), 0);
}

#[test]
fn a_false_join_sets_no_mark() {
    let _turn = turn();
    Runner::default().start(|context| async move {
        let lead: Change = Arc::new(|to, head: Head, bytes| {
            let (_, total, at, data) = Head::read(bytes).unwrap();
            let last = head.kind == DEAL && to == 0 && at + data.len() == total;
            *bytes.last_mut().unwrap() ^= u8::from(last);
            true
        });
        let net = Net::new(context, 4).await.begin(&[], &[(3, lead)]).await;
        assert!(net.carded(9).await.is_some() && !Plain::faulted().load(SeqCst));
        assert_eq!(net.sign().0, [1, 2, 3]);
    });
}
