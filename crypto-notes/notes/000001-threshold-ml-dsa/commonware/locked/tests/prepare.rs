//! The actor that prepares sessions.

mod net;

use chain_locked::desk::{Desk, Request};
use chain_locked::prepare::wire::*;
use commonware_p2p::{Recipients, Sender, simulated::Link};
use commonware_parallel::Sequential;
use commonware_runtime::deterministic::{Context, Runner};
use commonware_runtime::{Blob, Clock, Quota, Runner as _, Storage};
use commonware_utils::{NZU32, channel::oneshot, probability};
use freshet::members::retirement;
use mldsa::Xof;
use net::{Change, EPOCH, Net};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::SeqCst};
use std::sync::{Arc, Mutex, OnceLock};
use std::time::Duration;

const VIEWS: usize = 40;

fn drop_if(test: impl Fn(usize, Head) -> bool + Send + Sync + 'static) -> Change {
    Arc::new(move |to, head, _| !test(to, head))
}

/// The seconds to the card, the number of holders and the signed views.
fn outcome(n: usize, off: &'static [usize], cheats: Vec<(usize, Change)>) -> Option<(u64, usize, usize)> {
    Runner::default().start(|context| async move {
        let net = Net::new(context, n).await.begin(off, &cheats).await;
        let seconds = net.carded(40).await?;
        let (holders, signed) = net.sign();
        Some((seconds, holders.len(), signed))
    })
}

#[test]
fn calm_sessions_end_in_the_first_try() {
    for n in [4, 7, 10] {
        let (seconds, holders, signed) = outcome(n, &[], vec![]).unwrap();
        assert!(seconds < 3, "{seconds}");
        assert_eq!((holders, signed), (n, VIEWS));
    }
}

#[test]
fn f_silent_members_are_borne_and_silent_coordinators_are_passed() {
    let by_try =
        |off| outcome(7, off, vec![]).map(|(seconds, holders, signed)| (seconds / 10, holders, signed));
    assert_eq!(by_try(&[3, 4]), Some((0, 5, 30)));
    assert_eq!(by_try(&[0, 1]), Some((2, 5, 30)));
    assert_eq!(outcome(7, &[3, 4, 5], vec![]), None);
}

/// The holders and the base of the first session of seven, which member 0 leads.
fn held(cheats: Vec<(usize, Change)>) -> (Vec<usize>, Vec<u32>) {
    Runner::default().start(|context| async move {
        let net = Net::new(context, 7).await.begin(&[], &cheats).await;
        net.carded(9).await.unwrap();
        let base = net.desk(0).lock().kept[&EPOCH][0].0.base.clone();
        (net.sign().0, base)
    })
}

#[test]
fn a_parcel_that_is_held_back_is_fetched_or_its_dealer_is_left_out() {
    let (all, with, without) = ((0..7).collect::<Vec<_>>(), vec![1, 2, 3, 4, 5], vec![1, 2, 4, 5, 6]);
    let from = |first| drop_if(move |to, head| head.kind == PARCEL && to >= first);
    assert_eq!(held(vec![(2, from(5))]), (all.clone(), with));
    assert_eq!(held(vec![(2, from(4))]), (all.clone(), without.clone()));
    let both = drop_if(|to, head| head.kind == PARCEL && to == 5 || head.kind == SUPPLY);
    assert_eq!(held(vec![(2, both)]), (all, without));
}

#[test]
fn a_receiver_reads_only_fronts_on_the_list() {
    let list: Change = Arc::new(|to, head, bytes| {
        if head.kind == LIST && to == 5 {
            bytes[HEAD + 2 * DIGEST] ^= 1;
        }
        true
    });
    assert_eq!(held(vec![(0, list)]).0, [0, 1, 2, 3, 4, 6]);
}

fn piece(net: &Net, attempt: u8, kind: u8, body: &[u8]) -> Vec<u8> {
    let term = &net.parties[0].voters().domain()[..8];
    [term, &EPOCH.to_be_bytes(), &[attempt, kind, 0], &(body.len() as u32).to_be_bytes(), &[0; 4], body]
        .concat()
}

/// Counts the pieces of one kind that a member sends.
fn counter(kind: u8) -> (Arc<AtomicUsize>, Change) {
    let count = Arc::new(AtomicUsize::new(0));
    let seen = count.clone();
    (count, Arc::new(move |_, head, _| seen.fetch_add(usize::from(head.kind == kind), SeqCst) < usize::MAX))
}

/// Member 0 of four runs alone, and gets these messages. It gives the replies to invitations and whether it took a card.
fn alone(views: usize, messages: impl Fn(&Net) -> Vec<(usize, Vec<u8>)>) -> (usize, bool) {
    Runner::default().start(|context| async move {
        let (count, change) = counter(REPLY + INVITE);
        let mut net = Net::new(context, 4).await;
        net.config.views = views;
        let (net, mut ends) = (net.begin(&[1, 2, 3], &[(0, change)]).await, Vec::new());
        for peer in &net.who[1..] {
            let control = net.oracle.control(peer.clone());
            ends.push(control.register(0, Quota::per_second(NZU32!(200))).await.unwrap());
        }
        for (from, message) in messages(&net) {
            ends[from - 1].0.send(Recipients::One(net.who[0].clone()), message, false);
            net.context.sleep(Duration::from_millis(100)).await;
        }
        (count.load(SeqCst), net.desk(0).lock().cards.contains_key(&EPOCH))
    })
}

#[test]
fn invitations_count_from_the_coordinator_and_for_enough_views() {
    let invite = |from: usize| move |net: &Net| vec![(from, piece(net, 0, INVITE, &[]))];
    assert_eq!([alone(16, invite(3)).0, alone(16, invite(2)).0, alone(15, invite(3)).0], [1, 0, 0]);
}

#[test]
fn settings_with_no_spares_or_too_long_a_wait_are_refused() {
    let starts = |spares, wait| {
        let start = move || {
            Runner::default().start(|context| async move {
                let mut net = Net::new(context, 4).await;
                (net.config.spares, net.config.wait) = (spares, net.config.patience * wait / 2);
                net.launch(0, Arc::new(|_, _, _| true)).await;
            })
        };
        std::thread::spawn(start).join().is_ok()
    };
    assert!(starts((1, 1), 1) && !starts((0, 1), 1) && !starts((1, 0), 1) && !starts((1, 1), 2));
}

#[test]
fn a_card_needs_its_vouches_and_terms_and_counts_once_for_a_sender() {
    let card = Runner::default().start(|context| async move {
        let net = Net::new(context, 4).await.begin(&[], &[]).await;
        net.carded(5).await.unwrap();
        net.desk(0).lock().cards[&EPOCH].to_vec()
    });
    let mut forged = card.clone();
    *forged.last_mut().unwrap() ^= 1;
    let takes = |views, cards: &[(usize, &Vec<u8>)]| {
        alone(views, |net| cards.iter().map(|(from, card)| (*from, piece(net, 0, CARD, card))).collect()).1
    };
    assert!(takes(VIEWS, &[(1, &card)]) && takes(VIEWS, &[(1, &forged), (2, &card)]));
    assert!(!takes(VIEWS, &[(1, &forged)]) && !takes(VIEWS, &[(1, &forged), (1, &card)]));
    assert!(!takes(VIEWS + 1, &[(1, &card)]));
    // A message above the greatest length is dropped unread.
    assert!(takes(VIEWS, &[(1, &[&card[..], &[0; 64]].concat()), (1, &card)]));
}

#[test]
fn requests_count_from_the_coordinator_alone() {
    for (from, seconds) in [(1, 0), (3, 1)] {
        Runner::default().start(|context| async move {
            let mut net = Net::new(context, 4).await.begin(&[], &[]).await;
            let request = piece(&net, 0, ECHO, &[0; 9]);
            net.raw[from].as_mut().unwrap().send(Recipients::All, request, false);
            assert_eq!(net.carded(20).await.map(|taken| taken / 10), Some(seconds));
        });
    }
}

#[test]
fn a_dealer_supplies_f_different_parcels_at_most() {
    for (asked, sent) in [(&[4, 5][..], 2), (&[5, 5], 0), (&[3, 4, 5], 0)] {
        let fetch: Change = Arc::new(move |to, head, bytes| {
            if head.kind == CHECK && to == 2 {
                let sizes = [(asked.len() as u32).to_be_bytes(), [0; 4]].concat();
                *bytes = [&bytes[..17], &[FETCH, 0], &sizes, asked].concat();
            }
            true
        });
        let (count, change) = counter(SUPPLY);
        held(vec![(0, fetch), (2, change)]);
        assert_eq!(count.load(SeqCst) > 0, sent > 0);
    }
}

#[test]
fn a_report_of_more_than_f_missing_parcels_is_dropped() {
    for (lacks, fetched) in [(&[3, 4][..], 2), (&[3, 4, 5], 0)] {
        let claim: Change = Arc::new(move |_, head, bytes| {
            if head.kind == REPLY + LIST {
                *bytes = [&bytes[..19], &(lacks.len() as u32).to_be_bytes(), &[0; 4], lacks].concat();
            }
            true
        });
        let (count, change) = counter(FETCH);
        held(vec![(0, change), (2, claim)]);
        assert_eq!(count.load(SeqCst), fetched);
    }
}

#[test]
fn a_vouch_follows_the_disk_and_two_sessions_are_kept() {
    Runner::default().start(|context| async move {
        let (desk, early) = (Arc::new(OnceLock::<Desk>::new()), Arc::new(AtomicUsize::new(0)));
        let (known, count) = (desk.clone(), early.clone());
        let watch: Change = Arc::new(move |_, head, _| {
            let empty = head.kind == REPLY + TABLE && known.get().unwrap().lock().kept.is_empty();
            count.fetch_add(usize::from(empty), SeqCst) < usize::MAX
        });
        let keeps = drop_if(|_, head| head.kind == CARD);
        let cheats = [(0, keeps.clone()), (1, keeps.clone()), (2, keeps), (3, watch)];
        let net = Net::new(context, 7).await.begin(&[], &cheats).await;
        assert!(desk.set(net.desk(3).clone()).is_ok());
        net.context.sleep(Duration::from_secs(15)).await;
        let second = net.desk(3).lock().kept[&EPOCH][1].0.tab;
        net.context.sleep(Duration::from_secs(10)).await;
        assert_eq!((net.files(3).await, early.load(SeqCst)), (2, 0));
        assert_eq!(net.desk(3).lock().kept[&EPOCH][0].0.tab, second);
    });
}

/// The files and the sessions that a member has once it has started on a changed file.
fn restarted(change: impl FnOnce(&mut Vec<u8>) + Send + 'static) -> (usize, usize) {
    Runner::default().start(|context| async move {
        let mut net = Net::new(context, 4).await.begin(&[], &[]).await;
        net.carded(5).await.unwrap();
        net.nodes[1].take().unwrap().handle.abort();
        let file = net.context.scan("locked-1").await.unwrap().remove(0);
        let (blob, len) = net.context.open("locked-1", &file).await.unwrap();
        let read = blob.read_at(0, len as usize, Default::default()).await.unwrap();
        let mut bytes = read.coalesce().as_ref().to_vec();
        change(&mut bytes);
        blob.write_at(0, bytes, Default::default()).await.unwrap();
        blob.sync().await.unwrap();
        drop(blob);
        net.launch(1, Arc::new(|_, _, _| true)).await;
        (net.files(1).await, net.desk(1).lock().kept.len())
    })
}

#[test]
fn a_file_that_does_not_load_is_erased_at_the_start() {
    // Flips a bit at this distance from the end, and forms the digest of the file again if asked.
    let flip = |back: usize, by: u8, sealed: bool| {
        move |bytes: &mut Vec<u8>| {
            let end = bytes.len() - 48;
            bytes[end + 48 - back] ^= by;
            if sealed {
                let (body, digest) = bytes.split_at_mut(end);
                Xof::labelled(b"freshet/file").with(body).finish().squeeze(digest);
            }
        }
    };
    assert_eq!(restarted(flip(100, 0, true)), (1, 1));
    assert_eq!(restarted(flip(100, 1, false)), (0, 0));
    assert_eq!(restarted(flip(100, 1, true)), (0, 0));
}

/// Member 1 starts again with the file of member 2 under the name of this epoch.
async fn strayed(context: Context, epoch: u64) -> Net {
    let mut net = Net::new(context, 4).await.begin(&[], &[]).await;
    net.carded(5).await.unwrap();
    net.nodes[1].take().unwrap().handle.abort();
    let file = net.context.scan("locked-2").await.unwrap().remove(0);
    let (blob, len) = net.context.open("locked-2", &file).await.unwrap();
    let bytes = blob.read_at(0, len as usize, Default::default()).await.unwrap().coalesce();
    let name = [&epoch.to_be_bytes()[..], &file[8..]].concat();
    let blob = net.context.open("locked-1", &name).await.unwrap().0;
    blob.write_at(0, bytes.as_ref().to_vec(), Default::default()).await.unwrap();
    blob.sync().await.unwrap();
    drop(blob);
    net.launch(1, Arc::new(|_, _, _| true)).await;
    net
}

#[test]
fn a_whole_file_of_another_member_is_not_erased_by_the_load() {
    Runner::default().start(|context| async move {
        let net = strayed(context, EPOCH).await;
        assert_eq!((net.files(1).await, net.desk(1).lock().kept[&EPOCH][0].1[0]), (1, 3));
    });
}

#[test]
fn a_file_with_a_later_name_leaves_disk_and_memory() {
    // The name of the stray file, the two bounds, and the epochs that stay.
    let cases: [(u64, u64, u64, &[u64]); 6] = [
        (EPOCH + 1, EPOCH, EPOCH + 1, &[EPOCH, EPOCH + 1]),
        (EPOCH + 2, EPOCH, EPOCH + 1, &[EPOCH]),
        (u64::MAX, EPOCH, EPOCH + 1, &[EPOCH]),
        (u64::MAX, EPOCH, u64::MAX, &[EPOCH, u64::MAX]),
        (u64::MAX, u64::MAX, EPOCH + 1, &[]),
        (EPOCH + 1, EPOCH + 1, EPOCH, &[]),
    ];
    for (named, below, above, left) in cases {
        Runner::default().start(move |context| async move {
            let net = strayed(context, named).await;
            let kept = || net.desk(1).lock().kept.keys().copied().collect::<Vec<_>>();
            assert_eq!((net.files(1).await, kept()), (2, vec![EPOCH, named]));
            net.tell(1, Request::Erase { below, above });
            net.context.sleep(Duration::from_secs(1)).await;
            assert_eq!((net.files(1).await, &kept()[..]), (left.len(), left));
        });
    }
}

#[test]
fn calls_to_retire_repeat_until_the_chain_records_them() {
    Runner::default().start(|context| async move {
        let (count, change) = counter(RETIRE);
        let mut net = Net::new(context, 4).await;
        net.launch(0, change).await;
        net.launch(1, Arc::new(|_, _, _| true)).await;
        for i in 0..2 {
            net.tell(i, Request::Running { party: net.parties[i].clone(), epoch: EPOCH, tab: [5; 64] });
        }
        net.tell(0, Request::Retire { epoch: EPOCH });
        net.context.sleep(Duration::from_secs(1)).await;
        let short = piece(&net, 0, RETIRE, &[0; 9]);
        net.raw[1].as_mut().unwrap().send(Recipients::All, short, false);
        let first = count.load(SeqCst);
        net.context.sleep(Duration::from_secs(1)).await;
        net.tell(0, Request::Retired { epoch: EPOCH });
        net.context.sleep(Duration::from_millis(10)).await;
        let last = count.load(SeqCst);
        net.context.sleep(Duration::from_secs(2)).await;
        assert!(0 < first && first < last && last == count.load(SeqCst));
        assert!(net.oracle.blocked().await.unwrap().is_empty());
    });
}

#[test]
fn a_coordinator_that_stops_halfway_or_keeps_its_card_is_followed_by_the_next() {
    for kind in [ECHO, TABLE, CARD] {
        let stop = drop_if(move |_, head| head.kind == kind && head.attempt == 0);
        Runner::default().start(|context| async move {
            let mut net = Net::new(context, 4).await.begin(&[], &[(3, stop)]).await;
            net.context.sleep(Duration::from_secs(5)).await;
            net.nodes[3].take().unwrap().handle.abort();
            assert_eq!(net.carded(20).await, Some(5 + 1));
            assert_eq!(net.sign().0, [0, 1, 2]);
            assert_eq!(net.files(0).await, if kind == CARD { 2 } else { 1 });
        });
    }
}

#[test]
fn lies_in_each_reply_are_borne() {
    let kinds = [INVITE, JOIN, DEAL, LIST, CHECK, ECHO, SPARES, SHOW, PLAN, OPEN, TABLE];
    for kind in kinds.map(|kind| REPLY + kind) {
        let told = Arc::new(AtomicUsize::new(0));
        // An empty report comes to name a member that does not exist or its own sender. False sums draw a showing.
        let lie = |named: u8| -> Change {
            let told = told.clone();
            Arc::new(move |_, head, bytes| {
                if head.kind == kind && bytes.len() == HEAD {
                    bytes[19..23].copy_from_slice(&1u32.to_be_bytes());
                    bytes.push(named ^ 1);
                }
                let draws = kind == REPLY + SHOW && head.kind == REPLY + SPARES;
                *bytes.last_mut().unwrap() ^= u8::from(head.kind == kind || head.kind == COLUMN || draws);
                told.fetch_add(usize::from(head.kind == kind), SeqCst);
                true
            })
        };
        let (seconds, holders, signed) = outcome(7, &[], vec![(2, lie(7)), (4, lie(4))]).unwrap();
        assert!(seconds < 10 && holders >= 5 && signed >= 30, "{kind}: {seconds}, {holders}, {signed}");
        assert!(told.load(SeqCst) >= 2, "{kind}");
    }
}

#[test]
fn an_early_invitation_waits_for_its_time() {
    Runner::default().start(|context| async move {
        let mut net = Net::new(context, 4).await.begin(&[0], &[]).await;
        let quota = Quota::per_second(NZU32!(200));
        let (mut sender, _receiver) =
            net.oracle.control(net.who[0].clone()).register(0, quota).await.unwrap();
        let term = &net.parties[0].voters().domain()[..8];
        let invite = [term, &EPOCH.to_be_bytes(), &[1, INVITE, 0], &[0; 8]].concat();
        sender.send(Recipients::All, invite, false);
        assert!(net.carded(5).await.is_some());
        sender.send(Recipients::All, vec![0; 9], false);
        net.context.sleep(Duration::from_secs(1)).await;
        assert_eq!(net.oracle.blocked().await.unwrap().len(), 3);
        net.nodes.clear();
    });
}

#[test]
fn sessions_outlast_a_restart_and_go_when_they_are_not_recorded_or_old() {
    Runner::default().start(|context| async move {
        let mut net = Net::new(context, 4).await.begin(&[], &[]).await;
        net.carded(5).await.unwrap();
        let tab = net.desk(1).lock().kept[&EPOCH][0].0.tab;
        assert_eq!(net.context.scan("locked-1").await.unwrap(), [[&EPOCH.to_be_bytes()[..], &tab].concat()]);
        net.nodes[1].take().unwrap().handle.abort();
        net.launch(1, Arc::new(|_, _, _| true)).await;
        assert_eq!(net.sign(), (vec![0, 1, 2, 3], VIEWS));
        net.tell(0, Request::Recorded { epoch: EPOCH, tab });
        let other = std::array::from_fn(|i| tab[i] ^ u8::from(i == 63));
        net.tell(1, Request::Recorded { epoch: EPOCH, tab: other });
        net.tell(2, Request::Erase { below: EPOCH, above: EPOCH + 1 });
        net.tell(3, Request::Erase { below: EPOCH + 1, above: EPOCH + 1 });
        net.context.sleep(Duration::from_secs(1)).await;
        for (i, left) in [1, 0, 1, 0].into_iter().enumerate() {
            assert_eq!((net.files(i).await, net.desk(i).lock().kept.len()), (left, left));
        }
    });
}

#[test]
fn more_than_f_calls_retire_a_session_and_a_false_call_is_blocked() {
    Runner::default().start(|context| async move {
        let spoil: Change = Arc::new(|_, _, bytes| {
            bytes[99] ^= 1;
            true
        });
        let mut net = Net::new(context, 7).await;
        for i in 0..7 {
            net.launch(i, if i == 6 { spoil.clone() } else { Arc::new(|_, _, _| true) }).await;
        }
        let running =
            |i: usize| Request::Running { party: net.parties[i].clone(), epoch: EPOCH, tab: [5; 64] };
        (1..7).for_each(|i| net.tell(i, running(i)));
        [1, 2, 6].into_iter().for_each(|i| net.tell(i, Request::Retire { epoch: EPOCH }));
        net.context.sleep(Duration::from_secs(1)).await;
        assert!((0..6).all(|i| net.desk(i).lock().retirements.is_empty()));
        assert_eq!(net.oracle.blocked().await.unwrap().len(), 5);
        net.tell(0, running(0));
        net.tell(3, Request::Retire { epoch: EPOCH });
        net.context.sleep(Duration::from_secs(1)).await;
        for i in 0..6 {
            let list = net.desk(i).lock().retirements[&EPOCH].clone();
            assert!(net.parties[0].check(&retirement(&[5; 64]), 3, &list, &Sequential));
        }
    });
}

#[test]
fn a_slow_member_finishes_the_recorded_try_and_no_other() {
    for (recorded, below) in [(true, EPOCH), (false, EPOCH), (true, EPOCH + 1)] {
        Runner::default().start(|context| async move {
            let net = Net::new(context, 4).await.begin(&[], &[]).await;
            let slow = Link {
                latency: Duration::from_millis(250),
                jitter: Duration::ZERO,
                success_rate: probability!(1.0),
            };
            while net.desk(3).lock().kept.is_empty() {
                net.context.sleep(Duration::from_millis(1)).await;
            }
            net.oracle.remove_link(net.who[3].clone(), net.who[0].clone()).await.unwrap();
            net.oracle.add_link(net.who[3].clone(), net.who[0].clone(), slow).await.unwrap();
            let tab = if recorded { net.desk(3).lock().kept[&EPOCH][0].0.tab } else { [0; 64] };
            assert!(net.desk(0).lock().kept.is_empty());
            net.tell(0, Request::Recorded { epoch: EPOCH, tab });
            net.tell(0, Request::Erase { below, above: EPOCH });
            net.context.sleep(Duration::from_secs(15)).await;
            assert_eq!(net.files(0).await, usize::from(recorded && below == EPOCH));
        });
    }
}

/// The coordinator `lead` holds back the request of round 8 from member 1, and hands it over after these seconds. It
/// tells whether a card was ready by then, and whether the member replies.
fn left_out(off: &'static [usize], lead: usize, seconds: u64) -> (bool, bool) {
    Runner::default().start(|context| async move {
        let withheld = Arc::new(Mutex::new(Vec::new()));
        let kept = withheld.clone();
        let holds: Change = Arc::new(move |to, head, bytes| {
            let held = head.kind == OPEN && to == 1;
            kept.lock().unwrap().extend(held.then(|| bytes.clone()));
            !held
        });
        let (replies, count) = counter(REPLY + OPEN);
        let mut net = Net::new(context, 4).await.begin(off, &[(lead, holds), (1, count)]).await;
        net.context.sleep(Duration::from_secs(seconds)).await;
        let carded = net.desk(1).lock().cards.contains_key(&EPOCH);
        let pieces = std::mem::take(&mut *withheld.lock().unwrap());
        assert!(!pieces.is_empty() && replies.load(SeqCst) == 0);
        for piece in pieces {
            net.raw[lead].as_mut().unwrap().send(Recipients::One(net.who[1].clone()), piece, false);
        }
        net.context.sleep(Duration::from_millis(500)).await;
        (carded, replies.load(SeqCst) > 0)
    })
}

#[test]
fn a_member_that_is_left_out_ends_its_part_after_a_patience() {
    // After a card no later try begins.
    assert_eq!([left_out(&[], 3, 9), left_out(&[], 3, 11)], [(true, true), (true, false)]);
    // The second try is the last one.
    assert_eq!([left_out(&[3], 0, 19), left_out(&[3], 0, 21)], [(false, true), (false, false)]);
}

/// Whether a card forms among four if the members of `late` enter this many milliseconds after the others. Those of
/// `greeters` answer invitations and send nothing else.
fn late(off: &'static [usize], greeters: &'static [usize], late: &'static [usize], delay: u64) -> bool {
    Runner::default().start(|context| async move {
        let mut net = Net::new(context, 4).await;
        for i in (0..4).filter(|i| !off.contains(i)) {
            net.launch(i, drop_if(move |_, head| greeters.contains(&i) && head.kind != REPLY + INVITE)).await;
        }
        net.up().into_iter().filter(|i| !late.contains(i)).for_each(|i| net.enter(i));
        net.context.sleep(Duration::from_millis(delay)).await;
        late.iter().for_each(|i| net.enter(*i));
        net.carded(40).await.is_some()
    })
}

#[test]
fn patience_and_wait_must_cover_members_that_enter_late() {
    let beside_silent =
        [(&[2], 5_000), (&[2], 8_000), (&[0], 8_000)].map(|(who, delay)| late(&[3], &[], who, delay));
    assert_eq!(beside_silent, [true, false, true]);
    assert_eq!([late(&[], &[], &[1, 2], 8_000), late(&[], &[], &[1, 2], 11_000)], [true, false]);
    assert_eq!([late(&[], &[1], &[2], 300), late(&[], &[1], &[2], 1_000)], [true, false]);
}

/// The later pieces of this kind that member 0 sends, with or without a halt at its first one. Calls to retire that
/// are on their way still leave.
fn sent_later(kind: u8, halts: bool) -> usize {
    Runner::default().start(|context| async move {
        let (count, change) = counter(kind);
        let mut net = Net::new(context, 4).await;
        net.config.rate = 50;
        let net = net.begin(&[], &[(0, change)]).await;
        net.tell(0, Request::Running { party: net.parties[0].clone(), epoch: EPOCH - 1, tab: [5; 64] });
        net.tell(0, Request::Retire { epoch: EPOCH - 1 });
        while count.load(SeqCst) == 0 {
            net.context.sleep(Duration::from_millis(1)).await;
        }
        if halts {
            net.tell(0, Request::Halt(oneshot::channel().0));
        }
        net.context.sleep(Duration::from_millis(if kind == RETIRE { 250 } else { 1 })).await;
        let before = count.load(SeqCst);
        net.context.sleep(Duration::from_secs(3)).await;
        count.load(SeqCst) - before
    })
}

#[test]
fn neither_parcels_nor_new_calls_leave_after_a_halt() {
    for kind in [PARCEL, RETIRE] {
        assert!(sent_later(kind, false) > 0 && sent_later(kind, true) == 0, "{kind}");
    }
}

#[test]
fn a_halt_ends_the_try_and_erases_all_files() {
    for carded in [false, true] {
        Runner::default().start(|context| async move {
            let (replies, count) = counter(REPLY + TABLE);
            let net = Net::new(context, 4).await.begin(&[], &[(0, count)]).await;
            if carded {
                net.carded(5).await.unwrap();
            }
            assert_eq!(net.files(0).await, usize::from(carded));
            let (reply, erased) = oneshot::channel();
            net.tell(0, Request::Halt(reply));
            erased.await.unwrap();
            assert!(net.files(0).await == 0 && net.desk(0).lock().kept.is_empty());
            net.context.sleep(Duration::from_secs(25)).await;
            assert_eq!((net.files(0).await, replies.load(SeqCst)), (0, usize::from(carded)));
        });
    }
}

/// Members 2 and 3 cheat, and 5 and 6 are far from the first coordinator. The cheaters hold back parcels from the far
/// ones, claim to lack the parcels of `claims`, send empty replies ahead, and fall silent after the repair.
fn squeezed(views: usize, claims: &'static [u8]) -> (Vec<usize>, usize) {
    Runner::default().start(|context| async move {
        let mut net = Net::new(context, 7).await;
        (net.config.views, net.config.spares, net.config.rate) = (views, (8, 3), 1_000);
        net.config.patience = Duration::from_secs(30);
        for (a, b) in [(0, 5), (5, 0), (0, 6), (6, 0)].map(|(a, b)| (net.who[a].clone(), net.who[b].clone()))
        {
            let (latency, jitter) = (Duration::from_millis(40), Duration::from_millis(1));
            net.oracle.remove_link(a.clone(), b.clone()).await.unwrap();
            net.oracle
                .add_link(a, b, Link { latency, jitter, success_rate: probability!(1.0) })
                .await
                .unwrap();
        }
        for peer in net.who.clone() {
            net.oracle.limit_bandwidth(peer, Some(5_000_000), Some(5_000_000)).await.unwrap();
        }
        let cheat: Change = Arc::new(move |to, head, bytes| {
            if head.kind == REPLY + LIST {
                *bytes = [&bytes[..19], &(claims.len() as u32).to_be_bytes(), &[0; 4], claims].concat();
            }
            !(head.kind == PARCEL && to >= 5
                || (REPLY + CHECK..SUPPLY).contains(&head.kind)
                || head.kind > PARCEL)
        });
        let mut net = net.begin(&[], &[(2, cheat.clone()), (3, cheat)]).await;
        let term = net.parties[0].voters().domain()[..8].to_vec();
        for _ in 0..200 {
            for (kind, cheater) in
                [CHECK, ECHO, SPARES, PLAN, OPEN, TABLE].into_iter().flat_map(|k| [(k, 2), (k, 3)])
            {
                let empty = [&term[..], &EPOCH.to_be_bytes(), &[0, REPLY + kind, 0], &[0; 8]].concat();
                net.raw[cheater].as_mut().unwrap().send(Recipients::One(net.who[0].clone()), empty, false);
            }
            net.context.sleep(Duration::from_millis(100)).await;
        }
        let done = |i: &usize| net.desk(*i).lock().cards.contains_key(&EPOCH);
        let (holders, signed) = net.sign();
        (holders.into_iter().filter(done).filter(|i| ![2, 3].contains(i)).collect(), signed)
    })
}

#[test]
fn cheaters_squeeze_no_honest_member_out_of_an_honest_try() {
    for (views, claims) in [(VIEWS, &[][..]), (512, &[1, 4]), (512, &[0, 1, 4, 5, 6])] {
        assert_eq!(squeezed(views, claims), (vec![0, 1, 4, 5, 6], views), "{views} {claims:?}");
    }
}

/// The seconds until five honest members of seven hold a card. The cheaters send five times as fast and fall silent after
/// the check. The reply of `late` to the check takes the time of two parcels, as it does with two complaints, and the
/// member echoes only if this reply came in time.
fn hurried(cheaters: [usize; 2], late: Option<usize>) -> Option<u64> {
    Runner::default().start(|context| async move {
        let mut net = Net::new(context, 7).await;
        (net.config.views, net.config.spares) = (512, (8, 3));
        net.config.patience = Duration::from_secs(30);
        let (parcel, held) = (Arc::new(AtomicUsize::new(0)), Arc::new(Mutex::new(None)));
        let sending = Arc::new(AtomicBool::new(false));
        let (size, hold, busy) = (parcel.clone(), held.clone(), sending.clone());
        let slow: Change = Arc::new(move |to, head, bytes| {
            size.fetch_max(usize::from(head.kind == PARCEL) * Head::read(bytes).unwrap().1, SeqCst);
            if head.kind == REPLY + CHECK {
                busy.store(true, SeqCst);
                *hold.lock().unwrap() = Some((to, bytes.clone()));
            }
            !([REPLY + CHECK, REPLY + ECHO].contains(&head.kind) && busy.load(SeqCst))
        });
        let silent = drop_if(|_, head| {
            (REPLY + ECHO..SUPPLY).contains(&head.kind) || head.kind > PARCEL || head.kind == INVITE
        });
        for i in 0..7 {
            let cheats = cheaters.contains(&i);
            net.config.rate = if cheats { 5_000 } else { 1_000 };
            let change = match (cheats, late == Some(i)) {
                (true, _) => silent.clone(),
                (_, true) => slow.clone(),
                _ => Arc::new(|_, _, _: &mut Vec<u8>| true),
            };
            net.launch(i, change).await;
        }
        for i in net.up() {
            net.enter(i);
            net.context.sleep(Duration::from_millis(15)).await;
        }
        let start = net.context.current();
        while (0..7).any(|i| !cheaters.contains(&i) && !net.desk(i).lock().cards.contains_key(&EPOCH)) {
            let reply = held.lock().unwrap().take();
            if let Some((to, reply)) = reply {
                net.context.sleep(Duration::from_millis(2 * parcel.load(SeqCst) as u64 / 1_000)).await;
                let to = Recipients::One(net.who[to].clone());
                net.raw[late.unwrap()].as_mut().unwrap().send(to, reply, false);
                sending.store(false, SeqCst);
            }
            net.context.sleep(Duration::from_millis(10)).await;
            if net.context.current() > start + Duration::from_secs(100) {
                return None;
            }
        }
        Some(net.context.current().duration_since(start).unwrap().as_secs())
    })
}

#[test]
fn fast_cheaters_just_before_the_coordinator_end_no_try() {
    assert!(hurried([5, 6], None).is_some_and(|seconds| seconds < 30));
    assert!(hurried([0, 1], None).is_some());
}

#[test]
fn a_reply_with_f_complaints_is_waited_for() {
    assert!(hurried([2, 3], Some(6)).is_some_and(|seconds| seconds < 30));
}

#[test]
fn a_member_with_a_card_joins_no_later_try() {
    Runner::default().start(|context| async move {
        let deaf = drop_if(|to, head| head.kind == CARD && (to == 1 || to == 2));
        let net = Net::new(context, 7).await.begin(&[], &[(0, deaf.clone()), (1, deaf)]).await;
        net.context.sleep(Duration::from_secs(25)).await;
        assert_eq!((net.sign().0.len(), net.files(3).await), (7, 1));
    });
}

#[test]
fn entry_into_an_epoch_erases_what_does_not_run() {
    Runner::default().start(|context| async move {
        let net = Net::new(context, 4).await.begin(&[], &[]).await;
        net.carded(5).await.unwrap();
        let (tab, party) = (net.desk(0).lock().kept[&EPOCH][0].0.tab, |i: usize| net.parties[i].clone());
        net.tell(0, Request::Running { party: party(0), epoch: EPOCH, tab });
        net.tell(1, Request::Running { party: party(1), epoch: EPOCH, tab: [0; 64] });
        [0, 2].into_iter().for_each(|i| net.tell(i, Request::Begin { party: party(i), epoch: EPOCH + 1 }));
        net.context.sleep(Duration::from_secs(1)).await;
        assert_eq!([net.files(0).await, net.files(1).await, net.files(2).await], [1, 0, 0]);
    });
}

#[test]
fn a_named_dealer_is_not_counted_in_later_epochs_of_the_term() {
    Runner::default().start(|context| async move {
        let lie: Change = Arc::new(|_, head, bytes| {
            if head.kind == REPLY + SPARES && head.epoch == EPOCH {
                bytes[27] ^= 1;
            }
            true
        });
        let net = Net::new(context, 7).await.begin(&[], &[(1, lie)]).await;
        net.carded(5).await.unwrap();
        assert_eq!(net.desk(3).lock().kept[&EPOCH][0].0.base, [1, 2, 3, 4, 5]);
        for i in 0..7 {
            net.tell(i, Request::Erase { below: EPOCH + 7, above: EPOCH + 7 });
            net.tell(i, Request::Begin { party: net.parties[i].clone(), epoch: EPOCH + 7 });
        }
        net.context.sleep(Duration::from_secs(5)).await;
        assert_eq!(net.desk(3).lock().kept[&(EPOCH + 7)][0].0.base, [1, 3, 4, 5, 6]);
    });
}

/// The base of the session that member 0 leads seven epochs after its first try, in which all rows of round 8 moved
/// by one polynomial that is zero at member 0. The first opening is then false, and the liar's row fits nothing.
fn after_a_false_lot(liar: usize) -> Vec<u32> {
    Runner::default().start(|context| async move {
        let moved = |i: usize| -> Change {
            Arc::new(move |_, head, bytes| {
                if head.kind == REPLY + OPEN && head.epoch == EPOCH && head.attempt == 0 {
                    let word = u32::from_le_bytes(bytes[HEAD..HEAD + 4].try_into().unwrap());
                    let value = ((word & 0x7f_ffff) + i as u32 + u32::from(i == liar)) % mldsa::ring::Q;
                    bytes[HEAD..HEAD + 4].copy_from_slice(&(word & !0x7f_ffff | value).to_le_bytes());
                }
                true
            })
        };
        let cheats: Vec<_> = (1..7).map(|i| (i, moved(i))).collect();
        let net = Net::new(context, 7).await.begin(&[], &cheats).await;
        assert_eq!(net.carded(20).await.map(|seconds| seconds / 10), Some(1));
        for i in 0..7 {
            net.tell(i, Request::Erase { below: EPOCH + 7, above: EPOCH + 7 });
            net.tell(i, Request::Begin { party: net.parties[i].clone(), epoch: EPOCH + 7 });
        }
        net.context.sleep(Duration::from_secs(5)).await;
        net.desk(3).lock().kept[&(EPOCH + 7)][0].0.base.clone()
    })
}

#[test]
fn a_try_that_ends_on_a_false_lot_bars_all_that_it_named() {
    let alone = after_a_false_lot(0);
    let dealer = (1..=5).find(|i| !alone.contains(i)).unwrap();
    assert_eq!(alone, (1..=6).filter(|i| *i != dealer).collect::<Vec<_>>());
    for liar in (2..=4).filter(|i| *i != dealer) {
        let left: Vec<_> = (1..=7).filter(|i| ![dealer, liar].contains(i)).collect();
        assert_eq!(after_a_false_lot(liar as usize - 1), left);
    }
}

#[test]
fn a_reply_ahead_of_its_request_is_dropped() {
    Runner::default().start(|context| async move {
        let mut net = Net::new(context, 4).await.begin(&[0], &[]).await;
        let term = net.parties[0].voters().domain()[..8].to_vec();
        let empty = [&term[..], &EPOCH.to_be_bytes(), &[0, REPLY + TABLE, 0], &[0; 8]].concat();
        net.raw[1].as_mut().unwrap().send(Recipients::One(net.who[3].clone()), empty, false);
        assert!(net.carded(5).await.is_some());
    });
}
