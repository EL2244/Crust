//! Sessions on a running chain.

use bytes::Bytes;

use crate::testnet::*;
use chain_prepared::{
    board::{Entry, Parties, Record, Session, max_part},
    mocks::{Act, Cheat},
    service::{record, setup},
    streams::{BUNDLE, HEAD, Name, PART},
};
use commonware_consensus::types::{Epoch, Round, View};
use commonware_runtime::{Clock, Runner, Storage, deterministic};
use std::{
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering::SeqCst},
    },
    time::Duration,
};
use varve::{
    Plan, Step, log,
    wire::{CAPSULE, Digest},
};
use varve_keys::Step as KeyStep;

fn run<F: Future<Output = ()>>(shape: Shape, all: usize, first: usize, test: impl FnOnce(Testnet<4>) -> F) {
    deterministic::Runner::default().start(|context| async move {
        test(Testnet::new(context, shape, all, first).await).await;
    });
}

/// Changes one packed value.
fn bump(bytes: &mut [u8]) {
    bytes[0] = if bytes[0] == 0 { 1 } else { bytes[0] - 1 };
}

#[test]
fn each_epoch_after_the_first_has_seeds() {
    run(Shape::small(), 4, 4, |mut net| async move {
        net.start(0..4).await;
        net.reach(&[0, 1, 2, 3], 2 * L + 10).await;
        assert_eq!(net.seeds(0, 0).await, 0);
        assert_eq!(net.seeds(0, 1).await, L as usize - 1);
        assert_eq!(net.dealers(3, 2), Some(vec![1, 2, 3, 4]));
        net.assert_none_blocked().await;
    });
}

/// Two members sleep through the session. In the next epoch the chain needs their votes.
#[test]
fn members_left_out_of_the_dealing_vote_with_their_helpers_keys() {
    run(Shape::small(), 7, 7, |mut net| async move {
        net.start(0..5).await;
        net.reach(&[0], L - 10).await;
        net.start(5..7).await;
        net.reach(&[5, 6], L + 5).await;
        assert_eq!(net.dealers(6, 1), Some(vec![1, 2, 3, 4, 5]));
        net.stop(0).await;
        net.stop(1).await;
        net.reach(&[2, 3, 4, 5, 6], L + 40).await;
        assert!(net.seeds(6, 1).await >= 40);
        net.assert_none_blocked().await;
    });
}

struct Lies;
impl Cheat for Lies {
    fn post(&self, step: u8, body: &mut Vec<u8>, parts: &mut [Vec<u8>]) -> Act {
        match step {
            s if s == Step::Deal as u8 => {
                parts.iter_mut().filter(|p| p.len() > CAPSULE).for_each(|p| bump(&mut p[CAPSULE..]))
            }
            s if s == Step::Spread as u8 => parts.iter_mut().filter(|p| !p.is_empty()).for_each(|p| bump(p)),
            s if (s == Step::Coin as u8 || s == Step::Gather as u8) && !body.is_empty() => bump(body),
            _ => return Act::Keeps,
        }
        Act::Changes
    }
}

/// Hides the parts of its dealing and its bundle from some readers.
struct Hides(Parties, Parties);
impl Cheat for Hides {
    fn hides(&self, kind: u8, step: u8) -> Parties {
        match kind {
            PART if step == Step::Deal as u8 => self.0,
            BUNDLE => self.1,
            _ => 0,
        }
    }
}

/// A receipt that names no part.
fn lacks(entry: &mut Entry) -> Act {
    let Entry::Heads { parts, .. } = entry else { return Act::Keeps };
    *parts = 0;
    Act::Changes
}

/// Claims each part as lacking, after a join that may be malformed.
struct Claims(bool);
impl Cheat for Claims {
    fn post(&self, step: u8, body: &mut Vec<u8>, _: &mut [Vec<u8>]) -> Act {
        if !self.0 || step != Step::Join as u8 {
            return Act::Keeps;
        }
        body.pop();
        Act::Changes
    }

    fn claims(&self, _: &Session, entry: &mut Entry) -> Act {
        lacks(entry)
    }
}

/// Names the head of its join as the part of two readers. It stops after its echo.
struct Names;
impl Cheat for Names {
    fn post(&self, step: u8, _: &mut Vec<u8>, _: &mut [Vec<u8>]) -> Act {
        if step > Step::Echo as u8 { Act::Drops } else { Act::Keeps }
    }

    fn names(&self, step: u8, named: &mut [Digest], last: &Digest) {
        if step == Step::Deal as u8 {
            named[..2].fill(*last);
        }
    }
}

struct StopsAfter(u8);
impl Cheat for StopsAfter {
    fn post(&self, step: u8, _: &mut Vec<u8>, _: &mut [Vec<u8>]) -> Act {
        if step > self.0 { Act::Drops } else { Act::Keeps }
    }
}

/// The dealers of the first table, where the last `cheaters` of seven members cheat.
fn dealers_beside(cheaters: usize, cheat: Arc<dyn Cheat>, expected: Option<Vec<u16>>) {
    run(Shape::long(), 7, 7, |mut net| async move {
        net.start(0..7 - cheaters).await;
        for i in 7 - cheaters..7 {
            net.start_with(i, false, Some(cheat.clone())).await;
        }
        net.reach(&[0, 1, 2, 3, 4, 5, 6], net.shape.length + 20).await;
        assert_eq!(net.dealers(0, 1), expected);
        let honest = (1 << (7 - cheaters)) - 1;
        assert!(crate::worst::counted(&net).await.iter().all(|set| set & honest == honest));
        assert_eq!(net.seeds(0, 1).await >= 20, expected.is_some());
        net.assert_none_blocked().await;
    });
}

#[test]
fn dealers_of_false_points_do_not_count() {
    dealers_beside(2, Arc::new(Lies), Some(vec![1, 2, 3, 4, 5]));
}

struct Breaks(u8);
impl Cheat for Breaks {
    fn post(&self, step: u8, _: &mut Vec<u8>, _: &mut [Vec<u8>]) -> Act {
        if step >= self.0 { Act::Breaks } else { Act::Keeps }
    }
}

#[test]
fn posts_with_false_signatures_count_as_silence() {
    dealers_beside(2, Arc::new(Breaks(Step::Deal as u8)), Some(vec![1, 2, 3, 4, 5]));
    dealers_beside(2, Arc::new(Breaks(Step::Show as u8)), Some(vec![1, 2, 3, 4, 5, 6, 7]));
}

#[test]
fn a_dealer_that_hides_parts_counts_only_if_it_shows_them() {
    dealers_beside(2, Arc::new(Hides(0b11, 0)), Some(vec![1, 2, 3, 4, 5, 6, 7]));
    dealers_beside(2, Arc::new(Hides(0b11, 0b111)), Some(vec![1, 2, 3, 4, 5]));
}

/// The dealer owes member 1 a short part, and may give its bundle one byte more than it has.
#[test]
fn a_bundle_counts_only_at_the_size_of_its_show() {
    struct Sizes(u32);
    impl Cheat for Sizes {
        fn post(&self, step: u8, _: &mut Vec<u8>, parts: &mut [Vec<u8>]) -> Act {
            if step != Step::Deal as u8 {
                return Act::Keeps;
            }
            parts[0].pop();
            Act::Changes
        }

        fn hides(&self, kind: u8, step: u8) -> Parties {
            Hides(1, 0).hides(kind, step)
        }

        fn claims(&self, _: &Session, entry: &mut Entry) -> Act {
            let Entry::Show { size, .. } = entry else { return Act::Keeps };
            *size += self.0;
            Act::Changes
        }
    }
    for more in [0, 1] {
        run(Shape::long(), 4, 4, |mut net| async move {
            net.start(0..3).await;
            net.start_with(3, false, Some(Arc::new(Sizes(more)))).await;
            net.reach(&[0], net.shape.length + 2).await;
            assert_eq!(crate::worst::counted(&net).await[1], if more == 0 { 0b1111 } else { 0b111 });
        });
    }
}

/// The readers get their parts in fragments. Five members hold each bundle, and all of them serve.
#[test]
fn an_owed_part_comes_from_the_holders_of_the_bundle() {
    dealers_beside(2, Arc::new(Hides(0b11, 0b11)), Some(vec![1, 2, 3, 4, 5, 6, 7]));
}

/// The dealers stop after the echo, so the table needs the points of both readers.
#[test]
fn a_reader_waits_for_its_owed_parts() {
    struct HidesAndStops;
    impl Cheat for HidesAndStops {
        fn post(&self, step: u8, body: &mut Vec<u8>, parts: &mut [Vec<u8>]) -> Act {
            StopsAfter(Step::Echo as u8).post(step, body, parts)
        }

        fn hides(&self, kind: u8, step: u8) -> Parties {
            Hides(0b11, 0b11).hides(kind, step)
        }
    }
    dealers_beside(2, Arc::new(HidesAndStops), Some(vec![1, 2, 3, 4, 5, 6, 7]));
}

#[test]
fn a_dealer_that_owes_more_than_f_parts_does_not_count() {
    dealers_beside(2, Arc::new(Hides(0b111, 0)), Some(vec![1, 2, 3, 4, 5]));
}

/// An honest dealer can show each part that is asked for, also the empty part of a party that the
/// dealing leaves out.
#[test]
fn false_claims_drop_no_honest_dealer() {
    dealers_beside(2, Arc::new(Claims(false)), Some(vec![1, 2, 3, 4, 5, 6, 7]));
    dealers_beside(2, Arc::new(Claims(true)), Some(vec![1, 2, 3, 4, 5]));
}

#[test]
fn a_dealer_that_names_other_data_as_a_part_does_not_count() {
    run(Shape::long(), 7, 7, |mut net| async move {
        net.start(0..5).await;
        for i in [5, 6] {
            net.start_with(i, false, Some(Arc::new(Names))).await;
        }
        net.reach(&[0], net.shape.length + 2).await;
        assert_eq!(crate::worst::counted(&net).await[1], 0b11111);
    });
}

struct Spoils;
impl Cheat for Spoils {
    fn post(&self, step: u8, body: &mut Vec<u8>, parts: &mut [Vec<u8>]) -> Act {
        StopsAfter(Step::Echo as u8).post(step, body, parts)
    }

    fn serves(&self, name: Name, bytes: Bytes) -> Option<Bytes> {
        Some(if name.0 == PART { Bytes::from_static(&[1]) } else { bytes })
    }
}

#[test]
fn a_dealer_that_serves_false_parts_is_blocked_and_does_not_count() {
    run(Shape { hears_blocked: true, ..Shape::long() }, 7, 7, |mut net| async move {
        net.start(0..5).await;
        for i in 5..7 {
            net.start_with(i, false, Some(Arc::new(Spoils))).await;
        }
        net.reach(&[0], net.shape.length + 2).await;
        assert_eq!(net.dealers(0, 1), Some(vec![1, 2, 3, 4, 5]));
        let blocked = net.oracle.blocked().await.unwrap();
        assert!(!blocked.is_empty() && blocked.iter().all(|(_, peer)| net.ids[5..].contains(peer)));
    });
}

struct HidesHeads(Parties);
impl Cheat for HidesHeads {
    fn hides(&self, kind: u8, step: u8) -> Parties {
        if kind == HEAD && step >= Step::Deal as u8 { self.0 } else { 0 }
    }
}

/// A head that three honest members hold reaches the two others in fragments. One that two hold
/// does not count.
#[test]
fn a_head_counts_if_a_quorum_holds_it() {
    dealers_beside(2, Arc::new(HidesHeads(0b11)), Some(vec![1, 2, 3, 4, 5, 6, 7]));
    dealers_beside(2, Arc::new(HidesHeads(0b111)), Some(vec![1, 2, 3, 4, 5]));
}

#[test]
fn f_members_may_fall_silent_at_any_step() {
    dealers_beside(2, Arc::new(StopsAfter(Step::Join as u8)), Some(vec![1, 2, 3, 4, 5]));
    dealers_beside(2, Arc::new(StopsAfter(Step::Deal as u8)), Some(vec![1, 2, 3, 4, 5, 6, 7]));
    dealers_beside(2, Arc::new(StopsAfter(Step::Coin as u8)), Some(vec![1, 2, 3, 4, 5, 6, 7]));
}

#[test]
fn a_session_that_fails_leaves_an_epoch_with_leaders_in_turn() {
    dealers_beside(3, Arc::new(StopsAfter(Step::Deal as u8)), None);
}

#[test]
fn members_leave_a_session_at_their_own_deadline() {
    for (lifetime, made) in [(1, false), (10, true)] {
        run(Shape { lifetime, ..Shape::small() }, 4, 4, |mut net| async move {
            net.start(0..4).await;
            net.reach(&[0, 1, 2, 3], L + 2).await;
            assert_eq!(net.dealers(0, 1).is_some(), made);
        });
    }
}

/// Two members leave and two join. A third newcomer follows later and starts from the turn.
#[test]
fn the_next_committee_prepares_its_own_table() {
    run(Shape::small(), 10, 7, |mut net| async move {
        net.start(0..9).await;
        net.reach(&[0, 7, 8], 20).await;
        net.change(&[2, 3, 4, 5, 6, 7, 8], &[7, 8], &[0, 1, 2, 3, 4]).await;
        net.reach(&[2, 7, 8], 2 * L + 5).await;
        assert_eq!(net.status(7).await.origin.height, 2 * L - 1);
        assert_eq!(net.dealers(7, 2), Some(vec![1, 2, 3, 4, 5, 6, 7]));
        for leaver in [0, 1, 2, 3] {
            net.stop(leaver).await;
        }
        net.start_with(9, true, None).await;
        net.reach(&[4, 5, 6, 7, 8, 9], 3 * L + 15).await;
        assert!(net.seeds(9, 2).await >= 100 && net.seeds(9, 3).await >= 10);
        assert_eq!(net.dealers(9, 3), Some(vec![3, 4, 5, 6, 7]));
        net.assert_none_blocked().await;
    });
}

#[test]
fn keys_for_sessions_change_with_the_vote_keys() {
    run(Shape { refresh: 1, ..Shape::small() }, 4, 4, |mut net| async move {
        net.start(0..4).await;
        net.reach(&[0, 1, 2, 3], 2 * L + 10).await;
        let block = net.node(0).block(2 * L - 1).await.unwrap();
        let before = net.node(0).block(L - 1).await.unwrap();
        assert!(block.inner().extras().iter().all(|extra| !before.inner().extras().contains(extra)));
        assert_eq!(block.inner().extras().len(), 4);
        assert_eq!(net.seeds(0, 1).await, L as usize - 1);
        assert!(net.seeds(0, 2).await >= 9);
    });
}

#[test]
fn all_nodes_restart_within_a_seeded_epoch() {
    run(Shape::small(), 4, 4, |mut net| async move {
        net.start(0..4).await;
        net.reach(&[0, 1, 2, 3], L + 4).await;
        for i in 0..4 {
            net.stop(i).await;
        }
        net.start(0..4).await;
        net.reach(&[0, 1, 2, 3], 2 * L + 10).await;
        assert_eq!(net.seeds(0, 1).await, L as usize - 1);
        assert_eq!(net.dealers(0, 2), Some(vec![1, 2, 3, 4]));
    });
}

/// A restart ends a member's part in the session. It fetches the table and votes.
#[test]
fn one_node_restarts_at_each_moment_of_a_session() {
    for height in (8..70).step_by(9) {
        run(Shape::small(), 4, 4, |mut net| async move {
            net.start(0..4).await;
            net.reach(&[3], height).await;
            net.stop(3).await;
            net.start([3]).await;
            net.reach(&[0, 1, 2, 3], L + 2).await;
            net.stop(0).await;
            net.reach(&[1, 2, 3], L + 10).await;
            assert!(net.seeds(3, 1).await >= 9, "after a restart at {height}");
            net.assert_none_blocked().await;
        });
    }
}

#[test]
#[should_panic(expected = "the board does not fit")]
fn a_node_that_lost_its_board_does_not_start() {
    run(Shape::small(), 4, 4, |mut net| async move {
        net.start(0..4).await;
        net.reach(&[3], 20).await;
        net.stop(3).await;
        net.context.remove("prepared-3-board", None).await.unwrap();
        net.start([3]).await;
        net.reach(&[3], 40).await;
    });
}

/// The first start leaves a record, so a restart before the first session is no loss.
#[test]
fn a_node_restarts_before_the_board_has_changed() {
    run(Shape::small(), 4, 4, |mut net| async move {
        net.start(0..4).await;
        net.reach(&[3], 3).await;
        net.stop(3).await;
        assert!(net.status(0).await.tip.height < 8);
        net.start([3]).await;
        net.reach(&[3], 40).await;
    });
}

/// A member has lost its table of 1.4 MB and sits on a slow link. The chain needs its vote.
#[test]
fn a_member_on_a_slow_link_fetches_the_table() {
    for (rate, seconds) in [(2_000_000, 3), (300_000, 14)] {
        run(Shape { plan: Plan::plain(5000), ..Shape::small() }, 7, 7, |mut net| async move {
            net.start(0..7).await;
            net.reach(&[0, 1, 2, 3, 4, 5, 6], L + 2).await;
            for i in 4..7 {
                net.stop(i).await;
            }
            net.context.remove("prepared-6-tables-1", None).await.unwrap();
            net.oracle.limit_bandwidth(net.ids[6].clone(), None, Some(rate)).await.unwrap();
            let height = net.status(0).await.tip.height;
            net.start([6]).await;
            assert!(net.within(seconds, &[0], height + 2).await);
        });
    }
}

/// The session is lost or its table is on disk. The chain goes on in both cases.
#[test]
fn all_nodes_restart_near_the_end_of_a_session() {
    let mut seeded = Vec::new();
    for height in [30, 48, 51, 54, 57, 60, 80] {
        let (sender, receiver) = std::sync::mpsc::channel();
        run(Shape::small(), 4, 4, |mut net| async move {
            net.start(0..4).await;
            net.reach(&[0], height).await;
            for i in 0..4 {
                net.stop(i).await;
            }
            net.start(0..4).await;
            net.reach(&[0, 1, 2, 3], L + 10).await;
            sender.send(net.seeds(0, 1).await > 0).unwrap();
        });
        seeded.push(receiver.recv().unwrap());
    }
    assert!(!seeded[0] && seeded[6], "{seeded:?}");
}

/// All four members leave, so no voter takes part in the session.
#[test]
fn a_wholly_new_committee_has_seeds_from_its_first_epoch() {
    run(Shape { length: L + 20, ..Shape::small() }, 8, 4, |mut net| async move {
        net.start(0..8).await;
        net.reach(&[0, 4, 5, 6, 7], 1).await;
        net.change(&[4, 5, 6, 7], &[4, 5, 6, 7], &[0, 1, 2]).await;
        net.reach(&[4, 5, 6, 7], L + 22).await;
        assert_eq!(net.status(4).await.origin.height, L + 19);
        for leaver in 0..4 {
            net.stop(leaver).await;
        }
        net.reach(&[4, 5, 6, 7], L + 35).await;
        assert!(net.seeds(4, 1).await >= 14);
        net.assert_none_blocked().await;
    });
}

struct Mute(AtomicBool);
impl Cheat for Mute {
    fn mute(&self) -> bool {
        self.0.load(SeqCst)
    }
}

/// Hundreds of views fail, and all nodes may restart among them. The next block shows its parent's
/// seed and those of the last 16 views.
#[test]
fn the_chain_goes_on_after_a_long_run_of_failed_views() {
    for restart in [false, true] {
        run(
            Shape { plan: Plan { spare: 128, ..Plan::plain(160) }, ..Shape::small() },
            4,
            4,
            |mut net| async move {
                let mute = Arc::new(Mute(AtomicBool::new(false)));
                for i in 0..4 {
                    net.start_with(i, false, Some(mute.clone())).await;
                }
                net.reach(&[0, 1, 2, 3], L + 3).await;
                mute.0.store(true, SeqCst);
                net.context.sleep(Duration::from_secs(if restart { 20 } else { 130 })).await;
                for i in (0..4).filter(|_| restart) {
                    net.stop(i).await;
                    net.start_with(i, false, Some(mute.clone())).await;
                }
                let height = net.status(0).await.tip.height;
                mute.0.store(false, SeqCst);
                net.reach(&[0, 1, 2, 3], height + 5).await;
                let mut longest = Record::default();
                for at in height..height + 5 {
                    let record = record(net.node(0).block(at).await.unwrap().inner().payload()).unwrap();
                    if record.view - record.parent > longest.view - longest.parent {
                        longest = record;
                    }
                }
                assert!(longest.view - longest.parent > if restart { 16 } else { 300 }, "{}", longest.view);
                assert_eq!(longest.seeds.len(), 17);
            },
        );
    }
}

struct FalseSquares;
impl Cheat for FalseSquares {
    fn post(&self, step: u8, _: &mut Vec<u8>, parts: &mut [Vec<u8>]) -> Act {
        if step != KeyStep::Spread as u8 {
            return Act::Keeps;
        }
        parts.iter_mut().filter(|part| !part.is_empty()).for_each(|part| bump(part));
        Act::Changes
    }
}

fn timelock(cheat: Option<Arc<dyn Cheat>>) {
    run(Shape::keyed(), 4, 4, |mut net| async move {
        net.start(0..3).await;
        net.start_with(3, false, cheat).await;
        net.reach(&[0, 1, 2, 3], 415).await;
        let round = |view| Round::new(Epoch::new(1), View::new(view));
        let message = *b"a bid that opens at view sixty..";
        let key = net.form(1).key(round(60)).expect("the view has a key");
        let setup = &net.form(1).table(1).expect("the epoch has a table").setup;
        assert!(key.seal(setup, b"bid", &message, 60, &[1; 32]).is_none());
        let sealed = key.seal(setup, b"bid", &message, 30, &[1; 32]).unwrap();
        net.stop(2).await;
        net.start([2]).await;
        net.reach(&[0, 1, 2, 3], 455).await;
        assert!(net.form(2).unlock(round(60)).is_none());
        assert_eq!(net.form(2).unlock(round(40)).unwrap().unseal(b"bid", &sealed), None);
        net.reach(&[0, 1, 2, 3], 475).await;
        for i in 0..4 {
            let opened = net.form(i).unlock(round(60)).expect("the view has opened");
            assert_eq!(opened.unseal(b"bid", &sealed), Some(message));
            assert_eq!(opened.unseal(b"ask", &sealed), None);
        }
        assert!(net.form(0).key(round(41)).is_none());
        assert!(net.form(0).key(Round::new(Epoch::new(3), View::new(40))).is_none());
    });
}

#[test]
fn a_sealed_message_opens_at_its_view() {
    timelock(None);
}

#[test]
fn a_member_that_lies_on_squares_is_left_out_of_the_next_batch() {
    timelock(Some(Arc::new(FalseSquares)));
}

struct LiesAndClaims;
impl Cheat for LiesAndClaims {
    fn post(&self, step: u8, body: &mut Vec<u8>, parts: &mut [Vec<u8>]) -> Act {
        FalseSquares.post(step, body, parts)
    }

    fn claims(&self, _: &Session, entry: &mut Entry) -> Act {
        lacks(entry)
    }
}

#[test]
fn claims_of_a_member_that_is_left_out_drop_no_honest_post() {
    timelock(Some(Arc::new(LiesAndClaims)));
}

/// Plants a long part at one member through a slice, and names it as its own part in a step with a
/// smaller bound.
struct Plants(usize);
impl Cheat for Plants {
    fn post(&self, step: u8, _: &mut Vec<u8>, parts: &mut [Vec<u8>]) -> Act {
        if step != Step::Spread as u8 {
            return Act::Keeps;
        }
        parts[0] = vec![1; self.0];
        Act::Changes
    }

    fn names(&self, step: u8, named: &mut [Digest], _: &Digest) {
        if step == KeyStep::Spread as u8 {
            named[3] = log::part_digest(&vec![1; self.0]);
        }
    }

    fn claims(&self, _: &Session, entry: &mut Entry) -> Act {
        lacks(entry)
    }
}

#[test]
fn a_part_above_the_bound_of_its_step_costs_no_view() {
    run(Shape::keyed(), 4, 4, |mut net| async move {
        let setup = setup(net.shape.plan, &[0; 48], 1, net.genesis.extras()).unwrap();
        let long = max_part(&setup, KeyStep::Spread as u8) + 1;
        assert!(long <= max_part(&setup, Step::Spread as u8));
        net.start(0..3).await;
        net.start_with(3, false, Some(Arc::new(Plants(long)))).await;
        net.reach(&[0], 300).await;
        let view =
            async |height| record(net.node(0).block(height).await.unwrap().inner().payload()).unwrap().view;
        assert_eq!(view(300).await - view(10).await, 290);
        net.reach(&[0], 412).await;
        assert!(net.form(0).key(Round::new(Epoch::new(1), View::new(40))).is_some());
    });
}

struct Stalls;
impl Cheat for Stalls {
    fn stalls(&self, step: u8) -> bool {
        step == Step::Gather as u8
    }
}

/// The senders of joins for keys in the first epoch, and whether the keys were named.
fn joins_for_keys(timely: bool, cheat: Option<Arc<dyn Cheat>>, expected: (Vec<u16>, bool)) {
    let shape = Shape::keyed();
    run(Shape { plan: Plan { timely, ..shape.plan }, ..shape }, 4, 4, |mut net| async move {
        net.start(0..3).await;
        net.start_with(3, false, cheat).await;
        net.reach(&[0, 1, 2, 3], 412).await;
        let mut joins = Vec::new();
        for height in 1..410 {
            for entry in record(net.node(0).block(height).await.unwrap().inner().payload()).unwrap().entries {
                if let Entry::Post { sender, post, .. } = entry
                    && post.step == KeyStep::Join as u8
                {
                    joins.push(sender);
                }
            }
        }
        joins.sort_unstable();
        let named = net.form(0).key(Round::new(Epoch::new(1), View::new(40))).is_some();
        assert_eq!((joins, named), expected);
    });
}

/// The root is named while a member is one step behind. It still takes part in the first batch.
#[test]
fn a_member_that_the_root_overtakes_joins_the_keys() {
    joins_for_keys(true, Some(Arc::new(Stalls)), (vec![1, 2, 3, 4], true));
}

#[test]
fn without_the_timely_flag_the_keys_need_all_members() {
    joins_for_keys(false, None, (vec![1, 2, 3, 4], true));
    joins_for_keys(false, Some(Arc::new(StopsAfter(Step::Show as u8))), (vec![1, 2, 3], false));
}

#[test]
fn a_member_that_falls_silent_is_left_out_of_the_next_batch() {
    timelock(Some(Arc::new(StopsAfter(KeyStep::Deal as u8))));
}
