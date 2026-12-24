//! Nilas's keys under majority Moulin as the root, across changes of members.

mod common;

use chain_side::card::{ENROL, statement};
use chain_side::moulin::MoulinRoot;
use chain_side::signer::{Job, Progress, Root, Upkeep, Voter};
use chain_side::wire::{Form, Message};
use chain_side::{Config, Rooting, card};
use common::{Fault, World, identities};
use harness::stock::assert_verifies;
use std::sync::{Arc, Mutex};
use std::{cell::RefCell, collections::BTreeMap, rc::Rc};

fn world(machines: usize, first: usize) -> World<MoulinRoot> {
    let ids: Vec<_> = identities(machines).iter().map(|id| chain_core::hash::identity(id.as_ref())).collect();
    let parts = chain_side::mocks::launch(&ids, first, false).into_iter().map(Some).collect();
    World::new(first, Config { window: 60, root_wait: 300, ..Config::default() }, 1, parts)
}

/// A client with the root key alone takes the newest signed header.
fn assert_rooted(world: &World<MoulinRoot>) {
    let (height, signed) = world.first().pop_last().unwrap();
    assert!(height + 4 >= world.chain.len() as u64);
    let (_, card, certificate) = &world.cards[&(signed.card, Form::Rooted)];
    assert!(card::rooted(world.root_key.as_ref().unwrap(), card, certificate));
    assert!(card::signed(world.config.slots, card, &world.chain[height as usize], &signed.signature));
    let key = card::Card::decode(card).unwrap().key;
    assert_verifies(&key, b"", &card::on_header(&signed.header), &signed.signature);
}

#[test]
fn one_key_serves_a_joiner_a_leaver_and_a_disjoint_committee() {
    let mut world = world(12, 4);
    world.run(100);
    assert_rooted(&world);
    for (members, leavers) in [(vec![0, 1, 2, 4], vec![3]), ((5..12).collect(), vec![0, 1, 2, 4])] {
        world.turn(&members);
        world.released.clear();
        world.run(150);
        assert_rooted(&world);
        assert!(leavers.iter().all(|i| world.released.contains(i)), "{:?}", world.released);
        for i in leavers {
            world.faults.insert(i, Box::new(|_, _, _| None));
        }
    }
    world.turn(&[5, 6, 7, 8, 9, 10, 11]);
    world.run(100);
    assert_rooted(&world);
}

#[test]
fn the_root_signs_beside_a_silent_and_a_lying_holder() {
    let lie: Fault = Box::new(|_, _, message| match message {
        Message::RootReply { window, mut body } if body.len() > 200 => {
            body[100] ^= 1;
            Some(Message::RootReply { window, body })
        }
        message => Some(message),
    });
    let mut world = world(7, 7);
    world.faults.insert(1, lie);
    world.faults.insert(2, Box::new(|_, _, _| None));
    world.run(200);
    assert_rooted(&world);
    assert!(world.replays > 0);
}

/// A new member that stays silent holds up the move. The old holders stay and go on signing.
#[test]
fn leavers_stay_while_a_move_is_held_up() {
    let mut world = world(8, 4);
    world.run(100);
    world.faults.insert(7, Box::new(|_, _, _| None));
    world.turn(&[4, 5, 6, 7]);
    world.released.clear();
    world.run(200);
    assert_rooted(&world);
    assert!(world.released.is_empty());
    world.faults.clear();
    world.restart(7);
    world.run(300);
    assert_eq!(world.released.len(), 4);
}

/// A coordinator that keeps the last step of its move from some members releases nobody.
#[test]
fn a_move_that_is_not_confirmed_releases_nobody() {
    let mut world = world(8, 4);
    world.run(100);
    for coordinator in 4..8 {
        let cut: Fault = Box::new(|_, _, message| match &message {
            Message::RootRequest { body, .. } if body.get(8) == Some(&9) => None,
            _ => Some(message),
        });
        world.faults.insert(coordinator, cut);
    }
    world.turn(&[4, 5, 6, 7]);
    world.released.clear();
    world.run(300);
    assert_rooted(&world);
    assert!(world.released.is_empty());
}

/// Keeps a copy of each message that `i` sends.
fn tap(world: &mut World<MoulinRoot>, i: usize) -> Rc<RefCell<Vec<Message>>> {
    let seen = Rc::<RefCell<Vec<Message>>>::default();
    let copy = seen.clone();
    let fault = move |_, _, message: Message| {
        copy.borrow_mut().push(message.clone());
        Some(message)
    };
    world.faults.insert(i, Box::new(fault));
    seen
}

fn notices(seen: &Rc<RefCell<Vec<Message>>>) -> Vec<Vec<u8>> {
    let body = |message: &Message| match message {
        Message::Notice { body } if body.len() > 8 => Some(body.clone()),
        _ => None,
    };
    seen.borrow().iter().filter_map(body).collect()
}

#[test]
fn a_share_is_erased_on_a_true_proof_of_a_later_record_alone() {
    let mut world = world(5, 4);
    let taps: Vec<_> = (0..5).map(|i| tap(&mut world, i)).collect();
    world.run(100);
    let first = taps.iter().flat_map(notices).next().unwrap();
    let mut leaver = world.nodes[3].take().unwrap().close().unwrap();
    world.turn(&[0, 1, 2, 4]);
    world.run(200);
    let second = taps.iter().flat_map(notices).find(|notice| notice[3309..] != first[3309..]).unwrap();
    let mut forged = second.clone();
    forged[100] ^= 1;
    leaver.notice(&world.ids[0], &forged);
    assert_eq!(leaver.shares(), 1);
    leaver.notice(&world.ids[0], &second);
    assert_eq!(leaver.shares(), 0);
    let mut member = world.nodes[0].take().unwrap().close().unwrap();
    member.notice(&world.ids[1], &first);
    assert_eq!(member.upkeep(), None);
}

/// Member 1 coordinates window 1 by hand, after a turn at which validator 4 replaces validator 3.
fn puppet() -> (World<MoulinRoot>, MoulinRoot) {
    let mut world = world(5, 4);
    world.run(100);
    world.turn(&[0, 1, 2, 4]);
    let part = world.nodes[1].take().unwrap().close().unwrap();
    (world, part)
}

/// The number of the move that is called as `order`.
fn number(world: &World<MoulinRoot>, order: u64) -> u64 {
    chain_side::signer::number(world.opened, world.opened / 60 * 8, order).unwrap()
}

/// Calls a move, and gives the enrolments of the members that answer.
fn call(world: &mut World<MoulinRoot>, part: &mut MoulinRoot, order: u64) -> Vec<(Vec<u8>, Vec<u8>)> {
    let own = part.enrol(number(world, order), &[order as u8; 64]).unwrap();
    let signed = Voter::sign(&world.parties[1], &statement(ENROL, &card::enrolment(order, &own))).unwrap();
    let mut enrolments = BTreeMap::from([(1, (signed, own))]);
    (0..world.n).for_each(|to| world.inject(1, to, &Message::Call { order }));
    world.wait(200);
    for (from, message) in std::mem::take(&mut world.inbox) {
        if let Message::Enrol { signature, body, .. } = message {
            enrolments.insert(from, (signature, body));
        }
    }
    enrolments.into_values().collect()
}

fn moves(
    world: &mut World<MoulinRoot>,
    part: &mut MoulinRoot,
    order: u64,
    list: &[(Vec<u8>, Vec<u8>)],
) -> bool {
    let keys = list.iter().map(|enrolment| enrolment.1.clone()).collect();
    let job = Job::Move { order: number(world, order), keys };
    let ask = Message::Move { order, enrolments: list.to_vec() };
    matches!(world.session(1, part, 1, &ask, &job), Progress::Done(None))
}

/// Whether validator `i` answers the first request of a move with a message.
fn starts(
    world: &mut World<MoulinRoot>,
    part: &mut MoulinRoot,
    list: &[(Vec<u8>, Vec<u8>)],
    i: usize,
) -> bool {
    let keys = list.iter().map(|enrolment| enrolment.1.clone()).collect();
    let job = Job::Move { order: number(world, 9), keys };
    world.inject(1, i, &Message::Move { order: 9, enrolments: list.to_vec() });
    let Progress::Send(requests) = part.start(&job, &[1], &[1; 64]) else { panic!("the move starts") };
    let (_, body) = requests.into_iter().find(|(to, _)| [0, 1, 2, 4, 3][*to] == i).unwrap();
    world.inject(1, i, &Message::RootRequest { window: 1, body });
    world.wait(110);
    let gives = |(_, m): (usize, Message)| matches!(m, Message::RootReply { body, .. } if body[8] != 0);
    std::mem::take(&mut world.inbox).into_iter().any(gives)
}

#[test]
fn the_key_moves_to_the_enrolled_keys_alone_and_once_under_a_number() {
    for (i, place) in [(0, 3), (3, 3), (0, 0), (3, 1), (0, 2)] {
        let (mut world, mut part) = puppet();
        let list = call(&mut world, &mut part, 9);
        let mut forged = list.clone();
        forged[place].1 = moulin_majority::ext::kem_key(&[5; 64]);
        assert!(!starts(&mut world, &mut part, &forged, i));
        assert!(starts(&mut world, &mut part, &list, i));
        assert!(!starts(&mut world, &mut part, &list, i));
    }
}

#[test]
fn numbers_of_moves_rise_and_an_unused_enrolment_ends() {
    let (mut world, mut part) = puppet();
    assert_eq!(call(&mut world, &mut part, 9).len(), 4);
    assert!([9, 8].iter().all(|order| part.enrol(number(&world, *order), &[0; 64]).is_none()));
    let list = call(&mut world, &mut part, 10);
    world.wait(1500);
    assert!(!moves(&mut world, &mut part, 10, &list));
}

#[test]
fn a_member_stores_two_shares_for_a_coordinator() {
    let (mut world, mut part) = puppet();
    for (order, passes) in [(9, true), (10, true), (11, false)] {
        let list = call(&mut world, &mut part, order);
        assert_eq!(moves(&mut world, &mut part, order, &list), passes);
    }
    assert_eq!(world.nodes[4].take().unwrap().close().unwrap().shares(), 2);
}

/// A move ends well, and its proof is kept back. It can be given in the same term, and not after a turn.
#[test]
fn a_record_is_proved_in_its_own_term_alone() {
    for turns in [false, true] {
        let mut world = world(6, 4);
        world.run(100);
        let members = [0, 1, 2, 4, 5];
        for i in members {
            let hold = |_, _, message| (!matches!(message, Message::Prove { .. })).then_some(message);
            world.faults.insert(i, Box::new(hold));
        }
        world.turn(&members);
        world.run(130);
        let window = (world.chain.len() as u64 - 1) / 60;
        let from = members[window as usize % 5];
        let mut part = world.nodes[from].take().unwrap().close().unwrap();
        assert_eq!(part.upkeep(), Some(Upkeep::Prove));
        if turns {
            world.turn(&members);
            world.nodes[from] = None;
        }
        let end = world.session(from, &mut part, window, &Message::Prove { window }, &Job::Prove);
        assert_eq!(matches!(end, Progress::Done(Some(_))), !turns);
    }
}

/// The coordinator of the move shows the proof to one validator, after the next turn.
#[test]
fn a_proof_that_is_held_back_reaches_all_through_one_honest_peer() {
    for told in [0, 3] {
        let (mut world, mut part) = puppet();
        let list = call(&mut world, &mut part, 9);
        assert!(moves(&mut world, &mut part, 9, &list));
        let end = world.session(1, &mut part, 1, &Message::Prove { window: 1 }, &Job::Prove);
        let Progress::Done(Some(body)) = end else { panic!("the record is proved") };
        world.turn(&[0, 2, 3, 4]);
        world.nodes[1] = None;
        world.inject(1, told, &Message::Notice { body });
        world.run(200);
        assert_rooted(&world);
        assert!(
            [0, 2, 3, 4].iter().all(|i| world.nodes[*i].take().unwrap().close().unwrap().upkeep().is_none())
        );
    }
}

#[test]
fn requests_with_unknown_or_misplaced_steps_get_no_answer() {
    let (_, mut part) = puppet();
    for tags in [&[200u8][..], &[8, 9], &[0, 0], &[9]] {
        let items: Vec<u8> = tags.iter().flat_map(|tag| [&[*tag][..], &[0; 8]].concat()).collect();
        let reply = part.serve(0, &[vec![0; 8], items].concat(), &Job::Prove, &[0; 64]);
        assert!(reply.is_none());
    }
}

#[test]
fn a_session_serves_its_own_coordinator_and_job_alone() {
    let (mut world, mut part) = puppet();
    let list = call(&mut world, &mut part, 9);
    assert!(starts(&mut world, &mut part, &list, 3));
    let mut leaver = world.nodes[3].take().unwrap().close().unwrap();
    let (job, giving) =
        (Job::Move { order: 9, keys: Vec::new() }, [vec![0; 8], vec![7], vec![0; 8]].concat());
    assert!(leaver.serve(2, &giving, &job, &[0; 64]).is_none());
    assert!(leaver.serve(1, &giving, &Job::Prove, &[0; 64]).is_none());
    assert!(leaver.serve(1, &giving, &job, &[0; 64]).is_some());
}

/// The proof goes to the two leavers alone, after a turn. They erase, so the old sharing is dead, and
/// their first messages are lost.
#[test]
fn leavers_stay_until_members_hold_the_proof() {
    let mut world = world(6, 4);
    world.run(100);
    world.turn(&[0, 1, 4, 5]);
    let mut part = world.nodes[1].take().unwrap().close().unwrap();
    let list = call(&mut world, &mut part, 9);
    assert!(moves(&mut world, &mut part, 9, &list));
    let end = world.session(1, &mut part, 1, &Message::Prove { window: 1 }, &Job::Prove);
    let Progress::Done(Some(body)) = end else { panic!("the record is proved") };
    world.turn(&[0, 1, 4, 5]);
    world.boot(1, Some(part));
    world.wait(200);
    world.released.clear();
    for leaver in [2, 3] {
        let until = world.now + 1000;
        world.faults.insert(leaver, Box::new(move |now, _, message| (now > until).then_some(message)));
        world.inject(1, leaver, &Message::Notice { body: body.clone() });
    }
    world.wait(300);
    for leaver in [2, 3] {
        let state = world.nodes[leaver].take().unwrap().close().unwrap().state();
        let mut part = MoulinRoot::new(world.root_key.clone().unwrap(), false, &[1; 64], Box::new(|_| ()));
        part.load(&state).unwrap();
        world.boot(leaver, Some(part));
    }
    world.wait(300);
    assert!(world.released.is_empty(), "also after a restart");
    world.run(200);
    assert_rooted(&world);
    assert_eq!(world.released.len(), 2);
}

#[test]
fn a_part_comes_back_from_its_disk() {
    let mut world = world(5, 4);
    world.run(100);
    world.turn(&[0, 1, 2, 4]);
    world.run(150);
    let mut disks = BTreeMap::new();
    for i in [0, 1, 2, 4] {
        let state = world.nodes[i].take().unwrap().close().unwrap().state();
        let disk = disks.entry(i).or_insert_with(Arc::<Mutex<Vec<u8>>>::default).clone();
        let fresh = || {
            let disk = disk.clone();
            let store = move |state: &[u8]| *disk.lock().unwrap() = state.to_vec();
            MoulinRoot::new(world.root_key.clone().unwrap(), false, &[1; 64], Box::new(store))
        };
        assert!((0..state.len()).step_by(997).skip(1).all(|cut| fresh().load(&state[..cut]).is_none()));
        let mut part = fresh();
        part.load(&state).unwrap();
        world.boot(i, Some(part));
    }
    world.turn(&[0, 1, 2, 4]);
    world.run(150);
    assert_rooted(&world);
    for (i, disk) in disks {
        assert_eq!(*world.nodes[i].take().unwrap().close().unwrap().state(), *disk.lock().unwrap());
    }
}

#[test]
fn calls_count_in_windows_that_the_chain_has_reached() {
    let (mut world, mut part) = puppet();
    assert_eq!(call(&mut world, &mut part, 8 * 5).len(), 1, "a window far ahead");
    let (mut world, _) = puppet();
    world.nodes[2] = None;
    for (order, passes) in [(8 * 2, false), (8 * 2 + 1, true)] {
        world.inject(2, 0, &Message::Call { order });
        world.wait(200);
        let enrols = |(_, message): (usize, Message)| matches!(message, Message::Enrol { .. });
        assert_eq!(std::mem::take(&mut world.inbox).into_iter().any(enrols), passes);
        world.run(22);
    }
}

/// Member `owner` prepares a batch by hand in its window and falls silent. In window 2, member `caller` makes calls
/// a second apart. It gives the number of member 0's enrolments, and whether it signs on the batch after `seconds`.
fn idle(owner: usize, caller: usize, calls: u64, seconds: u64) -> (usize, bool) {
    let mut world = world(5, 4);
    world.config.rooting = Rooting::Turns;
    world.run(100);
    world.turn(&[0, 1, 2, 4]);
    let mut part = world.nodes[owner].take().unwrap().close().unwrap();
    let leads =
        |m: &Message| matches!(m, Message::Call { .. } | Message::Batch { .. } | Message::RootRequest { .. });
    world.faults.insert(3 - owner, Box::new(move |_, _, message| (!leads(&message)).then_some(message)));
    let seen = tap(&mut world, 0);
    let (window, job) = (owner as u64, Job::Sign(card::on_turn(&world.domain())));
    world.run([17, 22][owner - 1]);
    world.wait(10);
    [0, 3 - owner]
        .iter()
        .for_each(|to| world.inject(owner, *to, &Message::Batch { window, cards: Vec::new() }));
    let mut progress = part.start(&job, &[4], &[1; 64]);
    let sign = loop {
        let Progress::Send(requests) = progress else { panic!("the session goes on") };
        if requests[0].1[8] == 3 {
            break requests[0].1.clone();
        }
        world.inbox.clear();
        for (to, body) in requests {
            if to == owner {
                let body = part.serve(owner, &body, &job, &[2; 64]).unwrap();
                world.inbox.push((owner, Message::RootReply { window, body }));
            } else {
                world.inject(owner, to, &Message::RootRequest { window, body });
            }
        }
        world.wait(110);
        progress = Progress::Wait;
        for (from, message) in std::mem::take(&mut world.inbox) {
            if let (Message::RootReply { body, .. }, Progress::Wait) = (message, &progress) {
                progress = part.take(from, &body, &[3; 64]);
            }
        }
    };
    world.run([2, 0][owner - 1]);
    for second in 0..seconds {
        if second < calls {
            world.inject(caller, 0, &Message::Call { order: 8 * caller as u64 + second });
        }
        world.wait(1000);
    }
    world.inbox.clear();
    world.inject(owner, 0, &Message::RootRequest { window, body: sign });
    world.wait(110);
    let signs = |(_, m): &(usize, Message)| matches!(m, Message::RootReply { body, .. } if body[8] == 1);
    let enrolments = seen.borrow().iter().filter(|m| matches!(m, Message::Enrol { .. })).count();
    (enrolments, world.inbox.iter().any(signs))
}

#[test]
fn calls_neither_keep_an_idle_session_nor_end_that_of_the_running_window() {
    let cases = [
        // With no call, a session lives for four waits.
        ((2, 1, 0, 1), (0, true)),
        ((1, 2, 0, 0), (0, true)),
        ((2, 1, 0, 2), (0, false)),
        // The window before calls after a job of the running one, and before any.
        ((2, 1, 1, 1), (0, true)),
        ((2, 1, 8, 8), (0, false)),
        ((1, 1, 1, 1), (1, false)),
        // The running window calls beside a session of the window before.
        ((1, 2, 8, 8), (8, false)),
    ];
    let seen = cases.map(|((owner, caller, calls, seconds), _)| idle(owner, caller, calls, seconds));
    assert_eq!(seen, cases.map(|case| case.1));
}

/// A false word of silence would mark an honest holder.
#[test]
fn a_party_that_has_ended_its_session_answers_nobody() {
    let ids: Vec<_> = (0..4).map(|i| [i; 48]).collect();
    let (job, step) = (Job::Sign(Vec::new()), [vec![0; 8], vec![1], vec![0; 8]].concat());
    for ends in 0..4 {
        let mut parts = chain_side::mocks::launch(&ids, 4, false);
        parts.iter_mut().zip(&ids).for_each(|(part, me)| part.enter(false, &[9; 48], &ids, me));
        assert!(parts[1].serve(0, &step, &job, &[0; 64]).is_none());
        let Progress::Send(requests) = parts[0].start(&job, &[3], &[1; 64]) else { panic!("it starts") };
        assert!(parts[1].serve(0, &requests[1].1, &job, &[2; 64]).is_some());
        match ends {
            0 => assert!(parts[1].enrol(0, &[3; 64]).is_none()),
            1 => assert!(parts[1].enrol(7, &[3; 64]).is_some()),
            2 => parts[1].rest(),
            _ => parts[1].enter(false, &[9; 48], &ids, &ids[1]),
        }
        assert_eq!(parts[1].serve(0, &step, &job, &[4; 64]).is_some(), ends == 0);
    }
}

/// The first proof, by hand. `before` may send party 1 another request first, and the result is the
/// mark on party 1's reply to the first request with this tag.
fn first_reply(tag: u8, before: impl Fn(&mut MoulinRoot, &[u8])) -> u8 {
    let ids: Vec<_> = (0..4).map(|i| [i; 48]).collect();
    let mut parts = chain_side::mocks::launch(&ids, 4, false);
    parts.iter_mut().zip(&ids).for_each(|(part, me)| part.enter(true, &[9; 48], &ids, me));
    let mut progress = parts[0].start(&Job::Prove, &[3], &[1; 64]);
    for step in 2.. {
        let Progress::Send(requests) = progress else { panic!("the session goes on") };
        progress = Progress::Wait;
        for (to, request) in requests {
            let last = to == 1 && request[8] == tag;
            if last {
                before(&mut parts[1], &request);
            }
            let reply = parts[to].serve(0, &request, &Job::Prove, &[step; 64]).unwrap();
            if last {
                return reply[8];
            }
            progress = parts[0].take(to, &reply, &[step; 64]);
        }
    }
    unreachable!()
}

#[test]
fn a_failed_step_ends_the_batch_and_a_task_has_four_attempts() {
    assert_eq!(first_reply(3, |_, _| ()), 1);
    let online = [vec![0; 8], vec![4], vec![0; 8]].concat();
    assert_eq!(first_reply(3, |part, _| drop(part.serve(0, &online, &Job::Prove, &[0; 64]))), 0);
    first_reply(0, |part, request| {
        for at in (17 + 64..request.len()).filter(|at| request[*at] == 4) {
            let mut other = request.to_vec();
            other[at] = 8;
            assert_eq!(part.serve(0, &other, &Job::Prove, &[0; 64]).unwrap()[8], 0);
        }
    });
}

#[test]
fn a_member_gives_only_beside_taking_and_once() {
    gives(false);
    gives(true);
}

fn gives(spoils: bool) {
    let (mut world, mut part) = puppet();
    let list = call(&mut world, &mut part, 9);
    let keys = list.iter().map(|enrolment| enrolment.1.clone()).collect();
    let job = Job::Move { order: number(&world, 9), keys };
    let Progress::Send(requests) = part.start(&job, &[1], &[1; 64]) else { panic!("the move starts") };
    let (_, both) = requests.into_iter().find(|(to, _)| *to == 0).unwrap();
    let give = &both[..17 + u64::from_be_bytes(both[9..17].try_into().unwrap()) as usize];
    let mut member = world.nodes[0].take().unwrap().close().unwrap();
    assert!(give.len() < both.len() && member.serve(1, give, &job, &[0; 64]).is_none());
    let mut spoilt = both.clone();
    spoilt[give.len() + 9] ^= 1;
    let take = [&both[..8], &both[give.len()..]].concat();
    let other = Job::Move { order: number(&world, 8), keys: Vec::new() };
    assert!(member.serve(2, &take, &other, &[0; 64]).is_none_or(|reply| reply[8] == 0), "it spends nothing");
    let (first, others) = if spoils { (&spoilt, [&both, &take]) } else { (&both, [&both, &take]) };
    assert_eq!(member.serve(1, first, &job, &[0; 64]).is_some_and(|reply| reply[8] != 0), !spoils);
    assert!(
        others.iter().all(|again| member.serve(1, again, &job, &[0; 64]).is_none_or(|reply| reply[8] == 0))
    );
    let unknown = [vec![0; 8], vec![200], vec![0; 8]].concat();
    assert!(member.serve(1, &unknown, &job, &[0; 64]).is_none_or(|reply| reply[8] == 0));
}

#[test]
fn a_job_for_a_far_window_takes_no_budget() {
    let (mut world, mut part) = puppet();
    (0..30).for_each(|_| world.inject(1, 0, &Message::Prove { window: 12 * 1000 + 1 }));
    assert_eq!(call(&mut world, &mut part, 9).len(), 4);
}

/// Validator 4 replaces validator 3, by hand. After each call the disk holds the state.
#[test]
fn each_step_of_a_move_is_on_disk_before_the_answer() {
    let ids: Vec<_> = (0..5).map(|i| [i; 48]).collect();
    let (members, disks) = ([0, 1, 2, 4], [(); 5].map(|()| Arc::<Mutex<Vec<u8>>>::default()));
    let keep = |(old, disk): (MoulinRoot, &Arc<Mutex<Vec<u8>>>)| {
        let (state, copy) = (old.state(), disk.clone());
        let store = move |state: &[u8]| *copy.lock().unwrap() = state.to_vec();
        let mut part = MoulinRoot::new(old.public(), false, &[1; 64], Box::new(store));
        part.load(&state).unwrap();
        *disk.lock().unwrap() = state.to_vec();
        part
    };
    let mut parts: Vec<_> =
        chain_side::mocks::launch(&ids, 4, false).into_iter().zip(&disks).map(keep).collect();
    let run = |parts: &mut Vec<MoulinRoot>, job: &Job, peers: &[usize]| {
        let mut progress = parts[0].start(job, &[], &[1; 64]);
        let mut step = 1;
        while let Progress::Send(requests) = progress {
            progress = Progress::Wait;
            for (to, request) in requests {
                step += 1;
                let reply = parts[peers[to]].serve(0, &request, job, &[step; 64]).unwrap();
                assert_eq!(*parts[peers[to]].state(), *disks[peers[to]].lock().unwrap());
                progress = parts[0].take(to, &reply, &[step; 64]);
            }
        }
        progress
    };
    (0..5).for_each(|i| parts[i].enter(true, &[8; 48], &ids[..4], &ids[i]));
    let Progress::Done(Some(notice)) = run(&mut parts, &Job::Prove, &[0, 1, 2, 3]) else { panic!("a proof") };
    (0..5).for_each(|i| drop(parts[i].notice(&ids[0], &notice)));
    (0..5).for_each(|i| parts[i].enter(false, &[9; 48], &members.map(|i| ids[i]), &ids[i]));
    let keys = members.map(|i| parts[i].enrol(9, &[i as u8; 64]).unwrap()).to_vec();
    assert!(members.iter().all(|i| *parts[*i].state() == *disks[*i].lock().unwrap()));
    let moved = run(&mut parts, &Job::Move { order: 9, keys }, &[0, 1, 2, 4, 3]);
    assert!(matches!(moved, Progress::Done(None)));
}

/// Member 0 is in window 2. The coordinator of window 1 spends its budget, and that of window 3 keeps its own.
#[test]
fn each_of_three_windows_has_its_own_budget() {
    let (mut world, _) = puppet();
    world.nodes[3] = None;
    world.nodes[4] = None;
    world.run(22);
    world.inject(4, 0, &Message::Prove { window: 3 });
    (0..30).for_each(|_| world.inject(1, 0, &Message::Prove { window: 1 }));
    world.run(60);
    world.inbox.clear();
    world.inject(4, 0, &Message::Call { order: 8 * 3 + 7 });
    world.wait(200);
    assert!(world.inbox.iter().any(|(_, message)| matches!(message, Message::Enrol { .. })));
}

#[test]
fn a_part_takes_no_share_of_another_key() {
    let mut world = world(4, 4);
    let (part, key) = (world.nodes[0].take().unwrap().close().unwrap(), world.root_key.clone().unwrap());
    let other: Vec<u8> = key.iter().map(|byte| byte ^ 1).collect();
    let loads =
        |key: &[u8]| MoulinRoot::new(key.to_vec(), false, &[1; 64], Box::new(|_| ())).load(&part.state());
    assert!(loads(&key).is_some() && loads(&other).is_none());
    // The fourth item of the state is the share.
    let state = part.state();
    let item = |at: usize| at + 9 + u64::from_be_bytes(state[at + 1..at + 9].try_into().unwrap()) as usize;
    let at = item(item(item(72)));
    let turned = vec![world.ids[0], world.ids[2], world.ids[1], world.ids[3]];
    let kem: [u8; 64] = state[item(at) + 9..item(item(at))].try_into().unwrap();
    let ids = &world.ids;
    for (key, ids, me, kem, passes) in [
        (&key, ids, ids[0], kem, true),
        (&other, ids, ids[0], kem, false),
        (&key, &turned, ids[0], kem, false),
        (&key, ids, ids[1], kem, false),
        (&key, ids, ids[0], [2; 64], false),
    ] {
        let disk = Arc::<Mutex<Vec<u8>>>::default();
        let copy = disk.clone();
        let store = move |state: &[u8]| *copy.lock().unwrap() = state.to_vec();
        let mut fresh = MoulinRoot::new(key.clone(), false, &[1; 64], Box::new(store));
        let share = moulin_majority::committee::Share::read(&state[at + 9..item(at)]).unwrap();
        assert_eq!(fresh.launch(ids, &me, share, &kem).is_some(), passes);
        assert_eq!(!disk.lock().unwrap().is_empty(), passes);
    }
    world.root_key = Some(other);
    world.boot(0, Some(part));
    assert!(world.nodes[0].is_none());
}

/// Validator 3 has left and holds a proof. Only holders of the record can release it.
#[test]
fn a_leaver_counts_holders_of_the_record() {
    let mut world = world(6, 4);
    let seen = tap(&mut world, 1);
    world.run(100);
    world.turn(&[0, 1, 2, 4]);
    let mut leaver = world.nodes[3].take().unwrap().close().unwrap();
    world.run(200);
    let whole = |message: &Message| match message {
        Message::Notice { body } if body.len() > 8 => Some(body.clone()),
        _ => None,
    };
    let notice = seen.borrow().iter().rev().find_map(whole).unwrap();
    let ids = world.ids.clone();
    leaver.enter(false, &[7; 48], &[ids[0], ids[1], ids[2], ids[5]], &ids[3]);
    let before = leaver.state();
    leaver.notice(&ids[0], &notice);
    assert!(leaver.shares() == 0 && leaver.state()[8..72] != before[8..72]);
    let greeting = leaver.greeting();
    for (from, stays) in [(0, true), (5, true), (4, false)] {
        leaver.notice(&ids[from], &greeting);
        assert_eq!(leaver.holds(), stays);
    }
}

/// Two turns fall in one window, and all members change at each. The two moves have different numbers.
#[test]
fn no_two_terms_share_a_number() {
    let mut world = world(8, 4);
    world.run(61);
    let mut numbers = Vec::new();
    for members in [[4, 5, 6, 7], [0, 1, 2, 3]] {
        world.turn(&members);
        let seen = tap(&mut world, members[1]);
        world.run(28);
        let called = |message: &Message| match message {
            Message::Call { order } => Some(number(&world, *order)),
            _ => None,
        };
        numbers.push(seen.borrow().iter().filter_map(called).collect::<Vec<_>>());
    }
    assert!(numbers.iter().all(|calls| !calls.is_empty()) && numbers[0].last() < numbers[1].first());
    world.run(200);
    assert_rooted(&world);
}

/// A move that members refuse marks no holder that stays, so the next draw still takes it.
#[test]
fn a_refusal_by_members_marks_nobody() {
    let (mut world, mut part) = puppet();
    for order in [9, 10, 11, 12, 13] {
        let list = call(&mut world, &mut part, order);
        if !moves(&mut world, &mut part, order, &list) {
            part.late(&[0; 64]);
        }
    }
    let picked = |seed: u8| {
        let keys = (0..4).map(|i| moulin_majority::ext::kem_key(&[i; 64])).collect();
        let Progress::Send(requests) = part.start(&Job::Move { order: 1, keys }, &[], &[seed; 64]) else {
            panic!()
        };
        requests.iter().any(|(to, request)| *to == 4 && request[8] == 5)
    };
    assert!(!(1..20).all(picked), "the leaver is not always drawn first");
}

#[test]
fn numbers_go_on_in_a_long_term() {
    let number = |opened, order| chain_side::signer::number(opened, opened / 60 * 8, order);
    assert!(number(101, 8 + (1 << 20)) < number(101 + (60 << 17), (101 + (60 << 17)) / 60 * 8));
    assert_eq!(number(101, 8 + (1 << 20)), Some((101 << 16) + (1 << 20)));
    assert!(number(101, 7).is_none());
}

/// How often coordinator `part` draws each of four holders to give, in 40 moves.
fn draws(part: &mut MoulinRoot, ids: &[[u8; 48]], me: usize) -> [u32; 4] {
    part.enter(false, &[10; 48], ids, &ids[me]);
    let mut drawn = [0; 4];
    for seed in 1..=40 {
        let keys = (0..4).map(|i| moulin_majority::ext::kem_key(&[i; 64])).collect();
        let Progress::Send(requests) = part.start(&Job::Move { order: 1, keys }, &[], &[seed; 64]) else {
            panic!()
        };
        requests.iter().filter(|(_, request)| request[8] == 5).for_each(|(to, _)| drawn[*to] += 1);
    }
    drawn
}

/// Holder 0 keeps a proof back, and shows it to holder 2 in the session of coordinator 1.
#[test]
fn a_late_proof_leaves_no_mark() {
    let ids: Vec<_> = (0..4).map(|i| [i; 48]).collect();
    let mut parts = chain_side::mocks::launch(&ids, 4, false);
    parts.iter_mut().zip(&ids).for_each(|(part, me)| part.enter(true, &[9; 48], &ids, me));
    let mut proof = Vec::new();
    for by in [0, 1] {
        let (mut progress, mut step) = (parts[by].start(&Job::Prove, &[], &[by as u8; 64]), 100 * by as u8);
        while let Progress::Send(requests) = progress {
            progress = Progress::Wait;
            for (to, request) in requests {
                step = step.wrapping_add(1);
                if by == 1 && step == 108 {
                    parts[2].notice(&ids[0], &proof);
                }
                let reply = parts[to].serve(by, &request, &Job::Prove, &[step; 64]).unwrap();
                progress = parts[by].take(to, &reply, &[step; 64]);
            }
        }
        if let (0, Progress::Done(Some(notice))) = (by, progress) {
            proof = notice;
        }
    }
    parts[1].notice(&ids[2], &proof);
    assert!(draws(&mut parts[1], &ids, 1).iter().all(|drawn| (10..40).contains(drawn)));
}

#[test]
fn a_coordinator_that_restarts_waits_for_its_next_window() {
    let mut world = world(4, 4);
    let seen = tap(&mut world, 0);
    world.run(3);
    world.restart(0);
    seen.borrow_mut().clear();
    world.run(50);
    assert!(!seen.borrow().iter().any(|message| matches!(message, Message::RootRequest { .. })));
    world.run(100);
    assert_rooted(&world);
}

#[test]
fn nobody_enrols_in_the_first_term() {
    let ids: Vec<_> = (0..4).map(|i| [i; 48]).collect();
    for first in [true, false] {
        let mut part = chain_side::mocks::launch(&ids, 4, false).remove(1);
        part.enter(first, &[10; 48], &ids, &ids[1]);
        assert_eq!(part.upkeep(), Some(Upkeep::Prove));
        assert_eq!(part.enrol(9, &[9; 64]).is_none(), first);
    }
}

/// Two moves are proved, and members enrol for a third before they see a proof.
#[test]
fn a_proof_ends_the_enrolments_of_its_term() {
    let (mut world, mut part) = puppet();
    let mut proof = Vec::new();
    for order in [9, 10] {
        let list = call(&mut world, &mut part, order);
        assert!(moves(&mut world, &mut part, order, &list));
        let end = world.session(1, &mut part, 1, &Message::Prove { window: 1 }, &Job::Prove);
        let Progress::Done(Some(body)) = end else { panic!("the record is proved") };
        proof = body;
    }
    let list = call(&mut world, &mut part, 11);
    assert_eq!(list.len(), 4);
    part.notice(&world.ids[1], &proof);
    (0..world.n).for_each(|to| world.inject(1, to, &Message::Notice { body: proof.clone() }));
    world.wait(110);
    assert!(!moves(&mut world, &mut part, 11, &list));
}

#[test]
fn empty_replies_stretch_no_round() {
    let mut world = world(7, 7);
    for silent in [2, 5] {
        world.faults.insert(silent, Box::new(|_, _, _| None));
    }
    let block = std::mem::take(&mut world.block);
    for _ in 0..200 {
        let window = (world.chain.len() as u64 - 1) / 60;
        for _ in 0..block {
            // Sent a little earlier, so that it comes first in each millisecond.
            world.delay += 1;
            (0..7).for_each(|to| world.inject(2, to, &Message::RootReply { window, body: Vec::new() }));
            world.delay -= 1;
            world.wait(1);
        }
        world.run(1);
    }
    assert_rooted(&world);
}

#[test]
fn nobody_takes_a_share_from_a_record_with_no_proof() {
    let ids: Vec<_> = (0..4).map(|i| [i; 48]).collect();
    let mut parts = chain_side::mocks::launch(&ids, 4, false);
    (0..4).for_each(|i| parts[i].enter(false, &[9; 48], &ids, &ids[i]));
    let keys = (0..4).map(|i| parts[i].enrol(9, &[i as u8; 64]).unwrap()).collect();
    let job = Job::Move { order: 9, keys };
    let Progress::Send(requests) = parts[0].start(&job, &[], &[1; 64]) else { panic!("the move starts") };
    for (to, request) in requests {
        assert!(parts[to].serve(0, &request, &job, &[2; 64]).is_none_or(|reply| reply.len() < 30));
    }
    // The result of a replay ends a session whose state is gone.
    assert!(matches!(parts[0].found(chain_side::Done::new(()), &[1; 64]), Progress::Wait));
    assert!(matches!(parts[1].found(chain_side::Done::new(()), &[1; 64]), Progress::Failed));
}

/// The salts of a batch rest on the lasting secret, so it must differ after a restart that repeats the coins.
#[test]
fn the_lasting_secret_moves_on_at_each_batch() {
    let ids: Vec<_> = (0..4).map(|i| [i; 48]).collect();
    let old = chain_side::mocks::launch(&ids, 4, false).remove(0);
    let disk = Arc::new(Mutex::new(Vec::new()));
    let copy = disk.clone();
    let store = move |state: &[u8]| *copy.lock().unwrap() = state.to_vec();
    let mut part = MoulinRoot::new(old.public(), false, &[1; 64], Box::new(store));
    part.load(&old.state()).unwrap();
    part.enter(true, &[8; 48], &ids, &ids[0]);
    assert!(matches!(part.start(&Job::Prove, &[], &[1; 64]), Progress::Send(_)));
    assert_ne!(disk.lock().unwrap()[8..72], old.state()[8..72]);
}

/// A part on the state of another, with its disk.
fn on_disk(old: &MoulinRoot, state: &[u8]) -> (MoulinRoot, Arc<Mutex<Vec<u8>>>) {
    let disk = Arc::new(Mutex::new(state.to_vec()));
    let copy = disk.clone();
    let store = move |state: &[u8]| *copy.lock().unwrap() = state.to_vec();
    let mut part = MoulinRoot::new(old.public(), false, &[1; 64], Box::new(store));
    part.load(state).unwrap();
    (part, disk)
}

/// A coordinator repeats its request while the coins repeat, also across a restart of the party.
#[test]
fn a_repeated_request_draws_other_seeds() {
    let ids: Vec<_> = (0..4).map(|i| [i; 48]).collect();
    let mut parts = chain_side::mocks::launch(&ids, 4, false);
    parts[0].enter(true, &[9; 48], &ids, &ids[0]);
    let Progress::Send(requests) = parts[0].start(&Job::Prove, &[3], &[1; 64]) else {
        panic!("a batch starts")
    };
    let request = &requests.iter().find(|(to, _)| *to == 1).unwrap().1;
    let serve = |part: &mut MoulinRoot| {
        part.enter(true, &[9; 48], &ids, &ids[1]);
        part.serve(0, request, &Job::Prove, &[0; 64]).unwrap()
    };
    let (mut part, disk) = on_disk(&parts[1], &parts[1].state());
    let first = serve(&mut part);
    let state = disk.lock().unwrap().clone();
    let (again, restarted) = (serve(&mut part), serve(&mut on_disk(&part, &state).0));
    assert!(first[8] == 1 && again[8] == 1 && restarted[8] == 1);
    assert!(first != again && first != restarted);
}

/// With coins that are stuck at zero, the seed of an enrolled key is not the lasting secret after the proof.
#[test]
fn the_uses_of_the_lasting_secret_stand_apart() {
    let ids: Vec<_> = (0..4).map(|i| [i; 48]).collect();
    let mut parts = chain_side::mocks::launch(&ids, 4, false);
    let run = |parts: &mut Vec<MoulinRoot>, job: &Job| {
        let (mut progress, mut step) = (parts[0].start(job, &[], &[1; 64]), 1);
        while let Progress::Send(requests) = progress {
            progress = Progress::Wait;
            for (to, request) in requests {
                step += 1;
                let reply = parts[to].serve(0, &request, job, &[step; 64]).unwrap();
                progress = parts[0].take(to, &reply, &[step; 64]);
            }
        }
        progress
    };
    (0..4).for_each(|i| parts[i].enter(true, &[8; 48], &ids, &ids[i]));
    let Progress::Done(Some(notice)) = run(&mut parts, &Job::Prove) else { panic!("a proof") };
    (0..4).for_each(|i| drop(parts[i].notice(&ids[0], &notice)));
    (0..4).for_each(|i| parts[i].enter(false, &[9; 48], &ids, &ids[i]));
    let keys: Vec<_> = (0..4).map(|i| parts[i].enrol(9, &[0; 64]).unwrap()).collect();
    let mut idle = on_disk(&parts[1], &parts[1].state()).0;
    assert!(matches!(run(&mut parts, &Job::Move { order: 9, keys: keys.clone() }), Progress::Done(None)));
    let Progress::Done(Some(notice)) = run(&mut parts, &Job::Prove) else { panic!("a proof") };
    assert!(idle.notice(&ids[0], &notice).is_some());
    assert!(moulin_majority::ext::kem_key(idle.state()[8..72].try_into().unwrap()) != keys[1]);
}

/// After a move, party 0 asks for a proof and runs the session on the old sharing, with the claim of the new record.
#[test]
fn a_record_is_proved_on_its_own_sharing_alone() {
    let ids: Vec<_> = (0..4).map(|i| [i; 48]).collect();
    let mut parts = chain_side::mocks::launch(&ids, 4, false);
    let run = |parts: &mut Vec<MoulinRoot>, own: &Job, shown: &Job| {
        let (mut progress, mut step) = (parts[0].start(own, &[], &[1; 64]), 1);
        while let Progress::Send(requests) = progress {
            progress = Progress::Wait;
            for (to, request) in requests {
                step += 1;
                let reply =
                    parts[to].serve(0, &request, if to == 0 { own } else { shown }, &[step; 64]).unwrap();
                progress = parts[0].take(to, &reply, &[step; 64]);
            }
        }
        progress
    };
    (0..4).for_each(|i| parts[i].enter(true, &[8; 48], &ids, &ids[i]));
    let Progress::Done(Some(notice)) = run(&mut parts, &Job::Prove, &Job::Prove) else { panic!("a proof") };
    (0..4).for_each(|i| drop(parts[i].notice(&ids[0], &notice)));
    (0..4).for_each(|i| parts[i].enter(false, &[9; 48], &ids, &ids[i]));
    let moves = Job::Move { order: 9, keys: (0..4).map(|i| parts[i].enrol(9, &[0; 64]).unwrap()).collect() };
    assert!(matches!(run(&mut parts, &moves, &moves), Progress::Done(None)));
    // The twins: the new sharing proves its record, and the old one signs these bytes where all approve them.
    let Progress::Done(Some(notice)) = run(&mut parts, &Job::Prove, &Job::Prove) else { panic!("a proof") };
    let mut digest = [0; 48];
    mldsa::Xof::labelled(b"side-signer/record").with(&notice[3309..]).finish().squeeze(&mut digest);
    let claim = [&b"side-signer/holds"[..], &digest].concat();
    assert_verifies(&parts[0].public(), b"", &claim, &notice[..3309]);
    let signs = Job::Sign(claim);
    assert!(matches!(run(&mut parts, &signs, &signs), Progress::Signed(_)));
    assert!(matches!(run(&mut parts, &signs, &Job::Prove), Progress::Failed));
}
