//! Restarts, replays and late posts.
mod common;
use common::*;
use varve::count::COMPLAINT;
use varve::deal::Sharing;
use varve::ext::{self, CAPSULE, VERIFYING};
use varve::hash::DIGEST;
use varve::lab::joins;
use varve::session::process_seed;
use varve::setup::COIN;
use varve::{Done, Member, Step, count, field, log};

fn has_step(reply: &[u8], step: Step) -> bool {
    reply.len() > 4 && reply[4] == step as u8
}

/// Processes that each read the replies of the processes in their list. It gives what each holds at the end.
fn sides(world: &World, processes: &[(u16, [u8; 32], Vec<usize>)]) -> Vec<Option<Done>> {
    let new = |p: &(u16, [u8; 32], Vec<usize>)| Member::at(&world.setup, world.of(p.0), p.0, &p.1);
    let mut members: Vec<_> = processes.iter().map(new).collect();
    let (mut replies, mut done) = (vec![Vec::new(); processes.len()], Vec::new());
    let read = |replies: &[Vec<u8>], p: &(u16, [u8; 32], Vec<usize>)| {
        let mut shown = vec![Vec::new(); world.setup.n];
        p.2.iter().for_each(|&k| shown[processes[k].0 as usize - 1] = replies[k].clone());
        log::deliver(&shown, p.0)
    };
    while members.iter().flatten().all(|m| m.posted().0 != Some(Step::Show)) {
        let mut next = Vec::new();
        for (p, m) in processes.iter().zip(&mut members) {
            let reply =
                m.as_mut().and_then(|m| m.round(&world.setup, world.of(p.0), &read(&replies, p)).ok());
            if reply.is_none() {
                *m = None;
            }
            next.push(reply.unwrap_or_default());
        }
        assert!(members.iter().any(Option::is_some));
        replies = next;
        let shown = processes.iter().filter_map(|p| joins(&world.setup, p.0, &read(&replies, p)));
        world.lists.lock().unwrap().extend(shown);
    }
    for (p, m) in processes.iter().zip(members) {
        done.push(m.and_then(|mut m| m.finish(&world.setup, &read(&replies, p)).ok()));
    }
    done
}

#[test]
fn two_joins_shown_to_two_sides_give_one_table() {
    // Parties 6 and 7 run two processes each. Members 1 to 3 see the first joins, and members 4 and 5 the second.
    let world = small(7);
    let (one, two) = (vec![0, 1, 2, 3, 4, 5, 6], vec![0, 1, 2, 3, 4, 7, 8]);
    let side = |k: usize| if [0, 1, 2, 5, 6].contains(&k) { one.clone() } else { two.clone() };
    let party = |k: usize| if k < 7 { k as u16 + 1 } else { k as u16 - 1 };
    let processes: Vec<_> = (0..9).map(|k| (party(k), [k as u8; 32], side(k))).collect();
    let mut done = sides(&world, &processes);
    assert!(done.split_off(7).iter().chain(&done[3..5]).all(Option::is_none));
    let table = one_table(&world, done, &[1, 2, 3, 6, 7], &all_but(7, &[]));
    assert_eq!(table.head.missing, [4, 5]);
}

#[test]
fn posts_of_another_run_of_the_attempt_count_nowhere() {
    // Party 4 starts anew, so the run changes, while party 1 signs under the same keys in both runs.
    let (world, mut again) = (small(4), small(4));
    again.fresh[3][0] ^= 1;
    let mut old = Vec::new();
    let mut keep = With::nothing();
    keep.show = Box::new(|_, reader, replies| {
        old.extend((reader == 1).then(|| replies[0].clone()));
        None
    });
    run(&world, &[], &mut keep);
    drop(keep);
    assert_eq!(old.len(), 8);
    for post in &old[1..] {
        let mut replay = With::nothing();
        replay.show = Box::new(|_, _, replies| {
            (replies[0].len() > 4 && replies[0][4] == post[4])
                .then(|| [vec![post.clone(), Vec::new()], replies[2..].to_vec()].concat())
        });
        assert!(run(&again, &[], &mut replay).iter().all(Option::is_none));
    }
}

/// If late is set, the post of party 1 at this step comes in the next round, ahead of all others. A post of party 2
/// may be lost, at this step (1) or at the next (2). It gives the dealers of those that end.
fn delayed(world: &World, at: Step, late: bool, lost: Option<usize>) -> Vec<Vec<u16>> {
    let new = |j: u16| Member::at(&world.setup, world.of(j), j, &world.fresh[j as usize - 1]);
    let mut members: Vec<_> = (1..=4).map(new).collect();
    let (mut shown, mut held, mut round) = (vec![Vec::new(); 4], Vec::new(), 0);
    while members.iter().flatten().any(|m| m.posted().0 != Some(Step::Show)) {
        let mut replies = Vec::new();
        for ((j, m), incoming) in (1..).zip(&mut members).zip(&shown) {
            let reply = m.as_mut().and_then(|m| m.round(&world.setup, world.of(j), incoming).ok());
            if reply.is_none() {
                *m = None;
            }
            replies.push(reply.unwrap_or_default());
        }
        let came = [std::mem::take(&mut held)];
        round += (round > 0 || has_step(&replies[2], at)) as usize;
        if late && round == 1 {
            held = std::mem::take(&mut replies[0]);
        }
        if Some(round) == lost {
            replies[1].clear();
        }
        shown = (1..=4).map(|j| [log::deliver(&came, j), log::deliver(&replies, j)].concat()).collect();
    }
    let end = |(m, incoming): (Option<Member>, Vec<u8>)| m?.finish(&world.setup, &incoming).ok();
    members.into_iter().zip(shown).filter_map(end).map(|done| done.table.head.dealers).collect()
}

#[test]
fn a_post_that_comes_a_round_late_counts_as_missing() {
    let world = small(4);
    for at in [Step::Deal, Step::State, Step::Echo, Step::Coin, Step::Spread, Step::Gather] {
        for late in [false, true] {
            // Party 2 misses the same step, which then needs the post of party 1. After Deal and Spread the members go
            // on and must pass over the late post. After the other steps they stop before it comes.
            assert_eq!(delayed(&world, at, late, Some(1)).len(), if late { 0 } else { 4 }, "{at:?}");
            // Party 2 misses no step, or the next one, where the late post must not hide that of party 1.
            let dealers = all_but(4, if late && at == Step::Deal { &[1] } else { &[] });
            assert_eq!(delayed(&world, at, late, None), vec![dealers.clone(); 4], "{at:?}");
            assert_eq!(delayed(&world, at, late, Some(2)), vec![dealers; 4], "{at:?}");
        }
    }
}

#[test]
fn the_session_key_of_an_erased_party_gives_all_seeds() {
    // Party 4 is exposed. Dealer 1 lags after its statement, the rest finish, and party 2 is then corrupted. If
    // its session signing key is still in memory, a complaint opens a second point of dealer 1. This shows why
    // tests/erasure.rs matters: T - 1 corrupt parties and no vote give P(0).
    let world = small(4);
    let setup = &world.setup;
    let new = |j: u16| Member::at(setup, world.of(j), j, &world.fresh[j as usize - 1]).unwrap();
    let mut members: Vec<_> = (1..=4).map(new).collect();
    let mut rounds = vec![vec![Vec::new(); 4]];
    while members[1].posted().0 != Some(Step::Show) {
        let replies = rounds.last().unwrap();
        let next = |(j, m): (u16, &mut Member)| match j == 1 && m.posted().0 == Some(Step::State) {
            true => Vec::new(),
            false => m.round(setup, world.of(j), &log::deliver(replies, j)).unwrap(),
        };
        let replies = (1..).zip(&mut members).map(next).collect();
        rounds.push(replies);
    }
    let table = members.pop().unwrap().finish(setup, &log::deliver(rounds.last().unwrap(), 4)).unwrap().table;
    let (head, run) = (&table.head, table.head.run);
    let mut complaint = Draft::of(2, run, &rounds[3][1]);
    complaint.body[0] = COMPLAINT;
    rounds[3][1] = complaint.seal(&world);
    let answer = members[0].round(setup, world.of(1), &log::deliver(&rounds[3], 1)).unwrap();
    let answer = Draft::of(1, run, &answer).body;

    let shown = log::deliver(&rounds[1], 4);
    world.lists.lock().unwrap().extend(joins(setup, 4, &shown));
    let posts = log::read(4, &setup.keys, &setup.sid, Step::Join as u8, 4, &shown).unwrap();
    let mut frame = count::frame(4, &setup.sid, 2 * VERIFYING, &posts, &shown);
    frame.sharings.push(Sharing { degree: 1, len: setup.plan.pairs_len() + COIN, zero: false });
    let dealt = Draft::of(1, run, &rounds[2][0]);
    let digests: Vec<_> = dealt.parts.iter().map(|part| log::part_digest(part)).collect();
    let sums = frame.sums(&dealt.body).unwrap();
    let dk = ext::kem_expanded(&count::kem_seed(&process_seed(world.of(4), 4, &world.fresh[3], &setup.sid)));
    let at_2 =
        frame.reopen(1, 2, &digests, &sums, &answer[1..33].try_into().unwrap(), &answer[37..]).unwrap();
    let at_4 = frame.receive(1, 4, &digests, &sums, &dk, &dealt.parts[3]).unwrap();
    let pads = field::through(&[2, 4], &[at_2[0].to_vec(), at_4[0].to_vec()], setup.plan.pairs_len(), 0);
    for row in &table.rows {
        let (at, len) = (setup.plan.pad_at(row.u), setup.plan.pad_len(row.u));
        let field = |j: u16| field_of(&world, &table, j, row.u).unwrap();
        let point = |j: u16| row.check(setup, head, row.u as u64, j, &field(j)).unwrap();
        let stolen = field::through(&[1, 2, 4], &[pads[at..at + len].to_vec(), point(2), point(4)], len, 0);
        assert_eq!(
            Some(stolen),
            row.open(setup, head, row.u as u64, &[1, 2, 3], &[field(1), field(2), field(3)])
        );
    }
}

#[test]
fn a_member_past_the_echo_keeps_its_tails_when_later_posts_are_late() {
    for step in [Step::State, Step::Gather, Step::Show] {
        let world = small(4);
        let new = |j: u16| Member::at(&world.setup, world.of(j), j, &world.fresh[j as usize - 1]).unwrap();
        let mut members: Vec<_> = (1..=4).map(new).collect();
        let mut replies = vec![Vec::new(); 4];
        while !has_step(&replies[0], step) {
            let next =
                |(j, m): (u16, &mut Member)| m.round(&world.setup, world.of(j), &log::deliver(&replies, j));
            replies = (1..).zip(&mut members).map(next).collect::<Result<_, _>>().unwrap();
        }
        let (mut member, short) = (members.swap_remove(0), log::deliver(&replies[..2], 1));
        if step == Step::Show {
            assert!(member.table().is_some() && member.finish(&world.setup, &short).is_err());
            assert!(members[1].finish(&world.setup, &short).is_err());
            assert!(members[1].finish(&world.setup, &log::deliver(&replies, 2)).is_ok());
        } else {
            assert!(member.round(&world.setup, world.of(1), &short).is_err());
        }
        assert_eq!(member.take_carry().unwrap().tails().is_empty(), step == Step::State);
    }
}

#[test]
fn a_process_refuses_a_roster_with_another_signature_key() {
    for (change, deals) in [(false, true), (true, false)] {
        let world = small(4);
        let mut dealt = false;
        let mut faults = With::change(|d| {
            dealt |= d.sender == 1 && d.step == Step::Deal as u8;
            let hit = change && d.sender == 1 && d.step == Step::Join as u8;
            if hit {
                d.body[CAPSULE..CAPSULE + VERIFYING].copy_from_slice(&ext::phase_pair(&[1; 32]).unwrap().1);
            }
            hit
        });
        run(&world, &[], &mut faults);
        drop(faults);
        assert_eq!(dealt, deals);
    }
}

fn upto(world: &World, step: Step) -> (Vec<Member>, Vec<Vec<u8>>) {
    let n = world.setup.n;
    let new = |j: u16| Member::at(&world.setup, world.of(j), j, &world.fresh[j as usize - 1]).unwrap();
    let mut members: Vec<_> = (1..=n as u16).map(new).collect();
    let mut replies = vec![Vec::new(); n];
    while !has_step(&replies[0], step) {
        let next =
            |(j, m): (u16, &mut Member)| m.round(&world.setup, world.of(j), &log::deliver(&replies, j));
        replies = (1..).zip(&mut members).map(next).collect::<Result<_, _>>().unwrap();
    }
    (members, replies)
}

#[test]
fn a_member_past_the_echo_keeps_its_tails_when_coin_posts_are_late() {
    let world = small(4);
    let (mut members, replies) = upto(&world, Step::Coin);
    let mut member = members.remove(0);
    assert!(member.round(&world.setup, world.of(1), &log::deliver(&replies[..2], 1)).is_err());
    // The others go on and certify.
    let mut replies = replies;
    while members[0].posted().0 != Some(Step::Show) {
        let next = |(j, m): (u16, &mut Member)| {
            m.round(&world.setup, world.of(j), &log::deliver(&replies, j)).unwrap()
        };
        replies = std::iter::once(Vec::new()).chain((2..).zip(&mut members).map(next)).collect();
    }
    assert!(members[0].finish(&world.setup, &log::deliver(&replies, 2)).is_ok(), "the others certify");
    assert!(!member.take_carry().unwrap().tails().is_empty(), "no tails past the echo");
}

#[test]
fn a_part_that_comes_later_with_the_same_post_is_read() {
    let world = small(4);
    let post = Draft { sender: 2, step: 1, context: [0; DIGEST], body: vec![5], parts: vec![vec![1]; 4] }
        .seal(&world);
    let size = |at: usize| u32::from_le_bytes(post[at..at + 4].try_into().unwrap()) as usize;
    let end = 8 + size(0) + size(4 + size(0));
    let mut incoming = Vec::new();
    log::entry(2, &post[..end], &[1], &mut incoming);
    let posts = log::read(4, &world.setup.keys, &[0; DIGEST], 1, 1, &incoming).unwrap();
    assert!(posts[0].part.is_some(), "control");
    let mut incoming = Vec::new();
    log::entry(2, &post[..end], &[], &mut incoming);
    log::entry(2, &post[..end], &[1], &mut incoming);
    let posts = log::read(4, &world.setup.keys, &[0; DIGEST], 1, 1, &incoming).unwrap();
    assert!(posts[0].part.is_some(), "the bare copy hides the whole one");
}

#[test]
fn the_first_signed_post_counts_well_formed_or_not() {
    let world = small(4);
    let seal = |parts: usize, body: u8| {
        let mut replies = vec![Vec::new(); 2];
        replies[1] =
            Draft { sender: 2, step: 1, context: [0; DIGEST], body: vec![body], parts: vec![vec![1]; parts] }
                .seal(&world);
        log::deliver(&replies, 1)
    };
    let incoming = [seal(3, 1), seal(0, 2)].concat();
    let posts = log::read(4, &world.setup.keys, &[0; DIGEST], 1, 1, &incoming).unwrap();
    assert!(
        posts[0].twice && posts[0].body.from == posts[0].body.to && log::count(&posts, &incoming, &[]) == 0
    );
}

#[test]
fn short_deliveries_of_join_echo_coin_and_gather_take_a_second_call() {
    for step in [Step::Join, Step::Echo, Step::Coin, Step::Gather] {
        let world = small(4);
        let (mut members, replies) = upto(&world, step);
        assert!(members[0].round(&world.setup, world.of(1), &log::deliver(&replies[..2], 1)).is_err());
        assert!(members[0].round(&world.setup, world.of(1), &log::deliver(&replies, 1)).is_ok());
    }
}

#[test]
fn a_short_delivery_of_spreads_gives_an_empty_post() {
    let world = small(4);
    for count in [2, 3] {
        let (mut members, replies) = upto(&world, Step::Spread);
        let reply = members[0].round(&world.setup, world.of(1), &log::deliver(&replies[..count], 1)).unwrap();
        assert_eq!(Draft::of(1, [0; DIGEST], &reply).body.is_empty(), count == 2);
        assert!(members[0].erased());
    }
}

#[test]
fn a_post_with_too_few_parts_is_the_first_for_all_readers() {
    let world = small(4);
    let post = |parts| Draft {
        sender: 1,
        step: 1,
        context: [0; DIGEST],
        body: vec![5],
        parts: vec![vec![1]; parts],
    };
    for (first, malformed) in [(0, false), (1, true), (3, true)] {
        for reader in 1..=4 {
            let both = [first, 0].map(|parts| log::deliver(&[post(parts).seal(&world)], reader)).concat();
            let posts = log::read(4, &world.setup.keys, &[0; DIGEST], 1, reader, &both).unwrap();
            assert_eq!((posts[0].twice, posts[0].body.from == posts[0].body.to), (malformed, malformed));
        }
    }
}

#[test]
fn a_member_shows_no_point_of_the_coin_on_f_plus_one_echoes() {
    // Party 1 is corrupt and deals nothing. If party 4 showed its point on two echoes, party 1 would know the coin
    // before it posts its file, and could move its offsets so that two quorums open two seeds.
    let world = small(4);
    let new = |j: u16| Member::at(&world.setup, world.of(j), j, &world.fresh[j as usize - 1]).unwrap();
    let go = |m: &mut Member, j: u16, replies: &[Vec<u8>]| {
        m.round(&world.setup, world.of(j), &log::deliver(replies, j))
    };
    let mut members: Vec<_> = (1..=4).map(new).collect();
    let mut posts = vec![Vec::new(); 4];
    for round in 0..4 {
        if round == 2 {
            posts[0].clear();
        }
        posts = (1..).zip(&mut members).map(|(j, m)| go(m, j, &posts).unwrap()).collect();
    }
    posts[0].clear();
    let echoes: Vec<_> = (1..).zip(&mut members).map(|(j, m)| go(m, j, &posts).unwrap()).collect();
    assert!(has_step(&echoes[3], Step::Echo));
    let two = [echoes[0].clone(), Vec::new(), Vec::new(), echoes[3].clone()];
    assert!(go(&mut members[3], 4, &two).is_err());
    let three = [echoes[0].clone(), Vec::new(), echoes[2].clone(), echoes[3].clone()];
    assert!(has_step(&go(&mut members[2], 3, &three).unwrap(), Step::Coin));
}
