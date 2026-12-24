//! Deliveries that mix steps, copies and second posts.
mod common;
use common::*;
use harness::seed::Seeds;
use varve::deal::{Frame, Sharing};
use varve::hash::DIGEST;
use varve::session::{phase_seed, process_seed};
use varve::setup::set_bytes;
use varve::source::Source;
use varve::{Abort, Carry, Plan, Table, count, ext, field, log};
use varve_keys::{End, Member, Step, certified, secret};

const TIMELY: Plan = Plan { views: 1, spare: 0, first: 1, every: 1, count: 1, timely: true };
const OTHER: Plan = Plan { timely: false, ..TIMELY };

fn members(world: &World, table: &Table) -> Vec<Member> {
    let new =
        |(j, carry): (u16, Option<Carry>)| Member::new(&world.setup, j, table, carry.unwrap()).ok().unwrap();
    (1..).zip(prepare(world, &[]).1).map(new).collect()
}
fn step(world: &World, members: &mut [Member], replies: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let next = |(j, m): (u16, &mut Member)| m.round(&world.setup, world.of(j), &log::deliver(replies, j));
    (1..).zip(members).map(next).collect::<Result<_, _>>().unwrap()
}
/// Each member is shown its own post alone.
fn alone(world: &World, members: &mut [Member], replies: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let next = |(j, m): (u16, &mut Member)| {
        let mut own = vec![Vec::new(); replies.len()];
        own[j as usize - 1] = replies[j as usize - 1].clone();
        m.round(&world.setup, world.of(j), &log::deliver(&own, j)).unwrap()
    };
    (1..).zip(members).map(next).collect()
}
fn entries(list: &[(u16, &Vec<u8>)], reader: u16) -> Vec<u8> {
    let mut out = Vec::new();
    for (sender, reply) in list {
        let (signed, part) = log::cut(reply, reader).unwrap();
        log::entry(*sender, &reply[signed.from..signed.to], &reply[part.from..part.to], &mut out);
    }
    out
}
fn all_of(rounds: &[&Vec<Vec<u8>>], reader: u16) -> Vec<u8> {
    rounds.iter().flat_map(|r| log::deliver(r, reader)).collect()
}

/// Why no batch runs twice: honest party 3 starts again on its old fresh bytes, and signs void and then go.
/// Corrupt party 4 then reads a sealed message with no vote.
#[test]
fn a_restart_on_old_fresh_bytes_shows_the_secret() {
    let world = World::new(4, OTHER, Seeds::Fixed("mixed"));
    let setup = &world.setup;
    let table = prepare(&world, &[]).0;
    let mut m = members(&world, &table);
    let mut again = members(&world, &table).swap_remove(2);
    let base = m[0].posted().1;
    let go = |x: &mut Member, j: u16, read: &[u8]| x.round(setup, world.of(j), read).unwrap();
    let joins = step(&world, &mut m, &[]);
    let deals = step(&world, &mut m, &joins);
    let bid = m[0].posted().1;
    let states = step(&world, &mut m, &deals);
    let slices = step(&world, &mut m, &states);
    let counted = m[0].posted().1;
    let mut lie = Draft::of(4, counted, &slices[3]);
    bump(&mut lie.parts[0], 0);
    let lie = lie.seal(&world);
    let mut results = Vec::new();
    for j in 1..5u16 {
        let last = if j == 1 { &lie } else { &slices[3] };
        let read = entries(&[(1, &slices[0]), (2, &slices[1]), (3, &slices[2]), (4, last)], j);
        results.push(go(&mut m[j as usize - 1], j, &read));
    }
    let mut bad = Draft::of(4, counted, &results[3]);
    bump(&mut bad.body[DIGEST..], 0);
    let bad = bad.seal(&world);
    let with =
        |last: &Vec<u8>, j| entries(&[(1, &results[0]), (2, &results[1]), (3, &results[2]), (4, last)], j);
    let (v1, v3) = (go(&mut m[0], 1, &with(&bad, 1)), go(&mut m[2], 3, &with(&bad, 3)));
    let v4 = Draft { sender: 4, step: Step::Decide as u8, context: base, body: vec![], parts: vec![] }
        .seal(&world);
    let shown = go(&mut m[0], 1, &entries(&[(1, &v1), (3, &v3), (4, &v4)], 1));
    assert_eq!(m[0].posted().0, Some(Step::Reveal));
    // Party 3 crashes after its void, and starts again with the same coins.
    go(&mut again, 3, &[]);
    for round in [&joins, &deals, &states, &slices] {
        go(&mut again, 3, &log::deliver(round, 3));
    }
    m[2] = again;
    let mut replies = vec![Vec::new(); 4];
    for j in 2..5u16 {
        replies[j as usize - 1] = go(&mut m[j as usize - 1], j, &with(&results[3], j));
    }
    while m[1].posted().0 != Some(Step::Show) {
        let mut next = vec![Vec::new(); 4];
        for j in 2..5u16 {
            next[j as usize - 1] = go(&mut m[j as usize - 1], j, &log::deliver(&replies, j));
        }
        replies = next;
    }
    let Ok(End::Keys(keys, proof)) = m[1].finish(setup, &log::deliver(&replies, 2)) else { panic!("keys") };
    assert!(certified(setup, &table.root(), &keys.root(), &proof));
    // What party 4 computes from its own seed, the seed that party 1 showed and the log.
    let one: [u8; 32] = Draft::of(1, base, &shown).body.try_into().unwrap();
    let four = phase_seed(&process_seed(world.of(4), 4, &world.fresh[3], &setup.sid), 4, &setup.sid);
    assert_eq!(base, varve_keys::hash::batch(&table.root(), 1, &set_bytes(&[])));
    let seed = |j: u16| {
        if j == 1 { Source::new(&one, 1, &base) } else { Source::new(&four.under(&base).key(8, 0), 4, &base) }
    };
    let (len, zeros) = ((secret::SQUARES + secret::DIGITS).div_ceil(3), secret::SQUARES.div_ceil(3));
    let sharings =
        vec![Sharing { degree: 1, len, zero: false }, Sharing { degree: 2, len: zeros, zero: true }];
    let eks = (1..5).map(|j| Draft::of(j, base, &joins[j as usize - 1]).body).collect();
    let frame = Frame { run: bid, n: 4, members: vec![1, 2, 3, 4], keys: eks, sharings };
    let point = |i: u16, j: u16| {
        if i == j {
            let bound = seed(j).under(&bid);
            return frame.deal(j, &[bound.values(4, 0, len), Default::default()], &bound).unwrap().own[0]
                .to_vec();
        }
        let d = Draft::of(i, bid, &deals[i as usize - 1]);
        let digests: Vec<_> = d.parts.iter().map(|p| log::part_digest(p)).collect();
        let dk = ext::kem_expanded(&count::kem_seed(&seed(j)));
        frame.receive(i, j, &digests, &frame.sums(&d.body).unwrap(), &dk, &d.parts[j as usize - 1]).unwrap()
            [0]
        .to_vec()
    };
    let extracted = |j: u16| {
        let rows: Vec<_> = (1..5).map(|i| point(i, j)).collect();
        let row = |powers: &[u16; 4]| field::combine(powers, &rows, &[0, 1, 2, 3], 0, len);
        [[1; 4], [1, 2, 3, 4], [1, 4, 9, 16]].iter().flat_map(row).collect::<Vec<_>>()
    };
    let a = field::through(&[1, 4], &[extracted(1), extracted(4)], 3 * len, 0);
    let squares: Vec<_> = a.iter().map(|&x| field::mul(x, x)).collect();
    let both = secret::secret(&a, &squares, &secret::inverse_roots()).unwrap();
    let key = keys.keys[0].as_ref().unwrap();
    let sealed = key.seal(&world.setup, b"", &[3; 32], 0, &[4; 32]).unwrap();
    let read = key.open(&secret::pack(&both[..1024])).and_then(|o| o.unseal(b"", &sealed));
    assert_eq!(read, Some([3; 32]));
}

/// Party 2 complains falsely. Party 4 gets the statements together with the voids.
#[test]
fn one_late_delivery_does_not_split_the_named() {
    let world = World::new(4, OTHER, Seeds::Fixed("mixed"));
    let table = prepare(&world, &[]).0;
    let mut m = members(&world, &table);
    let joins = step(&world, &mut m, &[]);
    let deals = step(&world, &mut m, &joins);
    let mut states = step(&world, &mut m, &deals);
    let mut lie = Draft::of(2, m[1].posted().1, &states[1]);
    lie.body[0] = count::COMPLAINT;
    states[1] = lie.seal(&world);
    let mut voids = step(&world, &mut m[..3], &states);
    voids.push(Vec::new());
    assert_eq!(m[3].round(&world.setup, world.of(4), &[]).err(), Some(Abort::TooFew));
    let mut seeds = step(&world, &mut m[..3], &voids);
    let late = all_of(&[&joins, &deals, &states, &voids], 4);
    m[3].round(&world.setup, world.of(4), &late).unwrap();
    seeds.push(m[3].round(&world.setup, world.of(4), &late).unwrap());
    let mut sets = Vec::new();
    for j in [1u16, 3, 4] {
        let all = all_of(&[&joins, &deals, &states, &voids, &seeds], j);
        let Ok(End::Void { carry, .. }) = m[j as usize - 1].finish(&world.setup, &all) else { panic!() };
        sets.push((carry.batch(), carry.faulty().to_vec()));
    }
    assert_eq!(sets, vec![(2, vec![2]); 3]);
}

/// A post comes without its part, and then again with it.
#[test]
fn a_part_that_comes_later_ends_the_wait() {
    let world = World::new(4, OTHER, Seeds::Fixed("mixed"));
    let table = prepare(&world, &[]).0;
    let mut m = members(&world, &table);
    let joins = step(&world, &mut m, &[]);
    let deals = step(&world, &mut m, &joins);
    let (signed, _) = log::cut(&deals[1], 1).unwrap();
    let mut read = Vec::new();
    log::entry(2, &deals[1][signed.from..signed.to], &[], &mut read);
    assert_eq!(m[0].round(&world.setup, world.of(1), &read).err(), Some(Abort::TooFew));
    read.extend(log::deliver(&deals, 1));
    assert_eq!(m[0].round(&world.setup, world.of(1), &read).err(), None);
}

/// Party 6 voids the batch, and party 7 posts twice, at once or beside the seeds. All name party 7 first.
#[test]
fn a_double_post_names_its_maker_at_each_step() {
    let world = World::new(7, TIMELY, Seeds::Fixed("mixed"));
    let table = prepare(&world, &[]).0;
    for twice in Step::Join as u8..=Step::Decide as u8 {
        for late in [false, true] {
            let mut m = members(&world, &table);
            let (mut log, mut second) = (Vec::new(), vec![Vec::new(); 7]);
            let whole = |log: &[Vec<Vec<u8>>], j| all_of(&log.iter().collect::<Vec<_>>(), j);
            while m[0].posted().0 != Some(Step::Reveal) {
                let next = |(j, x): (u16, &mut Member)| x.round(&world.setup, world.of(j), &whole(&log, j));
                let mut posts: Vec<_> = (1..).zip(&mut m).map(next).collect::<Result<_, _>>().unwrap();
                if m[0].posted().0 == Some(Step::Spread) {
                    let mut lie = Draft::of(6, m[5].posted().1, &posts[5]);
                    lie.parts.iter_mut().for_each(|part| bump(part, 0));
                    posts[5] = lie.seal(&world);
                }
                if posts[6][4] == twice {
                    let mut other = Draft::of(7, m[6].posted().1, &posts[6]);
                    other.body.push(1);
                    second[6] = other.seal(&world);
                }
                log.push(posts);
                log.extend((!late).then(|| second.clone()));
            }
            log.push(second);
            for (j, x) in (1..6).zip(&mut m) {
                let Ok(End::Void { carry, .. }) = x.finish(&world.setup, &whole(&log, j)) else { panic!() };
                assert_eq!(carry.faulty(), [7], "step {twice}, late {late}, party {j}");
            }
        }
    }
}

/// The first post with a valid signature counts, well formed or not.
#[test]
fn a_signed_post_with_a_false_count_is_the_first() {
    let world = World::new(4, TIMELY, Seeds::Fixed("mixed"));
    let (table, carries) = prepare(&world, &[]);
    let mut m = members(&world, &table);
    let base = m[0].posted().1;
    let joins = step(&world, &mut m, &[]);
    let first = Draft { parts: vec![vec![1]; 3], ..Draft::of(4, base, &joins[3]) }.seal(&world);
    let read = entries(&[(4, &first), (4, &joins[3])], 1);
    let posts = log::read(4, carries[0].as_ref().unwrap().keys(), &base, Step::Join as u8, 1, &read).unwrap();
    assert!(posts[0].twice);
}

/// With waiting on: a liar voids the batch, and each step in turn is late at one reader. All end alike.
#[test]
fn a_liar_and_late_posts_end_in_one_set() {
    let world = World::new(4, OTHER, Seeds::Fixed("mixed"));
    let table = prepare(&world, &[]).0;
    let mut bad = Vec::new();
    for lie in [Step::Join, Step::Deal, Step::State, Step::Spread] {
        for late in Step::Join as u8..=Step::Reveal as u8 {
            let mut all = members(&world, &table);
            let mut ends: Vec<Option<End>> = all.iter().map(|_| None).collect();
            let mut posts: Vec<(usize, u16, Vec<u8>)> = Vec::new();
            for round in 0..30 {
                let mut new = Vec::new();
                for ((j, member), end) in (1..).zip(&mut all).zip(&mut ends) {
                    let mut seen = Vec::new();
                    for (_, sender, reply) in
                        posts.iter().filter(|p| !(j == 4 && p.2[4] == late && round - p.0 < 3))
                    {
                        let (signed, part) = log::cut(reply, j).unwrap();
                        log::entry(
                            *sender,
                            &reply[signed.from..signed.to],
                            &reply[part.from..part.to],
                            &mut seen,
                        );
                    }
                    if !matches!(member.posted().0, Some(Step::Show | Step::Reveal)) {
                        if let Ok(mut reply) = member.round(&world.setup, world.of(j), &seen) {
                            if j == 2 && reply[4] == lie as u8 {
                                let mut d = Draft::of(2, member.posted().1, &reply);
                                match lie {
                                    Step::Join => d.body.fill(255),
                                    Step::Deal => bump(&mut d.body, 0),
                                    Step::State => d.body[0] = count::COMPLAINT,
                                    _ => d.parts.iter_mut().for_each(|p| bump(p, 0)),
                                }
                                reply = d.seal(&world);
                            }
                            new.push((round, j, reply));
                        }
                    } else if end.is_none() {
                        *end = member.finish(&world.setup, &seen).ok();
                    }
                }
                posts.extend(new);
            }
            let sets: Vec<_> = [0, 2, 3]
                .iter()
                .map(|&i| match &ends[i] {
                    Some(End::Void { carry, .. }) => Some(carry.faulty().to_vec()),
                    _ => None,
                })
                .collect();
            assert!(sets.iter().flatten().all(|s| s.iter().all(|&j| j == 2)), "an honest party is left out");
            if !sets.iter().all(|s| *s == Some(vec![2])) {
                bad.push((lie, late, sets));
            }
        }
    }
    assert!(bad.is_empty(), "{bad:?}");
}

/// A member that lacks a cheater's slice follows T goes, and a void member keeps no secret.
#[test]
fn a_member_that_lacks_a_slice_follows_t_goes() {
    let world = World::new(4, OTHER, Seeds::Fixed("mixed"));
    let table = prepare(&world, &[]).0;
    let mut m = members(&world, &table);
    let mut replies = Vec::new();
    while m[0].posted().0 != Some(Step::Spread) {
        replies = step(&world, &mut m, &replies);
    }
    let mut lagging = m.remove(1);
    let slices = entries(&[(1, &replies[0]), (2, &replies[1]), (3, &replies[2])], 2);
    let others = |m: &mut Vec<Member>, read: &Vec<Vec<u8>>| {
        let next =
            |(j, x): (u16, &mut Member)| x.round(&world.setup, world.of(j), &log::deliver(read, j)).unwrap();
        let mut out: Vec<_> = [1, 3, 4].into_iter().zip(m).map(next).collect();
        out.insert(1, Vec::new());
        out
    };
    let results = others(&mut m, &replies);
    let goes = others(&mut m, &results);
    let mut round = |more: &[&Vec<Vec<u8>>]| {
        lagging.round(&world.setup, world.of(2), &[slices.clone(), all_of(more, 2)].concat())
    };
    assert_eq!(round(&[&results]).err(), Some(Abort::TooFew));
    round(&[&results, &goes]).unwrap();
    assert_eq!(lagging.posted().0, Some(Step::Digits));
}

#[test]
fn a_void_member_keeps_no_secret() {
    let world = World::new(4, TIMELY, Seeds::Fixed("mixed"));
    let table = prepare(&world, &[]).0;
    let mut m = members(&world, &table);
    let mut replies = Vec::new();
    while m[0].posted().0 != Some(Step::Gather) {
        replies = step(&world, &mut m, &replies);
    }
    let voids = alone(&world, &mut m, &replies);
    let seeds = step(&world, &mut m, &voids);
    // A call on the old reading replays nothing.
    assert!(matches!(m[0].finish(&world.setup, &log::deliver(&voids, 1)), Err(Abort::TooFew)));
    assert!(!m[0].erased() && m[0].finish(&world.setup, &log::deliver(&seeds, 1)).is_ok() && m[0].erased());
}

/// A join or a statement that names parts is malformed, on either plan, and so is a dealing with a false count.
#[test]
fn parts_at_a_step_that_has_none_void_the_batch() {
    for (plan, step) in [
        (TIMELY, Step::Join),
        (OTHER, Step::Join),
        (TIMELY, Step::State),
        (OTHER, Step::State),
        (OTHER, Step::Deal),
    ] {
        for parts in [0, 3, 4, 5] {
            let world = World::new(4, plan, Seeds::Fixed("mixed"));
            let (table, carries) = prepare(&world, &[]);
            let mut faults = With::change(|d| {
                let hit = d.sender == 2 && d.step == step as u8 && parts > 0;
                if hit {
                    d.parts = vec![Vec::new(); parts];
                }
                hit
            });
            let ends = batch(&mut harness::Meter::new(4), &world, &table, carries, &mut faults);
            assert_eq!(matches!(ends[0], Some(End::Void { .. })), parts > 0, "{step:?} {parts}");
            assert_eq!(matches!(ends[0], Some(End::Keys(..))), parts == 0);
        }
    }
}

/// A second join or decision comes beside the seeds alone.
#[test]
fn a_second_post_in_another_delivery_names_its_maker() {
    for (step_twice, body) in [(Step::Join, ext::kem_key(&[9; 64])), (Step::Decide, vec![1; DIGEST])] {
        let world = World::new(4, TIMELY, Seeds::Fixed("mixed"));
        let table = prepare(&world, &[]).0;
        let mut m = members(&world, &table);
        let base = m[0].posted().1;
        let joins = step(&world, &mut m, &[]);
        let deals = step(&world, &mut m, &joins);
        let states = alone(&world, &mut m, &deals);
        let voids = alone(&world, &mut m, &states);
        let seeds = step(&world, &mut m, &voids);
        let other =
            Draft { sender: 4, step: step_twice as u8, context: base, body, parts: vec![] }.seal(&world);
        let end = m[0].finish(&world.setup, &[log::deliver(&seeds, 1), entries(&[(4, &other)], 1)].concat());
        assert!(matches!(end, Ok(End::Void { named, .. }) if named == [4]));
    }
}

/// On a timely log all readers get a post with too few parts, so that no honest party is left out.
#[test]
fn a_post_with_too_few_parts_reaches_all_readers() {
    for step in Step::Join as u8..Step::Decide as u8 {
        for parts in 1..4 {
            let world = World::new(4, TIMELY, Seeds::Fixed("mixed"));
            let (table, carries) = prepare(&world, &[]);
            let mut faults = With::change(|d| {
                let hit = d.sender == 2 && d.step == step;
                if hit {
                    d.parts = vec![vec![1]; parts];
                }
                hit
            });
            for end in batch(&mut harness::Meter::new(4), &world, &table, carries, &mut faults) {
                match end.unwrap() {
                    End::Void { carry, .. } => assert_eq!(carry.faulty(), [2], "{step} {parts}"),
                    End::Keys(..) => assert_eq!(step, Step::Gather as u8),
                }
            }
        }
    }
}

/// A member forms its matrix only on 2f + 1 points of the digits, and its values of the keys only on 2f + 1 slices.
#[test]
fn an_opening_of_step_8_or_9_needs_2f_plus_1_senders() {
    let world = World::new(4, OTHER, Seeds::Fixed("mixed"));
    let table = prepare(&world, &[]).0;
    let mut m = members(&world, &table);
    let mut replies = Vec::new();
    for last in [Step::Digits, Step::SpreadKeys] {
        while m[0].posted().0 != Some(last) {
            replies = step(&world, &mut m, &replies);
        }
        let two = entries(&[(1, &replies[0]), (2, &replies[1])], 1);
        assert_eq!(m[0].round(&world.setup, world.of(1), &two).err(), Some(Abort::TooFew), "{last:?}");
        assert_eq!(m[0].posted().0, Some(last));
    }
}
