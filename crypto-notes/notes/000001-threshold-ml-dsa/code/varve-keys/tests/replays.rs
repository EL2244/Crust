//! Late posts, replays and equivocation, with and without a timely log.
mod common;
use common::*;
use harness::Meter;
use harness::seed::Seeds;
use varve::field::{self, P, add, inverse, mul, sub};
use varve::open::packed;
use varve::{Abort, Carry, Plan, Table, ext, lab, log};
use varve_keys::ring::{self, VECTOR};
use varve_keys::{End, Key, Member, Step, certified, hash, secret};

const TIMELY: Plan = Plan { views: 1, spare: 0, first: 1, every: 1, count: 1, timely: true };
const OTHER: Plan = Plan { timely: false, ..TIMELY };

fn at(replies: &[Vec<u8>], step: Step) -> bool {
    replies.iter().any(|r| r.get(4) == Some(&(step as u8)))
}

fn without(replies: &[Vec<u8>], senders: &[u16]) -> Vec<Vec<u8>> {
    let mut out = replies.to_vec();
    senders.iter().for_each(|&j| out[j as usize - 1].clear());
    out
}

fn members(world: &World, table: &Table, batch: usize, faulty: &[u16]) -> Vec<Member> {
    let new = |(j, carry): (u16, Option<Carry>)| {
        let carry = lab::renamed(carry.unwrap(), world.setup.sid, table.head.run);
        let carry = lab::rewound(carry, batch, faulty);
        Member::new(&world.setup, j, table, carry).ok()
    };
    (1..).zip(prepare(world, &[]).1).filter_map(new).collect()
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

/// Step 7: on T voids each party posts its seed. Party 6 lies to reader 5, and each reader but 1 misses two
/// results of others. So 1 signs go and six parties sign void.
#[test]
fn a_party_that_signed_go_shows_its_seed_on_t_voids() {
    let world = World::new(7, TIMELY, Seeds::Fixed("replays"));
    let (table, carries) = prepare(&world, &[]);
    let mut faults = With::change(|d| {
        let hit = d.sender == 6 && d.step == Step::Spread as u8;
        if hit {
            bump(&mut d.parts[4], 0);
        }
        hit
    });
    faults.show = Box::new(|_, reader, replies| {
        let late = [6, 7].map(|j| if j == reader { 1 } else { j });
        (at(replies, Step::Gather) && reader != 1).then(|| without(replies, &late))
    });
    let ends = batch(&mut Meter::new(7), &world, &table, carries, &mut faults);
    let Some(End::Void { named, silent, .. }) = &ends[1] else { panic!("the batch is void") };
    assert_eq!((&named[..], &silent[..], ends[0].is_some()), (&[6][..], &[][..], true));
}

/// Posts in their order, each with its round and its sender.
type Posts = Vec<(usize, u16, Vec<u8>)>;

/// Runs one batch on a log that keeps all posts. late says whether a reader does not yet see a post, by its
/// reader, sender, step and age in rounds. A member that lacks posts is called again.
fn patient(world: &World, late: impl Fn(u16, u16, u8, usize) -> bool) -> (Vec<Option<End>>, Posts) {
    let table = prepare(world, &[]).0;
    let mut all = members(world, &table, 1, &[]);
    let mut ends: Vec<Option<End>> = all.iter().map(|_| None).collect();
    let mut posts = Posts::new();
    for round in 0..30 {
        let mut new = Vec::new();
        for ((j, member), end) in (1..).zip(&mut all).zip(&mut ends) {
            let mut seen = Vec::new();
            for (at, sender, reply) in posts.iter().filter(|p| !late(j, p.1, p.2[4], round - p.0)) {
                let (signed, part) = log::cut(reply, j).unwrap_or_else(|| panic!("a post of round {at}"));
                log::entry(*sender, &reply[signed.from..signed.to], &reply[part.from..part.to], &mut seen);
            }
            if !matches!(member.posted().0, Some(Step::Show | Step::Reveal)) {
                match member.round(&world.setup, world.of(j), &seen) {
                    Ok(reply) => new.push((round, j, reply)),
                    Err(abort) => assert_eq!(abort, Abort::TooFew),
                }
            } else if end.is_none() {
                *end = member.finish(&world.setup, &seen).ok();
            }
        }
        posts.extend(new);
    }
    (ends, posts)
}

fn all_keys((ends, _): &(Vec<Option<End>>, Posts)) -> bool {
    ends.iter().all(|end| matches!(end, Some(End::Keys(..))))
}

/// With no timely log a member waits for a late post, at each step. Under the other plan the batch is void.
#[test]
fn late_posts_do_not_end_the_phase() {
    let world = World::new(4, OTHER, Seeds::Fixed("replays"));
    for step in Step::Join as u8..=Step::Show as u8 {
        assert!(all_keys(&patient(&world, |j, sender, s, age| j == 2
            && sender >= 3
            && s == step
            && age < 3)));
        assert!(all_keys(&patient(&world, |_, sender, s, age| sender == 4 && s == step && age < 3)));
        assert!(all_keys(&patient(&world, |j, sender, s, age| sender != j
            && sender >= 2
            && s == step
            && age < 3)));
    }
    let world = World::new(4, TIMELY, Seeds::Fixed("replays"));
    let (ends, _) = patient(&world, |_, sender, s, age| sender == 4 && s == Step::Join as u8 && age < 3);
    assert!(matches!(&ends[0], Some(End::Void { silent, .. }) if silent[..] == [4]));
}

/// A post of party j under its key for the phase.
fn signed(world: &World, j: u16, step: Step, context: [u8; 48], body: Vec<u8>) -> Vec<u8> {
    Draft { sender: j, step: step as u8, context, body, parts: Vec::new() }.seal(world)
}

/// A member that waits shows its seed on T voids, and not on fewer.
#[test]
fn a_waiting_member_follows_t_voids_alone() {
    let world = World::new(4, OTHER, Seeds::Fixed("replays"));
    let table = prepare(&world, &[]).0;
    let mut all = members(&world, &table, 1, &[]);
    let joins = step(&world, &mut all, &[]);
    let base = all[0].posted().1;
    step(&world, &mut all, &joins);
    let voids: Vec<_> = (2..5).map(|j| signed(&world, j, Step::Decide, base, Vec::new())).collect();
    let two = entries(&[(2, &voids[0]), (3, &voids[1])]);
    assert_eq!(all[0].round(&world.setup, world.of(1), &two).err(), Some(Abort::TooFew));
    all[0].round(&world.setup, world.of(1), &[two, entries(&[(4, &voids[2])])].concat()).unwrap();
    assert_eq!(all[0].posted().0, Some(Step::Reveal));
}

/// With no timely log a member waits for a part, and for a seed unless its maker is named.
#[test]
fn a_member_waits_for_parts_and_seeds() {
    let world = World::new(4, OTHER, Seeds::Fixed("replays"));
    let table = prepare(&world, &[]).0;
    let mut all = members(&world, &table, 1, &[]);
    let joins = step(&world, &mut all, &[]);
    let deals = step(&world, &mut all, &joins);
    let mut short = entries(&[(1, &deals[0]), (2, &deals[1]), (3, &deals[2])]);
    log::entry(4, &deals[3][..log::cut(&deals[3], 1).unwrap().0.to], &[], &mut short);
    assert_eq!(all[0].round(&world.setup, world.of(1), &short).err(), Some(Abort::TooFew));
    let mut states = step(&world, &mut all, &deals);
    let mut complaint = Draft::of(2, all[1].posted().1, &states[1]);
    complaint.body[0] = varve::count::COMPLAINT;
    states[1] = complaint.seal(&world);
    let voids = step(&world, &mut all, &states);
    let seeds = step(&world, &mut all, &voids);
    let short = all[0].finish(&world.setup, &log::deliver(&without(&seeds, &[4]), 1));
    assert!(matches!(short, Err(Abort::TooFew)));
    let other = varve::Setup::new(&[7; 32], OTHER, &world.listings).unwrap();
    assert!(matches!(all[0].finish(&other, &log::deliver(&seeds, 1)), Err(Abort::Order)));
    let end = all[0].finish(&world.setup, &log::deliver(&seeds, 1));
    assert!(matches!(end, Ok(End::Void { named, .. }) if named == [2]));
}

/// A member with no points does not follow goes, even if more than f parties sign them.
#[test]
fn a_member_with_no_points_follows_no_go() {
    let world = World::new(4, TIMELY, Seeds::Fixed("replays"));
    let table = prepare(&world, &[]).0;
    let mut one = members(&world, &table, 1, &[]).swap_remove(0);
    let join = one.round(&world.setup, world.of(1), &[]).unwrap();
    let mut round = |incoming: &[u8]| one.round(&world.setup, world.of(1), incoming).err();
    assert_eq!((round(&[]), round(&log::deliver(&[join], 1))), (Some(Abort::TooFew), None));
    let base = hash::batch(&table.root(), 1, &[0; 16]);
    let result = [vec![0; 48], packed(&[0; secret::SQUARES / 2])].concat();
    let go = hash::go(&base, &packed(&[0; secret::SQUARES])).to_vec();
    let post = |j| {
        [
            signed(&world, j, Step::Gather, base, result.clone()),
            signed(&world, j, Step::Decide, base, go.clone()),
        ]
    };
    let posts: Vec<_> = (2..5).map(post).collect();
    let list: Vec<_> = (2..).zip(&posts).flat_map(|(j, pair)| pair.iter().map(move |p| (j, p))).collect();
    assert_eq!(round(&entries(&list)), Some(Abort::TooFew));
}

/// Off a timely log only named parties are left out. A malformed key and a complaint on one's own dealing name.
#[test]
fn who_is_left_out() {
    type Change = fn(&mut Draft);
    let cases: [(Step, Change, bool); 3] = [
        (Step::State, |d| d.body[0] = if d.sender == 2 { 2 } else { 0 }, false),
        (Step::State, |d| d.body[49] = if d.sender == 2 { 2 } else { 1 }, false),
        (Step::Join, |d| d.body[..2].fill(255), true),
    ];
    for (case, (step, change, hide)) in cases.into_iter().enumerate() {
        for (plan, out) in [(OTHER, &[2][..]), (TIMELY, if case == 0 { &[2, 3] } else { &[2] })] {
            let world = World::new(7, plan, Seeds::Fixed("replays"));
            let (table, carries) = prepare(&world, &[]);
            let mut faults = With::change(|d| {
                let hit = d.step == step as u8 && (d.sender == 2 || (d.sender == 3 && !hide));
                if hit {
                    change(d);
                }
                hit
            });
            faults.silent = Box::new(move |sender, s| hide && sender == 2 && s == Step::Reveal as u8);
            let ends = batch(&mut Meter::new(7), &world, &table, carries, &mut faults);
            let Some(End::Void { carry, .. }) = &ends[0] else { panic!("case {case}: the batch is void") };
            assert_eq!(carry.faulty(), out, "case {case}");
        }
    }
}

/// Party 2 sees its own result alone and signs void. It follows T goes once the other results reach it.
#[test]
fn a_party_that_signed_void_follows_t_goes() {
    let world = World::new(4, TIMELY, Seeds::Fixed("replays"));
    let run = |delay| {
        let late = |j, sender, s, age| j == 2 && sender != 2 && s == Step::Gather as u8 && age < delay;
        let run = patient(&world, late);
        let posts = run.1.iter().filter(|p| p.1 == 2).map(|p| Draft::of(2, [0; 48], &p.2));
        let mut posts = posts.skip_while(|d| d.step != Step::Decide as u8);
        assert!(posts.next().unwrap().body.is_empty(), "party 2 signs void");
        let after = posts.count();
        (run, after)
    };
    assert!(all_keys(&run(2).0));
    let ((ends, _), after) = run(99);
    assert!(after == 0 && matches!(ends[0], Some(End::Keys(..))));
}

/// A join that comes after its deadline, beside the true seed of its maker, leaves the maker silent.
#[test]
fn a_late_join_beside_its_seed_stays_silent() {
    let world = World::new(4, TIMELY, Seeds::Fixed("replays"));
    let table = prepare(&world, &[]).0;
    let mut all = members(&world, &table, 1, &[]);
    let joins = step(&world, &mut all, &[]);
    let next = |(j, m): (u16, &mut Member)| {
        let hidden: &[u16] = if j == 4 { &[1, 2, 3] } else { &[4] };
        m.round(&world.setup, world.of(j), &log::deliver(&without(&joins, hidden), j)).unwrap()
    };
    let voids: Vec<_> = (1..).zip(&mut all).map(next).collect();
    let seeds = step(&world, &mut all, &voids);
    let whole = [&joins, &voids, &seeds].map(|posts| log::deliver(posts, 1)).concat();
    let Ok(End::Void { named, silent, .. }) = all[0].finish(&world.setup, &whole) else {
        panic!("the batch is void")
    };
    assert_eq!((named, silent), (vec![], vec![4]));
}

/// The premise: under the other plan the phase starts only under a roster of all parties.
#[test]
fn no_start_under_a_short_roster() {
    let world = World::new(4, OTHER, Seeds::Fixed("replays"));
    let (table, mut carries) = prepare(&world, &[4]);
    let carry = carries.swap_remove(0).unwrap();
    assert!(Member::new(&world.setup, 1, &table, carry).is_err());
}

/// Section 2: the phase runs for one table alone.
#[test]
fn a_carry_serves_its_own_table_alone() {
    let mut world = World::new(4, TIMELY, Seeds::Fixed("replays"));
    let (table, mut carries) = prepare(&world, &[]);
    world.fresh.iter_mut().for_each(|fresh| fresh[0] ^= 1);
    let other = prepare(&world, &[]).0;
    let later = varve::Setup::new(&[1; 32], TIMELY, &world.listings).unwrap();
    // Each refusal hands the carry back whole, and the batch then gives keys.
    let carry = Member::new(&world.setup, 1, &other, carries[0].take().unwrap()).err().unwrap();
    let carry = Member::new(&world.setup, 2, &table, carry).err().unwrap();
    carries[0] = Member::new(&later, 1, &table, carry).err();
    let ends = batch(&mut harness::Meter::new(4), &world, &table, carries, &mut Calm);
    assert!(ends.iter().all(|end| matches!(end, Some(End::Keys(..)))));
}

/// Party 2 shows another key to readers 6 and 7. Once these two are left out, it turns the first square into a
/// square over 81, so that the first sign is 9 or -9.
struct TwoKeysThenShift(Option<Draft>);
impl Faults for TwoKeysThenShift {
    fn change(&mut self, draft: &mut Draft) -> bool {
        if draft.sender == 2 {
            let (body, parts) = (ext::kem_key(&[9; 64]), Vec::new());
            self.0 = Some(Draft { sender: 2, step: draft.step, context: draft.context, body, parts });
        }
        false
    }
    fn show(&mut self, world: &World, reader: u16, replies: &[Vec<u8>]) -> Option<Vec<Vec<u8>>> {
        let mut other = replies.to_vec();
        if at(replies, Step::Join) && reader >= 6 {
            other[1] = self.0.as_ref()?.seal(world);
        }
        if at(replies, Step::Spread) && replies[5].is_empty() {
            let (context, width) = (self.0.as_ref()?.context, secret::SQUARES.div_ceil(3));
            let mut posts: Vec<_> = (1..6).map(|j| Draft::of(j, context, &replies[j as usize - 1])).collect();
            let (at_zero, slots) = (field::weights(&[1, 2, 3, 4, 5], 0), [3328, 3327, 3326]);
            let slice = |m: usize, r: usize| field::unpack(&posts[m].parts[r], width).unwrap()[0];
            let result = |r: usize| (0..5).fold(0, |sum, m| add(sum, mul(at_zero[m], slice(m, r))));
            let to_slot = field::weights(&[1, 2, 3], slots[0]);
            let square = (0..3).fold(0, |sum, r| add(sum, mul(to_slot[r], result(r))));
            let shift = mul(sub(mul(square, inverse(81)), square), inverse(at_zero[1]));
            for r in 0..5 {
                let mut row = field::unpack(&posts[1].parts[r], width).unwrap();
                row[0] = add(row[0], mul(shift, field::weights(&slots, r as u16 + 1)[0]));
                posts[1].parts[r] = packed(&row);
            }
            other[1] = posts[1].seal(world);
        }
        Some(other)
    }
}

/// What a party reads that knows which coefficient is long.
fn read_with_a_long_coefficient(key: &Key, y: &[u16], sealed: &[u8]) -> Option<[u8; 32]> {
    (3..7).flat_map(|x| [x, P as u16 - x]).find_map(|first| {
        let mut y = y.to_vec();
        y[0] = sub(y[0], first);
        let mut s = secret::unpack(&y).filter(|s| s[0] == 0)?;
        s[0] = first;
        ring::ntt(&mut s);
        let mut e = field::unpack(&key.ek[..1536], VECTOR)?;
        field::sub_assign(&mut e, &ring::matrix_times(&key.ek[1536..], &s));
        ring::inverse_ntt(&mut e);
        secret::short(&e).then_some(())?;
        let dk = [&packed(&s)[..], &key.ek, &hash::key_hash(&key.ek), &[0; 32]].concat();
        let mask = hash::mask(&*ext::decapsulate(&dk, &sealed[..1568])?, &sealed[1568..1600]);
        Some(core::array::from_fn(|i| mask[i] ^ sealed[1600 + i]))
    })
}

/// If the plan calls the log timely and it is not, honest parties are left out. One cheater then gets a key
/// certified that no reader opens, and reads what is sealed to it. Under the other plan no key comes.
#[test]
fn a_false_claim_of_a_timely_log_gives_a_false_key() {
    let run = |plan| {
        let world = World::new(7, plan, Seeds::Fixed("replays"));
        let (table, carries) = prepare(&world, &[]);
        let made = keys(&mut Meter::new(7), &world, &table, carries, &mut TwoKeysThenShift(None));
        (world, table, made)
    };
    assert!(run(OTHER).2.is_none());
    let (world, table, made) = run(TIMELY);
    let (keys, proof, voids) = made.unwrap();
    assert_eq!(voids, [(vec![], vec![6, 7])]);
    assert!(certified(&world.setup, &table.root(), &keys.root(), &proof));
    let key = keys.keys[0].as_ref().unwrap();
    let sealed = key.seal(&world.setup, b"", &[3; 32], 0, &[4; 32]).unwrap();
    let y = key.released(&value(&world, &table, 1, &[1, 3, 4, 5, 6])).unwrap();
    assert!(key.open(&y).is_none() && read_with_a_long_coefficient(key, &y, &sealed) == Some([3; 32]));
}

fn entries(list: &[(u16, &Vec<u8>)]) -> Vec<u8> {
    let mut out = Vec::new();
    for (sender, reply) in list {
        let (signed, part) = log::cut(reply, 1).unwrap();
        log::entry(*sender, &reply[signed.from..signed.to], &reply[part.from..part.to], &mut out);
    }
    out
}

/// A log that holds party 4's join of batch 1 again, ahead of its join of batch 2.
#[test]
fn a_replayed_join_does_not_displace_the_true_one() {
    let world = World::new(4, TIMELY, Seeds::Fixed("replays"));
    let table = prepare(&world, &[]).0;
    let old = step(&world, &mut members(&world, &table, 1, &[]), &[]);
    let mut now = members(&world, &table, 2, &[]);
    let new = step(&world, &mut now, &[]);
    assert!(log::whole(&old[3]));
    let both = entries(&[(1, &new[0]), (2, &new[1]), (3, &new[2]), (4, &old[3]), (4, &new[3])]);
    let reply = now[0].round(&world.setup, world.of(1), &both);
    assert_eq!((reply.err(), now[0].posted().0), (None, Some(Step::Deal)));
}

/// Varve, section 2: two posts of one kind under one key prove a fault. They must not stop the reader.
#[test]
fn two_keys_in_one_log_do_not_stop_a_reader() {
    let world = World::new(4, TIMELY, Seeds::Fixed("replays"));
    let table = prepare(&world, &[]).0;
    let mut now = members(&world, &table, 1, &[]);
    let new = step(&world, &mut now, &[]);
    let second =
        Draft { body: ext::kem_key(&[9; 64]), ..Draft::of(4, now[3].posted().1, &new[3]) }.seal(&world);
    let both = entries(&[(1, &new[0]), (2, &new[1]), (3, &new[2]), (4, &new[3]), (4, &second)]);
    let mut deals = vec![now[0].round(&world.setup, world.of(1), &both).unwrap()];
    // If the batch is void, the replay names the sender.
    let others =
        (2..).zip(&mut now[1..]).map(|(j, m)| m.round(&world.setup, world.of(j), &log::deliver(&new, j)));
    deals.extend(others.map(Result::unwrap));
    let states = alone(&world, &mut now, &deals);
    let voids = alone(&world, &mut now, &states);
    let seeds = step(&world, &mut now, &voids);
    let end = now[0].finish(&world.setup, &log::deliver(&seeds, 1));
    assert!(matches!(end, Ok(End::Void { named, .. }) if named == [4]));
}

/// Two seeds of one party name it, even if the first is true.
#[test]
fn two_seeds_name_their_maker() {
    let world = World::new(4, TIMELY, Seeds::Fixed("replays"));
    let table = prepare(&world, &[]).0;
    for twice in [false, true] {
        let mut all = members(&world, &table, 1, &[]);
        let joins = step(&world, &mut all, &[]);
        let deals = step(&world, &mut all, &joins);
        let states = alone(&world, &mut all, &deals);
        let voids = alone(&world, &mut all, &states);
        let seeds = step(&world, &mut all, &voids);
        let other = Draft { body: vec![1; 32], ..Draft::of(4, all[3].posted().1, &seeds[3]) }.seal(&world);
        let last = if twice { &other } else { &seeds[3] };
        let read = entries(&[(1, &seeds[0]), (2, &seeds[1]), (3, &seeds[2]), (4, &seeds[3]), (4, last)]);
        let Ok(End::Void { named, .. }) = all[0].finish(&world.setup, &read) else {
            panic!("the batch is void")
        };
        assert_eq!(named, if twice { &[4][..] } else { &[] });
    }
}

/// The joins and the voids of a batch in which each member is shown its own join alone.
fn joins_and_voids(world: &World, table: &Table, batch: usize, faulty: &[u16]) -> [Vec<Vec<u8>>; 2] {
    let mut all = members(world, table, batch, faulty);
    let mut next = |step: Step, last: &[Vec<u8>]| {
        let active = all_but(7, faulty).into_iter().zip(&mut all);
        let own =
            |j| log::deliver(&if last.is_empty() { vec![] } else { without(last, &all_but(7, &[j])) }, j);
        let mut posts: Vec<_> =
            active.map(|(j, m)| m.round(&world.setup, world.of(j), &own(j)).unwrap()).collect();
        let body = if step == Step::Join { ext::kem_key(&[9; 64]) } else { Vec::new() };
        posts.insert(faulty[0] as usize - 1, signed(world, faulty[0], step, all[0].posted().1, body));
        posts
    };
    let joins = next(Step::Join, &[]);
    let voids = next(Step::Decide, &joins);
    [joins, voids]
}

/// Posts of another batch, another X, another run or another session count for nothing.
#[test]
fn replayed_posts_count_for_nothing() {
    let world = World::new(7, TIMELY, Seeds::Fixed("replays"));
    let table = prepare(&world, &[]).0;
    let mut again = World::new(7, TIMELY, Seeds::Fixed("replays"));
    again.fresh.iter_mut().for_each(|fresh| fresh[0] ^= 1);
    let mut later = World::new(7, TIMELY, Seeds::Fixed("replays"));
    later.setup = varve::Setup::new(&[1; 32], TIMELY, &later.listings).unwrap();
    // No member of another session starts on this table, so its posts under this batch's name are made by hand.
    assert!(members(&later, &table, 2, &[7]).is_empty());
    let name = members(&world, &table, 2, &[7])[0].posted().1;
    let foreign =
        |step, body: Vec<u8>| (1..=7).map(|j| signed(&later, j, step, name, body.clone())).collect();
    let stale = [
        joins_and_voids(&world, &table, 1, &[7]),
        joins_and_voids(&world, &table, 2, &[6]),
        joins_and_voids(&again, &prepare(&again, &[]).0, 2, &[7]),
        joins_and_voids(&again, &table, 2, &[7]),
        joins_and_voids(&later, &prepare(&later, &[]).0, 2, &[7]),
        [foreign(Step::Join, ext::kem_key(&[9; 64])), foreign(Step::Decide, Vec::new())],
    ];
    let own = joins_and_voids(&world, &table, 2, &[7]);
    for [joins, voids] in &stale {
        let mut one = members(&world, &table, 2, &[7]).swap_remove(0);
        let mut round = |replies: &[Vec<u8>]| one.round(&world.setup, world.of(1), &log::deliver(replies, 1));
        let join = round(&[]).unwrap();
        assert_eq!(round(joins).err(), Some(Abort::TooFew));
        round(&[&[join], &joins[1..]].concat()).unwrap();
        assert_eq!(round(voids).err(), Some(Abort::TooFew));
        round(&own[1]).unwrap();
        assert_eq!(one.posted().0, Some(Step::Reveal));
    }
}

/// Voids of parties in X do not count: four of A and party 7 are not T.
#[test]
fn voids_of_parties_left_out_do_not_count() {
    let world = World::new(7, TIMELY, Seeds::Fixed("replays"));
    let table = prepare(&world, &[]).0;
    let voids = joins_and_voids(&world, &table, 1, &[7])[1].clone();
    let mut one = members(&world, &table, 1, &[7]).swap_remove(0);
    let mut round = |replies: &[Vec<u8>]| one.round(&world.setup, world.of(1), &log::deliver(replies, 1));
    let join = round(&[]).unwrap();
    round(&[join]).unwrap();
    assert_eq!(round(&without(&voids, &[5, 6])).err(), Some(Abort::TooFew));
    assert!(round(&without(&voids, &[6, 7])).is_ok());
}

/// A dealer shows another signed dealing, or another slice, to one reader. No honest party is named.
#[test]
fn equivocation_names_no_honest_party() {
    for (step, reader) in
        [(Step::Deal, 3), (Step::State, 3), (Step::Spread, 3), (Step::Gather, 3), (Step::Reveal, 3)]
    {
        let world = World::new(4, TIMELY, Seeds::Fixed("replays"));
        let (table, carries) = prepare(&world, &[]);
        let context = std::cell::Cell::new([0; 48]);
        let mut faults = With::change(|d| {
            if d.sender == 2 {
                context.set(d.context);
            }
            false
        });
        faults.show = Box::new(|world, r, replies| {
            let mut other = replies.to_vec();
            if at(replies, step) && r == reader && !replies[1].is_empty() {
                let mut d = Draft::of(2, context.get(), &replies[1]);
                match d.parts.get_mut(2) {
                    Some(part) => part[0] ^= 1,
                    None => d.body.push(1),
                }
                other[1] = d.seal(world);
            }
            // All lose two results, so that the batch is replayed. The reader keeps its own and that of 2, and the
            // others keep their own and that of the reader.
            let kept = [r, if r == reader { 2 } else { reader }];
            Some(if at(replies, Step::Gather) { without(&other, &all_but(4, &kept)) } else { other })
        });
        let ends = batch(&mut Meter::new(4), &world, &table, carries, &mut faults);
        assert!(ends[0].is_some());
        for end in ends.into_iter().flatten() {
            let End::Void { named, .. } = end else { panic!("{step:?}: the batch is void") };
            assert!(named.iter().all(|&j| j == 2), "{step:?}: {named:?}");
        }
    }
}

/// A timely log must admit whole posts alone. One that does not test it puts the victim into X.
#[test]
fn a_log_that_admits_a_post_without_its_part_puts_the_reader_into_x() {
    let world = World::new(4, TIMELY, Seeds::Fixed("replays"));
    let (table, carries) = prepare(&world, &[]);
    let mut faults = With::nothing();
    faults.show = Box::new(|_, _, replies| {
        let mut other = replies.to_vec();
        if at(replies, Step::Deal) {
            *other[1].last_mut().unwrap() ^= 1;
        }
        Some(other)
    });
    let ends = batch(&mut Meter::new(4), &world, &table, carries, &mut faults);
    let Some(End::Void { carry, .. }) = &ends[0] else { panic!("the batch is void") };
    assert_eq!(carry.faulty(), [4]);
}

/// One cheater signs a malformed post at one step, and perhaps lies on the squares before. On a timely log no
/// member panics, no other party is left out, and the key opens.
#[test]
fn signed_malformed_posts_end_in_a_key() {
    let world = World::new(4, TIMELY, Seeds::Fixed("replays"));
    for case in 0..11 * 9 * 2 {
        let (step, form, lie) = (17 + (case / 18) as u8, case % 9, case % 18 >= 9);
        let (table, carries) = prepare(&world, &[]);
        let mut faults = With::change(|d| {
            if d.sender == 2 && lie && d.step == Step::Spread as u8 {
                d.parts.iter_mut().for_each(|part| bump(part, 0));
            }
            if d.sender == 2 && d.step == step {
                match form {
                    0 => d.body.clear(),
                    1 => d.body.push(0),
                    2 => d.body.fill(255),
                    3 => d.body = vec![0; 48],
                    4 => d.parts.clear(),
                    5 => d.parts = vec![Vec::new(); 4],
                    6 => d.parts.iter_mut().for_each(|part| part.push(0)),
                    7 => d.parts.iter_mut().for_each(|part| part.fill(255)),
                    _ => d.parts = vec![vec![1]; 3],
                }
            }
            d.sender == 2
        });
        let (keys, proof, voids) = keys(&mut Meter::new(4), &world, &table, carries, &mut faults).unwrap();
        assert!(voids.iter().all(|v| [&v.0[..], &v.1[..]].concat() == [2]), "{step} {form} {lie} {voids:?}");
        assert!(certified(&world.setup, &table.root(), &keys.root(), &proof));
        let key = keys.keys[0].as_ref().unwrap();
        assert!(key.open(&key.released(&value(&world, &table, 1, &[1, 3, 4])).unwrap()).is_some());
    }
}
