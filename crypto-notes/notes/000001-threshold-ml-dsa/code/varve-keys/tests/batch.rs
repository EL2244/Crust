//! Batches beside cheaters, silent parties and a coordinator that shows different logs.
mod common;
use common::*;
use harness::Meter;
use harness::seed::Seeds;
use varve::ext::CAPSULE;
use varve::{Carry, Plan, Setup, count, field, hash::DIGEST, lab, log};
use varve_keys::{End, Member, Step};

const PLAN: Plan = Plan { views: 2, spare: 0, first: 1, every: 1, count: 2, timely: true };

/// A fault of some parties at one step.
struct At<F: FnMut(&mut Draft)>(Step, &'static [u16], F);
impl<F: FnMut(&mut Draft)> Faults for At<F> {
    fn change(&mut self, draft: &mut Draft) -> bool {
        let hit = draft.step == self.0 as u8 && self.1.contains(&draft.sender);
        if hit {
            self.2(draft);
        }
        hit
    }
}

struct Silent(Step, &'static [u16]);
impl Faults for Silent {
    fn silent(&mut self, sender: u16, step: u8) -> bool {
        step >= self.0 as u8 && self.1.contains(&sender)
    }
}

/// Runs all batches, tests each key on a message, and gives what the void batches found.
fn run(n: usize, late: &[u16], faults: &mut dyn Faults) -> Vec<Void> {
    let world = World::new(n, PLAN, Seeds::Fixed("batch"));
    let (table, carries) = prepare(&world, late);
    let (keys, proof, voids) = keys(&mut Meter::new(n), &world, &table, carries, faults).unwrap();
    assert!(varve_keys::certified(&world.setup, &table.root(), &keys.root(), &proof));
    let voters: Vec<u16> = (world.setup.f as u16 + 1..=n as u16).collect();
    for view in [1, 2] {
        let key = keys.keys[view - 1].as_ref().unwrap();
        let opened = key.open(&key.released(&value(&world, &table, view, &voters)).unwrap()).unwrap();
        assert_eq!(
            opened.unseal(b"", &key.seal(&world.setup, b"", &[3; 32], 0, &[4; 32]).unwrap()),
            Some([3; 32])
        );
    }
    voids
}

fn named(who: &[u16]) -> Vec<Void> {
    vec![(who.to_vec(), vec![])]
}

fn all_parts(draft: &mut Draft) {
    draft.parts.iter_mut().filter(|part| !part.is_empty()).for_each(|part| bump(part, 0));
}

#[test]
fn calm_batches_give_keys() {
    for (n, late) in [(4, &[][..]), (4, &[3]), (5, &[]), (7, &[]), (7, &[2, 7]), (10, &[4])] {
        assert_eq!(run(n, late, &mut Calm), []);
    }
}

#[test]
fn false_squares_are_named() {
    assert_eq!(run(4, &[], &mut At(Step::Spread, &[2], all_parts)), named(&[2]));
    assert_eq!(run(7, &[], &mut At(Step::Spread, &[2, 6], all_parts)), named(&[2, 6]));
    assert_eq!(run(7, &[5], &mut At(Step::Spread, &[7], all_parts)), named(&[7]));
    // In the last column too, and to three readers alone.
    let last = |d: &mut Draft| d.parts[..3].iter_mut().for_each(|p| *p.last_mut().unwrap() ^= 1);
    assert_eq!(run(7, &[], &mut At(Step::Spread, &[4], last)), named(&[4]));
}

#[test]
fn a_lie_to_f_readers_or_a_false_result_stops_nothing() {
    let two = |d: &mut Draft| d.parts[..2].iter_mut().for_each(|p| bump(p, 0));
    assert_eq!(run(7, &[], &mut At(Step::Spread, &[4], two)), []);
    assert_eq!(run(7, &[], &mut At(Step::Gather, &[2, 3], |d| bump(&mut d.body[DIGEST..], 0))), []);
    assert_eq!(run(7, &[], &mut At(Step::Gather, &[2, 3], |d| d.body = vec![1; DIGEST])), []);
    assert_eq!(run(7, &[], &mut At(Step::Decide, &[2, 3], |d| d.body.clear())), []);
    assert_eq!(run(7, &[], &mut At(Step::Digits, &[2, 3], |d| bump(&mut d.body, 0))), []);
    assert_eq!(run(7, &[], &mut At(Step::SpreadKeys, &[2, 3], all_parts)), []);
    assert_eq!(run(7, &[], &mut At(Step::GatherKeys, &[2, 3], |d| bump(&mut d.body, 0))), []);
    assert_eq!(run(7, &[], &mut At(Step::Show, &[2, 3], |d| d.body[0] ^= 1)), []);
}

#[test]
fn false_dealings_are_named() {
    // Dealer 2 of 7 streams the values to 3 and 4 and the zeros to 3 to 6, so 7 has a point of each.
    assert_eq!(run(7, &[], &mut At(Step::Deal, &[2], |d| bump(&mut d.parts[6][CAPSULE..], 0))), named(&[2]));
    assert_eq!(run(7, &[], &mut At(Step::Deal, &[2], |d| *d.parts[6].last_mut().unwrap() ^= 1)), named(&[2]));
    assert_eq!(run(7, &[], &mut At(Step::Deal, &[2], |d| d.parts[2][0] ^= 1)), named(&[2]));
    assert_eq!(run(7, &[], &mut At(Step::Deal, &[2], |d| bump(&mut d.body, 0))), named(&[2]));
    assert_eq!(run(7, &[], &mut At(Step::Deal, &[2], |d| d.body.clear())), named(&[2]));
    assert_eq!(run(7, &[], &mut At(Step::Join, &[2], |d| d.body.fill(255))), named(&[2]));
}

#[test]
fn a_false_complaint_is_named_and_a_missing_statement_is_a_lack() {
    assert_eq!(run(7, &[], &mut At(Step::State, &[2], |d| d.body[0] = count::COMPLAINT)), named(&[2]));
    assert_eq!(run(7, &[], &mut At(Step::State, &[2], |d| d.body[0] = count::NOTHING)), [(vec![], vec![2])]);
    assert_eq!(run(7, &[], &mut At(Step::State, &[2], |d| d.body[1] ^= 1)), [(vec![], vec![2])]);
}

/// Party 2 complains falsely on one dealer, and party 3 says nothing, so that the batch is replayed.
struct FalseAndLacking;
impl Faults for FalseAndLacking {
    fn change(&mut self, draft: &mut Draft) -> bool {
        let hit = draft.step == Step::State as u8 && [2, 3].contains(&draft.sender);
        if hit {
            draft.body[0] = if draft.sender == 2 { count::COMPLAINT } else { count::NOTHING };
        }
        hit
    }
}

/// Party 2 lies to all on the squares in each of its batches, and party 3 shows a false seed in the first.
struct FalseSeed;
impl Faults for FalseSeed {
    fn change(&mut self, draft: &mut Draft) -> bool {
        match (draft.sender, draft.step) {
            (2, step) if step == Step::Spread as u8 => all_parts(draft),
            (3, step) if step == Step::Reveal as u8 => draft.body[0] ^= 1,
            _ => return false,
        }
        true
    }
}

/// Four of ten readers void a true batch: by a false result, a false fail, a fail on other posts and a lack.
struct FalseReaders(Vec<u8>);
impl Faults for FalseReaders {
    fn change(&mut self, draft: &mut Draft) -> bool {
        if draft.step == Step::Spread as u8 {
            self.0.extend(log::id_of(&draft.context, draft.sender, draft.step, &[], &draft.parts));
        }
        match (draft.sender, draft.step == Step::Gather as u8) {
            (2, true) => bump(&mut draft.body[DIGEST..], 0),
            (3, true) => draft.body = varve_keys::hash::read(&self.0).to_vec(),
            (4, true) => draft.body = vec![1; DIGEST],
            (5, true) => draft.body.clear(),
            _ => return false,
        }
        true
    }
}

#[test]
fn the_replay_names_false_statements_seeds_and_results() {
    assert_eq!(run(7, &[], &mut FalseAndLacking), [(vec![2], vec![3])]);
    assert_eq!(run(7, &[], &mut FalseSeed), [(vec![3], vec![]), (vec![2], vec![])]);
    let world = World::new(10, PLAN, Seeds::Fixed("batch"));
    let (table, carries) = prepare(&world, &[]);
    let ends = batch(&mut Meter::new(10), &world, &table, carries, &mut FalseReaders(Vec::new()));
    let Some(End::Void { named, silent, .. }) = &ends[0] else { panic!("the batch is void") };
    assert_eq!((&named[..], &silent[..]), (&[2, 3][..], &[4, 5][..]));
}

#[test]
fn silence_voids_a_batch_until_the_squares_are_read() {
    for step in [Step::Join, Step::Deal, Step::State, Step::Spread] {
        assert_eq!(run(7, &[], &mut Silent(step, &[2, 5])), [(vec![], vec![2, 5])], "{step:?}");
    }
    for step in [Step::Gather, Step::Decide, Step::Digits, Step::SpreadKeys, Step::GatherKeys, Step::Show] {
        assert_eq!(run(7, &[], &mut Silent(step, &[2, 5])), [], "{step:?}");
    }
}

/// The coordinator hides the others' results of the squares from some readers, and notes which steps are posted.
struct Split(&'static [u16], Vec<(u16, u8)>);
impl Faults for Split {
    fn silent(&mut self, sender: u16, step: u8) -> bool {
        self.1.push((sender, step));
        false
    }
    fn show(&mut self, _: &World, reader: u16, replies: &[Vec<u8>]) -> Option<Vec<Vec<u8>>> {
        let results = replies.iter().any(|r| r.get(4) == Some(&(Step::Gather as u8)));
        let own = |(j, reply): (u16, &Vec<u8>)| if j == reader { reply.clone() } else { Vec::new() };
        (results && self.0.contains(&reader)).then(|| (1..).zip(replies).map(own).collect())
    }
}

#[test]
fn no_batch_shows_both_seeds_and_keys() {
    for (misled, seeds, digits) in [
        (&[][..], 0, 7),
        (&[6, 7], 0, 5),
        (&[5, 6, 7], 0, 0),
        (&[4, 5, 6, 7], 0, 0),
        (&[3, 4, 5, 6, 7], 7, 0),
    ] {
        let world = World::new(7, PLAN, Seeds::Fixed("batch"));
        let (table, carries) = prepare(&world, &[]);
        let mut split = Split(misled, Vec::new());
        batch(&mut Meter::new(7), &world, &table, carries, &mut split);
        let count = |step: Step| split.1.iter().filter(|p| p.1 == step as u8).count();
        assert_eq!((count(Step::Reveal), count(Step::Digits)), (seeds, digits), "{misled:?}");
    }
}

#[test]
fn a_party_left_out_is_not_heard_and_limits_are_kept() {
    let world = World::new(4, PLAN, Seeds::Fixed("batch"));
    let (table, carries) = prepare(&world, &[]);
    let carries = carries.into_iter().map(|carry| Some(lab::rewound(carry?, 1, &[4]))).collect();
    let ends = batch(&mut Meter::new(4), &world, &table, carries, &mut Calm);
    assert!(matches!(ends[0], Some(End::Keys(..))) && ends[3].is_none());
    let new = |batch: usize, faulty: &[u16]| {
        let carry = lab::rewound(prepare(&world, &[]).1.swap_remove(0).unwrap(), batch, faulty);
        Member::new(&world.setup, 1, &table, carry).is_ok()
    };
    assert!(new(1, &[]) && new(2, &[3]));
    assert!(!new(0, &[]) && !new(3, &[]) && !new(1, &[3, 4]) && !new(1, &[5]) && !new(1, &[1]));
    // A carry serves the session that made it, and no other that names its run.
    let other = Setup::new(&[7; 32], PLAN, &world.listings).unwrap();
    assert!(Member::new(&other, 1, &table, prepare(&world, &[]).1.swap_remove(0).unwrap()).is_err());
    let carry = prepare(&world, &[]).1.swap_remove(0).unwrap();
    let mut member = Member::new(&world.setup, 1, &table, carry).ok().unwrap();
    assert!(member.round(&other, world.of(1), &[]).is_err());
    assert!(member.round(&world.setup, world.of(1), &[]).is_ok());
    let (mut renamed, mut carries) = prepare(&world, &[]);
    renamed.head.sid = other.sid;
    assert!(Member::new(&world.setup, 1, &renamed, carries.swap_remove(0).unwrap()).is_err());
    // On a table that names the other session, the name in the carry alone decides.
    let named = |sid| lab::renamed(prepare(&world, &[]).1.swap_remove(0).unwrap(), sid, table.head.run);
    assert!(Member::new(&other, 1, &renamed, named(world.setup.sid)).is_err());
    assert!(Member::new(&other, 1, &renamed, named(other.sid)).is_ok());
}

#[test]
fn silent_parties_are_left_out_on_a_timely_log_alone() {
    for timely in [true, false] {
        let world = World::new(4, Plan { timely, ..PLAN }, Seeds::Fixed("batch"));
        let (table, carries) = prepare(&world, &[4]);
        let end = batch(&mut Meter::new(4), &world, &table, carries, &mut Calm).swap_remove(0);
        assert_eq!(end.is_some(), timely, "a late party");
        let (table, carries) = prepare(&world, &[]);
        let end =
            batch(&mut Meter::new(4), &world, &table, carries, &mut Silent(Step::State, &[4])).swap_remove(0);
        assert_eq!(end.is_some(), timely, "a silent party");
        let (table, carries) = prepare(&world, &[]);
        let end = batch(&mut Meter::new(4), &world, &table, carries, &mut At(Step::Spread, &[2], all_parts));
        let Some(End::Void { carry, .. }) = &end[0] else { panic!("the batch is void") };
        assert_eq!((carry.batch(), carry.faulty()), (2, &[2][..]));
    }
}

#[test]
fn a_member_holds_no_secret_after_its_last_opening() {
    let world = World::new(4, PLAN, Seeds::Fixed("batch"));
    let (table, carries) = prepare(&world, &[]);
    let new =
        |(j, carry): (u16, Option<Carry>)| Member::new(&world.setup, j, &table, carry.unwrap()).ok().unwrap();
    let mut members: Vec<_> = (1..).zip(carries).map(new).collect();
    let mut replies = vec![Vec::new(); 4];
    while members[0].posted().0 != Some(Step::Show) {
        let next =
            |(j, m): (u16, &mut Member)| m.round(&world.setup, world.of(j), &log::deliver(&replies, j));
        replies = (1..).zip(&mut members).map(next).collect::<Result<_, _>>().unwrap();
        let over = matches!(members[0].posted().0, Some(Step::GatherKeys | Step::Show));
        assert_eq!(members[0].erased(), over);
    }
}

#[test]
fn altered_deliveries_never_panic() {
    for run in 0..40usize {
        let world = World::new(
            4,
            Plan { views: 1, spare: 0, first: 1, every: 1, count: 1, timely: true },
            Seeds::Fixed("fuzz"),
        );
        let (table, carries) = prepare(&world, &[]);
        let mut meter = Meter::new(4);
        meter.tamper(move |hop, mut message| {
            if !hop.from_party && hop.step == 1 + run % 10 && hop.party == 3 && !message.is_empty() {
                let place = usize::from_le_bytes(harness::seed::fixed("place", run as u64)) % message.len();
                match run / 10 {
                    0 => message.truncate(place),
                    1 => message[place] ^= 128,
                    2 => message[place % 8] ^= 1,
                    _ => message.extend([1, 2, 3]),
                }
            }
            Some(message)
        });
        batch(&mut meter, &world, &table, carries, &mut Calm);
    }
}

/// Keeps the parts of the first round on the squares.
struct Listen(Vec<Vec<Vec<u8>>>);
impl Faults for Listen {
    fn change(&mut self, draft: &mut Draft) -> bool {
        if draft.step == Step::Spread as u8 {
            self.0.push(draft.parts.clone());
        }
        false
    }
}

#[test]
fn the_opened_polynomials_are_masked_up_to_degree_2f() {
    let world = World::new(4, PLAN, Seeds::Fixed("batch"));
    let (table, carries) = prepare(&world, &[]);
    let mut heard = Listen(Vec::new());
    batch(&mut Meter::new(4), &world, &table, carries, &mut heard);
    // Each party's points of the first half of the list, and from them the top and the lowest coefficient.
    let len = varve_keys::secret::SQUARES;
    let row = |parts: &Vec<Vec<u8>>| {
        let rows: Vec<_> = parts[..2].iter().map(|part| field::unpack(part, len).unwrap()).collect();
        field::combine(&field::weights(&[1, 2], 3328), &rows, &[0, 1], 0, len)
    };
    let rows: Vec<_> = heard.0.iter().map(row).collect();
    let roots = varve_keys::secret::inverse_roots();
    let squares = |weights: &[u16]| {
        let values = field::combine(weights, &rows, &[0, 1, 2], 0, len);
        values.iter().filter(|&&x| x == 0 || roots[x as usize] != 0).count()
    };
    assert_eq!(squares(&field::weights(&[1, 2, 3], 0)), len);
    let top = squares(&[1665, 3328, 1665]);
    assert!(top > len * 45 / 100 && top < len * 55 / 100, "{top}");
}

/// Party 2 shows another key to readers 6 and 7.
struct TwoKeys(Option<Draft>);
impl Faults for TwoKeys {
    fn change(&mut self, draft: &mut Draft) -> bool {
        if draft.sender == 2 && draft.step == Step::Join as u8 {
            let (body, parts) = (varve::ext::kem_key(&[9; 64]), Vec::new());
            self.0 = Some(Draft { sender: 2, step: draft.step, context: draft.context, body, parts });
        }
        false
    }
    fn show(&mut self, world: &World, reader: u16, replies: &[Vec<u8>]) -> Option<Vec<Vec<u8>>> {
        let joins = replies[1].get(4) == Some(&(Step::Join as u8));
        let mut other = replies.to_vec();
        other[1] = self.0.as_ref()?.seal(world);
        (joins && reader >= 6).then_some(other)
    }
}

#[test]
fn two_keys_of_one_party_get_no_honest_party_named() {
    let world = World::new(7, PLAN, Seeds::Fixed("batch"));
    let (table, carries) = prepare(&world, &[]);
    let ends = batch(&mut Meter::new(7), &world, &table, carries, &mut TwoKeys(None));
    for (j, end) in (1..).zip(&ends) {
        let Some(End::Void { named, .. }) = end else { panic!("the batch is void") };
        assert_eq!(named[..], *if j >= 6 { &[2][..] } else { &[] });
    }
}

/// A host may repeat a call on one delivery. On a timely log this must not void the batch.
#[test]
fn a_repeated_call_posts_nothing() {
    let world = World::new(4, PLAN, Seeds::Fixed("batch"));
    let (setup, (table, carries)) = (&world.setup, prepare(&world, &[]));
    let new = |(j, carry): (u16, Option<Carry>)| Member::new(setup, j, &table, carry.unwrap()).ok().unwrap();
    let mut members: Vec<_> = (1..).zip(carries).map(new).collect();
    let mut logs = vec![Vec::new(); 4];
    while members[0].posted().0 != Some(Step::Show) {
        let mut replies = Vec::new();
        for (j, m) in (1..).zip(&mut members) {
            replies.push(m.round(setup, world.of(j), &logs[j as usize - 1]).unwrap());
            let step = m.posted().0;
            assert!(m.round(setup, world.of(j), &logs[j as usize - 1]).is_err() && m.posted().0 == step);
        }
        (1..).zip(&mut logs).for_each(|(j, seen)| seen.extend(log::deliver(&replies, j)));
    }
    assert!(matches!(members[0].finish(setup, &logs[0]), Ok(End::Keys(..))));
}
