//! Plays on the map from attempts to messages, and on tags that serve at one step alone.
use attacks_gyre::Kind;
use attacks_gyre::algebra::key_from_two;
use attacks_gyre::desk::{Shown, Side, at};
use attacks_gyre::finish::{DIGIT_VALUES, RESPONSE_VALUES, challenge};
use attacks_gyre::hash::digest;
use attacks_gyre::message::{ECHOED, OF_BODY, ON_FIRST, OPENED, SHARES, TAGS};
use attacks_gyre::outcome::{dropped, line, under};
use attacks_gyre::switch::Switch;
use attacks_gyre::wire::{packed, unpack};
use attacks_gyre::world::World;

/// At 4 of 5, party 1 is corrupt. Parties 2 and 3 are told one attempt at a time, and parties 4 and 5 two. All openings
/// are true. Once a message ends on the first attempt of a pair, the second group has spent one attempt more, and the first group
/// takes this attempt for the next message.
fn two_schedules() -> String {
    let (mut world, record, sharing) = World::keyed(4, 5, 1, &[1], "two schedules");
    let tasks = [1, 2].map(|at_once| record.task(Kind::Sign, Some(&sharing), 32, at_once));
    let join = |party: u32| world.join(&record, &tasks[usize::from(party > 3)], party).unwrap();
    let processes = (1..=5).map(join).collect();
    let Some(mut one) = Side::open(&mut world, &tasks[0], processes) else {
        return world.outcome("the list is refused");
    };
    assert_eq!(one.lock(&mut world), 5);
    let mut twin = world.copy(one.process(1));
    world.inside(&mut twin).task.at_once = 2;
    let others = one.part(&[4, 5]);
    let mut two = one.fork([twin].into_iter().chain(others).collect(), &[1, 4, 5]);
    two.batch.task.at_once = 2;
    let mut spare: Option<Shown> = None;
    for message in 0u8.. {
        let mut tags = Vec::new();
        for side in [&mut one, &mut two] {
            side.ask_to_sign(&mut world, b"", &[message]);
            tags.push(side.replies_of(TAGS));
        }
        // Each group gets the tag of the corrupt process on its own side.
        let heard = |own: usize| [&tags[own][..1], &tags[0][1..], &tags[1][1..]].concat();
        let passed = [(&mut one, 0), (&mut two, 1)]
            .map(|(side, own)| side.send(&mut world, ECHOED, |side, to| side.tags(&heard(own), to)));
        if passed != [3, 3] {
            return world.outcome(&format!("no echo closes on message {}", message + 1));
        }
        if let Some(first) = spare {
            let again = one.finish(&mut world).unwrap();
            let (psi, c) = (&first.responses[RESPONSE_VALUES..], &first.challenges[1].c);
            return world
                .judge(&sharing.key, &key_from_two(psi, c, &again.responses, &again.challenges[0].c));
        }
        let mut signed = |side: &mut Side| {
            std::iter::repeat_with(|| side.finish(&mut world).unwrap()).find(|set| set.mask.is_some())
        };
        let last = [signed(&mut one), signed(&mut two)];
        spare = last.into_iter().flatten().last().filter(|_| one.first < two.first);
    }
    unreachable!()
}

#[test]
fn two_groups_on_two_schedules() {
    let both = [Switch::WidthInTask, Switch::VectorsInView];
    dropped("schedule", "width-in-task and vectors-in-view", &both, "forgery", two_schedules);
    for (name, alone) in [("width-in-task", both[0]), ("vectors-in-view", both[1])] {
        let outcome = under(&[(alone, 1)], two_schedules);
        line("schedule", &format!("{name} alone, the same move"), &format!("dropped: {outcome}"));
        assert!(!outcome.starts_with("forgery"));
    }
}

/// At 4 of 5, party 1 is corrupt. After a rejected set, party 5 gets the old digits of party 2 with their old tag, and
/// party 1 fits its own to them. So party 5 answers on another challenge than parties 1 to 4.
fn an_old_vector() -> String {
    let (mut world, record, sharing) = World::keyed(4, 5, 1, &[1], "two schedules");
    let task = record.task(Kind::Sign, Some(&sharing), 32, 1);
    let processes = world.join_all(&record, &task);
    let mut side = Side::open(&mut world, &task, processes).unwrap();
    assert_eq!(side.lock(&mut world), 5);
    let rejected = |message| {
        side.ask_to_sign(&mut world, b"", &[message]);
        side.echo(&mut world);
        let old = (side.replies_of(SHARES).remove(1), side.shares(SHARES, DIGIT_VALUES).remove(1));
        side.finish(&mut world).unwrap().mask.is_none().then_some(old)
    };
    let (tagged, old) = (0u8..).find_map(rejected).unwrap();
    let new = side.shares(SHARES, DIGIT_VALUES);
    let line = [old.clone(), new[4].clone()];
    let (member, mut fitted) =
        (world.inside(side.process(1)), [vec![SHARES], packed(&at(1, &line))].concat());
    let statement = member.topic(ON_FIRST).on(&digest(OF_BODY, &fitted[1..]));
    member.links.tags(&mut fitted, &statement);
    let body = side.opening(&[old], &vec![(1, fitted), tagged], 5);
    let Some(sent) = world.send(side.process(5), OPENED, &body) else {
        return world.outcome("the old vector is refused");
    };
    let [c, other] =
        [&new[..2], &line].map(|through| challenge(&side.mu, &side.d[side.first], &at(0, through)).c);
    drop(side.part(&[5]));
    side.relay(&mut world, DIGIT_VALUES);
    let owed = at(5, &side.shares(SHARES, RESPONSE_VALUES)[..2]);
    let share = key_from_two(&owed, &c, &unpack(&sent, 1, RESPONSE_VALUES).unwrap(), &other);
    let own = world.own(&record, 1).0.share.as_ref().unwrap().s1.0.clone();
    world.judge(&sharing.key, &at(0, &[(5, share), (1, own)]))
}

#[test]
fn a_tag_serves_at_one_step() {
    dropped("schedule", "vectors-in-view, an old vector", &[Switch::VectorsInView], "forgery", an_old_vector);
}
