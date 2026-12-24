//! A comparison of tags that reads one byte's worth, in majority Gyre (crate gyre) with T = 3, N = 4 and f = 1.
//! An opening passes if 2f + 1 members vouch, the reader among them (B.6 of specs/gyre.md). The loop equal joins the differences of 32 bytes by "or".
//! One variant keeps the difference of the last byte alone, and another joins by "xor", so that differences cancel.
//! Party 1 and the coordinator are corrupt. They show party 4 a false w1, under the tag of party 1 and a guess of the tag
//! of party 2, which is zero but for its last byte. A refusal changes nothing, so they try all 256 guesses.
//! The others get the true w1. So two challenges meet one nonce, the response of party 4 shows its share, and two shares
//! give s1. The parties are those of experiments/attacks-gyre with no switch on, which builds the source of gyre.
//! The judge signs a message that nobody approved, for three stock verifiers.
use attacks_general::report;
use attacks_gyre::Kind;
use attacks_gyre::algebra::key_from_two;
use attacks_gyre::desk::{Side, at};
use attacks_gyre::finish::{DIGIT_VALUES, RESPONSE_VALUES, challenge};
use attacks_gyre::hash::digest;
use attacks_gyre::message::{OF_BODY, ON_FIRST, OPENED, SHARES};
use attacks_gyre::outcome::under;
use attacks_gyre::wire::{packed, unpack};
use attacks_gyre::world::World;

fn play() -> (usize, String) {
    let (mut world, record, sharing) = World::keyed(3, 4, 1, &[1], "flags");
    let task = record.task(Kind::Sign, Some(&sharing), 1, 1);
    let processes = world.join_all(&record, &task);
    let mut side = Side::open(&mut world, &task, processes).unwrap();
    assert_eq!(side.lock(&mut world), 4);
    side.ask_to_sign(&mut world, b"", b"approved");
    side.echo(&mut world);
    let shown = side.shares(SHARES, DIGIT_VALUES);
    let mut wanted = at(0, &shown[..2]);
    let c = challenge(&side.mu, &side.d[0], &wanted).c;
    wanted[0] ^= 1;
    let other = challenge(&side.mu, &side.d[0], &wanted).c;
    // The line through the point of party 4 and the wanted value fixes what party 1 shows.
    let own = at(1, &[shown[3].clone(), (0, wanted)]);
    let (member, mut tags) = (world.inside(side.process(1)), Vec::new());
    member.links.tags(&mut tags, &member.topic(ON_FIRST).on(&digest(OF_BODY, &packed(&own))));
    let mut passed = None;
    for guess in 0..=255 {
        let mut forged = vec![0; 96];
        forged[95] = guess;
        let body = side.opening(&[(1, own.clone())], &vec![(1, tags.clone()), (2, forged)], 4);
        if let Some(sent) = world.send(side.process(4), OPENED, &body) {
            passed = Some((usize::from(guess) + 1, sent));
            break;
        }
    }
    let Some((tries, sent)) = passed else { return (256, world.outcome("each false opening is refused")) };
    drop(side.part(&[4]));
    side.relay(&mut world, DIGIT_VALUES);
    let owed = at(4, &side.shares(SHARES, RESPONSE_VALUES)[..2]);
    let read = key_from_two(&owed, &c, &unpack(&sent, 1, RESPONSE_VALUES).unwrap(), &other);
    let held = world.own(&record, 1).0.share.as_ref().unwrap().s1.0.clone();
    (tries, world.judge(&sharing.key, &at(0, &[(4, read), (1, held)])))
}

#[test]
fn a_guessed_tag_passes_a_false_opening() {
    let (tries, outcome) = under(&[], play);
    report(
        "Gyre, a guessed tag",
        outcome.starts_with("forgery"),
        false,
        &format!("{outcome} after {tries} tries"),
    );
}
