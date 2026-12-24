//! Two sets of key tags of a corrupt giver under one name (specs/nunatak-stateless.md, section 6.2, and
//! proofs/stateless-four.md, Lemma 5).
//!
//! Honest party 0 loses its disk but the head, twice, and J gives it another set each time under an unchanged pair
//! key. J deals one session, and replays it to party 0 after the second loss. If the view does not fix the set, step 6
//! leaves twice under one pad.
#[path = "../../../nunatak-stateless/tests/common/mod.rs"]
mod common;
mod pairs;
use attacks_stateless::{report, roomy};
use nunatak_stateless::keygen::key::give_one;
use nunatak_stateless::link::{Kind, Session, formatted};
use nunatak_stateless::tags::{self, Tag};
use pairs::{Group, J, Talk, answer, difference};

const PLAY: &str = "step 6 on two sets";
const AS_BUILT: &str = "party 0 refuses the replay (Link)";

/// A loss of party 0 and its repair, in which J gives a set of its choice about party 1.
fn loss(group: &mut Group, label: &str) -> Vec<Tag> {
    let value = |i: usize| u32::from_le_bytes(harness::seed::fixed(label, i as u64)) % mldsa::Q;
    let set: Vec<Tag> = (0..2816).map(|k| std::array::from_fn(|row| value(9 * k + row))).collect();
    let (pairings, finals) = group.repair(0, None);
    let mut given = vec![give_one(&group.own.pair[0], &group.own.kd, J, 0, 1, true, &set)];
    (1..3).for_each(|p| given.extend(group.pair(p, &pairings[p])));
    group.deliver(0, finals, given);
    set
}

#[test]
fn two_sets_under_one_name() {
    roomy(|| {
        let mut group = Group::generate("attacks-stateless/pairs");
        let message = formatted(b"", b"message 0").expect("a message");
        let session =
            |kind, roles| Session { kind, plan: 1, roles, message: message.clone(), items: vec![(0, 0)] };
        let first = loss(&mut group, "a first set");
        let mut facts = Talk::new(&group.own, &session(Kind::Nonces, [J, 1, 0]), Default::default());
        facts.run(&mut group.signers, 7).expect("a rounding");
        let mut talk = Talk::new(&group.own, &session(Kind::Attempts, [J, 1, 0]), facts.cookies);
        talk.run(&mut group.signers, 7).expect("step 6");
        let second = loss(&mut group, "a second set");
        let again = match answer(&mut group.signers[0], &talk.replay(2, 7), &message) {
            Ok(reply) => reply.out,
            Err(e) => return report(PLAY, &format!("party 0 refuses the replay ({e:?})"), AS_BUILT),
        };
        let xor =
            difference(talk.sent[7][2][1].as_ref().expect("step 6"), again[1].as_ref().expect("step 6"));
        // J reads c of this attempt as an evaluator, and opens its own message to party 0 for its tags.
        let mut facts = Talk::new(&group.own, &session(Kind::Nonces, [2, 1, J]), Default::default());
        facts.run(&mut group.signers, 7).expect("a rounding");
        let mut other = Talk::new(&group.own, &session(Kind::Attempts, [2, 1, J]), facts.cookies);
        other.run(&mut group.signers, 6).expect("the rounding");
        let (own, c) = (&group.own, other.challenges(&group.own)[0]);
        let (pair, name, sent) = (&own.pair[0], &own.names[0], talk.sent[4][0][2].as_ref().expect("tags"));
        let dealt =
            nunatak_stateless::link::decrypt_named(pair, name, &talk.views[4], J, 0, sent).expect("tags");
        let base: Vec<Tag> =
            (0..6).map(|p| tags::decode(&dealt, dealt.len() - 27 * (11 - p)).expect("a tag")).collect();
        let tag = |set: &[Tag]| {
            let mut bytes = Vec::new();
            tags::encode(&tags::prove(&base, set, &c, &[5, 6, 7, 8, 9, 10]), &mut bytes);
            bytes
        };
        let formed: Vec<u8> = tag(&first).iter().zip(tag(&second)).map(|(a, b)| a ^ b).collect();
        let (values, tags) = (xor[..4416].iter().any(|&b| b != 0), xor[4416..].iter().any(|&b| b != 0));
        let outcome = format!(
            "values differ {values}, tags differ {tags}, J forms the XOR from c {}",
            formed == xor[4416..]
        );
        report(PLAY, &outcome, AS_BUILT);
    })
}
