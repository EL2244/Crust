//! What a party tests before its first message, and calls out of turn. The caller names the committee, the share and
//! the message, and bytes from the coordinator that name others are refused.
mod common;

use common::{Group, LOPSIDED, STANDARD, batch, committee, consent, keygen, lucky, reshare, sign_key_file};
use harness::Meter;
use harness::seed::Seeds;
use moulin_core::hash::{encode, spans_most};
use moulin_unaided::engine::Plain;
use moulin_unaided::{
    Abort, Batch, Committee, Consent, Coordinator, Crs, GroupKey, Identity, Join, Keygen, Kind, Mark, NAME,
    Party, Prepare, Reshare, Session, Share, Step, Task, formatted, framed,
};

const SEEDS: Seeds = Seeds::Fixed("admit");
const REFUSED: Option<Abort> = Some(Abort::Task);

fn group(crs: &mut Crs, seeds: Seeds) -> Group {
    lucky(|number| keygen::<Plain>(&mut Meter::new(3), crs, (2, 3), STANDARD, seeds, number)).unwrap()
}

/// A task with one of its parts written again.
fn with_part(task: &[u8], part: usize, bytes: &[u8]) -> Vec<u8> {
    let mut parts: Vec<&[u8]> = spans_most(task, 8).unwrap().iter().map(|span| span.of(task)).collect();
    parts[part] = bytes;
    encode(&parts).to_vec()
}

#[test]
fn key_generation_runs_on_the_callers_committee() {
    let ((identities, ours), (strangers, other)) =
        (committee(2, 2, STANDARD, SEEDS, 0), committee(2, 2, STANDARD, Seeds::Fixed("strangers"), 0));
    let mut crs = Crs::new();
    crs.prepare_keygen(&ours).unwrap();
    let task = |committee| Keygen::<Plain>::coordinator(committee).unwrap().1;
    let start =
        |crs: &Crs, identity, task: &[u8]| Keygen::<Plain>::party(crs, identity, &ours, task, [1; 64]).err();
    assert_eq!(start(&crs, &identities[0], &task(&ours)), None);
    assert_eq!(start(&crs, &identities[0], &task(&other)), REFUSED);
    assert_eq!(start(&crs, &strangers[0], &task(&ours)), REFUSED);
    assert_eq!(start(&Crs::new(), &identities[0], &task(&ours)), REFUSED);
}

#[test]
fn a_batch_runs_on_the_callers_share() {
    let mut crs = Crs::new();
    let (ours, other) = (group(&mut crs, SEEDS), group(&mut crs, Seeds::Fixed("another key")));
    crs.prepare_batch(&ours.committee, &ours.key, &[1, 2, 3], 8).unwrap();
    let open = |committee, key, signers: &[u8], attempts| {
        Batch::<Plain>::coordinator(committee, key, signers, attempts).map(|opened| opened.1)
    };
    let task = open(&ours.committee, &ours.key, &[1, 2], 4).unwrap();
    let start = |crs: &Crs, i: usize, share: usize, task: &[u8]| {
        Batch::<Plain>::party(crs, &ours.identities[i], &ours.shares[share], task, [1; 64]).err()
    };
    assert_eq!(start(&crs, 0, 0, &task), None);
    // Another party's share, a party that is no signer, and a reference string that is not expanded.
    assert_eq!(
        [start(&crs, 1, 0, &task), start(&crs, 2, 2, &task), start(&Crs::new(), 0, 0, &task)],
        [REFUSED; 3]
    );
    // Another kind, size, committee, list of signers (one that is no party, one listed twice) and sharing.
    let parts: [(usize, &[u8]); 8] = [
        (1, &[1]),
        (2, &[5]),
        (2, &[36]),
        (3, &other.committee.hash()),
        (4, &[1, 1, 0]),
        (4, &[2, 1, 0, 4, 0]),
        (4, &[2, 1, 0, 1, 0]),
        (5, other.key.name()),
    ];
    for (part, bytes) in parts {
        assert_eq!(start(&crs, 0, 0, &with_part(&task, part, bytes)), REFUSED, "part {part}");
    }
    assert_eq!(with_part(&task, 4, &[2, 1, 0, 2, 0]), task);
    assert_eq!(open(&other.committee, &ours.key, &[1, 2], 4).err(), REFUSED);
    assert_eq!(open(&ours.committee, &ours.key, &[1], 4).err(), REFUSED);
    // The expansion takes a quorum of the key's committee and a size of batch.
    for signers in [&[0, 1][..], &[1, 4], &[1, 1], &[2, 1], &[1], &Vec::from_iter(1..=128)] {
        assert_eq!(crs.prepare_batch(&ours.committee, &ours.key, signers, 4).err(), REFUSED);
        assert_eq!(crs.prepare_reshare(&ours.committee, &ours.key, signers).err(), REFUSED);
    }
    for attempts in [0, 6] {
        assert_eq!(crs.prepare_batch(&ours.committee, &ours.key, &[1, 2], attempts).err(), REFUSED);
    }
    assert_eq!(crs.prepare_batch(&other.committee, &ours.key, &[1, 2], 4).err(), REFUSED);
    assert_eq!(crs.prepare_reshare(&other.committee, &ours.key, &[1, 2]).err(), REFUSED);
}

#[test]
fn a_resharing_goes_to_the_callers_committee() {
    let mut crs = Crs::new();
    let (old, other) = (group(&mut crs, SEEDS), group(&mut crs, Seeds::Fixed("another key")));
    crs.prepare_reshare(&old.committee, &old.key, &[1, 2]).unwrap();
    let ((fresh, new), (_, elsewhere)) =
        (committee(2, 2, STANDARD, SEEDS, 1), committee(2, 2, STANDARD, SEEDS, 2));
    let open = |committee: &Committee, key, signers: &[u8], new: &Committee| {
        Reshare::<Plain>::coordinator(committee, key, signers, new).map(|opened| opened.1)
    };
    let (task, astray) =
        (open(&old.committee, &old.key, &[1, 2], &new), open(&old.committee, &old.key, &[1, 2], &elsewhere));
    let (task, astray) = (task.unwrap(), astray.unwrap());
    let give = |crs: &Crs, identity, share: &Share, task: &[u8]| {
        Reshare::<Plain>::party(crs, identity, share, &new, &consent(share, &new), task, [1; 64]).err()
    };
    let join = |identity: &Identity, key, task: &[u8]| {
        Join::<Plain>::party(identity, &old.committee, key, &new, task, [1; 64]).err()
    };
    let (first, share) = (&old.identities[0], &old.shares[0]);
    assert_eq!((give(&crs, first, share, &task), join(&fresh[0], &old.key, &task)), (None, None));
    // A task for another committee, at an old party and at a new one.
    assert_eq!((give(&crs, first, share, &astray), join(&fresh[0], &old.key, &astray)), (REFUSED, REFUSED));
    // Fewer than T signers, another party's share, no signer, no expansion, another key, and a stranger.
    let few = with_part(&task, 4, &[1, 1, 0]);
    assert_eq!((give(&crs, first, share, &few), join(&fresh[0], &old.key, &few)), (REFUSED, REFUSED));
    assert_eq!(give(&crs, &old.identities[1], share, &task), REFUSED);
    assert_eq!(give(&crs, &old.identities[2], &old.shares[2], &task), REFUSED);
    assert_eq!(give(&Crs::new(), first, share, &task), REFUSED);
    assert_eq!((join(&fresh[0], &other.key, &task), join(first, &old.key, &task)), (REFUSED, REFUSED));
    assert_eq!(open(&other.committee, &old.key, &[1, 2], &new).err(), REFUSED);
    // The new committee has the old key set, a greater order number, and keys of its own.
    let with = |set, first: &Identity, order| {
        let keys = [first.public_key().to_vec(), fresh[1].public_key().to_vec()];
        open(&old.committee, &old.key, &[1, 2], &Committee::new(2, set, &keys, [0; 32], order).unwrap()).err()
    };
    assert_eq!(with(STANDARD, &fresh[0], 1), None);
    assert_eq!(
        [with(LOPSIDED, &fresh[0], 1), with(STANDARD, &fresh[0], 0), with(STANDARD, first, 1)],
        [REFUSED; 3]
    );
}

/// A host may find the share by the task and the consent by its target, or the consent by its share and the target by
/// the task.
#[test]
fn a_resharing_needs_a_consent_for_its_share_and_target() {
    let mut crs = Crs::new();
    let (old, other) = (group(&mut crs, SEEDS), group(&mut crs, Seeds::Fixed("another key")));
    crs.prepare_reshare(&old.committee, &old.key, &[1, 2]).unwrap();
    let [new, elsewhere] = [1, 2].map(|order| committee(2, 2, STANDARD, SEEDS, order).1);
    let task = Reshare::<Plain>::coordinator(&old.committee, &old.key, &[1, 2], &new).unwrap().1;
    let give = |given: Consent| {
        Reshare::<Plain>::party(&crs, &old.identities[0], &old.shares[0], &new, &given, &task, [1; 64]).err()
    };
    assert_eq!(give(consent(&old.shares[0], &new)), None);
    assert_eq!(give(consent(&other.shares[0], &new)), REFUSED);
    assert_eq!(give(consent(&old.shares[1], &new)), REFUSED);
    assert_eq!(give(consent(&old.shares[0], &elsewhere)), REFUSED);
}

#[test]
fn an_old_share_joins_no_batch_of_the_new_sharing() {
    let mut crs = Crs::new();
    let old = group(&mut crs, SEEDS);
    let new = reshare::<Plain>(&mut Meter::new(5), &mut crs, &old, &[1, 2], (2, 2), SEEDS, 0).unwrap();
    crs.prepare_batch(&new.committee, &new.key, &[1, 2], 4).unwrap();
    crs.prepare_batch(&old.committee, &old.key, &[1, 2], 4).unwrap();
    let task = Batch::<Plain>::coordinator(&new.committee, &new.key, &[1, 2], 4).unwrap().1;
    let start =
        |group: &Group| Batch::<Plain>::party(&crs, &group.identities[0], &group.shares[0], &task, [1; 64]);
    assert_eq!((start(&new).err(), start(&old).err()), (None, REFUSED));
}

#[test]
fn a_signer_takes_its_own_message_and_batch_and_each_attempt_once() {
    let mut crs = Crs::new();
    let group = group(&mut crs, SEEDS);
    let mut ready =
        |number| batch::<Plain>(&mut Meter::new(3), &mut crs, &group, &[1, 3], 8, SEEDS, number).unwrap();
    let (mut ours, mut other) = (ready(0), ready(1));
    let ([mine, theirs], left) =
        ([b"mine", b"else"].map(|m| formatted(b"", m).unwrap()), ours.coordinator.left());
    let (refused, on) = (Some(Abort::Request), group.shares[0].key_file());
    let request = ours.coordinator.request(&left[..1], &mine).unwrap().1;
    // The caller can tell the batch and its signers before it consents.
    assert!(
        ours.signers[0].sid() == ours.coordinator.sid() && ours.signers[0].sid() != other.signers[0].sid()
    );
    assert_eq!(ours.signers[0].signers(), [1, 3]);
    // Another message, another batch, and then the same attempt twice.
    assert_eq!(ours.signers[0].sign(&on, &request, &theirs).err(), refused);
    assert_eq!(other.signers[0].sign(&on, &request, &mine).err(), refused);
    assert!(ours.signers[0].sign(&on, &request, &mine).is_ok());
    assert_eq!(ours.signers[0].sign(&on, &request, &mine).err(), refused);
    assert_eq!(ours.signers[0].left(), left[1..]);
    // A message that FIPS 204 did not format, too long a list, and each side's call at the other.
    let empty = ours.coordinator.request(&left[1..2], &[]).unwrap().1;
    assert_eq!(ours.signers[0].sign(&on, &empty, &[]).err(), refused);
    assert_eq!(ours.coordinator.request(&[0; 256], &mine).err(), refused);
    assert_eq!(ours.signers[0].request(&left[2..3], &mine).err(), Some(Abort::OutOfTurn));
    assert_eq!(ours.coordinator.sign(&on, &request, &mine).err(), Some(Abort::OutOfTurn));
    // The rounds read the batch of the request: not another batch, the coordinator's copy or another signer's.
    for (k, due) in
        [None, Some(Abort::OutOfTurn), Some(Abort::OutOfTurn), Some(Abort::OutOfTurn)].into_iter().enumerate()
    {
        let request = ours.coordinator.request(&left[2 + k..3 + k], &mine).unwrap().1;
        let (mut party, _) = ours.signers[0].sign(&on, &request, &mine).unwrap();
        let context = [&ours.signers[0], &other.signers[0], &ours.coordinator, &ours.signers[1]][k];
        assert_eq!(party.round(context, &[0; 4_224]).err(), due);
    }
}

/// A request lists attempts of the batch, each once, and a signer takes only an M' that FIPS 204 formats (first byte 0
/// or 1). A refused request spends nothing; each refusal has a twin that is taken.
#[test]
fn a_request_lists_each_attempt_once_and_takes_a_formatted_message() {
    let mut crs = Crs::new();
    let group = group(&mut crs, SEEDS);
    let mut ours = batch::<Plain>(&mut Meter::new(3), &mut crs, &group, &[1, 3], 8, SEEDS, 2).unwrap();
    let (mine, left, refused) =
        (formatted(b"", b"mine").unwrap(), ours.coordinator.left(), Some(Abort::Request));
    assert!(left.len() >= 4, "the batch has four attempts left");
    let on = group.shares[0].key_file();
    // The coordinator lists no attempt twice.
    assert_eq!(ours.coordinator.request(&[left[0], left[0]], &mine).err(), refused);
    // A signer refuses a list that names one attempt twice, and then takes the same attempts listed once each.
    let request = ours.coordinator.request(&left[0..2], &mine).unwrap().1;
    let parts: Vec<&[u8]> = spans_most(&request, 3).unwrap().iter().map(|span| span.of(&request)).collect();
    let twice = encode(&[parts[0], &[2, left[0], left[0]], parts[2]]).to_vec();
    assert_eq!(ours.signers[0].sign(&on, &twice, &mine).err(), refused);
    // An attempt number outside the batch is refused at both ends, and spends nothing.
    assert_eq!(ours.coordinator.request(&[8], &mine).err(), refused);
    let outside = encode(&[parts[0], &[1, 200], parts[2]]).to_vec();
    assert_eq!(ours.signers[0].sign(&on, &outside, &mine).err(), refused);
    assert_eq!(ours.signers[0].left(), left);
    assert!(ours.signers[0].sign(&on, &request, &mine).is_ok());
    assert_eq!(ours.signers[0].left(), left[2..]);
    // A spent attempt before one that is left.
    let spent = encode(&[parts[0], &[2, left[1], left[2]], parts[2]]).to_vec();
    assert_eq!(ours.signers[0].sign(&on, &spent, &mine).err(), refused);
    assert_eq!(ours.signers[0].left(), left[2..]);
    // A message whose first byte is 2 is refused on a request made for it; one whose first byte is 1 is taken.
    for (first, taken) in [(2u8, false), (1, true)] {
        let message = [&[first, 0][..], &named(3, 64)].concat();
        let number = if taken { 3 } else { 2 };
        let request = ours.coordinator.request(&left[number..number + 1], &message).unwrap().1;
        assert_eq!(ours.signers[0].sign(&on, &request, &message).is_ok(), taken, "first byte {first}");
    }
    assert_eq!(ours.signers[0].left().len(), left.len() - 3);
}

/// An application cannot obtain the signature on which old shares are erased. The call made for it gives one.
#[test]
fn only_its_own_call_signs_the_key_file() {
    let mut crs = Crs::new();
    let group = group(&mut crs, SEEDS);
    let mut ready = batch::<Plain>(&mut Meter::new(3), &mut crs, &group, &[1, 3], 4, SEEDS, 0).unwrap();
    let (file, left) = (group.key.key_file(group.committee.order()), ready.coordinator.left());
    let request = ready.coordinator.request(&left[..1], &file).unwrap().1;
    assert_eq!(ready.signers[0].sign(&file, &request, &file).err(), Some(Abort::Request));
    assert!(ready.signers[0].sign_key_file(&group.marks[0], &request).is_ok());
    let other = ready.coordinator.request(&left[1..2], &group.key.key_file(7)).unwrap().1;
    assert_eq!(ready.signers[0].sign_key_file(&group.marks[0], &other).err(), Some(Abort::Request));
}

/// The identifier of a hash of NIST with this last byte, and a digest of this length.
fn named(id: u8, size: usize) -> Vec<u8> {
    [&[6, 9, 0x60, 0x86, 0x48, 1, 0x65, 3, 4, 2, id][..], &vec![7; size]].concat()
}

/// A consent names a sharing. One for another key, or for this key before or after a move, signs nothing here.
#[test]
fn a_consent_serves_its_own_sharing_alone() {
    let mut crs = Crs::new();
    let (ours, theirs) = (group(&mut crs, SEEDS), group(&mut crs, Seeds::Fixed("another key")));
    let mut meter = Meter::new(5);
    let moved = lucky(|n| reshare::<Plain>(&mut meter, &mut crs, &ours, &[1, 3], (2, 2), SEEDS, n)).unwrap();
    let mut ready = batch::<Plain>(&mut meter, &mut crs, &ours, &[1, 3], 4, SEEDS, 0).unwrap();
    let (message, left) = (formatted(b"", b"m").unwrap(), ready.coordinator.left());
    let request = ready.coordinator.request(&left[..1], &message).unwrap().1;
    let own = ours.shares[0].key_file();
    assert_eq!(own, ready.signers[0].key_file());
    for other in [theirs.shares[0].key_file(), moved.shares[0].key_file(), own[..64].to_vec(), Vec::new()] {
        assert_eq!(ready.signers[0].sign(&other, &request, &message).err(), Some(Abort::Request));
        assert_eq!(ready.signers[0].left(), left);
    }
    assert!(ready.signers[0].sign(&own, &request, &message).is_ok());
}

/// The mark comes with the end of the session alone, and serves one share: not another party's, sharing's or key's.
#[test]
fn a_key_file_needs_the_mark_of_the_own_share() {
    let mut crs = Crs::new();
    let (old, theirs) = (group(&mut crs, SEEDS), group(&mut crs, Seeds::Fixed("another key")));
    let mut meter = Meter::new(5);
    let new = lucky(|n| reshare::<Plain>(&mut meter, &mut crs, &old, &[1, 3], (2, 2), SEEDS, n)).unwrap();
    let mut ready = batch::<Plain>(&mut meter, &mut crs, &new, &[1, 2], 4, SEEDS, 0).unwrap();
    let (file, left) = (new.shares[0].key_file(), ready.coordinator.left());
    let request = ready.coordinator.request(&left[..1], &file).unwrap().1;
    for other in [&new.marks[1], &old.marks[0], &theirs.marks[0]] {
        assert_eq!(ready.signers[0].sign_key_file(other, &request).err(), Some(Abort::Request));
        assert_eq!(ready.signers[0].left(), left);
    }
    assert_eq!(ready.coordinator.sign_key_file(&new.marks[1], &request).err(), Some(Abort::OutOfTurn));
    // What a host has at Step::Store or finds at a restart reads as no mark, and nor does a torn record.
    let (own, stored) = (&new.identities[0], new.marks[0].write(&new.identities[0]));
    let (name, share) = (new.key.name().to_vec(), new.shares[0].write().to_vec());
    let long = [&stored[..], &[0]].concat();
    for bytes in [name, share, file.clone(), stored[..98].to_vec(), long, vec![0; 99], Vec::new()] {
        assert!(Mark::read(own, &bytes).is_none());
    }
    for at in 0..stored.len() {
        let mut torn = stored.clone();
        torn[at] ^= 1;
        assert!(Mark::read(own, &torn).is_none(), "byte {at}");
    }
    // Public values give no mark, with no tag or with the tag of another party.
    let public = [&[0xfe][..], &file, &[1]].concat();
    assert_eq!(stored[..67], public);
    assert!(Mark::read(own, &public).is_none());
    assert!(Mark::read(own, &new.marks[0].write(&new.identities[1])).is_none());
    assert!(ready.signers[0].sign_key_file(&Mark::read(own, &stored).unwrap(), &request).is_ok());
}

/// No step before the last gives a mark: a party that has stored its share and misses the last echo has none.
#[test]
fn the_mark_comes_with_the_last_echo() {
    let (identities, committee) = committee(2, 2, STANDARD, SEEDS, 0);
    let mut crs = Crs::new();
    crs.prepare_keygen(&committee).unwrap();
    for number in 0.. {
        let (mut desk, task) = Keygen::<Plain>::coordinator(&committee).unwrap();
        let start = |i: usize| {
            Keygen::<Plain>::party(&crs, &identities[i], &committee, &task, SEEDS.get("marks", i, number))
        };
        let (mut parties, mut sent): (Vec<_>, Vec<_>) = (0..2).map(|i| start(i).unwrap()).unzip();
        let mut stored = false;
        loop {
            (0..2).for_each(|i| desk.take(i, &sent[i]).unwrap());
            let Ok(turn) = desk.close(&crs) else { break };
            let mut reply = turn.replies.to(0);
            if stored {
                // The last echo passes at one party, and fails at the other.
                let done = Keygen::round(&mut parties[1], &crs, &turn.replies.to(1));
                assert!(matches!(done, Ok(Step::Done((share, mark))) if mark.fits(&share.key_file(), 2)));
                *reply.last_mut().unwrap() ^= 1;
                assert!(Keygen::round(&mut parties[0], &crs, &reply).is_err());
                return;
            }
            let steps = [0, 1].map(|i| Keygen::round(&mut parties[i], &crs, &turn.replies.to(i)));
            if steps.iter().any(|step| step.is_err()) {
                break;
            }
            for (i, step) in steps.into_iter().enumerate() {
                match step.unwrap() {
                    Step::Send(message) => sent[i] = message,
                    Step::Store(_, message) => (sent[i], stored) = (message, true),
                    _ => panic!("no mark before the last echo"),
                }
            }
        }
        assert!(number < 8, "a key passes");
    }
}

/// A key at two places is refused wherever the places lie.
#[test]
fn a_committee_holds_no_key_twice() {
    let keys = Vec::from_iter((0..4).map(|i| moulin_unaided::Identity::new([i; 64]).public_key().to_vec()));
    let made = |at: [usize; 4]| {
        moulin_unaided::Committee::new(2, 0, &at.map(|i| keys[i].clone()), [0; 32], 5).is_some()
    };
    assert!(made([0, 1, 2, 3]) && made([3, 1, 0, 2]), "the twins");
    assert!(!made([0, 1, 0, 3]) && !made([0, 1, 2, 1]) && !made([0, 1, 2, 0]) && !made([0, 1, 2, 2]));
}

/// A key starts at the order 0, since one that starts at the top could never move.
#[test]
fn key_generation_starts_at_order_zero() {
    for (order, due) in [(0, None), (1, Some(Abort::Task)), (u64::MAX, Some(Abort::Task))] {
        let (identities, committee) = committee(2, 2, STANDARD, SEEDS, order);
        let mut crs = Crs::new();
        crs.prepare_keygen(&committee).unwrap();
        assert_eq!(Keygen::<Plain>::coordinator(&committee).err(), due);
        let (hash, signers) = (committee.hash(), vec![1, 2]);
        let (design, kind, name, resharing) = (NAME, Kind::KeyGen, None, None);
        let task = Task { design, kind, attempts: 0, committee: hash, signers, name, resharing }.write();
        assert_eq!(Keygen::<Plain>::party(&crs, &identities[0], &committee, &task, [1; 64]).err(), due);
    }
}

/// The forms of M': pure with a context that fits, or with one of five hashes and a digest of its length.
#[test]
fn a_message_has_a_form_of_fips_204_and_no_weak_hash() {
    let with = |context: &[u8], rest: &[u8]| [&[1, context.len() as u8][..], context, rest].concat();
    for id in 0..=255u8 {
        for size in [0, 28, 32, 47, 48, 49, 63, 64, 65] {
            let strong = [(2, 48), (9, 48), (3, 64), (10, 64), (12, 64)].contains(&(id, size));
            assert_eq!(framed(&with(b"", &named(id, size))), strong, "{id} {size}");
            assert_eq!(framed(&with(&[5; 255], &named(id, size))), strong, "{id} {size}");
        }
    }
    for at in 0..10 {
        let mut other = named(3, 64);
        other[at] ^= 1;
        assert!(!framed(&with(b"", &other)), "byte {at}");
    }
    assert!(framed(&[0, 0]) && framed(&[0, 1, 9]) && framed(&formatted(&[5; 255], b"").unwrap()));
    assert_eq!(formatted(&[5; 256], b""), None);
    let short = named(3, 0);
    for message in
        [&[][..], &[0], &[1], &[0, 1], &[0, 2, 9], &[1, 0], &[1, 1], &[2, 0], &with(b"", &short[..10])]
    {
        assert!(!framed(message), "{message:?}");
    }
    // At the call: SHA-224 and SHA-256 are refused and spend nothing, and SHA-384 is taken.
    let mut crs = Crs::new();
    let group = group(&mut crs, SEEDS);
    let mut ready = batch::<Plain>(&mut Meter::new(3), &mut crs, &group, &[1, 3], 8, SEEDS, 2).unwrap();
    let (on, left) = (group.shares[0].key_file(), ready.coordinator.left());
    for (k, (id, size, taken)) in [(4, 28, false), (1, 32, false), (2, 48, true)].into_iter().enumerate() {
        let message = with(b"ctx", &named(id, size));
        let request = ready.coordinator.request(&left[k..k + 1], &message).unwrap().1;
        assert_eq!(ready.signers[0].sign(&on, &request, &message).is_ok(), taken);
    }
    assert_eq!(ready.signers[0].left().len(), left.len() - 1);
}

#[test]
fn the_coordinator_closes_a_round_only_with_all_messages() {
    let (crs, (_, committee)) = (Crs::new(), committee(2, 2, STANDARD, SEEDS, 0));
    let mut coordinator = Keygen::<Plain>::coordinator(&committee).unwrap().0;
    coordinator.take(0, &[1; 64]).unwrap();
    assert_eq!(coordinator.close(&crs).err(), Some(Abort::OutOfTurn));
    coordinator.take(1, &[2; 64]).unwrap();
    assert!(coordinator.close(&crs).is_ok());
}

/// Only a batch that is ready can take a request, since nothing else gives a value on which to call one. It comes
/// with the last reply and not before, and a signer whose last check fails gets none, also on a second call.
#[test]
fn a_batch_is_ready_only_after_its_last_check() {
    let mut crs = Crs::new();
    let group = group(&mut crs, SEEDS);
    crs.prepare_batch(&group.committee, &group.key, &[1, 2], 4).unwrap();
    let (mut coordinator, task) =
        Batch::<Plain>::coordinator(&group.committee, &group.key, &[1, 2], 4).unwrap();
    let start =
        |i: usize| Batch::<Plain>::party(&crs, &group.identities[i], &group.shares[i], &task, [1; 64]);
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = (0..2).map(|i| start(i).unwrap()).unzip();
    let last = loop {
        (0..2).for_each(|i| coordinator.take(i, &messages[i]).unwrap());
        let turn = coordinator.close(&crs).unwrap();
        if turn.done.is_some() {
            break turn.replies;
        }
        for i in 0..2 {
            let Ok(Step::Send(message)) = parties[i].round(&crs, &turn.replies.to(i)) else {
                panic!("a round is due")
            };
            messages[i] = message;
        }
    };
    let mut false_tag = last.to(1);
    *false_tag.last_mut().unwrap() ^= 1;
    assert!(matches!(parties[0].round(&crs, &last.to(0)), Ok(Step::Done(_))));
    assert_eq!(parties[1].round(&crs, &false_tag).err(), Some(Abort::Echo));
    assert_eq!([0, 1].map(|i| parties[i].round(&crs, &last.to(i)).err()), [Some(Abort::OutOfTurn); 2]);
}

/// The smaller set of the lopsided key serves 32 signers, in a resharing as in a batch.
#[test]
fn a_resharing_takes_no_more_signers_than_the_key_set_serves() {
    let any = group(&mut Crs::new(), SEEDS).key.write();
    let ((_, old), (fresh, new)) =
        (committee(2, 33, LOPSIDED, SEEDS, 0), committee(2, 2, LOPSIDED, SEEDS, 1));
    let key = GroupKey::read(&with_part(&any, 1, &old.hash())).unwrap();
    let open = |count: u8| {
        Reshare::<Plain>::coordinator(&old, &key, &Vec::from_iter(1..=count), &new).map(|opened| opened.1)
    };
    let join = |task: &[u8]| Join::<Plain>::party(&fresh[0], &old, &key, &new, task, [1; 64]).err();
    let listed = |count: u8| Vec::from_iter([count].into_iter().chain((1..=count).flat_map(|i| [i, 0])));
    let task = open(32).unwrap();
    assert_eq!(with_part(&task, 4, &listed(32)), task);
    assert_eq!((open(33).err(), join(&task)), (REFUSED, None));
    assert_eq!(join(&with_part(&task, 4, &listed(33))), REFUSED);
}

type Started<S> = Result<(Party<S>, Vec<u8>), Abort>;

/// How the first two places take the first reply: one with the expanded reference string, and one after it was dropped
/// and then again with it.
fn first_step<S: Session<Context = Crs>>(
    crs: &Crs,
    mut coordinator: Coordinator<S>,
    started: [Started<S>; 2],
) -> [Option<Abort>; 3] {
    let mut parties = started.map(Result::unwrap);
    for place in coordinator.owing() {
        let nonce = parties.get(place).map_or(vec![place as u8; 64], |party| party.1.clone());
        coordinator.take(place, &nonce).unwrap();
    }
    let replies = coordinator.close(crs).unwrap().replies;
    let mut take = |place: usize, crs| parties[place].0.round(crs, &replies.to(place)).err();
    [take(0, crs), take(1, &Crs::new()), take(1, crs)]
}

/// The caller passes the reference string to each round. One that lacks the session's parts is refused, and the
/// session goes on.
#[test]
fn each_round_tests_the_reference_string() {
    let mut crs = Crs::new();
    let old = group(&mut crs, SEEDS);
    let ((identities, ours), new) =
        (committee(2, 2, STANDARD, SEEDS, 0), committee(2, 2, STANDARD, SEEDS, 1).1);
    crs.prepare_batch(&old.committee, &old.key, &[1, 2], 4).unwrap();
    crs.prepare_reshare(&old.committee, &old.key, &[1, 2]).unwrap();
    let (coordinator, task) = Keygen::<Plain>::coordinator(&ours).unwrap();
    let started = [0, 1].map(|i| Keygen::party(&crs, &identities[i], &ours, &task, [1; 64]));
    assert_eq!(first_step(&crs, coordinator, started), [None, REFUSED, None]);
    let (coordinator, task) = Batch::<Plain>::coordinator(&old.committee, &old.key, &[1, 2], 4).unwrap();
    let started = [0, 1].map(|i| Batch::party(&crs, &old.identities[i], &old.shares[i], &task, [1; 64]));
    assert_eq!(first_step(&crs, coordinator, started), [None, REFUSED, None]);
    let (coordinator, task) = Reshare::<Plain>::coordinator(&old.committee, &old.key, &[1, 2], &new).unwrap();
    let started = [0, 1].map(|i| {
        let share = &old.shares[i];
        Reshare::party(&crs, &old.identities[i], share, &new, &consent(share, &new), &task, [1; 64])
    });
    assert_eq!(first_step(&crs, coordinator, started), [None, REFUSED, None]);
}

/// An old holder takes the key file of the new committee, and no file with another part or of another key.
#[test]
fn a_key_file_is_valid_for_its_parts_and_its_key_alone() {
    let mut crs = Crs::new();
    let (old, other) = (group(&mut crs, SEEDS), group(&mut crs, Seeds::Fixed("another key")));
    let mut meter = Meter::new(5);
    let new = lucky(|n| reshare::<Plain>(&mut meter, &mut crs, &old, &[1, 3], (2, 2), SEEDS, n)).unwrap();
    let mut ready = batch::<Plain>(&mut meter, &mut crs, &new, &[1, 2], 8, SEEDS, 0).unwrap();
    let left = ready.coordinator.left();
    let file = sign_key_file(&mut meter, &mut ready, &new, &left).unwrap().remove(0);
    let (hash, order, name) = (new.committee.hash(), new.committee.order(), new.key.name());
    assert!(old.key.accepts_key_file(&hash, order, name, &file));
    assert!(!old.key.accepts_key_file(&old.committee.hash(), order, name, &file));
    assert!(!old.key.accepts_key_file(&hash, order + 1, name, &file));
    assert!(!old.key.accepts_key_file(&hash, order, old.key.name(), &file));
    assert!(!other.key.accepts_key_file(&hash, order, name, &file));
    assert!(!old.key.accepts_key_file(&hash, order, name, &file[1..]));
}
