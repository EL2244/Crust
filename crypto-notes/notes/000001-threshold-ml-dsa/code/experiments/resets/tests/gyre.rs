//! Gyre: a locked batch serves any T of its members, so two sets of T can spend one attempt on two messages if all
//! members that they share are corrupt or copied.
#[path = "../../../gyre/examples/support/net.rs"]
mod support;

use gyre::coordinator::Event;
use gyre::message::{ATTESTED, LACK, SEEN, TAGS};
use gyre::online::request;
use gyre::task::Kind;
use harness::seed::Seeds;
use harness::{Meter, stock};
use resets::algebra::{forge, from_signatures};
use resets::{Forgery, NEVER};
use support::{Net, Party};

fn word(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap())
}

/// A member skips messages whose numbers lie below its count. So the coordinator moves the numbers of the second branch
/// on for a party that is kept, such that the last message of its first delivery is the next that it takes.
fn renumbered(party: &mut Party, delivery: &[u8]) -> Option<Vec<u8>> {
    let (member, mut moved, mut starts) = (party.member.as_mut().unwrap(), delivery.to_vec(), vec![0]);
    while let Some(&at) = starts.last().filter(|&&at| at < delivery.len()) {
        starts.push(at + 8 + word(delivery, at + 4) as usize);
    }
    starts.pop();
    let first = party.notes.is_empty();
    if let (Some(&last), true) = (starts.last(), first) {
        let seen = word(&member.step(Some(&party.identity), &[]).unwrap(), 1);
        party.notes.push((seen - word(delivery, last)).to_le_bytes().to_vec());
    }
    let (by_known, by) = (!party.notes.is_empty(), party.notes.first().map_or(0, |note| word(note, 0)));
    for at in starts.into_iter().filter(|&at| word(delivery, at) != u32::MAX) {
        moved[at..at + 4].copy_from_slice(&(word(delivery, at) + by).to_le_bytes());
    }
    let mut answer = member.step(Some(&party.identity), &moved).unwrap_or_default();
    assert!(!first || delivery.is_empty() || answer[0] == TAGS, "the member echoes the request");
    if answer.len() == 5 && [SEEN, LACK].contains(&answer[0]) {
        let count = word(&answer, 1) - by;
        answer[1..].copy_from_slice(&count.to_le_bytes());
    }
    if by_known && !answer.is_empty() {
        return noted(party, delivery, answer);
    }
    Some(answer)
}

/// Notes the kind of an answer.
fn noted(party: &mut Party, _: &[u8], answer: Vec<u8>) -> Option<Vec<u8>> {
    party.notes.push(answer[..1].to_vec());
    Some(answer)
}

/// Key generation and a locked batch of all n parties at T = 3 and f = 1, on fixed seeds. Then the listed parties alone
/// are reached with the message. A party that is kept runs on as the process of an earlier branch. It gives the key, the
/// signature if one comes, and the parties.
fn branch(
    n: usize,
    reached: &[usize],
    message: &[u8],
    kept: Option<(usize, Party)>,
) -> (Vec<u8>, Option<Vec<u8>>, Net) {
    let (mut meter, mut net) = (Meter::new(n), Net::new(n, Seeds::Fixed("resets")));
    let mut group = net.group(&(0..n).collect::<Vec<_>>(), 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let task = Net::task(&group, Kind::Sign, Some(&sharing), 16, 1);
    let mut batch = net.prepare(&mut meter, &mut group, &task).unwrap();
    if let Some((i, mut party)) = kept {
        party.plot = Some(renumbered);
        party.notes.clear();
        net.parties[i - 1] = party;
    }
    let mut away = Vec::new();
    for (i, party) in net.parties.iter_mut().enumerate() {
        party.cheat = Some(noted);
        match reached.contains(&(i + 1)) {
            true => assert!(party.member.as_mut().unwrap().approve(&group.committee.name(), b"", message)),
            false => away.push((i, party.member.take())),
        }
    }
    assert!(batch.sign(&request(b"", message).unwrap(), &[], &[]));
    let event = net.drive(&mut meter, &mut group, &mut batch);
    away.into_iter().for_each(|(i, member)| net.parties[i].member = member);
    (sharing.key.encoded().to_vec(), if let Event::Signature(sig, _) = event { Some(sig) } else { None }, net)
}

/// A party that both branches reach is corrupt or was copied after the lock, unless it is the good one, whose process
/// runs on from the first branch. The play starts again on other second messages until one is signed by the same
/// attempt as the first. None if the second branch does not sign, and then no share may have left any party.
fn two_branches(n: usize, first: &[usize], second: &[usize], good: usize) -> Option<Forgery> {
    for count in 0..5 {
        let (pk, one, mut net) = branch(n, first, b"one", None);
        let kept = (good > 0).then(|| (good, net.parties.remove(good - 1)));
        let (_, two, net) = branch(n, second, format!("two {count}").as_bytes(), kept);
        let Some(two) = two else {
            for &i in second {
                let notes = net.parties[i - 1].notes.iter().filter(|note| note.len() == 1);
                let kinds: Vec<u8> = notes.map(|note| note[0]).collect();
                let want = if i == good { &[TAGS, LACK][..] } else { &[TAGS, LACK, ATTESTED] };
                assert_eq!(kinds, want, "party {i} echoes, lacks a quorum and shows no share");
            }
            return None;
        };
        if let Some(s1) = from_signatures(&one.unwrap(), &two) {
            return Some(forge(&pk, &s1).expect("a forgery"));
        }
    }
    panic!("no attempt signed twice")
}

#[test]
fn four_members_fall_to_one_copy_beside_one_corrupt() {
    let f = two_branches(4, &[1, 2, 4], &[1, 3, 4], 3).unwrap();
    stock::assert_verifies(&f.pk, b"", NEVER, &f.sig);
    assert!(two_branches(4, &[1, 2, 4], &[1, 3, 4], 1).is_none());
}

#[test]
fn three_members_bear_one_copy_beside_one_corrupt() {
    assert!(two_branches(3, &[1, 2, 3], &[1, 2, 3], 2).is_none());
    let f = two_branches(3, &[1, 2, 3], &[1, 2, 3], 0).unwrap();
    stock::assert_verifies(&f.pk, b"", NEVER, &f.sig);
}
