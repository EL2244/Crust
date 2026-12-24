//! The two signing rounds on edited presignatures, shares, tickets and records.
#![no_main]

use faest::params::{N_MASK, N_MULT};
use tf_core::shake::tagged_hash;
use tf_fuzz::Input;
use tf_fuzz::group::{Group, MESSAGE};
use tf_threshold::potluck::{self, Order, Presignature, Share, Ticket};
use tf_threshold::{PartySet, SOURCE_CHECKSUM};

/// The shares as a corrupt sender (or a coordinator mixing up the senders) could deliver them, plus
/// whether they have the right lengths and come from enough distinct signers.
fn deliver(
    input: &mut Input,
    group: &Group,
    shares: impl Iterator<Item = (u8, Share)>,
) -> Option<(Vec<Share>, bool)> {
    let (mut senders, mut fit) = (Vec::new(), true);
    let deliver = |(party, share): (u8, Share)| {
        let (party, valid) = (party ^ input.length(64) as u8, share.to_bytes());
        let bytes = input.edit(&valid);
        fit &= bytes.len() == valid.len()
            && group.presignature.signers().contains(party)
            && !senders.contains(&party);
        senders.push(party);
        let share = Share::from_bytes(party, &bytes).ok();
        assert_eq!(share.as_ref().map(Share::to_bytes), bytes.len().is_multiple_of(16).then_some(bytes));
        share
    };
    let shares: Vec<_> = shares.map(deliver).collect::<Option<_>>()?;
    let enough = shares.len() >= group.keys[0].threshold();
    Some((shares, fit && enough))
}

fn coordinator(input: &mut Input, group: &Group) -> Option<()> {
    let (key, sid, holders) = (group.keys[0].public_key(), group.presignature.sid(), group.keys[0].holders());
    let (tau, ell) = (key.scheme.params.tau(), key.scheme.params.ell());
    let public = 16 + tau * (key.scheme.params.leaf_commitment_bytes() + ell / 8) + N_MASK * N_MULT / 8 + 64;
    let bytes = input.edit_field(&group.presignature.to_bytes(), &[32, 4, public, 56, 7]);
    let presignature = Presignature::from_bytes(key, &bytes).ok()?;
    assert_eq!(presignature.to_bytes(), bytes);

    let absent = PartySet::from_bytes([input.byte(), 0, 0, 0]);
    let quorum = PartySet::new(holders.iter().filter(|&party| !absent.contains(party)));
    let signer = |party: u8| {
        (&group.keys[usize::from(party)], group.store(party.into(), &group.records[usize::from(party)]))
    };
    let first = quorum.iter().filter_map(|party| {
        let (key, store) = signer(party);
        let share = potluck::round1(key, &store, &Order { sid, quorum, message: MESSAGE });
        assert_eq!(share.is_ok(), quorum.len() >= key.threshold());
        Some((party, share.ok()?))
    });
    let (first, fit) = deliver(input, group, first)?;
    let tickets = presignature.tickets(key, MESSAGE, &first);
    assert!(presignature != group.presignature || tickets.is_ok() == fit);
    let tickets = tickets.ok()?;
    assert_eq!(tickets.len(), presignature.signers().len());

    let second = holders.iter().zip(&tickets).filter(|(party, _)| quorum.contains(*party)).filter_map(
        |(party, ticket)| {
            let (key, store) = signer(party);
            let share = potluck::round2(key, &store, sid, MESSAGE, ticket);
            assert_eq!(share.is_ok(), *ticket == group.tickets[usize::from(party)]);
            Some((party, share.ok()?))
        },
    );
    let ((second, fit), ticket) = (deliver(input, group, second)?, input.edit(&tickets[0].to_bytes()));
    let signature = presignature.combine(key, MESSAGE, &Ticket::from_bytes(&ticket).ok()?, &second).ok()?;
    Some(assert!(signature == group.signature && fit))
}

fn signer(input: &mut Input, group: &Group) {
    let (me, sid) = (input.below(group.records.len()), group.presignature.sid());
    let (key, mut record, forged) = (&group.keys[me], input.edit(&group.records[me]), input.flag());
    if forged {
        let checksum = |body: &[u8]| {
            tagged_hash("threshold-faest record", &[SOURCE_CHECKSUM.as_bytes(), &sid, body]).bytes::<16>()
        };
        tf_fuzz::repair(&mut record, checksum);
    }
    let (store, intact) = (group.store(me, &record), record == *group.records[me]);
    assert!(forged || potluck::pool(key, &store, sid).is_ok() == intact);

    let mut bound = None;
    for _ in 0..2 {
        let (quorum, message) = (input.edit(&key.holders().to_bytes()), input.edit(MESSAGE));
        let quorum = PartySet::from_bytes(quorum.try_into().unwrap_or_default());
        let answered = potluck::round1(key, &store, &Order { sid, quorum, message: &message }).is_ok();
        let fits =
            quorum.contains(key.me()) && quorum.is_subset(key.holders()) && quorum.len() >= key.threshold();
        assert!(!answered || *bound.get_or_insert(message.clone()) == message);
        assert!((forged && !intact) || answered == (intact && fits && bound.as_ref() == Some(&message)));
        assert!(!intact || !fits || bound.is_some());
    }
    let (bytes, message) =
        (input.edit_field(&group.tickets[me].to_bytes(), &[Ticket::BYTES - 16]), input.edit(MESSAGE));
    let Ok(ticket) = Ticket::from_bytes(&bytes) else { return assert_ne!(bytes.len(), Ticket::BYTES) };
    assert_eq!(ticket.to_bytes(), bytes);
    let answered = potluck::round2(key, &store, sid, &message, &ticket).is_ok();
    assert!((forged && !intact) || answered == (intact && ticket == group.tickets[me] && message == MESSAGE));
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let input = &mut Input(data);
    let group = Group::get(input.byte());
    if input.flag() { signer(input, group) } else { coordinator(input, group).unwrap_or(()) }
});
