//! The two signing rounds on edited presignatures, shares, tickets and records.
#![no_main]

use mqom_fuzz::{Group, MESSAGE};
use mqom_threshold::{
    Order, PartySet, Presignature, Rule, SOURCES, Share, Ticket, default_quorum, round1, round2,
};
use tf_core::shake::tagged_hash;
use tf_fuzz::Input;

/// The shares as a corrupt sender, or a coordinator that mixes up the senders, could deliver them, and
/// whether they have the right lengths and come from enough different signers.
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

/// The quorum that signs if none is named.
fn usual(group: &Group) -> PartySet {
    let quorum = default_quorum(&group.keys[0], &group.store(0, &group.records[0]), group.presignature.sid());
    quorum.unwrap().unwrap_or(group.keys[0].parties())
}

fn allowed(group: &Group, quorum: PartySet) -> bool {
    let (pool, threshold) = (group.keys[0].parties(), group.keys[0].threshold());
    quorum.is_subset(pool)
        && match group.rule {
            Rule::Overlap => 2 * quorum.len() >= pool.len() + threshold,
            Rule::Allot => quorum == usual(group) && quorum.len() == threshold,
            Rule::External => quorum.len() >= threshold,
        }
}

fn coordinator(input: &mut Input, group: &Group) -> Option<()> {
    let (key, sid) = (group.keys[0].public_key(), group.presignature.sid());
    let fields = [32, 5, mqom::Public::bytes(&key.params)];
    let bytes = input.edit_field(&group.presignature.to_bytes(), &fields);
    let presignature = Presignature::from_bytes(key, &bytes).ok()?;
    assert_eq!(presignature.to_bytes(), bytes);

    let (usual, changed) = (usual(group), PartySet::from_bytes([input.byte(), 0, 0, 0]));
    let quorum =
        PartySet::new(group.keys[0].parties().iter().filter(|&i| usual.contains(i) != changed.contains(i)));
    let signer = |party: u8| {
        (&group.keys[usize::from(party)], group.store(party.into(), &group.records[usize::from(party)]))
    };
    let first = quorum.iter().filter_map(|party| {
        let (key, store) = signer(party);
        let share = round1(key, &store, &Order { sid, quorum, message: MESSAGE });
        assert_eq!(share.is_ok(), allowed(group, quorum));
        Some((party, share.ok()?))
    });
    let (first, fit) = deliver(input, group, first)?;
    let tickets = presignature.tickets(key, MESSAGE, &first);
    assert!(presignature != group.presignature || tickets.is_ok() == fit);
    let tickets = tickets.ok()?;
    assert_eq!(tickets.len(), presignature.signers().len());

    let second = (0..group.keys.len() as u8)
        .zip(&tickets)
        .filter(|(party, _)| quorum.contains(*party))
        .filter_map(|(party, ticket)| {
            let (key, store) = signer(party);
            let share = round2(key, &store, sid, MESSAGE, ticket);
            assert_eq!(share.is_ok(), *ticket == group.tickets[usize::from(party)]);
            Some((party, share.ok()?))
        });
    let ((second, fit), ticket) = (deliver(input, group, second)?, input.edit(&tickets[0].to_bytes()));
    let signature = presignature.combine(key, MESSAGE, &Ticket::from_bytes(&ticket).ok()?, &second).ok()?;
    Some(assert!(signature == group.signature && fit))
}

fn signer(input: &mut Input, group: &Group) {
    let (me, sid) = (input.below(group.records.len()), group.presignature.sid());
    let (key, mut record, forged) = (&group.keys[me], input.edit(&group.records[me]), input.flag());
    if forged {
        let [ours, theirs] = SOURCES.map(str::as_bytes);
        tf_fuzz::repair(&mut record, |body| {
            tagged_hash("tmqom record", &[ours, theirs, &sid, body]).bytes::<16>()
        });
    }
    let (store, intact) = (group.store(me, &record), record == *group.records[me]);
    assert!(forged || default_quorum(key, &store, sid).is_ok() == intact);

    let mut bound = None;
    for _ in 0..2 {
        let (quorum, message) = (input.edit(&usual(group).to_bytes()), input.edit(MESSAGE));
        let quorum = PartySet::from_bytes(quorum.try_into().unwrap_or_default());
        let answered = round1(key, &store, &Order { sid, quorum, message: &message }).is_ok();
        let fits = quorum.contains(key.me()) && allowed(group, quorum);
        assert!(!answered || *bound.get_or_insert(message.clone()) == message);
        assert!((forged && !intact) || answered == (intact && fits && bound.as_ref() == Some(&message)));
        assert!(!intact || !fits || bound.is_some());
    }
    let (bytes, message) = (input.edit_field(&group.tickets[me].to_bytes(), &[64]), input.edit(MESSAGE));
    let Ok(ticket) = Ticket::from_bytes(&bytes) else { return assert_ne!(bytes.len(), 80) };
    assert_eq!(ticket.to_bytes(), bytes);
    let answered = round2(key, &store, sid, &message, &ticket).is_ok();
    assert!((forged && !intact) || answered == (intact && ticket == group.tickets[me] && message == MESSAGE));
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let input = &mut Input(data);
    let group = Group::get(input.byte());
    if input.flag() { signer(input, group) } else { coordinator(input, group).unwrap_or(()) }
});
