use super::*;
use crate::MemoryStore;
use crate::tests::{SCHEME, failed_check, is_refused, mutations, shares, whole_pool};
use faest::{Scheme, SecretKey};
use std::collections::HashSet;
use std::ops::RangeBounds;
use tf_mpc::clear::Clear;
use tf_net::memory;

/// A group with one presignature for all its members.
struct Group {
    keys: Vec<KeyShare>,
    stores: Vec<MemoryStore>,
    presignature: Presignature,
}

impl Group {
    fn new(threshold: usize, parties: usize) -> Self {
        let all = PartySet::all(parties);
        Self::with(shares(threshold, parties), Request::new(all, all, 1))
    }

    fn with(keys: Vec<KeyShare>, request: Request) -> Self {
        let (stores, coins): (Vec<_>, _) = (keys.iter().map(MemoryStore::new).collect(), os_random());
        let mut outputs = memory::run(keys.len(), |net| {
            let me = net.me();
            presign(&mut Clear::new(net, coins), &keys[me], &stores[me], &request).unwrap()
        });
        Self { keys, stores, presignature: outputs[0].remove(0) }
    }

    fn round1(&self, party: u8, quorum: PartySet, message: &[u8]) -> Result<Share> {
        let i = usize::from(party);
        round1(&self.keys[i], &self.stores[i], &Order { sid: self.presignature.sid(), quorum, message })
    }

    fn round2(&self, party: u8, message: &[u8], ticket: &Ticket) -> Result<Share> {
        let i = usize::from(party);
        round2(&self.keys[i], &self.stores[i], self.presignature.sid(), message, ticket)
    }

    /// Makes `parties` forget which message they answered, as corrupt ones can.
    fn roll_back(&self, parties: PartySet) {
        for i in parties.iter().map(usize::from) {
            let (store, sid) = (&self.stores[i], self.presignature.sid());
            let secret = store.read(sid).unwrap();
            store.discard(sid);
            store.insert(&[(sid, secret)]).unwrap();
        }
    }

    /// Every signer's ticket, or nothing if a member of `quorum` refuses.
    fn tickets(&self, message: &[u8], quorum: PartySet) -> Vec<Ticket> {
        let shares: Vec<_> = quorum.iter().flat_map(|party| self.round1(party, quorum, message)).collect();
        let tickets = self.presignature.tickets(self.keys[0].public_key(), message, &shares);
        tickets.ok().filter(|_| shares.len() == quorum.len()).unwrap_or_default()
    }

    /// The signature, if enough of `asked` accept their tickets.
    fn finish(&self, message: &[u8], tickets: &[Ticket], asked: PartySet) -> Option<Vec<u8>> {
        let received = (0..)
            .zip(tickets)
            .map(|(party, ticket)| (party, Ticket::from_bytes(&ticket.to_bytes()).unwrap()));
        let shares = received
            .filter(|&(party, _)| asked.contains(party))
            .flat_map(|(party, ticket)| self.round2(party, message, &ticket));
        self.presignature
            .combine(self.keys[0].public_key(), message, tickets.first()?, &shares.collect::<Vec<_>>())
            .ok()
    }

    /// What `party` can work out from its own state: its pad for `message`, without weight or masks.
    fn bare_pad(&self, party: u8, message: &[u8]) -> Vec<Gf128> {
        let (key, sid) = (&self.keys[usize::from(party)], self.presignature.sid());
        let record = Record::load(key, &self.stores[usize::from(party)], sid).unwrap();
        let pads = record.seed.expand(key, &sid, record.terms.layout(&SCHEME.params).ticket_pads);
        evaluate(&pads.to_elements(), &key.public_key().mu(message))
    }
}

/// Every set of `sizes` parties out of the first `parties`.
fn sets(parties: usize, sizes: impl RangeBounds<usize>) -> impl Iterator<Item = PartySet> {
    let all = (0..1u32 << parties).map(|bitmap| PartySet::from_bytes(bitmap.to_le_bytes()));
    all.filter(move |set| sizes.contains(&set.len()))
}

/// Presigns and signs over channels, and returns the signatures on the messages `[0]`, `[1]`, ...
fn sign_batch(keys: &[KeyShare], request: Request) -> Vec<Vec<u8>> {
    let (members, coins): (Vec<_>, _) = (request.committee.iter().collect(), os_random());
    let mut outputs = memory::run(members.len(), |net| {
        let key = &keys[usize::from(members[net.me()])];
        let (mut abb, store) = (Clear::new(net, coins), MemoryStore::new(key));
        let presignatures = presign(&mut abb, key, &store, &request).unwrap();
        if !request.signers.contains(key.me()) {
            return Vec::new();
        }
        let sids: HashSet<_> = presignatures.iter().map(Presignature::sid).collect();
        assert_eq!(sids, store.ready().into_iter().collect());
        let signed = (0..).zip(&presignatures).map(|(i, presignature)| {
            sign(abb.net(), request.committee, key, &store, presignature, &whole_pool(presignature, &[i]))
                .unwrap()
        });
        signed.collect::<Vec<_>>()
    });
    outputs.retain(|signatures| !signatures.is_empty());
    assert_eq!(outputs.len(), request.signers.len());
    assert!(outputs.iter().all(|signatures| signatures.len() == request.count && *signatures == outputs[0]));
    for (i, signature) in (0..).zip(&outputs[0]) {
        assert!(keys[0].public_key().verify(&[i], signature));
        assert!(!keys[0].public_key().verify(&[i + 1], signature));
    }
    outputs.remove(0)
}

#[test]
fn every_parameter_set_gives_ordinary_signatures() {
    for params in faest::Params::ALL {
        let secret = SecretKey::generate(Scheme { params: *params, ..SCHEME });
        let keys = crate::keygen::split(&secret, 2, 3).unwrap();
        let signatures = sign_batch(&keys, Request::new(PartySet::all(3), PartySet::new([1, 2]), 2));
        assert_eq!(signatures[0].len(), secret.sign(&[0]).len());
    }
}

#[test]
fn a_pool_of_one_quorum_is_made_with_or_without_helpers() {
    let keys =
        memory::run(5, |net| crate::keygen::generate(&mut Clear::new(net, [4; 32]), SCHEME, 3).unwrap());
    for signers in sets(5, 3..=3) {
        sign_batch(&keys, Request::new(signers, signers, 1));
        sign_batch(&keys, Request::new(PartySet::all(5), signers, 1));
    }
}

#[test]
fn every_choice_of_signers_gives_the_same_signature() {
    for (threshold, parties) in [(2, 2), (2, 3), (2, 4), (3, 5), (4, 7)] {
        let (group, all) = (Group::new(threshold, parties), PartySet::all(parties));
        let tickets = group.tickets(b"m", all);
        let signature = group.finish(b"m", &tickets, all);
        assert!(tickets.len() == parties && signature.is_some());
        assert!(sets(parties, threshold..).all(|first| group.tickets(b"m", first) == tickets));
        assert!(sets(parties, ..threshold).all(|first| group.tickets(b"m", first).is_empty()));
        // Round 2 does not depend on having answered round 1.
        group.roll_back(all);
        assert!(sets(parties, threshold..).all(|second| group.finish(b"m", &tickets, second) == signature));
    }
}

#[test]
fn a_signer_consents_to_one_message_only() {
    let (group, all) = (Group::new(2, 3), PartySet::all(3));
    assert_eq!(group.round1(0, all, b"m").unwrap(), group.round1(0, all, b"m").unwrap());
    assert!(is_refused(&group.round1(0, all, b"other")));
    let order = whole_pool(&group.presignature, b"m");
    assert!(is_refused(&round1(&group.keys[0], &group.stores[0], &Order { sid: [0; 32], ..order })));
    assert!(is_refused(&round1(&group.keys[0], &group.stores[1], &order)));
    for quorum in [&[1][..], &[0, 2], &[1, 2, 3], &[0, 1, 2, 3]] {
        assert!(is_refused(&group.round1(1, PartySet::new(quorum.iter().copied()), b"m")));
    }
    assert_eq!(group.stores.iter().map(|store| store.ready().len()).collect::<Vec<_>>(), [0, 1, 1]);
}

/// The coordinator asks two overlapping quorums for different messages, and corrupt signers answer both.
#[test]
fn splitting_the_signers_never_opens_a_presignature_twice() {
    for (threshold, parties) in [(2, 2), (2, 3), (2, 4), (3, 4), (2, 5), (3, 5)] {
        let (group, all) = (Group::new(threshold, parties), PartySet::all(parties));
        let large = || sets(parties, (parties + threshold).div_ceil(2)..);
        for corrupt in sets(parties, threshold - 1..threshold) {
            for (first, second) in large().flat_map(|q| large().map(move |r| (q, r))) {
                group.roll_back(all);
                let one = group.tickets(b"one", first);
                group.roll_back(corrupt);
                let two = group.tickets(b"two", second);
                assert!(one.is_empty() || two.is_empty());
                assert!((0..).zip(&one).all(|(party, ticket)| group.round2(party, b"two", ticket).is_err()));
            }
        }
    }
}

/// This is why the caller needs a rule against reuse.
#[test]
fn without_a_rule_one_corrupt_signer_opens_the_tree_twice() {
    let group = Group::new(2, 3);
    for (honest, message) in [(0, b"one"), (1, b"two")] {
        let pair = PartySet::new([honest, 2]);
        assert!(group.finish(message, &group.tickets(message, pair), pair).is_some());
        group.roll_back(PartySet::new([2]));
    }
}

/// The presignature is assigned to parties 0 and 1. Corrupt party 2 holds a share as well, and if it
/// could stand in for either of them it would get tickets for two messages.
#[test]
fn a_corrupt_signer_cannot_replace_a_member_of_the_assigned_quorum() {
    let (group, assigned) = (Group::new(2, 3), PartySet::all(2));
    for (honest, message) in [(0, b"one"), (1, b"two")] {
        let pair = PartySet::new([honest, 2]);
        let scaled = |party: u8, values: Vec<Gf128>, factor: Gf128| Share {
            party: party.into(),
            values: values.into_iter().map(|value| value * factor * weight(pair, party)).collect(),
        };
        let outsider = scaled(2, group.bare_pad(2, message), Gf128::ONE);
        let ticket = |share| {
            group
                .presignature
                .tickets(group.keys[0].public_key(), message, &[share, outsider.clone()])
                .unwrap()[usize::from(honest)]
        };
        let answer = group.round1(honest, assigned, message).unwrap();
        let guess = ticket(scaled(honest, answer.values, weight(assigned, honest).inverse()));
        // The same attack works on an answer without masks.
        let truth = ticket(scaled(honest, group.bare_pad(honest, message), Gf128::ONE));
        assert!(
            group.round2(honest, message, &truth).is_ok() && group.round2(honest, message, &guess).is_err()
        );
        assert!(guess.a.iter().zip(&truth.a).all(|(guess, a)| guess != a));
    }
}

/// Party 1 is correctly assigned one presignature, but is handed the public part of a used one.
#[test]
fn the_public_part_cannot_redirect_an_assignment() {
    let (group, quorum) = (Group::new(2, 3), PartySet::new([1, 2]));
    let order = Order { sid: [1; 32], quorum, message: b"m" };
    memory::run(2, |mut net| {
        let me = net.me() + 1;
        assert!(is_refused(&sign(
            &mut net,
            quorum,
            &group.keys[me],
            &group.stores[me],
            &group.presignature,
            &order
        )));
        assert_eq!(group.stores[me].ready().len(), 1);
    });
}

/// A proof known before the message is fixed allows a birthday attack on the challenge.
#[test]
fn the_proof_stays_hidden_unless_the_whole_quorum_answers_the_same_request() {
    let (group, quorum) = (Group::new(2, 4), PartySet::all(3));
    let truth = group.tickets(b"m", quorum)[0].a;
    let answer = |party, quorum, message: &[u8]| {
        group.roll_back(quorum);
        group.round1(party, quorum, message).unwrap()
    };
    for last in [None, Some(answer(2, quorum, b"other")), Some(answer(2, PartySet::all(4), b"m"))] {
        let shares: Vec<_> =
            [0, 1].map(|party| answer(party, quorum, b"m")).into_iter().chain(last).collect();
        let guess = group.presignature.tickets(group.keys[0].public_key(), b"m", &shares).unwrap()[0].a;
        assert!(guess.iter().zip(&truth).all(|(guess, a)| guess != a));
    }
}

/// Were a pair's mask the same under two quorums or presignatures, sums of answers would cancel it.
#[test]
fn pairwise_masks_are_never_reused() {
    let (keys, all) = (shares(2, 3), PartySet::all(3));
    let groups = [(); 2].map(|()| Group::with(keys.clone(), Request::new(all, all, 1)));
    let mask = |group: &Group, quorum| {
        group.round1(0, quorum, b"m").unwrap().values[0] ^ (weight(quorum, 0) * group.bare_pad(0, b"m")[0])
    };
    let [with_1, with_2] = [1, 2].map(|other| mask(&groups[0], PartySet::new([0, other])));
    assert_ne!(with_1 ^ with_2, mask(&groups[0], all));
    assert_ne!(mask(&groups[0], all), mask(&groups[1], all));
}

/// Masks cancel whatever they are, so a valid signature does not show that they hide anything.
#[test]
fn round_1_is_padded_and_masked_exactly_as_specified() {
    let (group, quorum) = (Group::new(2, 4), PartySet::new([0, 1, 3]));
    let (key, sid) = (&group.keys[1], group.presignature.sid());
    let (label, mu) = (key.public_key().label(), key.public_key().mu(b"m"));
    let pads = Record::load(key, &group.stores[1], sid).unwrap().seed.expand(key, &sid, 10..10 + 7 + 3 * 4);
    let mut masks = [(0, [0, 1]), (3, [1, 3])].map(|(other, pair)| {
        tagged_hash("tfaest pair PRF", &[&key.pair_keys[other], &label, &pair, &sid, &quorum.to_bytes(), &mu])
    });
    let masked = |pad: Gf128| {
        masks.iter_mut().fold(weight(quorum, 1) * pad, |sum, mask| sum ^ Gf128::from_bytes(mask.bytes()))
    };
    let expected: Vec<Gf128> = evaluate(&pads.to_elements(), &mu).into_iter().map(masked).collect();
    assert_eq!(group.round1(1, quorum, b"m").unwrap().values, expected);
}

/// The sid alone makes pads differ between runs, so comparing pads would not notice repeated seeds.
#[test]
fn every_signer_draws_a_new_seed_in_every_run() {
    let (keys, both, mut seeds) = (shares(2, 2), PartySet::all(2), HashSet::new());
    for group in [(); 2].map(|()| Group::with(keys.clone(), Request::new(both, both, 1))) {
        for (key, store) in keys.iter().zip(&group.stores) {
            assert!(seeds.insert(Record::load(key, store, group.presignature.sid()).unwrap().seed.0));
        }
    }
}

#[test]
fn a_key_holder_outside_the_pool_cannot_be_in_a_quorum() {
    let group = Group::with(shares(2, 4), Request::new(PartySet::all(4), PartySet::all(3), 1));
    assert!(is_refused(&group.round1(0, PartySet::new([0, 1, 3]), b"m")));
}

/// Otherwise a collision in half of the digest would let a ticket serve two messages.
#[test]
fn pads_and_macs_depend_on_every_byte_of_the_digest() {
    let mut prg = tf_core::Prg::new([5; 32]);
    let (pads, key) = (prg.matrix(DEGREE + 3, 128).to_elements(), prg.blocks());
    let digests = (0..=32).map(|byte| std::array::from_fn(|i| u8::from(i == byte)));
    let values = digests.flat_map(|mu| [evaluate(&pads, &mu)[DEGREE], mac(&key, &[Gf128::ONE; DEGREE], &mu)]);
    assert_eq!(values.map(Gf128::to_u128).collect::<HashSet<_>>().len(), 2 * 33);
}

/// A coordinator who could change the proof could choose the challenge.
#[test]
fn no_part_of_a_ticket_can_be_changed() {
    let group = Group::new(2, 3);
    let ticket = group.tickets(b"m", PartySet::all(3))[0];
    for element in 0..=DEGREE {
        let mut bytes = ticket.to_bytes();
        bytes[16 * element] ^= 1;
        assert_eq!(
            failed_check(&group.round2(0, b"m", &Ticket::from_bytes(&bytes).unwrap())),
            "the MAC of the ticket"
        );
    }
    assert_eq!(failed_check(&group.round2(1, b"m", &ticket)), "the MAC of the ticket");
    assert_eq!(failed_check(&group.round2(0, b"other", &ticket)), "the MAC of the ticket");
    assert!(group.round2(0, b"m", &ticket).is_ok());
}

#[test]
fn a_wrong_share_does_not_spoil_the_presignature() {
    let (group, [first, second]) = (Group::new(3, 5), [0..4, 1..5].map(PartySet::new));
    let mut shares: Vec<_> = first.iter().map(|party| group.round1(party, first, b"m").unwrap()).collect();
    shares[0].values[0] ^= Gf128::ONE;
    let tickets = group.presignature.tickets(group.keys[0].public_key(), b"m", &shares).unwrap();
    assert!(group.finish(b"m", &tickets, PartySet::all(5)).is_none());
    assert!(group.finish(b"m", &group.tickets(b"m", second), second).is_some());
}

#[test]
fn a_record_has_111_bytes_of_which_88_are_the_seed_and_the_second_challenge() {
    let group = Group::new(2, 3);
    assert_eq!(group.stores[0].read(group.presignature.sid()).unwrap().len(), 111);
    assert_eq!(size_of::<Seed>() + size_of::<Chall2>(), 88);
}

#[test]
fn a_record_with_the_reserved_byte_set_is_refused() {
    let (group, all) = (Group::new(2, 2), PartySet::all(2));
    let tickets = group.tickets(b"m", all);
    let (store, sid) = (&group.stores[0], group.presignature.sid());
    let mut record = store.read(sid).unwrap().to_vec();
    for marker in 0..=u8::MAX {
        let (body, checksum) = record.split_last_chunk_mut().unwrap();
        body[5] = marker;
        *checksum = Record::checksum(SOURCE_CHECKSUM, &sid, body);
        store.discard(sid);
        store.insert(&[(sid, record.clone().into())]).unwrap();
        assert_eq!(group.round1(0, all, b"m").is_ok(), marker == 0);
        assert_eq!(group.round2(0, b"m", &tickets[0]).is_ok(), marker == 0);
    }
}

#[test]
fn any_threshold_of_signers_completes_a_sketched_tree() {
    let all = PartySet::all(5);
    let group =
        Group::with(shares(3, 5), Request { node_code: NodeCode::Sketch, ..Request::new(all, all, 1) });
    let tickets = group.tickets(b"m", all);
    let signatures: HashSet<_> =
        sets(5, 3..).map(|asked| group.finish(b"m", &tickets, asked).unwrap()).collect();
    assert_eq!(signatures.len(), 1);
}

#[test]
fn damaged_data_gives_the_coordinator_an_error_and_never_a_bad_signature() {
    NodeCode::ALL.into_iter().for_each(|(_, node_code)| damage_data(node_code));
}

fn damage_data(node_code: NodeCode) {
    let all = PartySet::all(3);
    let group = Group::with(shares(2, 3), Request { node_code, ..Request::new(all, all, 1) });
    let (public_key, tickets) = (group.keys[0].public_key(), group.tickets(b"m", all));
    let valid = group.finish(b"m", &tickets, all);
    let firsts = [0, 1, 2].map(|party| group.round1(party, all, b"m").unwrap());
    let [second, other] =
        [1, 2].map(|party| group.round2(party, b"m", &tickets[usize::from(party)]).unwrap());
    let combine = |presignature: &Presignature, ticket: &Ticket, second: Share| {
        drop(presignature.tickets(public_key, b"m", &firsts));
        presignature.combine(public_key, b"m", ticket, &[second, other.clone()]).ok()
    };

    let stored = group.presignature.to_bytes();
    assert_eq!(
        combine(&Presignature::from_bytes(public_key, &stored).unwrap(), &tickets[0], second.clone()),
        valid
    );
    for damaged in mutations(&stored).flat_map(|bytes| Presignature::from_bytes(public_key, &bytes)) {
        assert!([&None, &valid].contains(&&combine(&damaged, &tickets[0], second.clone())));
    }
    for damaged in mutations(&tickets[0].to_bytes()).flat_map(|bytes| Ticket::from_bytes(&bytes)) {
        assert!([&None, &valid].contains(&&combine(&group.presignature, &damaged, second.clone())));
    }
    for damaged in mutations(&second.to_bytes()).flat_map(|bytes| Share::from_bytes(1, &bytes)) {
        assert_eq!(combine(&group.presignature, &tickets[0], damaged), None);
    }
    for party in [2, 3, 200] {
        assert_eq!(combine(&group.presignature, &tickets[0], Share { party, ..second.clone() }), None);
    }
    for scheme in Scheme::all().filter(|&scheme| scheme != SCHEME) {
        assert!(
            group
                .presignature
                .combine(
                    &PublicKey { scheme, ..*public_key },
                    b"m",
                    &tickets[0],
                    &[second.clone(), other.clone()]
                )
                .is_err()
        );
    }
}

#[test]
fn masks_are_salted_with_the_key_session_signer_and_position() {
    let (keys, other_keys) = (shares(2, 2), shares(2, 2));
    let inputs =
        [(&keys[0], 0, 0), (&keys[1], 0, 0), (&other_keys[0], 0, 0), (&keys[0], 1, 0), (&keys[0], 0, 1)];
    let masks = inputs
        .iter()
        .flat_map(|&(key, sid, seed)| Seed([seed; 32]).expand(key, &[sid; 32], 0..100).to_elements());
    assert_eq!(masks.map(Gf128::to_u128).collect::<HashSet<_>>().len(), 500);
}

#[test]
fn a_used_ticket_is_refused_if_the_record_is_altered_or_from_other_sources() {
    let group = Group::new(2, 3);
    let (store, sid, quorum) = (&group.stores[0], group.presignature.sid(), PartySet::all(2));
    let ticket = group.tickets(b"signed", quorum)[0];
    let rounds = |record: Vec<u8>| {
        store.discard(sid);
        store.insert(&[(sid, record.into())]).unwrap();
        [group.round1(0, quorum, b"signed"), group.round2(0, b"signed", &ticket)]
    };
    let record = store.read(sid).unwrap().to_vec();
    let (body, _) = record.split_last_chunk::<16>().unwrap();
    let made_by = |sources, sid| [body, &Record::checksum(sources, &sid, body)].concat();

    assert!(rounds(made_by(SOURCE_CHECKSUM, sid)).iter().all(Result::is_ok));
    assert!(rounds(made_by("0123456789abcdef", sid)).iter().all(is_refused));
    assert!(rounds(made_by(SOURCE_CHECKSUM, [0; 32])).iter().all(is_refused));
    for bit in 0..8 * record.len() {
        let mut altered = record.clone();
        altered[bit / 8] ^= 1 << (bit % 8);
        assert!(rounds(altered).iter().all(is_refused));
    }
}

#[test]
fn no_two_of_a_signers_pads_are_equal_in_any_pool() {
    let (key, seed) = (&shares(2, 2)[0], Seed([1; 32]));
    let pools = (2..=crate::MAX_PARTIES).map(|pool| (SCHEME.params, pool));
    for (params, pool) in pools.chain(Params::ALL.map(|params| (*params, crate::MAX_PARTIES))) {
        for (_, node_code) in NodeCode::ALL {
            let layout = Terms { signers: PartySet::all(pool), threshold: 2, node_code }.layout(&params);
            let rows: Vec<_> = (0..MAC_KEY).chain(layout.ticket_pads).chain(layout.node_pads).collect();
            let pads = seed.expand(key, &[2; 32], rows.iter().copied());
            assert_eq!(pads.words().chunks(2).collect::<HashSet<_>>().len(), rows.len());
        }
    }
}

/// Erasing one presignature would otherwise leave its secrets in the others.
#[test]
fn every_presignature_of_a_batch_has_its_own_seed() {
    let group = Group::with(shares(2, 2), Request::new(PartySet::all(2), PartySet::all(2), 3));
    let (key, store) = (&group.keys[0], &group.stores[0]);
    let seeds = store.ready().into_iter().map(|sid| Record::load(key, store, sid).unwrap().seed.0);
    assert_eq!(seeds.collect::<HashSet<_>>().len(), 3);
}

#[test]
fn a_seed_expands_as_specified_and_is_wiped() {
    let (key, seed, sid) = (&shares(2, 2)[1], Seed(os_random()), [2; 32]);
    let block = |index: u32| {
        let input = [&index.to_le_bytes()[..], &seed.0, &key.public_key().label(), &sid, &[1]].concat();
        tagged_hash("tfaest seed PRF", &[&input]).bytes::<128>()
    };
    assert_eq!(seed.expand(key, &sid, 4..20).to_bytes(), [block(0), block(1), block(2)].concat()[64..320]);
    let secret = seed.0;
    crate::tests::remains::assert_wiped(seed, &[&secret]);
}

#[test]
fn nothing_may_follow_an_encoding() {
    let (group, all) = (Group::new(2, 2), PartySet::all(2));
    let (public_key, ticket) = (group.keys[0].public_key(), group.tickets(b"m", all)[0].to_bytes());
    assert_eq!(ticket.len(), Ticket::BYTES);
    assert!(Ticket::from_bytes(&[ticket, vec![0]].concat()).is_err());
    assert!(
        Presignature::from_bytes(public_key, &[group.presignature.to_bytes(), vec![0]].concat()).is_err()
    );

    let (store, sid) = (&group.stores[0], group.presignature.sid());
    let body = [&store.read(sid).unwrap()[..95], &[0]].concat();
    store.discard(sid);
    store
        .insert(&[(sid, [&body[..], &Record::checksum(SOURCE_CHECKSUM, &sid, &body)].concat().into())])
        .unwrap();
    assert!(group.round1(0, all, b"m").is_err());
}

#[test]
fn a_v3_key_uses_no_presignature() {
    let (group, all) = (Group::new(2, 2), PartySet::all(2));
    let (sid, ticket, mut key) =
        (group.presignature.sid(), group.tickets(b"m", all)[0], group.keys[0].clone());
    let shares = [0, 1].map(|party| group.round2(party, b"m", &group.tickets(b"m", all)[usize::from(party)]));
    key.public_key.scheme.variant = Variant::V3;
    let store = MemoryStore::new(&key);
    store.insert(&[(sid, group.stores[0].read(sid).unwrap())]).unwrap();
    assert!(is_refused(&round1(&key, &store, &whole_pool(&group.presignature, b"m"))));
    assert!(is_refused(&group.presignature.combine(
        &key.public_key,
        b"m",
        &ticket,
        &shares.map(Result::unwrap)
    )));
}

#[test]
fn nothing_is_bound_if_the_channels_do_not_match() {
    let group = Group::new(2, 4);
    let [low, high] = [[0, 1], [0, 2]].map(PartySet::new);
    // Too many parties, this signer in another position, and a quorum that is not connected.
    for (on_net, signer, quorum) in [(PartySet::all(3), 0, low), (low, 1, low), (low, 0, high)] {
        let order = Order { sid: group.presignature.sid(), quorum, message: b"m" };
        let mut net = memory::named(memory::mesh(2).remove(0));
        let (key, store) = (&group.keys[signer], &group.stores[signer]);
        assert!(is_refused(&sign(&mut net, on_net, key, store, &group.presignature, &order)));
        assert_eq!(store.ready().len(), 1);
    }
}

#[test]
fn a_share_counts_once_and_only_from_the_pool() {
    let (group, pair) = (Group::new(2, 3), PartySet::all(2));
    let [first, second] = [0, 1].map(|party| group.round1(party, pair, b"m").unwrap());
    for extra in [second.clone(), Share { party: 3, ..second.clone() }] {
        let shares = [first.clone(), second.clone(), extra];
        assert!(is_refused(&group.presignature.tickets(group.keys[0].public_key(), b"m", &shares)));
    }
}
