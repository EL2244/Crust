//! A master seed serves one record and goes with its share, so a machine that is read later speaks for no old record.
#[path = "../examples/support/net.rs"]
mod net;
use gyre::Held;
use gyre::ext::{encapsulate, kem_key};
use gyre::hash::{digest, give_pad};
use gyre::message::{GIVEN, HELLO, LINK, OF_GIFT, OF_HELLO, STORED};
use gyre::newcomer::receipt_statement;
use gyre::online::give_statement;
use gyre::task::Committee;
use gyre::transport::{link_record, link_statement};
use gyre::wire::{digest_at, packed, put_parties};
use gyre::{Book, Coordinator, Identity, Kind, Member, Sharing, Task, may_erase_abandoned, moved, receive};
use harness::Meter;
use harness::seed::Seeds;
use net::{Group, Net, Party};

/// The identities that a read of the machine shows.
fn read(p: &Party) -> Vec<&Identity> {
    std::iter::once(&p.identity).chain(&p.others).collect()
}

/// The first identity of a party, as a host would still hold it that erased no master seed.
fn kept(net: &Net, i: usize) -> Identity {
    Identity::new(&net.seeds.get("identity", i, 0)).unwrap()
}

/// A key at parties 0 to 3.
fn key(label: &'static str) -> (Meter, Net, Group, Sharing) {
    let (mut meter, mut net) = (Meter::new(9), Net::new(9, Seeds::Fixed(label)));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    (meter, net, group, sharing)
}

/// A move to new places up to the gifts.
fn gifts(
    meter: &mut Meter,
    net: &mut Net,
    old: &mut Group,
    sharing: &Sharing,
    to: &[usize],
) -> (Group, Task, Coordinator) {
    let mut next = net.group(to, 3, 1);
    net.renew(&mut next);
    net.link(&mut next, sharing.name, old.committee.name());
    let task =
        Task { target: Some(next.committee.clone()), ..Net::task(old, Kind::Reshare, Some(sharing), 0, 0) };
    let batch = net.until(meter, old, &task).unwrap().0;
    (next, task, batch)
}

/// All newcomers take their gifts. It gives the proof of the move.
fn proof(net: &mut Net, next: &Group, task: &Task, batch: &Coordinator) -> Vec<u8> {
    let mut receipts = Vec::new();
    for (k, &i) in next.places.iter().enumerate() {
        let p = &mut net.parties[i];
        p.act_as(&next.committee.keys[k]);
        let gift = &batch.gifts()[k].1;
        let (share, receipt) =
            receive(&p.identity, task, k as u32 + 1, &next.links[k], Held::Nothing, gift, &[0; 64]).unwrap();
        p.older.extend(p.share.replace(share));
        receipts.push(receipt);
    }
    batch.erasure_proof(&receipts).unwrap()
}

#[test]
fn a_master_seed_goes_with_its_share() {
    let (mut meter, mut net, mut group, mut sharing) = key("goes");
    for places in [[1, 2, 3, 4], [1, 2, 3, 4], [4, 3, 0, 5]] {
        let listed = |net: &Net, group: &Group| {
            net.parties.iter().flat_map(read).filter(|me| group.committee.keys.contains(&me.public)).count()
        };
        let mut next = net.group(&places, 3, 1);
        assert_eq!(listed(&net, &group), 4);
        let (moved, erased) = net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap();
        assert!(erased && listed(&net, &group) == 0 && listed(&net, &next) == 4);
        (group, sharing) = (next, moved);
        let task = Net::task(&group, Kind::Sign, Some(&sharing), 8, 1);
        assert!(net.sign_many(&mut meter, &mut group, &task, 1).is_some());
    }
}

#[test]
fn each_key_of_a_machine_keeps_its_own_master_seed() {
    let (mut meter, mut net, mut first, one) = key("two keys");
    for to in [[4, 5, 6, 7], [5, 6, 7, 8]] {
        let mut group = net.group(&[0, 1, 2, 3], 3, 1);
        let other = net.keygen(&mut meter, &mut group).unwrap();
        assert!(group.committee.keys.iter().all(|key| !first.committee.keys.contains(key)));
        let mut next = net.group(&to, 3, 1);
        assert!(net.reshare(&mut meter, &mut group, &mut next, &other).unwrap().1);
    }
    let mut next = net.group(&[0, 1, 2, 3], 3, 1);
    assert!(net.reshare(&mut meter, &mut first, &mut next, &one).unwrap().1);
}

#[test]
fn a_seed_with_no_share_goes_whole_and_a_live_batch_stays() {
    let (mut meter, mut net, mut group, sharing) = key("nameless");
    let (next, task, batch) = gifts(&mut meter, &mut net, &mut group, &sharing, &[0, 1, 2, 4]);
    let proof = proof(&mut net, &next, &task, &batch);
    // Party 4 of the old record stands for a member that stored nothing.
    let p = &mut net.parties[3];
    p.share = None;
    assert!(p.link == group.links[3] && p.identity.public == group.committee.keys[3]);
    assert!(!p.erase(&task, 3, &group.links[3], &proof[1..], &[1; 64]) && p.link == group.links[3]);
    assert!(!p.erase(&task, 3, &[9; 64], &proof, &[1; 64]) && p.identity.public == group.committee.keys[3]);
    assert!(!p.erase(&task, 3, &group.links[3], &proof, &[1; 64]));
    assert!(p.link == [0; 64] && p.joined.is_none() && p.identity.public != group.committee.keys[3]);
    // Party 1 is in a batch of the new name when the proof comes.
    let moved = net.parties[4].share.as_ref().unwrap().sharing.clone();
    net.open(&mut meter, &next, &Net::task(&next, Kind::Sign, Some(&moved), 2, 1)).unwrap();
    let p = &mut net.parties[0];
    assert!(p.erase(&task, 0, &group.links[0], &proof, &[1; 64]) && p.member.is_some());
}

#[test]
fn a_caller_with_no_share_tests_a_proof() {
    let (mut meter, mut net, mut group, sharing) = key("no share");
    let (next, task, batch) = gifts(&mut meter, &mut net, &mut group, &sharing, &[4, 5, 6, 7]);
    let (other, beside, _) = gifts(&mut meter, &mut net, &mut group, &sharing, &[5, 6, 7, 8]);
    let proof = proof(&mut net, &next, &task, &batch);
    assert!(moved(&task, &proof));
    // The batch, the view, a giver's number, its digests and its signature, and the first and the last receipt.
    let receipts = proof.len() - 4 * 4627;
    for at in [0, 64, 130, 131, 131 + 4 * 64, receipts - 1, receipts, proof.len() - 1] {
        let mut changed = proof.clone();
        changed[at] ^= 1;
        assert!(!moved(&task, &changed), "byte {at}");
    }
    assert!(!moved(&task, &proof[..proof.len() - 1]) && !moved(&task, &[&proof[..], &[0]].concat()));
    // The proof shows no other move, and none from a record whose links are not signed.
    let mut unsigned = task.clone();
    unsigned.committee.links[0][1568] ^= 1;
    let signing = Net::task(&group, Kind::Sign, Some(&sharing), 1, 1);
    assert!(other.committee.valid() && [beside, unsigned, signing].iter().all(|task| !moved(task, &proof)));
}

/// Strangers list these link keys in a record of their own, and prove a move from it.
fn strangers(links: &Committee, sharing: &Sharing, like: &Task) -> (Task, Vec<u8>) {
    let ids: Vec<_> = (0..8u8).map(|i| Identity::new(&[100 + i; 64]).unwrap()).collect();
    let keys = |from: usize| ids[from..from + 4].iter().map(|i| i.public.clone()).collect();
    let mut old = Committee { origin: [0; 64], parent: [0; 64], keys: keys(0), links: vec![], ..*links };
    let purpose = old.purpose().unwrap();
    for k in 0..4 {
        let link = links.link_key(k as u32 + 1);
        old.links.push([link, &ids[k].sign_any(LINK, &link_statement(&purpose, link), &[1; 64])].concat());
    }
    let (origin, parent) = (sharing.name, old.name());
    let mut next = Committee { label: [9; 32], origin, parent, keys: keys(4), links: vec![], ..*links };
    let purpose = next.purpose().unwrap();
    next.links = (0..4).map(|k| link_record(&ids[4 + k], &[50 + k as u8; 64], &purpose, &[2; 64])).collect();
    let task = Task { committee: old, target: Some(next.clone()), ..like.clone() };
    let (sid, view, digests) = ([7; 64], [8; 64], [0; 256]);
    let mut proof = [sid, view].concat();
    put_parties(&mut proof, &[1, 2]);
    for giver in &ids[..2] {
        proof.extend(digests);
        proof.extend(giver.sign_any(GIVEN, &give_statement(&task.name(), &sid, &view, &digests), &[3; 64]));
    }
    let receipt = receipt_statement(&Sharing::made(&sid, &view, sharing.key.clone()).name, &next.name());
    ids[4..].iter().for_each(|id| proof.extend(id.sign_any(STORED, &receipt, &[4; 64])));
    (task, proof)
}

#[test]
fn strangers_erase_no_seed() {
    let (mut meter, mut net, mut group, sharing) = key("retired/strangers");
    let (next, task, _) = gifts(&mut meter, &mut net, &mut group, &sharing, &[4, 5, 6, 7]);
    let (theirs, proof) = strangers(&next.committee, &sharing, &task);
    let p = &mut net.parties[4];
    p.link = next.links[0];
    assert!(!p.erase(&theirs, 0, &next.links[0], &proof, &[1; 64]) && p.link == next.links[0]);
    // An older identity of the party at that place does not serve.
    p.others.push(Identity::new(&[100; 64]).unwrap());
    assert!(!p.erase(&theirs, 0, &next.links[0], &proof, &[1; 64]) && p.link == next.links[0]);
    // The proof is true, and a seed that was drawn under the identity of that place goes.
    p.drawn.push((next.committee.link_key(1).to_vec(), theirs.committee.keys[0].clone()));
    assert!(!p.erase(&theirs, 0, &next.links[0], &proof, &[1; 64]) && p.link == [0; 64]);
}

#[test]
fn a_kept_key_greets_beside_late_holders() {
    let (mut meter, mut net, mut group, sharing) = key("greets");
    let (next, task, batch) = gifts(&mut meter, &mut net, &mut group, &sharing, &[4, 5, 6, 7]);
    let proof = proof(&mut net, &next, &task, &batch);
    // Party 4 of the old record sees the proof and is then read. Parties 1 and 2 have not seen it.
    assert!(net.parties[3].erase(&task, 3, &group.links[3], &proof, &[1; 64]));
    let sign = Net::task(&group, Kind::Sign, Some(&sharing), 2, 1);
    let join = |k: usize| {
        let p = &net.parties[k];
        Member::join(
            &p.identity,
            sign.clone(),
            k as u32 + 1,
            &group.links[k],
            Held::Whole(p.share.as_ref().unwrap()),
            &[2; 64],
        )
        .map(|joined| joined.1)
    };
    let listed = |me: &Identity| {
        let head = [&[3; 64][..], &kem_key(&[4; 64])].concat();
        let what = digest(OF_HELLO, &[&sign.name()[..], &[4], &head].concat());
        let hello = [head, me.sign_any(HELLO, &what, &[5; 64])].concat();
        Coordinator::new(
            sign.clone(),
            Book::new(&group.book.record, 4, group.book.f),
            &[join(0), join(1), None, Some(hello)],
        )
        .is_some()
    };
    assert!(listed(&kept(&net, 3)));
    assert!(!read(&net.parties[3]).into_iter().any(listed));
}

/// Gifts of the share zero for newcomer j, under the batch and view of true gifts.
fn planted(task: &Task, true_gifts: &[u8], j: u32, givers: [&Identity; 3]) -> Vec<u8> {
    let (session, view) = (digest_at(true_gifts, 0), digest_at(true_gifts, 64));
    let mut out = true_gifts[..128].to_vec();
    put_parties(&mut out, &[1, 2, 3]);
    for (giver, me) in (1..).zip(givers) {
        let key = task.target.as_ref().unwrap().link_key(j);
        let (ciphertext, secret) = encapsulate(key, &[giver as u8; 32]).unwrap();
        let pad = give_pad(&secret, &ciphertext, &session, &view, giver, j);
        let parcel = [ciphertext, packed(&pad.0)].concat();
        let digests = digest(OF_GIFT, &parcel).repeat(4);
        let sig = me.sign_any(GIVEN, &give_statement(&task.name(), &session, &view, &digests), &[6; 64]);
        out.extend([digests, sig, parcel].concat());
    }
    out
}

#[test]
fn kept_keys_plant_a_share_at_a_late_newcomer() {
    let (mut meter, mut net, mut group, sharing) = key("plants");
    // Newcomer 4 of the first target stays silent, the key moves to a second target, and the old places go.
    let (first, task, batch) = gifts(&mut meter, &mut net, &mut group, &sharing, &[4, 5, 6, 7]);
    let (second, later, done) = gifts(&mut meter, &mut net, &mut group, &sharing, &[4, 5, 6, 8]);
    let proof = proof(&mut net, &second, &later, &done);
    for k in 0..4 {
        assert!(net.parties[k].erase(&later, k, &group.links[k], &proof, &[k as u8; 64]));
    }
    let packet = &batch.gifts()[3].1;
    let late = &net.parties[7].identity;
    let take = |gifts: &[u8]| {
        receive(late, &task, 4, &first.links[3], Held::Nothing, gifts, &[7; 64]).map(|taken| taken.0)
    };
    // The kept packet needs no secret of its givers, and the share goes as an abandoned one.
    let share = take(packet).unwrap();
    assert!(share.s1.0.iter().any(|&c| c != 0));
    assert!(may_erase_abandoned(&share, &first.committee, &later, &proof));
    // Three kept keys give a known share under the true name, with which the newcomer joins.
    let old = [kept(&net, 0), kept(&net, 1), kept(&net, 2)];
    let known = take(&planted(&task, packet, 4, [&old[0], &old[1], &old[2]])).unwrap();
    assert!(known.s1.0.iter().all(|&c| c == 0) && known.sharing.name == share.sharing.name);
    let sign = Net::task(&first, Kind::Sign, Some(&share.sharing), 2, 1);
    assert!(Member::join(late, sign, 4, &first.links[3], Held::Whole(&known), &[8; 64]).is_some());
    // What the machines hold now gives nothing.
    let now = [0, 1, 2].map(|i| read(&net.parties[i]));
    assert!(now.iter().all(|held| held.len() == 1));
    assert!(take(&planted(&task, packet, 4, now.map(|held| held[0]))).is_err());
}

/// Keys at parties 0 to 3 and at parties 4 to 7, of twelve.
fn two_keys(label: &'static str) -> (Meter, Net, [(Group, Sharing); 2]) {
    let (mut meter, mut net) = (Meter::new(12), Net::new(12, Seeds::Fixed(label)));
    let keys = [[0, 1, 2, 3], [4, 5, 6, 7]].map(|at| {
        let mut group = net.group(&at, 3, 1);
        let sharing = net.keygen(&mut meter, &mut group).unwrap();
        (group, sharing)
    });
    (meter, net, keys)
}

/// A network that loses all messages of one party.
fn without(party: usize) -> Meter {
    let mut meter = Meter::new(12);
    meter.tamper(move |hop, message| (hop.party != party).then_some(message));
    meter
}

#[test]
fn a_failed_join_leaves_no_copy_of_an_older_seed() {
    let (mut meter, mut net, [(mut a, one), (mut b, two)]) = two_keys("copy");
    let (next, task, batch) = gifts(&mut meter, &mut net, &mut a, &one, &[8, 9, 10, 11]);
    let proof = proof(&mut net, &next, &task, &batch);
    assert!(net.parties[0].joined.as_ref().unwrap().2 == a.links[0]);
    // Party 0 is a newcomer of the other key, its gift is lost, and a batch of that record opens.
    let mut late = net.group(&[5, 6, 7, 0], 3, 1);
    let moved = net.reshare(&mut without(0), &mut b, &mut late, &two).unwrap().0;
    net.open(&mut meter, &late, &Net::task(&late, Kind::Sign, Some(&moved), 2, 1)).unwrap();
    let p = &mut net.parties[0];
    assert!(p.erase(&task, 0, &a.links[0], &proof, &[1; 64]) && p.joined.is_none() && p.link != a.links[0]);
}

#[test]
fn a_move_gives_the_sharing_of_the_moved_key() {
    let (mut meter, mut net, [(mut a, one), _]) = two_keys("moved");
    // The first newcomer holds the other key, and its gift is lost.
    let mut next = net.group(&[5, 6, 7, 8], 3, 1);
    let moved = net.reshare(&mut without(5), &mut a, &mut next, &one).unwrap().0;
    assert!(moved.key.encoded() == one.key.encoded() && moved.name != one.name);
    let task = Net::task(&next, Kind::Sign, Some(&moved), 8, 1);
    assert!(net.sign_many(&mut meter, &mut next, &task, 1).is_some());
}

#[test]
fn a_live_batch_keeps_its_identity_beside_a_new_key() {
    let (mut meter, mut net, [(mut a, one), (mut b, two)]) = two_keys("live");
    let task = Net::task(&a, Kind::Sign, Some(&one), 16, 1);
    let mut batch = net.prepare(&mut meter, &mut a, &task).unwrap();
    let mut next = net.group(&[0, 1, 2, 3], 3, 1);
    net.reshare(&mut meter, &mut b, &mut next, &two).unwrap();
    net.sign(&mut meter, &mut a, &mut batch, b"m");
    assert!(net.failed == 0 && !a.book.silent.contains(&true));
}

#[test]
fn a_late_newcomer_keeps_its_seed_and_lends_it_to_no_record() {
    for keygen in [false, true] {
        let (mut meter, mut net, [(mut a, one), (mut b, two)]) = two_keys("late");
        let (late, task, batch) = gifts(&mut meter, &mut net, &mut a, &one, &[8, 9, 10, 11]);
        // Before its gift comes, party 11 takes another key or makes one.
        let mut next = net.group(&[11, 8, 9, 10], 3, 1);
        if keygen {
            net.keygen(&mut meter, &mut next).unwrap();
        } else {
            net.reshare(&mut meter, &mut b, &mut next, &two).unwrap();
        }
        assert!(next.committee.keys.iter().all(|key| !late.committee.keys.contains(key)));
        let proof = proof(&mut net, &late, &task, &batch);
        assert!(net.parties[0].erase(&task, 0, &a.links[0], &proof, &[1; 64]));
    }
}

#[test]
fn a_label_with_no_share_is_given_up_with_its_seed() {
    let mut net = Net::new(4, Seeds::Fixed("given up"));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let first = group.committee.keys.clone();
    net.renew(&mut group);
    assert!(net.parties.iter().flat_map(read).all(|me| !first.contains(&me.public)));
}
