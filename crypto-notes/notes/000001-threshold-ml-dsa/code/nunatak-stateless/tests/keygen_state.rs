//! Rules of a party in key generation, each with a twin that passes: an item of a cheater under an honest peer's key
//! opens nothing and draws no complaint; a hello with a key that fails FIPS 203's check is not valid; a dealer's
//! draw number stands under its signature; a party keeps the first part of a peer's highest draw, and the parts of its
//! other items when it complains; an item under a table that the list does not name gives its part alone; a party
//! keeps its mark, commits and final state across a restart and runs no other list after its commits; its disk shows
//! the list with the certificate and the commits; and a reply names its request.
mod common;

use common::Ends;
use common::{certificate, first_coordinator, keygen_parties, last_step, named, run_keygen};
use harness::Meter;
use harness::seed::Seeds;
use nunatak_stateless::Abort;
use nunatak_stateless::ext;
use nunatak_stateless::keygen::coordinator::Status;
use nunatak_stateless::keygen::key;
use nunatak_stateless::keygen::seeds::{
    self, Dealing, Hello, Listed, Opened, Own, Part, Purpose, judge, list_digest, sign,
};
use nunatak_stateless::keygen::wire::{self, Delivery, Reply, Request};
use nunatak_stateless::keygen::{Party, ending};
use nunatak_stateless::keys::{self, Keys};
use nunatak_stateless::oracle::{Key, RULES};

/// A purpose among four identity keys from fixed seeds, with the secrets and purpose seeds.
fn setup() -> (Purpose, Vec<Vec<u8>>, Vec<[u8; 64]>) {
    let mut identities = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    let mut secrets = Vec::new();
    for i in 0..4 {
        let (pk, sk) = ext::identity(&[i as u8 + 21; 32]);
        identities[i] = pk;
        secrets.push(sk.to_vec());
    }
    let purpose = Purpose { task: b"rules of a party".to_vec(), identities, rules: RULES };
    let mut sigmas = Vec::new();
    for i in 0..4 {
        sigmas.push(seeds::purpose_seed(&secrets[i], &purpose.digest(), 0, &[i as u8 + 31; 32]));
    }
    (purpose, secrets, sigmas)
}

/// A purpose, the identity secrets, the purpose seeds, the hellos and the dealings of part A.
type PartA = (Purpose, Vec<Vec<u8>>, Vec<[u8; 64]>, Vec<Hello>, Vec<Dealing>);

/// The hellos and dealings of all four parties to each other.
fn part_a() -> PartA {
    let (purpose, secrets, sigmas) = setup();
    let pi = purpose.digest();
    let hellos: Vec<Hello> = (0..4)
        .map(|i| Hello::make(i, 0, &sigmas[i], &secrets[i], &purpose.identities, &pi).unwrap())
        .collect();
    let dealings = (0..4)
        .map(|i| Dealing::make(i, 0, &sigmas[i], &secrets[i], &purpose.identities, &pi, &hellos).unwrap())
        .collect();
    (purpose, secrets, sigmas, hellos, dealings)
}

/// Party j's items from the given dealings, each with its header.
fn items_for(dealings: &[Dealing], j: usize) -> Vec<(seeds::Header, seeds::Item)> {
    let mut out = Vec::new();
    for d in dealings {
        if let Some(k) = d.item_for(j) {
            out.push((d.header.clone(), d.items[k].clone()));
        }
    }
    out
}

/// A false item of cheater 3 for party 2, under party 2's key for the peer at place key_of in its hello, signed by 3.
fn cheaters_item(key_of: usize) -> (Purpose, Vec<[u8; 64]>, Vec<Hello>, Dealing) {
    let (purpose, secrets, sigmas, hellos, _) = part_a();
    let pi = purpose.digest();
    let mut shown = hellos[2].clone();
    shown.keys[3] = hellos[2].keys[key_of].clone();
    let mut d = Dealing::make(3, 0, &sigmas[3], &secrets[3], &purpose.identities, &pi, &[shown]).unwrap();
    d.items[0].masked[0] ^= 1;
    d.resign(&secrets[3], &purpose.identities, &pi).unwrap();
    (purpose, sigmas, hellos, d)
}

#[test]
fn a_cheaters_item_under_an_honest_peers_key_is_ignored() {
    // Cheater 3 signs a false item for party 2 under the key that party 2 made for party 0. Party 2 opens nothing
    // and shows no seed, so no seed of a key that an honest peer's items travel under ever leaves.
    let (purpose, sigmas, _, d) = cheaters_item(0);
    let pi = purpose.digest();
    let ids = &purpose.identities;
    assert!(matches!(seeds::open_deal(2, 0, &sigmas[2], &pi, ids, &d.header, &d.items[0]), Opened::Ignored));
    let own = Own { me: 2, draw: 0, sigma: &sigmas[2], purpose: &pi, ids };
    let list: Listed = vec![d.header.clone(), d.header.clone()];
    let g = seeds::gather(&own, &list, &[(d.header.clone(), d.items[0].clone())], &[], &[]);
    assert!(g.complaint.is_none());
}

#[test]
fn twin_a_cheaters_false_item_under_its_own_key_draws_a_complaint() {
    let (purpose, sigmas, hellos, d) = cheaters_item(3);
    let pi = purpose.digest();
    let ids = &purpose.identities;
    assert!(matches!(seeds::open_deal(2, 0, &sigmas[2], &pi, ids, &d.header, &d.items[0]), Opened::False));
    let dealings = part_a().4;
    let list: Listed = vec![dealings[0].header.clone(), d.header.clone()];
    let own = Own { me: 2, draw: 0, sigma: &sigmas[2], purpose: &pi, ids };
    let g = seeds::gather(&own, &list, &[(d.header.clone(), d.items[0].clone())], &[], &[]);
    let c = g.complaint.expect("a complaint on the cheater's item");
    assert!(c.accused == 3 && judge(&pi, ids, &hellos[2], &list, &c));
    // On a list that does not name the cheater's table, the same complaint proves nothing.
    let unlisted: Listed = vec![dealings[0].header.clone(), dealings[1].header.clone()];
    assert!(!judge(&pi, ids, &hellos[2], &unlisted, &c));
}

/// Party 1's hello, with the first coefficient of its key for peer 0 set to q if at_q, signed anew by it.
fn hello_with_key_value(at_q: bool) -> (Purpose, Hello) {
    let (purpose, secrets, sigmas) = setup();
    let pi = purpose.digest();
    let mut h = Hello::make(1, 0, &sigmas[1], &secrets[1], &purpose.identities, &pi).unwrap();
    if at_q {
        // The first coefficient is 12 bits, little endian, in the first byte and the low half of the second.
        let q = 3329u16;
        h.keys[0][0] = (q & 0xff) as u8;
        h.keys[0][1] = (h.keys[0][1] & 0xf0) | (q >> 8) as u8;
    }
    let mut body = vec![h.draw];
    for i in 0..4 {
        if i != 1 {
            body.extend_from_slice(&h.keys[i]);
        }
    }
    h.sig = sign(&secrets[1], &purpose.identities, &pi, 1, b"hello", &body).unwrap();
    (purpose, h)
}

#[test]
fn a_hello_whose_key_fails_the_check_of_fips_203_is_not_valid() {
    let (purpose, h) = hello_with_key_value(true);
    assert!(!ext::kem_valid(&h.keys[0]));
    assert!(!h.valid(&purpose.identities, &purpose.digest()));
}

#[test]
fn twin_a_hello_signed_anew_with_its_true_keys_is_valid() {
    let (purpose, h) = hello_with_key_value(false);
    assert!(h.valid(&purpose.identities, &purpose.digest()));
}

#[test]
fn a_dealers_draw_stands_under_its_signature() {
    let (purpose, _, _, _, dealings) = part_a();
    let (pi, ids) = (purpose.digest(), &purpose.identities);
    assert!(dealings[0].header.valid(ids, &pi));
    let mut moved = dealings[0].header.clone();
    moved.draw = 1;
    assert!(!moved.valid(ids, &pi));
}

#[test]
fn a_party_keeps_the_first_part_of_a_peers_highest_draw() {
    let part = |draw: u8, x: u8| Part { draw, p: [x; 32] as Key };
    let held = |parts: &[Option<Part>; 4]| parts[1].as_ref().map(|x| (x.draw, x.p));
    let mut parts = [None; 4];
    seeds::keep_part(&mut parts, 1, &part(0, 1));
    seeds::keep_part(&mut parts, 1, &part(0, 2));
    assert!(held(&parts) == Some((0, [1; 32])), "the first part of a draw stays");
    seeds::keep_part(&mut parts, 1, &part(1, 3));
    assert!(held(&parts) == Some((1, [3; 32])), "a higher draw takes its place");
    seeds::keep_part(&mut parts, 1, &part(0, 1));
    assert!(held(&parts) == Some((1, [3; 32])), "a replay of an older draw undoes nothing");
}

#[test]
fn a_party_that_complains_keeps_the_parts_of_its_other_items() {
    // Dealer 0 is listed and signs a false item for party 2; dealer 3, unlisted, deals true. Party 2 complains of
    // dealer 0 and still holds the part of dealer 3.
    let (purpose, secrets, sigmas, _, mut dealings) = part_a();
    let (pi, ids) = (purpose.digest(), &purpose.identities);
    let k = dealings[0].item_for(2).unwrap();
    dealings[0].items[k].masked[3] ^= 1;
    dealings[0].resign(&secrets[0], &purpose.identities, &pi).unwrap();
    let list: Listed = vec![dealings[0].header.clone(), dealings[1].header.clone()];
    let own = Own { me: 2, draw: 0, sigma: &sigmas[2], purpose: &pi, ids };
    let g = seeds::gather(&own, &list, &items_for(&dealings, 2), &[], &[]);
    assert!(g.complaint.is_some());
    assert!(g.held.parts[3].is_some() && g.held.parts[1].is_some());
}

#[test]
fn an_item_under_a_table_that_the_list_does_not_name_gives_its_part_alone() {
    // Dealer 0 deals again from another purpose seed. Its item under the second table gives party 2 its part, none
    // of the listed bytes, and no complaint, even with a false byte.
    let (purpose, secrets, sigmas, hellos, dealings) = part_a();
    let (pi, ids) = (purpose.digest(), &purpose.identities);
    let other = seeds::purpose_seed(&secrets[0], &pi, 1, &[88; 32]);
    let mut second = Dealing::make(0, 1, &other, &secrets[0], &purpose.identities, &pi, &hellos).unwrap();
    let list: Listed = vec![dealings[0].header.clone(), dealings[1].header.clone()];
    let own = Own { me: 2, draw: 0, sigma: &sigmas[2], purpose: &pi, ids };
    let mut shown = items_for(&dealings[1..], 2);
    shown.push((second.header.clone(), second.items[second.item_for(2).unwrap()].clone()));
    let g = seeds::gather(&own, &list, &shown, &[], &[]);
    assert!(g.complaint.is_none() && g.missing == vec![(0, 1), (0, 3)]);
    assert_eq!(g.held.parts[0].map(|p| p.draw), Some(1));
    let k = second.item_for(2).unwrap();
    second.items[k].masked[0] ^= 1;
    second.resign(&secrets[0], &purpose.identities, &pi).unwrap();
    shown.pop();
    shown.push((second.header.clone(), second.items[k].clone()));
    let g = seeds::gather(&own, &list, &shown, &[], &[]);
    assert!(g.complaint.is_none());
    assert_eq!(g.held.parts[0].map(|p| p.draw), Some(1), "the part, untested, since no table covers it");
}

/// An honest run, and the requests that each party met, in order.
fn honest_run(label: &'static str) -> (Purpose, Vec<Party>, Vec<Vec<Request>>) {
    let (purpose, mut parties) = keygen_parties(Seeds::Fixed(label));
    let seen = std::sync::Arc::new(std::sync::Mutex::new(vec![Vec::new(); 4]));
    let kept = seen.clone();
    let mut meter = Meter::new(4);
    meter.tamper(move |hop, m| {
        if !hop.from_party
            && let Some(r) = last_step(&m)
        {
            kept.lock().unwrap()[hop.party].push(r);
        }
        Some(m)
    });
    assert!(run_keygen(&mut meter, &purpose, &mut parties).done);
    let requests = seen.lock().unwrap().clone();
    (purpose, parties, requests)
}

/// The last request of a kind that a party met.
fn last_of(requests: &[Request], kind: fn(&Request) -> bool) -> Request {
    requests.iter().rev().find(|r| kind(r)).cloned().expect("a request of that kind")
}

/// A list of two dealers other than the run's, with the items that party 1 met in its list requests.
fn another_list(requests: &[Request]) -> (Request, Listed) {
    match last_of(requests, |r| matches!(r, Request::List { .. })) {
        Request::List { list, deals, forwards, windows } => {
            let mut other: Listed = Vec::new();
            for (h, _) in &deals {
                if other.len() < 2 && !list.iter().any(|x| x.from == h.from && x.table == h.table) {
                    other.push(h.clone());
                }
            }
            for h in &list {
                if other.len() < 2 && !other.iter().any(|x| x.from == h.from) {
                    other.push(h.clone());
                }
            }
            other.sort_by_key(|h| h.from);
            (Request::List { list: other.clone(), deals, forwards, windows }, other)
        }
        _ => unreachable!(),
    }
}

#[test]
fn a_restored_party_runs_no_other_list_after_its_commits() {
    // After an honest run, party 1 restarts from its disk: it answers another list with its commits alone, and it
    // still forwards its bytes of the run's list.
    let (purpose, parties, requests) = honest_run("keygen party restore");
    let secret = ext::identity(&Seeds::Fixed("keygen party restore").get("identity", 1, 0)).1;
    let disk = parties[1].disk();
    assert!(disk.committed.is_some() && disk.last.is_some());
    let mut back = Party::restore(1, &purpose, &secret, &disk.encode()).unwrap();
    assert!(back.disk().mark().is_some() && back.disk().mark() == disk.mark());
    let (other, listed) = another_list(&requests[1]);
    assert_ne!(Some(list_digest(&purpose.digest(), &listed)), disk.bound());
    let shown = Reply::decode_named(&back.answer(&other.encode()).unwrap()).unwrap().1;
    assert!(matches!(shown, Reply::Marks { commits: Some(_), .. }));
    let list = match last_of(&requests[1], |r| matches!(r, Request::List { .. })) {
        Request::List { list, .. } => list,
        _ => unreachable!(),
    };
    let hello = match last_of(&requests[1], |r| matches!(r, Request::Hellos(_))) {
        Request::Hellos(h) => h.into_iter().find(|h| h.from == 2).unwrap(),
        _ => unreachable!(),
    };
    let fwd = back.answer(&Request::Forward { list, hello }.encode()).unwrap();
    assert!(matches!(Reply::decode_named(&fwd).unwrap().1, Reply::Forward(_)));
}

#[test]
fn twin_a_party_with_no_disk_takes_another_list() {
    let (purpose, _, requests) = honest_run("keygen party restore");
    let seeds = Seeds::Fixed("keygen party restore");
    let secret = ext::identity(&seeds.get("identity", 1, 0)).1;
    let mut fresh = Party::new(1, &purpose, &secret, &seeds.get("purpose", 1, 0)).unwrap();
    let (other, _) = another_list(&requests[1]);
    let reply = fresh.answer(&other.encode()).unwrap();
    assert!(matches!(Reply::decode_named(&reply).unwrap().1, Reply::Accept { .. }));
}

#[test]
fn the_disk_shows_the_list_with_its_certificate_and_its_commits() {
    let (purpose, mut parties, _) = honest_run("keygen party marks");
    let request = Request::Marks.encode();
    let reply = parties[0].answer(&request).unwrap();
    let (answers, shown) = Reply::decode_named(&reply).unwrap();
    assert_eq!(answers, wire::answers(&purpose.digest(), 0, &request));
    match shown {
        Reply::Marks {
            mark: Some((m, certificate)),
            commits: Some((c, commits)),
            last: Some((l, replies, finals)),
        } => {
            assert_eq!(l, c);
            assert_eq!(replies.len(), 4);
            assert!(
                finals.len() >= 3 && finals.iter().any(|f| f.0 == 0),
                "with the party's own final signature"
            );
            let pi = purpose.digest();
            assert_eq!(Some(list_digest(&pi, &m)), parties[0].disk().mark());
            assert_eq!(Some(list_digest(&pi, &c)), parties[0].disk().bound());
            assert_eq!((certificate.accepts.len(), commits.len()), (3, 3));
            let names = &parties[0].disk().named;
            assert!(certificate.valid(&purpose.identities, &pi, names, &list_digest(&pi, &m)));
        }
        other => panic!("marks and commits, not {other:?}"),
    }
}

/// An honest run up to its first delivery: the parties and the deliveries.
fn until_delivery(label: &'static str) -> (Vec<Party>, Vec<(usize, Vec<u8>)>) {
    let (purpose, mut parties) = keygen_parties(Seeds::Fixed(label));
    let mut c = first_coordinator(&purpose);
    for _ in 0..100 {
        if c.status() != Status::Going {
            break;
        }
        for (p, bytes) in c.requests() {
            let r = parties[p].answer(&bytes);
            c.take(p, r);
        }
    }
    assert_eq!(c.status(), Status::Deliver);
    let deliveries = c.deliveries();
    (parties, deliveries)
}

/// The first delivery with the first set in full given to it changed by one bit under its pad if flip: the stored
/// keys once the delivery is marked last, with the giver and W of that set, and the refusal before.
fn tags_after(flip: bool) -> (Result<Vec<u8>, Abort>, Keys, usize, usize) {
    let (mut parties, deliveries) = until_delivery("keygen party tags");
    let (p, bytes) = deliveries[0].clone();
    let mut d = Delivery::decode(&bytes).unwrap();
    let k = d.given.iter().position(|g| g.full).unwrap();
    let (giver, about) = (d.given[k].from, d.given[k].about);
    if flip {
        d.given[k].body[0] ^= 1;
    }
    let before = parties[p].end(&d.encode()).map(|keys| keys.to_vec());
    d.last = true;
    let keys = Keys::decode(&parties[p].end(&d.encode()).unwrap()).unwrap();
    (before, keys, giver, about)
}

#[test]
fn key_tags_changed_on_the_way_are_not_kept() {
    // A bit of a set flipped under its pad fails the MAC, so the set counts as absent: the party asks for more, and
    // at the last delivery it ends without that set, and without the other giver's hash, which confirms nothing.
    let (before, keys, giver, about) = tags_after(true);
    assert_eq!(before, Err(Abort::Tag));
    assert!(keys.key_tags[about][giver].is_empty());
}

#[test]
fn twin_key_tags_that_arrive_whole_are_kept_for_both_givers() {
    let (before, keys, giver, about) = tags_after(false);
    assert!(before.is_ok());
    assert!(!keys.key_tags[about][giver].is_empty());
    let g = keys::givers(keys.me, about);
    assert_eq!(keys.key_tags[about][g[0]], keys.key_tags[about][g[1]]);
}

/// Party 2 accepts and commits to a list whose first dealer, the cheater 0, signed a second table, and is then shown
/// a list: the same one, or the one with the cheater's first table, with no item of the cheater. What it replies.
fn after_a_mark_on_a_second_table(same_list: bool) -> Reply {
    let (purpose, secrets, _, hellos, dealings) = part_a();
    let pi = purpose.digest();
    let other = seeds::purpose_seed(&secrets[0], &pi, 0, &[66; 32]);
    let second = Dealing::make(0, 0, &other, &secrets[0], &purpose.identities, &pi, &hellos).unwrap();
    let marked: Listed = vec![second.header.clone(), dealings[1].header.clone()];
    let mut parties: Vec<Party> =
        (0..4).map(|i| named(Party::new(i, &purpose, &secrets[i], &[i as u8 + 31; 32]).unwrap())).collect();
    let shown = vec![second.clone(), dealings[1].clone(), dealings[2].clone(), dealings[3].clone()];
    let mut accepts = Vec::new();
    for j in 1..4 {
        let request = Request::List {
            list: marked.clone(),
            deals: items_for(&shown, j),
            forwards: Vec::new(),
            windows: Vec::new(),
        };
        match Reply::decode_named(&parties[j].answer(&request.encode()).unwrap()).unwrap().1 {
            Reply::Accept { sig, .. } => accepts.push((j, sig)),
            other => panic!("an accept, not {other:?}"),
        }
    }
    let commit = Request::Commit {
        certificate: Some(certificate(&pi, &list_digest(&pi, &marked), accepts, 0)),
        opened: vec![0; key::VALUES],
        windows: Vec::new(),
    };
    assert!(parties[2].answer(&commit.encode()).is_ok());
    assert_eq!(parties[2].disk().mark(), Some(list_digest(&pi, &marked)));
    let list: Listed =
        if same_list { marked } else { vec![dealings[0].header.clone(), dealings[1].header.clone()] };
    let request = Request::List {
        list,
        deals: items_for(&dealings[1..2], 2),
        forwards: Vec::new(),
        windows: Vec::new(),
    };
    Reply::decode_named(&parties[2].answer(&request.encode()).unwrap()).unwrap().1
}

#[test]
fn stored_bytes_count_only_on_the_list_whose_tables_they_meet() {
    // The bytes on disk from the cheater's second table miss its first: party 2 lacks them, and opens nothing.
    match after_a_mark_on_a_second_table(false) {
        Reply::Missing(m) => assert!(m.iter().all(|&(i, _)| i == 0) && !m.is_empty()),
        other => panic!("bytes of the cheater missing, not {other:?}"),
    }
}

#[test]
fn twin_stored_bytes_count_on_their_own_list() {
    assert!(matches!(after_a_mark_on_a_second_table(true), Reply::Accept { .. }));
}

#[test]
fn a_complaint_on_an_honest_item_for_another_party_proves_nothing() {
    // Party 3 shows dealer 0's true item for party 1, with 3's own seed for dealer 0: the item names another receiver
    // and key, so it does not prove the honest dealer false.
    let (purpose, _, sigmas, hellos, dealings) = part_a();
    let (pi, ids) = (purpose.digest(), &purpose.identities);
    let k = dealings[0].item_for(1).unwrap();
    let c = seeds::Complaint {
        by: 3,
        accused: 0,
        header: Some(dealings[0].header.clone()),
        forward: None,
        item: dealings[0].items[k].clone(),
        seed: seeds::kem_seed(&sigmas[3], 0, 0),
    };
    let list: Listed = vec![dealings[0].header.clone(), dealings[1].header.clone()];
    assert!(!judge(&pi, ids, &hellos[3], &list, &c));
    let mut renamed = c.clone();
    renamed.item.to = 3;
    assert!(!judge(&pi, ids, &hellos[3], &list, &renamed));
}

/// Party 1 restarts from its disk and is shown a repair on its list, with another t if changed, under final
/// signatures of parties 2 and 3 on the values shown: its answer. Two such signers are more than the model allows,
/// so the refusal is that of the party's own rule.
fn repair_after_restore(changed: bool) -> Result<Vec<u8>, Abort> {
    let label = "keygen party one kd";
    let (purpose, parties, _) = honest_run(label);
    let secret = |i: usize| ext::identity(&Seeds::Fixed(label).get("identity", i, 0)).1;
    let mut back = Party::restore(1, &purpose, &secret(1), &parties[1].disk().encode()).unwrap();
    let disk = parties[0].disk();
    let committed = disk.committed.as_ref().unwrap();
    let mut replies = disk.last.as_ref().unwrap().replies.clone();
    replies[3][0] = (replies[3][0] + changed as u32) % 8_380_417;
    let pi = purpose.digest();
    let body = ending(&pi, &disk.bound().unwrap(), &replies).unwrap().1;
    let request = Request::Repair {
        list: committed.list.clone(),
        deals: Vec::new(),
        forwards: Vec::new(),
        replies,
        finals: [2, 3]
            .map(|i| (i, sign(&secret(i), &purpose.identities, &pi, i, b"final", &body).unwrap()))
            .to_vec(),
        commits: committed.commits.clone(),
    };
    back.answer(&request.encode())
}

#[test]
fn a_party_that_holds_a_share_signs_no_other_kd() {
    assert_eq!(repair_after_restore(true), Err(Abort::Order));
}

#[test]
fn twin_a_party_signs_its_own_kd_again() {
    let reply = repair_after_restore(false).unwrap();
    assert!(matches!(Reply::decode_named(&reply).unwrap().1, Reply::Final { .. }));
}

#[test]
fn a_copied_key_meets_another_ciphertext() {
    // Cheater 3 signs a hello that holds party 2's key for dealer 0. Dealer 0's items to 2 and to 3 go under one key,
    // and their coins read the receiver, so the ciphertexts differ.
    let (purpose, secrets, sigmas, hellos, _) = part_a();
    let pi = purpose.digest();
    let mut copied = hellos[3].clone();
    copied.keys[0] = hellos[2].keys[0].clone();
    let d =
        Dealing::make(0, 0, &sigmas[0], &secrets[0], &purpose.identities, &pi, &[hellos[2].clone(), copied])
            .unwrap();
    let (to2, to3) = (&d.items[d.item_for(2).unwrap()], &d.items[d.item_for(3).unwrap()]);
    assert_eq!(to2.key_hash, to3.key_hash);
    assert_ne!(to2.ct, to3.ct);
}

#[test]
fn twin_a_dealer_gives_one_ciphertext_for_each_hello() {
    let (purpose, secrets, sigmas, hellos, _) = part_a();
    let pi = purpose.digest();
    let a = Dealing::make(0, 0, &sigmas[0], &secrets[0], &purpose.identities, &pi, &hellos).unwrap();
    let b = Dealing::make(0, 0, &sigmas[0], &secrets[0], &purpose.identities, &pi, &hellos[2..3]).unwrap();
    assert_eq!(a.items[a.item_for(2).unwrap()], b.items[0]);
}

#[test]
fn a_dealing_above_the_last_draw_is_not_valid() {
    let (purpose, secrets, sigmas, hellos, _) = part_a();
    let (pi, ids) = (purpose.digest(), &purpose.identities);
    let last = Dealing::make(0, seeds::DRAWS - 1, &sigmas[0], &secrets[0], &purpose.identities, &pi, &hellos)
        .unwrap();
    assert!(last.header.valid(ids, &pi));
    let high =
        Dealing::make(0, seeds::DRAWS, &sigmas[0], &secrets[0], &purpose.identities, &pi, &hellos).unwrap();
    assert!(!high.header.valid(ids, &pi));
}

/// After an honest run, party 0 is asked to prove again on the same replies, or on another o2, and then for its
/// opening of t: its answer to the last.
fn key_after_another_prove(moved: bool) -> Result<Vec<u8>, Abort> {
    let (_, mut parties, requests) = honest_run("keygen party views");
    let mut prove = last_of(&requests[0], |r| matches!(r, Request::Prove { .. }));
    if moved && let Request::Prove { opened, .. } = &mut prove {
        opened[0] = (opened[0] + 1) % 8_380_417;
    }
    assert!(parties[0].answer(&prove.encode()).is_ok());
    let key = last_of(&requests[0], |r| matches!(r, Request::Key { .. }));
    parties[0].answer(&key.encode())
}

#[test]
fn another_o2_drops_the_opened_values() {
    assert_eq!(key_after_another_prove(true), Err(Abort::Order));
}

#[test]
fn twin_a_proof_again_on_the_same_replies_leaves_them() {
    assert!(key_after_another_prove(false).is_ok());
}

#[test]
fn a_restored_party_keeps_its_pair_keys() {
    // Party 1 restarts from its disk and still gives key tags in full, under the pair keys that its stored parts
    // give.
    let label = "keygen party restore parts";
    let (purpose, parties, _) = honest_run(label);
    let secret = ext::identity(&Seeds::Fixed(label).get("identity", 1, 0)).1;
    let mut back = Party::restore(1, &purpose, &secret, &parties[1].disk().encode()).unwrap();
    let reply = back.answer(&Request::Tags { to: 2, about: 3 }.encode()).unwrap();
    assert!(matches!(Reply::decode_named(&reply).unwrap().1, Reply::Given(_)));
}

/// After an honest run, party 0 is asked to prove again, in a request that names the view after o1: its own, or
/// another. Its answer.
fn prove_at(own: bool) -> Result<Vec<u8>, Abort> {
    let (purpose, mut parties, requests) = honest_run("keygen party at");
    let pi = purpose.digest();
    let last = parties[0].disk().last.as_ref().unwrap();
    let kd0 = seeds::first_digest(&pi, &parties[0].disk().bound().unwrap());
    let mut v1 = key::next_view(&key::first_view(&kd0, 0), &last.replies[0]);
    if !own {
        v1[0] ^= 1;
    }
    let prove = last_of(&requests[0], |r| matches!(r, Request::Prove { .. }));
    parties[0].answer(&Request::At { at: v1, request: Box::new(prove) }.encode())
}

#[test]
fn a_request_for_another_view_is_refused() {
    assert_eq!(prove_at(false), Err(Abort::Order));
}

#[test]
fn twin_a_request_for_the_partys_own_view_is_answered() {
    assert!(prove_at(true).is_ok());
}

/// Party 0 accepted the run's list, and then another one if moved. Its answer to the coordinator's request of the
/// commit with no certificate, which names the first view of the run's list.
fn commit_at_first_view(moved: bool) -> Result<Vec<u8>, Abort> {
    let label = "keygen party first view";
    let (purpose, parties, requests) = honest_run(label);
    let pi = purpose.digest();
    let v0 = key::first_view(&seeds::first_digest(&pi, &parties[0].disk().bound().unwrap()), 0);
    let mut fresh = keygen_parties(Seeds::Fixed(label)).1;
    fresh[0].answer(&last_of(&requests[0], |r| matches!(r, Request::List { .. })).encode()).unwrap();
    if moved {
        fresh[0].answer(&another_list(&requests[0]).0.encode()).unwrap();
    }
    let mut commit = last_of(&requests[0], |r| matches!(r, Request::Commit { .. }));
    if let Request::Commit { certificate, .. } = &mut commit {
        *certificate = None;
    }
    fresh[0].answer(&Request::At { at: v0, request: Box::new(commit) }.encode())
}

#[test]
fn a_party_on_another_list_gives_no_points_of_the_cubes() {
    assert_eq!(commit_at_first_view(true), Err(Abort::Order));
}

#[test]
fn twin_a_party_on_the_list_gives_its_points_and_no_commit() {
    let reply = Reply::decode_named(&commit_at_first_view(false).unwrap()).unwrap().1;
    assert!(matches!(reply, Reply::Commit { sig: None, .. }));
}
