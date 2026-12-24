//! Malformed and foreign input to key generation: every message of an honest run, cut, lengthened or with a byte
//! changed, is refused or read without a panic; parties refuse a wrong identity secret; and the rules of part A
//! that guard contributions hold beside twins that pass: an item opens only for the party and key that it names, a
//! false forward proves its holder false, and a complaint proves nothing but a lie of the accused.
mod common;

use common::{keygen_parties, last_step, run_keygen};
use harness::Meter;
use harness::seed::Seeds;
use nunatak_stateless::Abort;
use nunatak_stateless::ext;
use nunatak_stateless::keygen::Party;
use nunatak_stateless::keygen::seeds::{
    self, Bytes, Complaint, Dealing, Forward, Hello, Listed, Opened, Own, Purpose, judge, list_digest,
};
use nunatak_stateless::keygen::wire::{Delivery, Reply, Request};
use nunatak_stateless::oracle::RULES;
use std::sync::{Arc, Mutex};

/// The messages of a run, as the meter carries them: requests to parties, and their replies, but for the outcomes
/// of deliveries, whose form is the caller's. Party 2 misses one request, so the later ones to it are whole.
fn transcript() -> Vec<(bool, usize, Vec<u8>)> {
    let (purpose, mut parties) = keygen_parties(Seeds::Fixed("keygen malformed"));
    let log = Arc::new(Mutex::new(Vec::new()));
    let kept = log.clone();
    let mut meter = Meter::new(4);
    let mut missed = false;
    meter.tamper(move |hop, m| {
        kept.lock().unwrap().push((hop.from_party, hop.party, m.clone()));
        let commit = !hop.from_party && matches!(last_step(&m), Some(Request::Commit { .. }));
        if commit && hop.party == 2 && !std::mem::replace(&mut missed, true) { None } else { Some(m) }
    });
    assert!(run_keygen(&mut meter, &purpose, &mut parties).done);
    let outcome = |m: &(bool, usize, Vec<u8>)| m.0 && m.2.len() == 65 && m.2[64] == 255;
    log.lock().unwrap().iter().filter(|m| !outcome(m)).cloned().collect()
}

#[test]
fn cut_lengthened_and_changed_messages_are_refused_or_read_without_a_panic() {
    let log = transcript();
    assert!(log.iter().any(|m| !m.0 && matches!(Request::decode(&m.2), Ok(Request::Whole(_)))));
    let (_, mut parties) = keygen_parties(Seeds::Fixed("keygen malformed"));
    let mut seen = 0;
    for (k, (reply, party, m)) in log.iter().enumerate() {
        if *reply {
            assert!(Reply::decode_named(m).is_ok(), "reply {k}");
        } else {
            assert!(Request::decode(m).is_ok() || Delivery::decode(m).is_ok(), "request {k}");
        }
        let step = 1 + m.len() / 23;
        let mut cuts = vec![0, 1, m.len() / 2, m.len().saturating_sub(1)];
        let mut at = 0;
        while at < m.len() {
            cuts.push(at);
            at += step;
        }
        for &n in &cuts {
            if n < m.len() {
                let cut = &m[..n];
                let refused = if *reply {
                    Reply::decode_named(cut).is_err()
                } else if Request::decode(m).is_ok() {
                    Request::decode(cut).is_err()
                } else {
                    Delivery::decode(cut).is_err()
                };
                assert!(refused, "a cut message {k} at {n}");
                let mut changed = m.clone();
                changed[n] ^= 0x5a;
                let _ = Reply::decode_named(&changed);
                if !*reply {
                    let _ = parties[*party].answer(&changed);
                    let _ = parties[*party].answer(cut);
                    let _ = parties[*party].finish(&changed);
                    let _ = parties[*party].finish(cut);
                }
                seen += 1;
            }
        }
        let mut long = m.clone();
        long.push(0);
        let refused = if *reply {
            Reply::decode_named(&long).is_err()
        } else if Request::decode(m).is_ok() {
            Request::decode(&long).is_err()
        } else {
            Delivery::decode(&long).is_err()
        };
        assert!(refused, "a lengthened message {k}");
    }
    assert!(seen > 1500);
}

/// A purpose among four identity keys from fixed seeds, with the secrets and purpose seeds.
fn setup() -> (Purpose, Vec<Vec<u8>>, Vec<[u8; 64]>) {
    let mut identities = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    let mut secrets = Vec::new();
    for i in 0..4 {
        let (pk, sk) = ext::identity(&[i as u8 + 1; 32]);
        identities[i] = pk;
        secrets.push(sk.to_vec());
    }
    let purpose = Purpose { task: b"part A".to_vec(), identities, rules: RULES };
    let mut sigmas = Vec::new();
    for i in 0..4 {
        sigmas.push(seeds::purpose_seed(&secrets[i], &purpose.digest(), 0, &[i as u8 + 9; 32]));
    }
    (purpose, secrets, sigmas)
}

#[test]
fn a_party_refuses_a_secret_that_is_not_its_own() {
    let (purpose, secrets, _) = setup();
    assert!(Party::new(1, &purpose, &secrets[1], &[9; 32]).is_ok());
    assert!(matches!(Party::new(1, &purpose, &secrets[2], &[9; 32]), Err(Abort::Key)));
    assert!(matches!(Party::new(4, &purpose, &secrets[1], &[9; 32]), Err(Abort::Key)));
    let mut short = purpose.clone();
    short.identities[3].pop();
    assert!(matches!(Party::new(1, &short, &secrets[1], &[9; 32]), Err(Abort::Key)));
    // One key at two places, side by side or apart.
    for (to, from) in [(3, 2), (3, 0), (2, 0), (3, 1)] {
        let mut twice = purpose.clone();
        twice.identities[to] = twice.identities[from].clone();
        assert!(matches!(Party::new(1, &twice, &secrets[1], &[9; 32]), Err(Abort::Key)), "{to} {from}");
    }
}

#[test]
fn a_whole_request_holds_its_steps_in_order_and_nothing_nested() {
    let log = transcript();
    let mut wholes: Vec<Vec<Request>> = Vec::new();
    for m in log.iter().filter(|m| !m.0) {
        if let Ok(Request::Whole(steps)) = Request::decode(&m.2) {
            wholes.push(steps);
        }
    }
    let longest = wholes.into_iter().max_by_key(|s| s.len()).unwrap();
    assert!(longest.len() >= 4);
    let reads = |steps: Vec<Request>| Request::decode(&Request::Whole(steps).encode()).is_ok();
    for n in 0..=longest.len() {
        assert_eq!(reads(longest[..n].to_vec()), n >= 2, "{n} steps");
    }
    for k in 0..longest.len() {
        let mut short = longest.clone();
        short.remove(k);
        assert_eq!(reads(short), k + 1 == longest.len(), "without step {k}");
        let mut named = longest.clone();
        named[k] = Request::At { at: [0; 64], request: Box::new(longest[k].clone()) };
        assert!(!reads(named), "a view inside step {k}");
        let mut nested = longest.clone();
        nested[k] = Request::Whole(longest.clone());
        assert!(!reads(nested), "a whole request as step {k}");
    }
    // A signature on the proof stands in the place of the ends only as the last step.
    let mut signs = longest[..3].to_vec();
    signs.push(Request::SignProof);
    assert!(reads(signs.clone()));
    signs.push(Request::Cubes { commits: Vec::new(), ends: Vec::new() });
    assert!(!reads(signs));
    let at = |request: Request| Request::At { at: [0; 64], request: Box::new(request) };
    assert!(Request::decode(&at(Request::SignProof).encode()).is_ok());
    assert!(Request::decode(&at(at(Request::SignProof)).encode()).is_err());
    assert!(Request::decode(&at(Request::Whole(longest)).encode()).is_err());
}

/// A purpose, the identity secrets, the purpose seeds, the hellos and the dealings of part A.
type PartA = (Purpose, Vec<Vec<u8>>, Vec<[u8; 64]>, Vec<Hello>, Vec<Dealing>);

/// Hellos and dealings of all four parties to each other.
fn part_a() -> PartA {
    let (purpose, secrets, sigmas) = setup();
    let pi = purpose.digest();
    let mut hellos = Vec::new();
    for i in 0..4 {
        hellos.push(Hello::make(i, 0, &sigmas[i], &secrets[i], &purpose.identities, &pi).unwrap());
        assert!(hellos[i].valid(&purpose.identities, &pi));
    }
    let mut dealings = Vec::new();
    for i in 0..4 {
        dealings
            .push(Dealing::make(i, 0, &sigmas[i], &secrets[i], &purpose.identities, &pi, &hellos).unwrap());
        assert!(dealings[i].header.valid(&purpose.identities, &pi) && dealings[i].items.len() == 3);
    }
    (purpose, secrets, sigmas, hellos, dealings)
}

/// Party j's items from all dealers, each with its header.
fn items_for(dealings: &[Dealing], j: usize) -> Vec<(seeds::Header, seeds::Item)> {
    let mut out = Vec::new();
    for d in dealings {
        if let Some(k) = d.item_for(j) {
            out.push((d.header.clone(), d.items[k].clone()));
        }
    }
    out
}

#[test]
fn an_item_opens_only_for_the_party_and_key_it_names() {
    let (purpose, _, sigmas, _, dealings) = part_a();
    let pi = purpose.digest();
    let ids = &purpose.identities;
    let (i, j, o) = (0, 1, 2);
    let own = |me| Own { me, draw: 0, sigma: &sigmas[me], purpose: &pi, ids };
    let header = &dealings[i].header;
    let for_j = &dealings[i].items[dealings[i].item_for(j).unwrap()];
    let for_o = &dealings[i].items[dealings[i].item_for(o).unwrap()];
    assert!(matches!(seeds::open_deal(j, 0, &sigmas[j], &pi, ids, header, for_j), Opened::Good(_)));
    // The same item shown to another party, or to this party at another draw, opens nothing and draws no complaint.
    assert!(matches!(seeds::open_deal(j, 0, &sigmas[j], &pi, ids, header, for_o), Opened::Ignored));
    assert!(matches!(seeds::open_deal(j, 1, &sigmas[j], &pi, ids, header, for_j), Opened::Ignored));
    let mut renamed = for_o.clone();
    renamed.to = j;
    assert!(matches!(seeds::open_deal(j, 0, &sigmas[j], &pi, ids, header, &renamed), Opened::Ignored));
    let list: Listed = vec![dealings[0].header.clone(), dealings[1].header.clone()];
    assert!(seeds::gather(&own(j), &list, &items_for(&dealings, j), &[], &[]).ready());
    let mut swapped = items_for(&dealings, j);
    swapped[0].1 = for_o.clone();
    assert!(!seeds::gather(&own(j), &list, &swapped, &[], &[]).missing.is_empty());
}

#[test]
fn a_list_needs_f_plus_one_dealers() {
    let (purpose, _, _, _, dealings) = part_a();
    let pi = purpose.digest();
    let two: Listed = vec![dealings[0].header.clone(), dealings[2].header.clone()];
    assert!(seeds::list_valid(&purpose.identities, &pi, &two));
    let one: Listed = vec![dealings[3].header.clone()];
    assert!(!seeds::list_valid(&purpose.identities, &pi, &one));
    let twice: Listed = vec![dealings[3].header.clone(), dealings[3].header.clone()];
    assert!(!seeds::list_valid(&purpose.identities, &pi, &twice));
}

#[test]
fn a_complaint_proves_only_a_lie_of_the_accused() {
    let (purpose, secrets, sigmas, hellos, mut dealings) = part_a();
    let pi = purpose.digest();
    let ids = &purpose.identities;
    let own = Own { me: 2, draw: 0, sigma: &sigmas[2], purpose: &pi, ids };
    let list: Listed = vec![dealings[0].header.clone(), dealings[1].header.clone()];
    // A complaint on a true item proves nothing.
    let true_items = items_for(&dealings, 2);
    let c = Complaint {
        by: 2,
        accused: 0,
        header: Some(true_items[0].0.clone()),
        forward: None,
        item: true_items[0].1.clone(),
        seed: seeds::kem_seed(&sigmas[2], 0, 0),
    };
    assert!(!judge(&pi, ids, &hellos[2], &list, &c));
    // Dealer 0 signs a false item for party 2: party 2 complains, and this proves dealer 0 false.
    let k = dealings[0].item_for(2).unwrap();
    dealings[0].items[k].masked[5] ^= 1;
    dealings[0].resign(&secrets[0], &purpose.identities, &pi).unwrap();
    let list2: Listed = vec![dealings[0].header.clone(), dealings[1].header.clone()];
    assert_eq!(list_digest(&pi, &list), list_digest(&pi, &list2));
    match seeds::gather(&own, &list2, &items_for(&dealings, 2), &[], &[]).complaint {
        Some(c) => {
            assert_eq!((c.by, c.accused), (2, 0));
            assert!(judge(&pi, ids, &hellos[2], &list, &c));
            // The complaint shown with another party's hello, or with another key's seed, proves nothing.
            assert!(!judge(&pi, ids, &hellos[1], &list, &c));
            let mut other = (*c).clone();
            other.seed = seeds::kem_seed(&sigmas[2], 1, 0);
            assert!(!judge(&pi, ids, &hellos[2], &list, &other));
        }
        _ => panic!("a complaint"),
    }
}

#[test]
fn a_false_forward_proves_its_holder_false_beside_a_true_one() {
    let (purpose, secrets, sigmas, hellos, dealings) = part_a();
    let pi = purpose.digest();
    let ids = &purpose.identities;
    let list: Listed = vec![dealings[0].header.clone(), dealings[1].header.clone()];
    let held = |me: usize| -> Bytes {
        let own = Own { me, draw: 0, sigma: &sigmas[me], purpose: &pi, ids };
        let g = seeds::gather(&own, &list, &items_for(&dealings, me), &[], &[]);
        assert!(g.ready(), "party {me} holds its bytes");
        g.held.bytes.clone()
    };
    let holder = held(1);
    let fwd: Forward =
        seeds::make_forward(1, &sigmas[1], &secrets[1], &purpose.identities, &pi, &list, &holder, &hellos[3])
            .unwrap()
            .unwrap();
    assert!(matches!(seeds::open_forward(3, 0, &sigmas[3], &pi, ids, &list, &fwd), Opened::Good(_)));
    let mut false_fwd = fwd.clone();
    false_fwd.item.masked[0] ^= 1;
    false_fwd.resign(&secrets[1], &purpose.identities, &pi).unwrap();
    assert!(matches!(seeds::open_forward(3, 0, &sigmas[3], &pi, ids, &list, &false_fwd), Opened::False));
    let own = Own { me: 3, draw: 0, sigma: &sigmas[3], purpose: &pi, ids };
    // Party 3 lacks dealer 0's items; with the false forward it complains, which proves the holder false on this
    // list and on no other.
    match seeds::gather(&own, &list, &items_for(&dealings[1..], 3), &[false_fwd], &[]).complaint {
        Some(c) => {
            assert!(c.accused == 1 && judge(&pi, ids, &hellos[3], &list, &c));
            let other: Listed = vec![dealings[1].header.clone(), dealings[2].header.clone()];
            assert!(!judge(&pi, ids, &hellos[3], &other, &c));
        }
        None => panic!("a complaint"),
    }
    let g = seeds::gather(&own, &list, &items_for(&dealings[1..], 3), std::slice::from_ref(&fwd), &[]);
    assert!(g.complaint.is_none() && !g.missing.is_empty(), "bytes still missing");
    let fwd2 = seeds::make_forward(
        2,
        &sigmas[2],
        &secrets[2],
        &purpose.identities,
        &pi,
        &list,
        &held(2),
        &hellos[3],
    )
    .unwrap()
    .unwrap();
    assert!(seeds::gather(&own, &list, &items_for(&dealings[1..], 3), &[fwd, fwd2], &[]).ready());
}

#[test]
fn an_item_under_another_table_than_the_listed_one_gives_nothing() {
    // Dealer 0 signs a second dealing under other contributions. Its item to party 2 is true under its own table, and
    // gives party 2 nothing of the list, which names the first table, and no complaint either.
    let (purpose, secrets, sigmas, hellos, dealings) = part_a();
    let pi = purpose.digest();
    let ids = &purpose.identities;
    let other = seeds::purpose_seed(&secrets[0], &pi, 0, &[77; 32]);
    let second = Dealing::make(0, 0, &other, &secrets[0], &purpose.identities, &pi, &hellos).unwrap();
    assert_ne!(second.header.table, dealings[0].header.table);
    let list: Listed = vec![dealings[0].header.clone(), dealings[1].header.clone()];
    let own = Own { me: 2, draw: 0, sigma: &sigmas[2], purpose: &pi, ids };
    let mut shown = items_for(&dealings, 2);
    assert!(seeds::gather(&own, &list, &shown, &[], &[]).ready());
    shown[0] = (second.header.clone(), second.items[second.item_for(2).unwrap()].clone());
    assert!(matches!(
        seeds::open_deal(2, 0, &sigmas[2], &pi, ids, &shown[0].0, &shown[0].1),
        Opened::Good(_)
    ));
    let g = seeds::gather(&own, &list, &shown, &[], &[]);
    assert!(g.complaint.is_none(), "no complaint");
    assert_eq!(g.missing, vec![(0, 1), (0, 3)], "the bytes of dealer 0 missing");
}

#[test]
fn a_party_serves_at_most_d_hellos_of_a_peer() {
    // Party 1 says five valid hellos from five seeds. Party 0 deals to the first four, again to the first, and not
    // to the fifth; a draw number of D is no hello at all.
    let (purpose, secrets, sigmas) = setup();
    let pi = purpose.digest();
    let mut dealer = Party::new(0, &purpose, &secrets[0], &[9; 32]).unwrap();
    for seed in [0, 1, 2, 3, 0, 4] {
        let h = Hello::make(1, 0, &[seed; 64], &secrets[1], &purpose.identities, &pi).unwrap();
        assert!(h.valid(&purpose.identities, &pi));
        let reply = dealer.answer(&Request::Hellos(vec![h]).encode()).unwrap();
        match Reply::decode_named(&reply).unwrap().1 {
            Reply::Deal(d) => assert_eq!(d.items.len(), (seed < seeds::DRAWS) as usize, "seed {seed}"),
            other => panic!("a dealing, not {other:?}"),
        }
    }
    let high = Hello::make(1, seeds::DRAWS, &sigmas[1], &secrets[1], &purpose.identities, &pi).unwrap();
    assert!(!high.valid(&purpose.identities, &pi));
}
