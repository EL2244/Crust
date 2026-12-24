//! The engine with honest parties, and its parts one by one.
mod common;
#[path = "../examples/support/net.rs"]
mod net;
use common::tape;
use gyre::check::{CHECK_VALUES, Check, Claims, FOLD_VALUES, ends_meet};
use gyre::circuit::{Form, KEY_VALUES, Round};
use gyre::deal::{Shape, deal, extract, header_parses, parcel_fits, receive};
use gyre::extension::{Ext, ZERO, constant, plus, read, times};
use gyre::field::{Shares, inverse, inverse_cube_root, inverses, is_non_residue, pow, roots};
use gyre::message::{DEAL, PARTS};
use gyre::poly::{combine, decode, weights};
use gyre::task::{Kind, Share};
use gyre::wire::{equal, packed, packed_len, parties_at, same, unpack};
use harness::seed::Seeds;
use harness::{Meter, Phase, Setting, bench};
use mldsa::ring::{Q, add, mul, sub};
use net::{Cheat, Net};
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;

fn whole(t: usize, n: usize, f: usize, batch: usize, at_once: usize, label: &'static str) -> Meter {
    let (mut meter, mut net) = (Meter::new(n), Net::new(n, Seeds::Fixed(label)));
    let mut group = net.group(&(0..n).collect::<Vec<_>>(), t, f);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    assert!(net.parties.iter().all(|p| p.share.as_ref().unwrap().sharing.name == sharing.name));
    let task = Net::task(&group, Kind::Sign, Some(&sharing), batch, at_once);
    net.sign_many(&mut meter, &mut group, &task, 2).unwrap();
    let mut next = net.group(&(0..n).rev().collect::<Vec<_>>(), t, f);
    let (moved, erase) = net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap();
    assert!(erase && moved.name != sharing.name && moved.key.encoded() == sharing.key.encoded());
    let task = Net::task(&next, Kind::Sign, Some(&moved), batch, at_once);
    net.sign_many(&mut meter, &mut next, &task, 1).unwrap();
    assert_eq!(net.failed, 0);
    assert!(group.book.lied.iter().chain(&group.book.silent).chain(&next.book.lied).all(|&named| !named));
    meter
}

#[test]
fn three_of_four() {
    let meter = whole(3, 4, 1, 6, 1, "three of four");
    // Label, identity keys, link keys, hello, deal, two rounds of products, four folds, the last fold, echo, ends,
    // echo, rho, t and receipts.
    assert_eq!(meter.of(Phase::Keygen).rounds, 18);
    assert_eq!(meter.of(Phase::Reshare).rounds, 9);
}

#[test]
fn three_of_five_gives_the_fifth_party_its_share_by_a_resharing() {
    assert_eq!(whole(3, 5, 1, 6, 2, "three of five").of(Phase::Keygen).rounds, 18 + 9);
}

#[test]
fn seven_of_ten_in_sets_of_four() {
    whole(7, 10, 3, 6, 4, "seven of ten");
}

#[test]
fn batches_of_one_attempt_and_a_threshold_above_two_f_plus_one() {
    whole(4, 5, 1, 1, 1, "four of five");
}

#[test]
fn stored_shares_lie_on_short_vectors_and_survive_their_bytes() {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("shares")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let shares: Vec<_> = net.parties.iter().map(|p| p.share.as_ref().unwrap().s1.copy()).collect();
    let s1 = combine(&weights(&[1, 2], 0), &shares, 1280);
    assert!(s1.0.iter().all(|&x| common::signed(x).abs() <= 4));
    assert_eq!(combine(&weights(&[1, 2], 4), &shares, 1280).0, shares[3].0);
    let bytes = net.parties[1].share.as_ref().unwrap().to_bytes();
    let again = Share::from_bytes(&bytes).unwrap();
    assert!(again.party == 2 && again.s1.0 == shares[1].0 && again.sharing.name == sharing.name);
    assert!(
        Share::from_bytes(&bytes[1..]).is_none() && Share::from_bytes(&[&bytes[..], &[0]].concat()).is_none()
    );
    // The first values of t and of s1, under a digest that fits.
    for at in [226, 226 + packed_len(1536)] {
        for (value, fits) in [(Q - 1, true), (Q, false)] {
            let mut changed = bytes[..bytes.len() - 64].to_vec();
            changed[at..at + 3].copy_from_slice(&packed(&[value]));
            changed.extend(gyre::hash::digest(gyre::message::OF_STORED, &changed));
            assert_eq!(Share::from_bytes(&changed).is_some(), fits);
        }
    }
}

#[test]
fn roots_and_inverses() {
    let root = |g: u32| Some(roots(&[g], 1)[0]).filter(|&r| mul(r, r) == g);
    for &a in tape("field", 0, 2000).iter().chain(&[1, 2, Q - 1]) {
        let s = root(mul(a, a)).unwrap();
        assert!(s <= Q / 2 && (s == a || s == Q - a));
        assert_eq!(root(a).is_none(), is_non_residue(a));
        assert_eq!(mul(a, inverse(a)), 1);
        let r = inverse_cube_root(mul(a, mul(a, a))).unwrap();
        assert_eq!(pow(mul(a, r), 3), 1);
        assert_eq!(inverse_cube_root(a).is_some(), pow(a, (Q - 1) / 3) == 1);
    }
    assert_eq!((root(0), root(10), is_non_residue(0)), (Some(0), None, false));
    let list = tape("field", 1, 50);
    assert_eq!(inverses(&list), list.iter().map(|&a| inverse(a)).collect::<Vec<_>>());
}

/// a^(q^k), by k times the power q.
fn frobenius(a: &Ext, k: usize) -> Ext {
    let power = |a: Ext| {
        (0..23).rev().fold(constant(1), |r, i| {
            let square = times(&r, &r);
            if Q >> i & 1 == 1 { times(&square, &a) } else { square }
        })
    };
    (0..k).fold(*a, |a, _| power(a))
}

#[test]
fn the_extension_is_a_field_of_degree_sixteen() {
    let mut x = ZERO;
    x[1] = 1;
    // Rabin's test: X^(q^16) = X, and X^(q^8) - X = -2X is prime to X^16 - 10.
    assert_eq!(frobenius(&x, 16), x);
    assert_eq!(plus(&frobenius(&x, 8), &x), ZERO);
    let v = tape("extension", 0, 48);
    let (a, b, c) = (read(&v, 0), read(&v, 16), read(&v, 32));
    assert_eq!(times(&a, &plus(&b, &c)), plus(&times(&a, &b), &times(&a, &c)));
    assert_eq!(times(&times(&a, &b), &c), times(&a, &times(&b, &c)));
    let top = [Q - 1; 16];
    assert_eq!(times(&top, &top)[0], 151);
}

/// Runs the check in the clear on n products and five plain values, with an error added at one opened value of the
/// claims, or of the fold with this number.
fn check_passes(n: usize, claim: Option<usize>, fold: Option<usize>) -> bool {
    let (x, y, l) = (tape("x", 0, n), tape("y", 0, n), tape("l", 0, n));
    let round = Round { x: Shares(x), y: Shares(y), l: Shares(l), plain: Shares(tape("plain", 0, 5)) };
    let mut opened = common::open(&round);
    if let Some(i) = claim {
        opened[i] = add(opened[i], 1);
    }
    let mut claims = Claims::with_room(n + 5);
    claims.add(&round, &opened, 0);
    let (fresh, coins) = (tape("fresh", 0, CHECK_VALUES), tape("coins", 0, 16 * 9));
    let mut check = Check::new(claims, &read(&coins, 0));
    let mut folds = 0;
    assert!(!check.is_short());
    let spoil = |mut sums: Shares, number: usize| {
        assert!(sums.0.iter().all(|&v| v < Q));
        if fold == Some(number) {
            sums.0[17] = add(sums.0[17], 1);
        }
        sums
    };
    while folds == 0 || !check.is_short() {
        let sums = spoil(check.ask(&fresh, folds * FOLD_VALUES), folds);
        check.fold(&sums.0, &fresh, folds * FOLD_VALUES, &read(&coins, 16 * (folds + 1)));
        folds += 1;
    }
    let sums = spoil(check.ask_last(&fresh), 9);
    assert!(check.ends(&sums.0, &fresh, &ZERO).is_none());
    ends_meet(&check.ends(&sums.0, &fresh, &read(&coins, 128)).unwrap().0)
}

#[test]
fn the_check_passes_true_claims_and_no_other() {
    for n in [1, 11, 12, 251, 252, 5000] {
        assert!(check_passes(n, None, None), "{n}");
        for place in [0, n / 2, n - 1, n, n + 4] {
            assert!(!check_passes(n, Some(place), None), "{n} {place}");
        }
        assert!(!check_passes(n, None, Some(0)) && !check_passes(n, None, Some(9)));
    }
    assert!(check_passes(200_000, None, None));
    assert!(!check_passes(5000, None, Some(1)) && !check_passes(5000, None, Some(3)));
}

/// Shares of 40 polynomials of degree f at the points 1 to m.
fn codeword(m: u32, f: usize) -> (Vec<u32>, Vec<Shares>) {
    let base: Vec<_> = (0..=f).map(|k| Shares(tape("code", k as u64, 40))).collect();
    let nodes: Vec<u32> = (0..=f as u32).collect();
    ((1..=m).collect(), (1..=m).map(|x| combine(&weights(&nodes, x), &base, 40)).collect())
}

#[test]
fn decoding_drops_exactly_the_false_vectors() {
    for (m, f, bad) in [
        (4, 1, vec![]),
        (4, 1, vec![0]),
        (10, 3, vec![0, 1, 9]),
        (9, 3, vec![2, 3]),
        (25, 8, (0..8).collect()),
    ] {
        let (points, mut vectors) = codeword(m, f);
        for (k, &i) in bad.iter().enumerate() {
            vectors[i].0[(7 * k) % 40] = add(vectors[i].0[(7 * k) % 40], 1 + k as u32);
            vectors[i].0[39] = add(vectors[i].0[39], 5);
        }
        let (good, kept) = decode(points.clone(), vectors, f, 40).unwrap();
        assert_eq!(
            good,
            points.iter().copied().filter(|&x| !bad.contains(&(x as usize - 1))).collect::<Vec<_>>()
        );
        assert_eq!(combine(&weights(&good[..f + 1], 0), &kept, 40).0, tape("code", 0, 40));
    }
    // Each count of errors up to f, at places that move.
    for (count, from) in (1..=8).flat_map(|count| [0, 5, 9, 17].map(|from| (count, from))) {
        let (points, mut vectors) = codeword(25, 8);
        (from..from + count).for_each(|i| vectors[i].0[3] = add(vectors[i].0[3], 1 + i as u32));
        assert_eq!(decode(points, vectors, 8, 40).unwrap().0.len(), 25 - count);
    }
    let (points, mut vectors) = codeword(3, 1);
    assert!(decode(points.clone(), codeword(3, 1).1, 1, 40).is_some());
    vectors[1].0[0] = add(vectors[1].0[0], 1);
    assert!(decode(points.clone(), vectors, 1, 40).is_none());
    assert!(decode(points[..2].to_vec(), codeword(2, 1).1, 1, 40).is_none());
}

#[test]
fn a_dealing_passes_its_test_and_a_moved_point_fails_it() {
    let (listed, spare, objections) = (vec![1, 3, 4, 6, 9], Vec::new(), Vec::new());
    let shape = Shape { session: [7; 64], listed, spare, objections, f: 1, len: 200 + 16 };
    let dealing = deal(&shape, 4, &[1; 32], &[0; 5 * gyre::transport::SEAL_BYTES]);
    assert!(header_parses(&shape, &dealing.header) && !header_parses(&shape, &dealing.header[1..]));
    let (mut at, mut points) = (0, Vec::new());
    for (i, &party) in shape.listed.iter().enumerate() {
        let parcel = &dealing.parcels[at..at + shape.parcel_len(4, party)];
        at += parcel.len();
        if party == 4 {
            points.push(dealing.own.copy());
            continue;
        }
        assert_eq!(shape.seeded(4, party), party == 6 || party == 9);
        assert!(parcel_fits(&shape, 4, party, &dealing.header, parcel));
        let link = dealing.links[i];
        points.push(receive(&shape, 4, party, &dealing.header, parcel, &link).unwrap());
        assert!(receive(&shape, 4, party, &dealing.header, parcel, &[0; 32]).is_none());
        let mut moved = parcel.to_vec();
        *moved.last_mut().unwrap() ^= 1;
        assert!(!parcel_fits(&shape, 4, party, &dealing.header, &moved));
        assert_eq!(
            receive(&shape, 4, party, &dealing.header, &moved, &link).is_some(),
            shape.seeded(4, party)
        );
    }
    assert_eq!(decode(shape.listed.clone(), points, 1, shape.len).unwrap().0, shape.listed);
}

#[test]
fn each_place_of_a_comparison_counts() {
    let (listed, spare, objections) = (vec![1, 3, 4, 6, 9], Vec::new(), Vec::new());
    let shape = Shape { session: [7; 64], listed, spare, objections, f: 1, len: 200 + 16 };
    let dealing = deal(&shape, 4, &[1; 32], &[0; 5 * gyre::transport::SEAL_BYTES]);
    // Party 6 takes its points from a seed, and its sum is the first of the header.
    let sums = unpack(&dealing.header, 64 * 5, 32).unwrap();
    let passes = |places: &[usize]| {
        let mut moved = sums.clone();
        places.iter().for_each(|&i| moved[i] ^= 1);
        let header = [&dealing.header[..64 * 5], &packed(&moved)].concat();
        receive(&shape, 4, 6, &header, &[], &dealing.links[3]).is_some()
    };
    assert!(passes(&[]) && (0..16).all(|i| !passes(&[i]) && !passes(&[i, (i + 1) % 16])));
    for i in 0..64 {
        let (mut one, mut two) = ([5; 64], [5; 64]);
        (one[i], two[i], two[(i + 1) % 64]) = (4, 4, 4);
        assert!(same(&[5; 64], &[5; 64]) && !same(&one, &[5; 64]) && !same(&two, &[5; 64]));
        let (mut one, mut two) = ([5; 32], [5; 32]);
        (one[i / 2], two[i / 2], two[(i / 2 + 1) % 32]) = (4, 4, 4);
        assert!(equal(&[5; 32], &[5; 32]) && !equal(&one, &[5; 32]) && !equal(&two, &[5; 32]));
    }
}

#[test]
fn extraction_is_a_vandermonde_matrix_on_rows() {
    let dealt: Vec<_> = (0..4).map(|k| Shares(tape("dealt", k, 19))).collect();
    let out = extract(&[2, 3, 5, 8], &dealt, 1, 19);
    assert_eq!(out.0.len(), 9);
    let expected = [2, 3, 5, 8].iter().zip(&dealt).fold(0, |sum, (&x, v)| add(sum, mul(x * x, v.0[1])));
    assert_eq!(out.0[3 + 2], expected);
}

#[test]
fn the_wire_refuses_what_it_did_not_write() {
    for n in [0, 1, 7, 8, 9, 100] {
        let v = tape("wire", n as u64, n);
        let bytes = packed(&v);
        assert_eq!((bytes.len(), unpack(&bytes, 0, n)), (packed_len(n), Some(v)));
        assert!(n == 0 || unpack(&bytes, 1, n).is_none());
    }
    assert!(unpack(&packed(&[Q - 1]), 0, 1).is_some() && unpack(&packed(&[Q]), 0, 1).is_none());
    assert!(unpack(&[0, 0, 128], 0, 1).is_none() && unpack(&[], 5, 0).is_none());
    assert_eq!(parties_at(&[9, 2, 1, 4], 1, &[1, 2, 4]), Some(vec![1, 4]));
    for bad in [&[2, 4, 1][..], &[2, 1, 1], &[2, 1, 3], &[2, 1], &[1, 0], &[]] {
        assert!(parties_at(bad, 0, &[1, 2, 4]).is_none(), "{bad:?}");
    }
    assert_eq!(sub(0, 1), Q - 1);
}

#[test]
fn pads_read_the_group_and_tags_read_their_topic() {
    use gyre::links::{Links, Request, Topic};
    let all = [1, 2, 3, 4, 5];
    let links = Links::new(&[0; 64], 1, &all, &[[1; 32]; 5], &[[2; 32]; 5]);
    let parts = |a: u32, b: u32| {
        let mut out = Vec::new();
        links.parts(&mut out, &[0; 40], &Request { active: vec![1, a, b], blocks: vec![1] }, 1, &[0; 64]);
        unpack(&out, 0, 8).unwrap()[0]
    };
    // If pads read the pair alone, both sums would hold the same four pads.
    assert!(parts(2, 3) == parts(2, 3) && add(parts(2, 3), parts(4, 5)) != add(parts(2, 4), parts(3, 5)));
    let peer = Links::new(&[0; 64], 2, &all, &[[2; 32]; 5], &[[1; 32]; 5]);
    let topic = |kind, session, view| Topic { kind, session: [session; 64], view: [view; 64] };
    let mut tags = Vec::new();
    peer.tags(&mut tags, &topic(1, 0, 0).on(&[0; 64]));
    let body = [&[1, 2][..], &tags[..32]].concat();
    let needs = |t| gyre::task::Committee {
        f: 1,
        t,
        label: [0; 32],
        origin: [0; 64],
        parent: [0; 64],
        keys: Vec::new(),
        links: Vec::new(),
    };
    assert!(
        links.quorum(&needs(2), &body, &topic(1, 0, 0)) && !links.quorum(&needs(3), &body, &topic(1, 0, 0))
    );
    for other in [topic(3, 0, 0), topic(1, 1, 0), topic(1, 0, 1)] {
        assert!(!links.quorum(&needs(2), &body, &other));
    }
}

#[test]
fn an_approval_serves_once() {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("once")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let task = Net::task(&group, Kind::Sign, Some(&sharing), 8, 1);
    loop {
        let mut batch = net.prepare(&mut meter, &mut group, &task).unwrap();
        if net.sign(&mut meter, &mut group, &mut batch, b"m").is_some() && batch.attempts_left() > 0 {
            assert!(batch.sign(&gyre::online::request(b"", b"m").unwrap(), &[], &[]));
            assert!(matches!(
                net.drive(&mut meter, &mut group, &mut batch),
                gyre::coordinator::Event::Declined
            ));
            assert!(group.book.lied.iter().chain(&group.book.silent).all(|&named| !named));
            break;
        }
    }
}

#[test]
fn the_meter_times_approvals_and_the_request() {
    let mut net = Net::new(5, Seeds::Fixed("timed"));
    let mut group = net.group(&[0, 1, 2, 3, 4], 3, 1);
    let sharing = net.keygen(&mut Meter::new(5), &mut group).unwrap();
    let task = Net::task(&group, Kind::Sign, Some(&sharing), 1, 1);
    let mut batch = net.prepare(&mut Meter::new(5), &mut group, &task).unwrap();
    net.sign(&mut Meter::new(5), &mut group, &mut batch, b"m");
    // The batch has no attempt left, so no round follows. It lists four of the five, and the fifth does no work.
    // The message is long, so that the clock moves.
    let mut meter = Meter::new(5);
    assert!(net.sign(&mut meter, &mut group, &mut batch, &vec![0; 1 << 20]).is_none());
    let online = meter.of(Phase::Online);
    let worked: Vec<_> = online.cpu.iter().map(|&time| time > 0.0).collect();
    assert_eq!((online.rounds, worked), (0, vec![true, true, true, true, false]));
    assert!(online.coordinator_cpu > 0.0);
}

#[test]
fn the_meter_counts_the_making_of_a_record_and_what_is_stored() {
    for renews in [false, true] {
        let (mut meter, mut net) = (Meter::new(5), Net::new(5, Seeds::Fixed("made")));
        let mut group = net.group(&[0, 1, 2, 3], 3, 1);
        let seen = Rc::new(RefCell::new(Vec::new()));
        let noted = seen.clone();
        meter.tamper(move |hop, message| {
            noted.borrow_mut().push((hop.phase, hop.party, hop.step, message.len()));
            Some(message)
        });
        net.renews = renews;
        let sharing = net.keygen(&mut meter, &mut group).unwrap();
        let mut next = net.group(&[1, 2, 3, 4], 3, 1);
        net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap();
        let first = |phase, party, count| -> Vec<_> {
            let seen = seen.borrow();
            seen.iter().filter(|m| (m.0, m.1) == (phase, party)).map(|m| (m.2, m.3)).take(count).collect()
        };
        // Identity keys and link keys are two steps of local work ahead of the first message. A party of the record
        // sends 32 bytes for the label, its identity key with label and point, and its signed link key.
        let (key, link) = (2592 + 33, 1568 + 4627);
        let made = |from, callers: usize| {
            let sizes = [0, 32, 32 * callers, key, 4 * key, link, 4 * link];
            sizes.into_iter().enumerate().map(|(k, size)| (from + k / 2, size)).collect::<Vec<_>>()
        };
        assert_eq!(first(Phase::Keygen, 1, 7), made(2 * renews as usize, 4));
        assert_eq!(first(Phase::Reshare, 4, 7), made(2, 5));
        // A party that leaves helps to choose the label, learns it ahead of the keys, and gets all the rest.
        assert_eq!(
            first(Phase::Reshare, 0, 5),
            [(2, 0), (2, 32), (3, 5 * 32), (3, 0), (5, 4 * (key + link))]
        );
        let rows = bench::rows("gyre", &Setting::new(3, 4, 1), &[meter]);
        let share = net.parties[1].share.as_ref().unwrap().to_bytes().len();
        // The master seed, the share, its signature and the record.
        let record = 163 + 4 * (2592 + link);
        let stored = rows.iter().find(|row| row.what == "store").unwrap().value;
        assert_eq!(stored, (64 + share + 4627 + record) as f64);
        // Two givers with four digests each, four receipts, and the task.
        assert_eq!(net.proof, 131 + 2 * (4 * 64 + 4627) + 4 * 4627 + 100 + 4416 + 2 * record);
    }
}

#[test]
fn a_label_holds_fresh_bytes_of_each_caller() {
    let (mut meter, mut net) = (Meter::new(5), Net::new(5, Seeds::Fresh));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let seen = Rc::new(RefCell::new(Vec::new()));
    let noted = seen.clone();
    meter.tamper(move |hop, message| {
        if message.len() == 32 {
            noted.borrow_mut().push((hop.phase, message.clone()));
        }
        Some(message)
    });
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let mut next = net.group(&[1, 2, 3, 4], 3, 1);
    net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap();
    // Four callers make the key, and the party that leaves joins the four of the next record.
    let sent = |phase| seen.borrow().iter().filter(|m| m.0 == phase).map(|m| m.1.clone()).collect::<Vec<_>>();
    let (made, moved) = (sent(Phase::Keygen), sent(Phase::Reshare));
    assert_eq!([&made[..], &moved].concat().into_iter().collect::<BTreeSet<_>>().len(), 4 + 5);
    for (record, drawn) in [(&group.committee, made), (&next.committee, moved)] {
        let hash = mldsa::Xof::labelled(b"host/label").with(&drawn.concat()).digest32();
        assert_eq!(record.label[8..], hash[..24]);
    }
}

#[test]
fn a_pool_counts_all_values_of_ready_attempts() {
    let key = common::keygen(tape("key", 0, KEY_VALUES), &mut Vec::new()).unwrap().0;
    for (form, values) in [(Form::Short, common::ATTEMPT_VALUES), (Form::Wide, common::WIDE_VALUES)] {
        let ready = common::prepare(&key, tape("pool", 0, values), &mut Vec::new()).unwrap();
        let parts = [&ready.xi.0, &ready.m.0, &ready.m2.0, &ready.x.0, &ready.e.0, &ready.d];
        assert_eq!(net::pool(form, 3), 3 * parts.map(|part| size_of_val(&part[..])).iter().sum::<usize>());
    }
}

#[test]
fn the_mean_time_leaves_out_unlisted_parties_and_cheaters() {
    let honest: Cheat = |_, _, answer| Some(answer);
    for kind in 0..4 {
        let (mut meter, mut net) = (Meter::new(5), Net::new(5, Seeds::Fixed("mean")));
        let mut group = net.group(&[0, 1, 2, 3, 4], 3, 1);
        let sharing = net.keygen(&mut meter, &mut group).unwrap();
        match kind {
            0 => {}
            1 => net.parties[1].cheat = Some(honest),
            2 => net.parties[1].plot = Some(|_, _| None),
            // It would start at the second batch.
            _ => net.staged = vec![(1, honest), (4, honest)],
        }
        let task = Net::task(&group, Kind::Sign, Some(&sharing), 2, 1);
        let mut batch = net.prepare(&mut meter, &mut group, &task).unwrap();
        net.sign(&mut meter, &mut group, &mut batch, b"m");
        // The fifth party answers hellos and is not listed.
        let idle = |phase| -> Vec<_> { meter.of(phase).busy.iter().map(|&calls| calls == 0).collect() };
        assert_eq!(idle(Phase::Keygen), [false, false, false, false, true]);
        for phase in [Phase::Offline, Phase::Online] {
            assert_eq!(idle(phase), [false, kind > 0, false, false, true]);
        }
    }
}

#[test]
fn the_mean_time_leaves_out_a_party_that_joins_late() {
    let (mut meter, mut net) = (Meter::new(5), Net::new(5, Seeds::Fixed("joins")));
    let mut group = net.group(&[0, 1, 2, 3, 4], 3, 1);
    let sharing = net.keygen(&mut Meter::new(5), &mut group).unwrap();
    net.parties[1].cheat = Some(|_, _, answer| (answer[0] == DEAL).then_some(answer));
    let task = Net::task(&group, Kind::Sign, Some(&sharing), 1, 1);
    net.prepare(&mut meter, &mut group, &task).unwrap();
    let mut batch = net.prepare(&mut meter, &mut group, &task).unwrap();
    net.sign(&mut meter, &mut group, &mut batch, b"m");
    let mut next = net.group(&[0, 1, 2, 3, 4], 3, 1);
    net.reshare(&mut meter, &mut group, &mut next, &sharing).unwrap();
    // The fifth party takes the place of the silent one in the second batch, and gives in the resharing.
    for (phase, late) in [(Phase::Offline, true), (Phase::Online, true), (Phase::Reshare, false)] {
        let idle: Vec<_> = meter.of(phase).busy.iter().map(|&calls| calls == 0).collect();
        assert!(meter.of(phase).sent[4] > 8000);
        assert_eq!(idle, [false, true, false, false, late]);
    }
}

#[test]
fn a_list_that_does_not_form_counts_as_a_fault() {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("unformed")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut Meter::new(4), &mut group).unwrap();
    let task = Net::task(&group, Kind::Sign, Some(&sharing), 1, 1);
    net.prepare(&mut meter, &mut group, &task).unwrap();
    let clean = meter.of(Phase::Offline).rounds;
    group.book.silent[..2].fill(true);
    net.prepare(&mut meter, &mut group, &task).unwrap();
    // One round of hellos leads to no list.
    assert_eq!((net.fault.0.rounds, meter.of(Phase::Offline).rounds), (1, 2 * clean + 1));
}

#[test]
fn batches_beside_a_cheater_are_counted_apart() {
    let false_part: Cheat = |_, _, mut answer| {
        answer[1] ^= (answer[0] == PARTS && answer.len() > 50_000) as u8;
        Some(answer)
    };
    let silent: Cheat = |_, _, answer| (answer[0] == DEAL).then_some(answer);
    for (cheat, failed) in [(None, 0), (Some(false_part), 1), (Some(silent), 0)] {
        let mut net = Net::new(4, Seeds::Fixed("apart"));
        let mut group = net.group(&[0, 1, 2, 3], 3, 1);
        let sharing = net.keygen(&mut Meter::new(4), &mut group).unwrap();
        let task = Net::task(&group, Kind::Sign, Some(&sharing), 2, 1);
        let (mut first, mut second) = (Meter::new(4), Meter::new(4));
        net.prepare(&mut first, &mut group, &task).unwrap();
        let ahead = first.of(Phase::Offline).clone();
        net.parties[3].cheat = cheat;
        let locked = net.prepare(&mut first, &mut group, &task).unwrap().attempts_left() as u64;
        net.prepare(&mut second, &mut group, &task).unwrap();
        let (first, second, fault) = (first.of(Phase::Offline), second.of(Phase::Offline), &net.fault.0);
        assert_eq!(net.failed, failed);
        // What is left after the costs of faults are whole batches like the second.
        let clean = if cheat.is_none() || failed == 1 { 1 } else { 0 };
        assert_eq!(net.fault.1, if clean == 1 { 0 } else { locked });
        assert_eq!(first.rounds - ahead.rounds - fault.rounds, clean * second.rounds);
        assert_eq!(fault.begun, (cheat.is_some() && failed == 0) as u64);
        for i in 0..3 {
            assert_eq!(first.sent[i] - ahead.sent[i] - fault.sent[i], clean * second.sent[i]);
            assert_eq!(fault.cpu[i] > 0.0, cheat.is_some());
            assert_eq!(fault.cpu[i] == first.cpu[i] - ahead.cpu[i], clean == 0);
        }
        assert_eq!(fault.coordinator_cpu > 0.0, cheat.is_some());
        assert_eq!(fault.coordinator_cpu == first.coordinator_cpu - ahead.coordinator_cpu, clean == 0);
    }
}

#[test]
fn a_resharing_gives_fresh_shares_of_full_degree() {
    let (mut meter, mut net) = (Meter::new(7), Net::new(7, Seeds::Fixed("degree")));
    let (mut old, mut new) = (net.group(&[0, 1, 2, 3], 3, 1), net.group(&[0, 1, 2, 3, 4, 5, 6], 5, 2));
    let sharing = net.keygen(&mut meter, &mut old).unwrap();
    let shares = |net: &Net, n| {
        net.parties[..n].iter().map(|p| p.share.as_ref().unwrap().s1.copy()).collect::<Vec<_>>()
    };
    let before = shares(&net, 4);
    let s1 = combine(&weights(&[1, 2], 0), &before, 1280);
    net.reshare(&mut meter, &mut old, &mut new, &sharing).unwrap();
    let after = shares(&net, 7);
    let equal = |a: &Shares, b: &Shares| a.0.iter().zip(&b.0).filter(|(x, y)| x == y).count();
    // Three shares give s1, and two give neither s1 nor a third share, in any coefficient.
    assert_eq!(combine(&weights(&[1, 2, 3], 0), &after, 1280).0, s1.0);
    assert_eq!(combine(&weights(&[1, 2, 3], 7), &after, 1280).0, after[6].0);
    assert!(equal(&combine(&weights(&[1, 2], 0), &after, 1280), &s1) < 2);
    assert!(equal(&combine(&weights(&[1, 2], 3), &after, 1280), &after[2]) < 2);
    assert!(equal(&before[0], &after[0]) < 2 && equal(&after[0], &s1) < 2);
}

#[test]
fn a_signature_under_a_context() {
    let (mut meter, mut net) = (Meter::new(4), Net::new(4, Seeds::Fixed("context")));
    let mut group = net.group(&[0, 1, 2, 3], 3, 1);
    let sharing = net.keygen(&mut meter, &mut group).unwrap();
    let task = Net::task(&group, Kind::Sign, Some(&sharing), 8, 8);
    loop {
        let mut batch = net.prepare(&mut meter, &mut group, &task).unwrap();
        for party in &mut net.parties {
            let _ = party.member.as_mut().unwrap().approve(&group.committee.name(), b"context", b"m");
        }
        assert!(batch.sign(&gyre::online::request(b"context", b"m").unwrap(), &[], &[]));
        if let gyre::coordinator::Event::Signature(sig, _) = net.drive(&mut meter, &mut group, &mut batch) {
            harness::stock::assert_verifies(sharing.key.encoded(), b"context", b"m", &sig);
            harness::stock::assert_refused(sharing.key.encoded(), b"", b"m", &sig);
            harness::stock::assert_refused(sharing.key.encoded(), b"", b"contextm", &sig);
            break;
        }
    }
}

#[test]
fn long_sums_are_reduced() {
    let mut vectors: Vec<_> = (0..128).map(|_| Shares(vec![Q - 1; 2000])).collect();
    vectors[0] = Shares((0..2000).map(|c| Q - 1 - c).collect());
    assert_eq!(combine(&[Q - 1; 128], &vectors, 2000).0, (128..2128).collect::<Vec<_>>());
}
