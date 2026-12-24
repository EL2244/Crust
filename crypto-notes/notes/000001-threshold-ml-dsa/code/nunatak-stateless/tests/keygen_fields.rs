//! Each test of a single field in part A, in the key circuit and in the readers of messages, beside a twin that passes.
mod by_hand;
mod common;

use by_hand::*;
use nunatak_stateless::bytes::Reader;
use nunatak_stateless::keygen::ending;
use nunatak_stateless::keygen::key::Opening;
use nunatak_stateless::keygen::seeds::{Complaint, Opened};
use nunatak_stateless::keygen::wire::stamped;
use nunatak_stateless::params::Q;

/// Dealer i's dealing after a change, signed anew.
fn changed(s: &Setup, i: usize, change: impl FnOnce(&mut Dealing)) -> Dealing {
    let mut d = s.dealings[i].clone();
    change(&mut d);
    d.resign(&s.secrets[i], &s.purpose.identities, &s.purpose.digest()).unwrap();
    d
}

/// What party j finds in an item under a header: 0 if it ignores it, 1 if it takes it, 2 if it complains.
fn verdict(found: Opened) -> u8 {
    match found {
        Opened::Ignored => 0,
        Opened::Good(_) => 1,
        Opened::False => 2,
    }
}

/// An item to party j under its own key for its own place, which no hello shows.
fn to_itself(s: &Setup, j: usize) -> (Item, [u8; 64]) {
    let seed = seeds::kem_seed(&s.sigmas[j], j, 0);
    let mut item = s.dealings[j].items[0].clone();
    (item.to, item.key_hash) = (j, seeds::key_hash(&ext::kem_public(&seed)));
    (item, seed)
}

/// The dealing of party 0 when party 3 has put the key of party j for party 0 into its own hello.
fn to_a_copied_key(s: &Setup, j: usize) -> Dealing {
    let mut hellos = s.hellos.clone();
    hellos[3].keys[0] = s.hellos[j].keys[0].clone();
    Dealing::make(0, 0, &s.sigmas[0], &s.secrets[0], &s.purpose.identities, &s.purpose.digest(), &hellos)
        .unwrap()
}

/// All contributions of all parties.
fn all_bytes(s: &Setup) -> seeds::Bytes {
    let mut bytes = seeds::Bytes::default();
    for i in 0..4 {
        for l in 0..4 {
            bytes.put(i, l, &seeds::contribution(&s.sigmas[i], l));
        }
    }
    bytes
}

/// Party 0's forward on a list to a hello.
fn forward(s: &Setup, list: &Listed, hello: &Hello) -> Forward {
    let pi = s.purpose.digest();
    seeds::make_forward(
        0,
        &s.sigmas[0],
        &s.secrets[0],
        &s.purpose.identities,
        &pi,
        list,
        &all_bytes(s),
        hello,
    )
    .unwrap()
    .unwrap()
}

#[test]
fn a_task_has_at_most_4096_bytes_and_a_signer_is_one_of_four() {
    let s = Setup::new();
    let mut p = s.purpose.clone();
    p.task = vec![1; 4096];
    assert!(p.well_formed());
    p.task.push(1);
    assert!(!p.well_formed());
    let (pi, ids) = (s.purpose.digest(), &s.purpose.identities);
    assert_ne!(Purpose { rules: RULES + 1, ..s.purpose.clone() }.digest(), pi);
    let sign = |secret: usize, signer| seeds::sign(&s.secrets[secret], ids, &pi, signer, b"accept", b"x");
    assert_eq!(sign(3, 4), Err(Abort::Key));
    assert_eq!(sign(2, 3), Err(Abort::Key), "another party's secret");
    let sig = sign(3, 3).unwrap();
    assert!(seeds::signed(ids, &pi, 3, b"accept", b"x", &sig));
    assert!(!seeds::signed(ids, &pi, 4, b"accept", b"x", &sig));
}

#[test]
fn a_purpose_with_a_blank_identity_key_is_refused() {
    let s = Setup::new();
    for (place, fill) in [(0, 0), (1, 255), (2, 0), (3, 255)] {
        let mut p = s.purpose.clone();
        p.identities[place][32..].fill(fill);
        assert!(!p.well_formed());
        assert!(Party::new((place + 1) % 4, &p, &s.secrets[(place + 1) % 4], &[1; 32]).is_err());
    }
}

#[test]
fn a_header_names_a_party_an_empty_own_place_and_three_items_at_most() {
    let s = Setup::new();
    let (pi, ids) = (s.purpose.digest(), &s.purpose.identities);
    let good = s.dealings[1].header.clone();
    assert!(good.valid(ids, &pi));
    assert!(!Header { from: 4, ..good.clone() }.valid(ids, &pi));
    let mut own = good.clone();
    own.table[1][0] = 1;
    assert!(!own.valid(ids, &pi));
    let four = changed(&s, 1, |d| d.items.push(d.items[0].clone()));
    assert!(!four.header.valid(ids, &pi));
    assert!(changed(&s, 1, |d| d.items[1] = d.items[0].clone()).header.valid(ids, &pi));
    // The readers refuse four hashes and four items.
    let read = |h: &Header, items: &[Item]| {
        let mut bytes = Vec::new();
        Dealing { header: h.clone(), items: items.to_vec() }.put(&mut bytes);
        Dealing::read(&mut Reader::new(&bytes)).is_ok()
    };
    assert!(read(&good, &s.dealings[1].items));
    assert!(!read(&four.header, &s.dealings[1].items));
    assert!(!read(&good, &four.items));
}

#[test]
fn a_dealing_holds_one_item_for_each_peer() {
    let s = Setup::new();
    let pi = s.purpose.digest();
    assert_eq!(s.dealings[0].items.len(), 3);
    let twice = [s.hellos[2].clone(), s.hellos[2].clone()];
    assert_eq!(
        Dealing::make(0, 0, &s.sigmas[0], &s.secrets[0], &s.purpose.identities, &pi, &twice)
            .unwrap()
            .items
            .len(),
        1
    );
    let mut own = s.hellos[0].clone();
    own.keys[0] = own.keys[1].clone();
    assert!(
        Dealing::make(0, 0, &s.sigmas[0], &s.secrets[0], &s.purpose.identities, &pi, &[own])
            .unwrap()
            .items
            .is_empty()
    );
}

#[test]
fn a_list_takes_its_dealers_in_increasing_order() {
    let s = Setup::new();
    let (pi, ids) = (s.purpose.digest(), &s.purpose.identities);
    assert!(seeds::list_valid(ids, &pi, &s.list(0, 2)));
    assert!(!seeds::list_valid(ids, &pi, &s.list(2, 0)));
    for (n, read) in [(4, true), (5, false)] {
        let mut bytes = Vec::new();
        seeds::put_list(&vec![s.dealings[0].header.clone(); n], &mut bytes);
        assert_eq!(seeds::read_list(&mut Reader::new(&bytes)).is_ok(), read);
    }
}

#[test]
fn a_dealt_item_counts_only_from_a_peer_and_at_its_length() {
    let s = Setup::new();
    let (pi, ids) = (s.purpose.digest(), &s.purpose.identities);
    let open =
        |d: &Dealing, k| verdict(seeds::open_deal(1, 0, &s.sigmas[1], &pi, ids, &d.header, &d.items[k]));
    assert_eq!(open(&s.dealings[0], 0), 1);
    let mut unnamed = s.dealings[0].clone();
    unnamed.items[0].masked[0] ^= 1;
    assert_eq!(open(&unnamed, 0), 0);
    let mut unsigned = changed(&s, 0, |d| d.items[0].masked[0] ^= 1);
    assert_eq!(open(&unsigned, 0), 2);
    unsigned.header.sig[5] ^= 1;
    assert_eq!(open(&unsigned, 0), 0);
    assert_eq!(open(&to_a_copied_key(&s, 1), 2), 0);
    let long = changed(&s, 0, |d| d.items[0].masked.push(0));
    assert_eq!(open(&long, 0), 2);
    assert_eq!(open(&changed(&s, 1, |d| d.items[0] = to_itself(&s, 1).0), 0), 0);
    // Under a table that the list does not name, a longer body gives no part.
    let own = seeds::Own { me: 1, draw: 0, sigma: &s.sigmas[1], purpose: &pi, ids };
    for (d, part) in [(&s.dealings[0], true), (&long, false)] {
        let found = seeds::gather(&own, &s.list(2, 3), &[(d.header.clone(), d.items[0].clone())], &[], &[]);
        assert_eq!((found.held.parts[0].is_some(), found.complaint.is_some()), (part, false));
    }
}

#[test]
fn a_forward_counts_only_as_signed_for_this_list_receiver_and_key() {
    let s = Setup::new();
    let (pi, ids, list) = (s.purpose.digest(), &s.purpose.identities, s.list(0, 1));
    let open = |j: usize, draw, f: &Forward| {
        let sigma = if draw == 0 { s.sigmas[j] } else { s.drawn(j, draw) };
        verdict(seeds::open_forward(j, draw, &sigma, &pi, ids, &list, f))
    };
    let good = forward(&s, &list, &s.hellos[2]);
    assert_eq!(open(2, 0, &good), 1);
    // Each of these would draw a complaint, which shows the seed of a key that masks honest bytes.
    assert_eq!(open(2, 0, &forward(&s, &s.list(0, 3), &s.hellos[2])), 0);
    assert_eq!(open(2, 1, &good), 0);
    let mut unsigned = good.clone();
    unsigned.item.masked[0] ^= 1;
    assert_eq!(open(2, 0, &unsigned), 0);
    let mut copied = s.hellos[3].clone();
    copied.keys[0] = s.hellos[2].keys[0].clone();
    assert_eq!(open(2, 0, &forward(&s, &list, &copied)), 0);
    let mut own = Forward { from: 2, item: to_itself(&s, 2).0, ..good.clone() };
    own.resign(&s.secrets[2], &s.purpose.identities, &pi).unwrap();
    assert_eq!(open(2, 0, &own), 0);
    // A signed forward that is changed or longer is false.
    for long in [false, true] {
        let mut f = good.clone();
        if long {
            f.item.masked.push(0);
        } else {
            f.item.masked[0] ^= 1;
        }
        f.resign(&s.secrets[0], &s.purpose.identities, &pi).unwrap();
        assert_eq!(open(2, 0, &f), 2);
    }
    // The complaint on a false forward stands beside a later true one, and beside all bytes.
    let own = seeds::Own { me: 2, draw: 0, sigma: &s.sigmas[2], purpose: &pi, ids };
    let mut lie = good.clone();
    lie.item.masked[0] ^= 1;
    lie.resign(&s.secrets[0], &s.purpose.identities, &pi).unwrap();
    assert!(seeds::gather(&own, &list, &s.items(2), &[good.clone(), good.clone()], &[]).ready());
    let found = seeds::gather(&own, &list, &s.items(2), &[lie, good.clone()], &[]);
    assert!(found.complaint.is_some() && found.missing.is_empty() && !found.ready());
    // A holder that lacks a byte makes no forward.
    let mut lacking = all_bytes(&s);
    lacking.held[1][3] = false;
    let none = seeds::make_forward(
        0,
        &s.sigmas[0],
        &s.secrets[0],
        &s.purpose.identities,
        &pi,
        &list,
        &lacking,
        &s.hellos[2],
    );
    assert_eq!(none, Ok(None));
}

#[test]
fn a_complaint_proves_only_the_signer_of_a_false_item_false() {
    let s = Setup::new();
    let (pi, ids, list) = (s.purpose.digest(), &s.purpose.identities, s.list(0, 1));
    let complaint = |accused: usize, d: &Dealing, seed| Complaint {
        by: 2,
        accused,
        header: Some(d.header.clone()),
        forward: None,
        item: d.items[1].clone(),
        seed,
    };
    let seed = |i| seeds::kem_seed(&s.sigmas[2], i, 0);
    let judge = |hello: &Hello, c: &Complaint| seeds::judge(&pi, ids, hello, &list, c);
    let lie = changed(&s, 0, |d| d.items[1].masked[0] ^= 1);
    assert!(judge(&s.hellos[2], &complaint(0, &lie, seed(0))));
    assert!(!judge(&s.hellos[2], &complaint(4, &lie, seed(0))));
    // The hello, or the header, bears no true signature, or the header does not name the item.
    let mut hello = s.hellos[2].clone();
    hello.sig[5] ^= 1;
    assert!(!judge(&hello, &complaint(0, &lie, seed(0))));
    let mut unsigned = lie.clone();
    unsigned.header.sig[5] ^= 1;
    assert!(!judge(&s.hellos[2], &complaint(0, &unsigned, seed(0))));
    let unnamed = Dealing { header: s.dealings[0].header.clone(), items: lie.items.clone() };
    assert!(!judge(&s.hellos[2], &complaint(0, &unnamed, seed(0))));
    // A true item under the key of an earlier hello, beside the hello and seed of a new draw.
    let sigma = s.drawn(2, 1);
    let newer = Hello::make(2, 1, &sigma, &s.secrets[2], &s.purpose.identities, &pi).unwrap();
    assert!(!judge(&newer, &complaint(0, &s.dealings[0], seeds::kem_seed(&sigma, 0, 1))));
    // A true item for party 3, which copied the key of party 2.
    let mut copied = to_a_copied_key(&s, 2);
    copied.items.swap(1, 2);
    assert!(!judge(&s.hellos[2], &complaint(0, &copied, seed(0))));
    // A false item for party 2 under the key of party 3, beside the hello of party 3.
    let mut hellos = s.hellos.clone();
    hellos[2].keys[0] = s.hellos[3].keys[0].clone();
    let mut other =
        Dealing::make(0, 0, &s.sigmas[0], &s.secrets[0], &s.purpose.identities, &pi, &hellos).unwrap();
    other.items[1].masked[0] ^= 1;
    other.resign(&s.secrets[0], &s.purpose.identities, &pi).unwrap();
    assert!(!judge(&s.hellos[3], &complaint(0, &other, seeds::kem_seed(&s.sigmas[3], 0, 0))));
    // Dealer 0 signs the true item of dealer 1, who is accused on it.
    let borrowed = changed(&s, 0, |d| d.items[1] = s.dealings[1].items[1].clone());
    assert!(!judge(&s.hellos[2], &complaint(1, &borrowed, seed(1))));
    // A party accuses itself, under a key at its own place of the hello, which no signature covers.
    let (item, own) = to_itself(&s, 2);
    let itself = changed(&s, 2, |d| d.items[1] = item);
    let mut hello = s.hellos[2].clone();
    hello.keys[2] = ext::kem_public(&own);
    assert!(!seeds::judge(&pi, ids, &hello, &s.list(0, 2), &complaint(2, &itself, own)));
}

#[test]
fn the_factors_skip_zero_cubes_and_refuse_a_fourth_or_a_value_that_is_no_cube() {
    let with = |changes: &[(usize, u32)]| {
        let mut cubes = vec![1; VALUES];
        for &(at, x) in changes {
            cubes[at] = x;
        }
        key::factors(&cubes).map(|f| f.places)
    };
    let places = with(&[(0, 0), (2, 0), (5, 0)]).unwrap();
    assert_eq!((places[..4].to_vec(), places[key::TRITS - 1]), (vec![1, 3, 4, 6], VALUES - 1));
    assert_eq!(with(&[(0, 0), (2, 0), (5, 0), (9, 0)]).err(), Some(Abort::Claim));
    // 10 generates the group of units mod q, so it is no cube.
    assert!(with(&[(7, 1000)]).is_ok());
    assert_eq!(with(&[(7, 10)]).err(), Some(Abort::Claim));
    assert_eq!(key::factors(&vec![1; VALUES + 1]).err(), Some(Abort::Malformed));
}

#[test]
fn an_opening_takes_a_vector_of_another_party_and_of_the_same_length() {
    let pair = [None, Some([1; 32]), Some([2; 32]), Some([3; 32])];
    let o = Opening { me: 0, pair: &pair, kd0: &[4; 64], step: 3, view: &[5; 64] };
    // A constant line, with the MACs of parties 1 and 2.
    let own = vec![7u32; 4];
    let mut tags = [[0; 32]; 4];
    for i in [1, 2] {
        tags[i] = key::open_tag(&pair[i].unwrap(), o.kd0, 3, o.view, i, 0, &own);
    }
    assert_eq!(key::accept_opening(&o, &own, &(1, own.clone()), &tags), Ok(own.clone()));
    for other in [(0, own.clone()), (4, own.clone()), (1, vec![7; 5])] {
        assert_eq!(key::accept_opening(&o, &own, &other, &tags), Err(Abort::Malformed), "{other:?}");
    }
}

#[test]
fn given_tags_name_three_distinct_parties_and_have_their_length() {
    let (pair, kd, tags) = ([1; 32], [2; 64], vec![[3; 9]; 2816]);
    let opens = |x: &Given| key::open_given(&pair, &kd, 0, x).is_some();
    let give = |g, w| key::give_one(&pair, &kd, g, 0, w, false, &tags);
    assert!(opens(&give(1, 2)));
    assert!(!opens(&Given { to: 3, ..give(1, 2) }));
    for (g, w) in [(0, 2), (1, 0), (1, 1)] {
        assert!(!opens(&give(g, w)), "{g} {w}");
    }
    for length in [63, 95, 97] {
        let mut x = give(1, 2);
        x.body.resize(length, 0);
        assert!(!opens(&x), "{length}");
    }
}

#[test]
fn an_ending_takes_four_replies_of_their_lengths() {
    let lengths = [VALUES, VALUES, VALUES + 20, 1536];
    let ends = |n: &[usize]| {
        let replies: Vec<Vec<u32>> = n.iter().map(|&x| vec![1; x]).collect();
        ending(&[1; 64], &[2; 64], &replies).is_some()
    };
    assert!(ends(&lengths));
    assert!(!ends(&lengths[..3]));
    assert!(!ends(&[VALUES, VALUES, VALUES + 20, 1536, 1]));
    for k in 0..4 {
        let mut n = lengths;
        n[k] += 1;
        assert!(!ends(&n), "reply {k}");
    }
}

#[test]
fn a_window_names_parties_below_four_and_a_check_has_four_provers_at_most() {
    for e in 0..3 {
        let mut w = Window { segment: 0, lo: 0, hi: 5, parties: [0, 1, 2] };
        w.parties[e] = 3;
        assert!(engine::covers(&[w], &[5]));
        w.parties[e] = 4;
        assert!(!engine::covers(&[w], &[5]));
    }
    let zeros = |n: usize| [Some(vec![0; 48 * n]), Some(vec![0; 48 * n]), Some(vec![0; 48 * n]), None];
    assert_eq!(engine::failed(&[0, 1, 2, 3], &zeros(4)), Some(vec![]));
    assert_eq!(engine::failed(&[0, 1, 2, 3, 0], &zeros(5)), None);
    // A longer vector lies on no line with the others.
    let vectors = |n| [Some(vec![0; 3]), Some(vec![0; n]), Some(vec![0; 3]), Some(vec![0; 3])];
    assert_eq!(engine::fit(&vectors(3)), Some(([0, 1], [true; 4])));
    assert_eq!(engine::fit(&vectors(4)), Some(([0, 2], [true, false, true, true])));
}

#[test]
fn requests_keep_their_counts_ranges_and_flags() {
    let s = Setup::new();
    let list = s.list(0, 1);
    let reads = |r: Request| Request::decode(&r.encode()).is_ok();
    let prove = |x| Request::Prove { opened: vec![0, x], windows: vec![] };
    assert!(reads(prove(Q - 1)) && !reads(prove(Q)) && !reads(prove(Q + 1)));
    assert!(!reads(Request::Prove { opened: vec![Q, 0], windows: vec![] }));
    let long = |n| Request::Prove { opened: vec![0; n], windows: vec![] };
    assert!(reads(long(1 << 14)) && !reads(long((1 << 14) + 1)));
    assert!(Request::decode(&[11, 3, 0]).is_ok() && Request::decode(&[11, 4, 0]).is_err());
    let item = |n| {
        let (header, item) = s.items(0).remove(0);
        pairing((header, Item { masked: vec![0; n], ..item }))
    };
    assert!(reads(item(256)) && !reads(item(257)));
    assert!(Request::decode(&[14]).is_ok() && Request::decode(&[17]).is_err());
    // One stamp of 32 bytes may lead a request, and none stands inside it.
    let led = |kind: u8, n: usize, rest: &[u8]| Request::decode(&[&[kind][..], &vec![7; n], rest].concat());
    assert!(led(17, 32, &[14]) == Ok(Request::Marks) && led(18, 32, &[14]).is_err());
    assert!(led(17, 31, &[14]).is_err() && led(17, 33, &[14]).is_err() && led(17, 32, &[]).is_err());
    let inner = stamped(&[7; 32], &[14]);
    assert!(led(17, 32, &inner).is_err() && led(15, 64, &inner).is_err() && led(15, 64, &[14]).is_ok());
    let hellos = |n| Request::Hellos(vec![s.hellos[0].clone(); n]);
    assert!(reads(hellos(4)) && !reads(hellos(5)));
    let signed = |n| Request::Cubes { commits: vec![(0, s.hellos[0].sig.clone()); n], ends: vec![] };
    assert!(reads(signed(4)) && !reads(signed(5)));
    // The flags of a certificate and of a signature on a proof.
    let commit = |flag| Request::decode(&[4, flag, 0, 0, 0, 0, 0, 0, 0, 0]).is_ok();
    assert!(commit(0) && !commit(2));
    let shown = |flag| Request::decode(&[&[6, 1][..], &[0; 1 + 48 + 1 + 32], &[flag]].concat()).is_ok();
    assert!(shown(0) && !shown(2));
    let f = forward(&s, &list, &s.hellos[2]);
    let listed = |n| Request::List {
        list: list.clone(),
        deals: vec![],
        forwards: vec![f.clone(); n],
        windows: vec![],
    };
    assert!(reads(listed(4)) && !reads(listed(5)));
    let proof = Proof { nu: Fq16::ZERO, rounds: vec![] };
    let ends = |n| Request::Ends { proofs: vec![(0, proof.clone(), [0; 32], None); n] };
    assert!(reads(ends(4)) && !reads(ends(5)));
    let cubes = |n| Request::Cubes { commits: vec![], ends: vec![(0, vec![], [0; 32]); n] };
    assert!(reads(cubes(4)) && !reads(cubes(5)));
    let repair = |n| Request::Repair {
        list: list.clone(),
        deals: vec![],
        forwards: vec![],
        replies: vec![vec![]; n],
        finals: vec![],
        commits: vec![],
    };
    assert!(reads(repair(4)) && !reads(repair(3)) && !reads(repair(5)));
    // The fields of a list with or without a window, then the rest of a repair.
    for windows in [vec![], vec![window(0, [0, 1, 2])]] {
        let none = windows.is_empty();
        let mut bytes =
            Request::List { list: list.clone(), deals: vec![], forwards: vec![], windows }.encode();
        bytes[0] = 12;
        bytes.push(4);
        bytes.extend([0; 18]);
        assert_eq!(Request::decode(&bytes).is_ok(), none);
    }
}

#[test]
fn replies_and_deliveries_keep_their_counts_and_flags() {
    let s = Setup::new();
    let reads = |r: Reply| Reply::decode(&r.encode()).is_ok();
    assert!(reads(Reply::Missing(vec![(0, 1); 12])) && !reads(Reply::Missing(vec![(0, 1); 13])));
    let points = |n| Reply::Commit { sig: None, points: vec![vec![]; n] };
    assert!(reads(points(64)) && !reads(points(65)));
    assert!(reads(Reply::Complain(vec![0; 4])) && !reads(Reply::Complain(vec![0; 5])));
    let last =
        |n| Reply::Marks { mark: None, commits: None, last: Some((s.list(0, 1), vec![vec![]; n], vec![])) };
    assert!(reads(last(4)) && !reads(last(3)) && !reads(last(5)));
    assert!(Reply::decode(&[14, 0, 0, 0]).is_ok() && Reply::decode(&[15]).is_err());
    assert!(Reply::decode(&[6, 0, 0]).is_ok() && Reply::decode(&[6, 2, 0]).is_err());
    for bytes in [[14, 2, 0, 0], [14, 0, 2, 0], [14, 0, 0, 2]] {
        assert!(Reply::decode(&bytes).is_err(), "{bytes:?}");
    }
    let given = Given { from: 0, to: 1, about: 2, full: true, body: vec![] };
    let delivery = |n| Delivery { finals: vec![], given: vec![given.clone(); n], last: true }.encode();
    assert!(Delivery::decode(&delivery(12)).is_ok() && Delivery::decode(&delivery(13)).is_err());
    let once = stamped(&[7; 32], &delivery(1));
    assert!(Delivery::decode(&once) == Delivery::decode(&delivery(1)));
    assert!(Delivery::decode(&stamped(&[7; 32], &once)).is_err());
    let long = |n| Reply::Given(Given { body: vec![0; n], ..given.clone() });
    assert!(reads(long(1 << 17)) && !reads(long((1 << 17) + 1)));
    // The kind of the given set, then the last flag.
    for at in [5, 10] {
        let mut bytes = delivery(1);
        assert_eq!(bytes[at], 1);
        bytes[at] = 0;
        assert!(Delivery::decode(&bytes).is_ok());
        bytes[at] = 2;
        assert!(Delivery::decode(&bytes).is_err());
    }
}

#[test]
fn a_complaint_with_both_or_neither_of_header_and_forward_proves_nothing() {
    let s = Setup::new();
    let (pi, ids, list) = (s.purpose.digest(), &s.purpose.identities, s.list(0, 1));
    let lie = changed(&s, 0, |d| d.items[1].masked[0] ^= 1);
    let mut c = Complaint {
        by: 2,
        accused: 0,
        header: Some(lie.header.clone()),
        forward: None,
        item: lie.items[1].clone(),
        seed: seeds::kem_seed(&s.sigmas[2], 0, 0),
    };
    assert!(seeds::judge(&pi, ids, &s.hellos[2], &list, &c));
    c.forward = Some(lie.header.sig.clone());
    assert!(!seeds::judge(&pi, ids, &s.hellos[2], &list, &c), "both");
    (c.header, c.forward) = (None, None);
    assert!(!seeds::judge(&pi, ids, &s.hellos[2], &list, &c), "neither");
}

#[test]
fn the_count_of_replies_is_read_apart_from_the_length() {
    let s = Setup::new();
    let list = s.list(0, 1);
    let mut wrong = Vec::new();
    for count in [4u8, 3, 5, 0, 255] {
        let mut repair = Request::Repair {
            list: list.clone(),
            deals: vec![],
            forwards: vec![],
            replies: vec![vec![]; 4],
            finals: vec![],
            commits: vec![],
        }
        .encode();
        let at = repair.len() - 19;
        assert_eq!(repair[at], 4);
        repair[at] = count;
        let last = Some((list.clone(), vec![vec![]; 4], vec![]));
        let mut marks = Reply::Marks { mark: None, commits: None, last }.encode();
        let at = marks.len() - 18;
        assert_eq!(marks[at], 4);
        marks[at] = count;
        if Request::decode(&repair).is_ok() != (count == 4) {
            wrong.push(("repair", count));
        }
        if Reply::decode(&marks).is_ok() != (count == 4) {
            wrong.push(("marks", count));
        }
    }
    assert!(wrong.is_empty(), "{wrong:?}");
}
