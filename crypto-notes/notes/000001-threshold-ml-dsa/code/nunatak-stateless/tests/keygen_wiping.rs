//! Secrets of key generation do not stay in freed memory (tests/freed). A run, a restart, forwards, a repair, a
//! pairing, false items, a false set of key tags and the end of the parties free no block that holds a purpose seed,
//! contribution, part, pad, seed, pair key, stream, share, mask, piece or key tag, and a refused identity signature,
//! a coordinator's secrets and the disks, keys and identity secrets that calls hand out are wiped. The folded factors
//! of a proof bear no mark, and the stack is not searched here.
mod by_hand;
mod common;
mod freed;

use by_hand::*;
use common::Ends;
use freed::Marks;
use nunatak_stateless::keygen::coordinator::Coordinator;
use nunatak_stateless::keygen::seeds::Part;
use std::hint::black_box;
use zeroize::Zeroize;

const WHO: [usize; 3] = [0, 1, 2];

/// x XOR y on the first 32 bytes.
fn xor(x: &[u8], y: &[u8]) -> Vec<u8> {
    (0..32).map(|i| x[i] ^ y[i]).collect()
}

/// The seeds and pair keys of key generation at party j, on a list.
fn keys_at(s: &Setup, list: &Listed, j: usize) -> (View, [Key; 4], [Option<Key>; 4]) {
    let pi = s.purpose.digest();
    let kd0 = seeds::first_digest(&pi, &seeds::list_digest(&pi, list));
    let mut bytes = seeds::Bytes::default();
    let mut parts = [None; 4];
    for i in 0..4 {
        for l in 0..4 {
            bytes.put(i, l, &seeds::contribution(&s.sigmas[i], l));
        }
        parts[i] = Some(Part { draw: 0, p: seeds::part(&s.sigmas[i], j) });
    }
    (kd0, seeds::set_seeds(&kd0, list, j, &bytes), seeds::pair_keys(&kd0, j, &s.sigmas[j], &parts))
}

/// Marks on what part A draws, with the pad of each dealt item.
fn mark_seeds(marks: &mut Marks, s: &Setup) {
    for i in 0..4 {
        let (mut key, mut encoded) = (vec![0; 1952], vec![0; 4032]);
        let seed = s.secrets[i][..].try_into().unwrap();
        assert!(mldsa::keygen(mldsa::Set::MlDsa65, seed, &mut key, &mut encoded));
        marks.bytes(format!("identity secret {i}"), seed);
        marks.bytes(format!("encoded identity secret {i}"), &encoded[128..]);
        encoded.zeroize();
        marks.bytes(format!("purpose seed {i}"), &s.sigmas[i]);
        for j in (0..4).filter(|&j| j != i) {
            marks.bytes(format!("contribution {i} {j}"), &seeds::contribution(&s.sigmas[i], j));
            marks.bytes(format!("part {i} {j}"), &seeds::part(&s.sigmas[i], j));
            let item = &s.dealings[i].items[s.dealings[i].item_for(j).unwrap()];
            let pad = xor(&item.masked[64..], &seeds::part(&s.sigmas[i], j));
            marks.bytes(format!("pad {i} {j}"), &pad);
        }
    }
}

/// Marks on what part B draws and derives in a run that ended on these replies.
fn mark_key(marks: &mut Marks, s: &Setup, list: &Listed, e: &Ended, keys: &[Keys]) {
    let windows = [window(0, WHO), window(1, WHO)];
    for j in 0..4 {
        let (kd0, seeds, pair) = keys_at(s, list, j);
        let v0 = key::first_view(&kd0, 0);
        let v1 = key::next_view(&v0, &e.replies[0]);
        let (ctx, gamma) = engine::gamma(&key::next_view(&v1, &e.replies[1]), &windows);
        let l = (j + 1) % 4;
        marks.bytes(format!("seed {l}"), &seeds[l]);
        for name in ["trit", "square-mask", "square-zero"] {
            let mut stream = vec![0; 8];
            engine::stream(&seeds[l], &key::label(&v0, name.as_bytes()), &mut stream);
            marks.u32s(format!("stream {name} {l}"), &stream);
        }
        let first = key::squares(&seeds, j, &v0);
        let second = key::cubes(&seeds, j, &v1, &first, &e.replies[0]);
        for (name, p) in [("squares", &first), ("cubes", &second)] {
            marks.u32s(format!("x of the {name} at {j}"), &p.x);
            marks.u32s(format!("mask of the {name} at {j}"), &p.mask);
            marks.u32s(format!("zero of the {name} at {j}"), &p.zero);
        }
        let f = key::factors(&e.replies[2][..VALUES]).unwrap();
        marks.u32s(format!("share {j}"), &key::key_from(&f, &first.x, &second.x));
        let masks = engine::rand_share(&seeds, j, &engine::label(b"proof", &ctx, 1), 16);
        marks.u32s(format!("masks of proof 1 at {j}"), &masks);
        let (_, theirs, _) = keys_at(s, list, 1);
        let products = [key::squares(&theirs, 1, &v0)];
        let products =
            [key::cubes(&theirs, 1, &v1, &products[0], &e.replies[0]), key::squares(&theirs, 1, &v0)];
        let [b, a] = products;
        let mut code = Code::new().fixed(&ctx).number(1);
        engine::prove(&theirs, 1, &ctx, &gamma, &windows, &[a, b]).put(&mut code.bytes);
        let vanish = engine::label(b"vanish", &view(b"proof", &code.bytes), 1);
        if j != 1 {
            marks.u32s(format!("lines on ends at {j}"), &engine::vanishing_share(&seeds, j, 1, &vanish, 16));
        }
        for i in j + 1..4 {
            let k = pair[i].unwrap();
            marks.bytes(format!("pair key {j} {i}"), &k);
            marks.bytes(
                format!("signer's pair key {j} {i}"),
                &key::signing_key(&k, &keys[0].kd, b"signing-pair"),
            );
        }
        marks.bytes(format!("signer's seed {l}"), &key::signing_key(&seeds[l], &keys[0].kd, b"signing-seed"));
        marks.bytes(format!("cookie key {j}"), &seeds::cookie_key(&s.sigmas[j], &keys[0].kd));
        let holder = if l == 3 { &keys[0] } else { &keys[(l + 1) % 3] };
        marks.u32s(format!("piece {l}"), &holder.pieces[l]);
    }
    // Each set of key tags in both forms, its digest, its lasting masks and its pad.
    for (p, w) in [(0, 1), (1, 0), (0, 3), (3, 0), (3, 1)] {
        let g = *key::givers(p, w).iter().find(|&&g| g < 3).unwrap();
        let tags = key::make_key_tags(&keys[g].seeds[p], &keys[g].kd, w, &keys[g].pieces[w]);
        let bytes = key::tag_bytes(&tags);
        marks.u32s(format!("key tags {p} {w}"), &tags[0]);
        marks.bytes(format!("key tags {p} {w} as bytes"), &bytes);
        marks.bytes(format!("digest of key tags {p} {w}"), &key::tags_digest(&keys[g].kd, p, w, &bytes));
        let lasting = nunatak_stateless::tags::lasting(&keys[g].seeds[p], &keys[g].kd, RULES, w);
        marks.u32s(format!("lasting masks {p} {w}"), &lasting.1[0]);
        let given = key::give_one(&keys[g].pair[p], &keys[g].kd, g, p, w, true, &tags);
        marks.bytes(format!("pad of key tags {p} {w}"), &xor(&given.body, &bytes));
    }
}

/// A last delivery, whose stored keys the caller drops.
fn end(p: &mut Party, j: usize, finals: &Signatures, given: &[Given]) {
    let given = given.iter().filter(|g| g.to == j).cloned().collect();
    p.end(&Delivery { finals: finals.clone(), given, last: true }.encode()).unwrap();
}

/// A request of a list with these items and forwards, and no window.
fn listed(list: &Listed, deals: Vec<(Header, Item)>, forwards: Vec<Forward>) -> Request {
    Request::List { list: list.clone(), deals, forwards, windows: Vec::new() }
}

#[test]
fn no_freed_block_holds_a_secret_of_key_generation() {
    let s = Setup::new();
    let (pi, list) = (s.purpose.digest(), s.list(0, 1));
    let mut parties = s.parties();
    let e = run(&s, &mut parties, &list, WHO).unwrap();
    let keys: Vec<Keys> =
        WHO.iter().map(|&j| deliver(&mut parties[j], j, &e.finals, &e.given).unwrap()).collect();
    let mut marks = Marks::new();
    mark_seeds(&mut marks, &s);
    mark_key(&mut marks, &s, &list, &e, &keys);
    // The controls: plain copies of a disk, of stored keys and of an identity secret.
    let (_, found) = marks.during(|| drop(black_box(parties[2].disk().encode().to_vec())));
    assert!(found.contains(&"purpose seed 2") && found.contains(&"contribution 0 1"), "{found:?}");
    let (_, found) = marks.during(|| drop(black_box(parties[2].stored().unwrap().to_vec())));
    assert!(found.contains(&"signer's seed 0") && found.contains(&"cookie key 2"), "{found:?}");
    let seed = s.secrets[1][..].try_into().unwrap();
    let (_, found) = marks.during(|| drop(black_box(ext::identity(seed).1.to_vec())));
    assert_eq!(found, ["identity secret 1"]);
    // The values themselves, which the caller drops with no wipe.
    let disk = marks.during(|| drop(black_box(parties[2].disk().encode()))).1;
    let stored = marks.during(|| drop(black_box(parties[2].stored()))).1;
    let identity = marks.during(|| drop(black_box(ext::identity(seed)))).1;
    assert!(disk.is_empty() && stored.is_empty() && identity.is_empty(), "{disk:?} {stored:?} {identity:?}");

    let (mut parties, found) = marks.during(|| {
        let mut parties = s.parties();
        for j in 0..4 {
            assert!(matches!(ask(&mut parties[j], &Request::Start), Ok(Reply::Hello(_))));
            assert!(matches!(ask(&mut parties[j], &Request::Hellos(s.hellos.clone())), Ok(Reply::Deal(_))));
        }
        let again = run(&s, &mut parties, &list, WHO).unwrap();
        for j in WHO {
            end(&mut parties[j], j, &again.finals, &again.given);
        }
        parties
    });
    assert!(found.is_empty(), "a run: {found:?}");

    let (_, found) = marks.during(|| {
        parties[0] = s.restore(0, &parties[0].disk().encode()).unwrap();
        parties[0].stored().unwrap();
    });
    assert!(found.is_empty(), "a restart: {found:?}");

    let other = Request::Commit { certificate: None, opened: vec![0; VALUES], windows: vec![] };
    let (_, found) = marks.during(|| assert!(ask(&mut parties[1], &other).is_ok()));
    assert!(found.is_empty(), "a view that is dropped: {found:?}");

    // Party 3 takes its bytes from two forwards and its parts from the dealt items, and is repaired and paired.
    let (forwards, found) = marks.during(|| {
        let r = Request::Forward { list: list.clone(), hello: s.hellos[3].clone() };
        let forwards = [0, 2].map(|j| match ask(&mut parties[j], &r) {
            Ok(Reply::Forward(f)) => f,
            other => panic!("{other:?}"),
        });
        let late = listed(&list, Vec::new(), forwards.to_vec());
        assert!(matches!(ask(&mut s.fresh(3), &late), Ok(Reply::Missing(_) | Reply::Accept { .. })));
        assert!(matches!(ask(&mut parties[3], &repair(&list, s.items(3), &e)), Ok(Reply::Final { .. })));
        let mut given = Vec::new();
        for j in WHO {
            let shown = s.items(j).pop().unwrap();
            match ask(&mut parties[j], &pairing(shown)) {
                Ok(Reply::Final { given: g, .. }) => given.extend(g),
                other => panic!("{other:?}"),
            }
        }
        assert!(matches!(ask(&mut parties[2], &Request::Tags { to: 0, about: 1 }), Ok(Reply::Given(_))));
        end(&mut parties[3], 3, &e.finals, &given);
        forwards
    });
    assert!(found.is_empty(), "forwards, a repair and a pairing: {found:?}");

    // False items under true signatures: one changed byte, and a body that is cut short.
    for cut in [false, true] {
        let mut dealing = s.dealings[0].clone();
        let mut forward = forwards[0].clone();
        for masked in [&mut dealing.items[2].masked, &mut forward.item.masked] {
            if cut {
                masked.truncate(64);
            } else {
                masked[0] ^= 1;
            }
        }
        dealing.resign(&s.secrets[0], &s.purpose.identities, &pi).unwrap();
        forward.resign(&s.secrets[0], &s.purpose.identities, &pi).unwrap();
        let dealt = (dealing.header.clone(), dealing.items[2].clone());
        let (_, found) = marks.during(|| {
            for r in
                [listed(&list, vec![dealt.clone()], vec![]), listed(&list, vec![], vec![forward.clone()])]
            {
                assert!(matches!(ask(&mut s.fresh(3), &r), Ok(Reply::Complaint(_))));
            }
            assert_eq!(ask(&mut parties[3], &pairing(dealt.clone())).is_err(), cut);
        });
        assert!(found.is_empty(), "false items: {found:?}");
    }

    // An identity signature that is refused, since the secret gives another key than the listed one.
    let ids = &s.purpose.identities;
    let sig = ext::sign(&s.secrets[0], &ids[0], &[3; 64]).unwrap();
    marks.bytes("refused signature".into(), &sig[48..]);
    let (_, found) = marks.during(|| drop(black_box(sig)));
    assert_eq!(found, ["refused signature"], "the control");
    let (refused, found) = marks.during(|| ext::sign(&s.secrets[0], &ids[1], &[3; 64]));
    assert!(refused.is_none() && found.is_empty(), "a refused signature: {found:?}");

    // A coordinator on the heap, with its identity secret and the fresh bytes of its stamps.
    let stamps: Key = view(b"stamps", &[])[..32].try_into().unwrap();
    marks.bytes("fresh bytes of stamps".into(), &stamps);
    let (_, found) = marks.during(|| {
        let mut c = Box::new(Coordinator::new(&s.purpose, &ids[0], &s.secrets[0], &stamps).unwrap());
        assert_eq!(c.requests().len(), 4);
        drop(black_box(c));
    });
    assert!(found.is_empty(), "a coordinator: {found:?}");

    // A set of key tags with its last value out of range, under a true MAC, at a party that lacks the set.
    let mut tags = key::make_key_tags(&keys[2].seeds[0], &keys[2].kd, 1, &keys[2].pieces[1]);
    tags[2815][8] = (1 << 24) - 1;
    let given = key::give_one(&keys[2].pair[0], &keys[2].kd, 2, 0, 1, true, &tags);
    let mut fresh = s.parties();
    let again = run(&s, &mut fresh, &list, WHO).unwrap();
    let (_, found) = marks.during(|| end(&mut fresh[0], 0, &again.finals, &[given]));
    assert!(found.is_empty(), "a false set: {found:?}");

    let (_, found) = marks.during(|| drop((parties, fresh)));
    assert!(found.is_empty(), "the end of the parties: {found:?}");
}
