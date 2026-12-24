//! One copy of an honest helper in key generation, beside h corrupt helpers (outside the model). The first process
//! ends with the others. The copy runs on the same seeds and takes the same messages up to one change. False lanes
//! for the kept squares move its show of each cube by its point of the draw. A shift of the padded points of one
//! dealer, or another ciphertext from a corrupt helper and so another run key, moves its points by known amounts, and
//! two squares under known differences of masks show the point. With h more points each draw opens, and so each trit
//! of s1. No message is signed. All steps of honest parties are real.
#[path = "support/keygen.rs"]
mod support;
use attacks_gyre_helped::judge::{KEY, NO_KEY, key, report};
use gyre_helped::deal::{self, dealings};
use gyre_helped::ext::{CIPHERTEXT_BYTES as CT, KEY_BYTES, decapsulate, encapsulate};
use gyre_helped::field::{add, cube_root, inverse, mul, sub};
use gyre_helped::hash::{Digest, digest, short, stream};
use gyre_helped::key::N1;
use gyre_helped::keycircuit::{FRESH, INVERSE_ROOT, RHO_DRAWS, TRIT_DRAWS};
use gyre_helped::keygen::{Committee, Party, Step};
use gyre_helped::links::pair_key;
use gyre_helped::pack::{Geometry, point};
use gyre_helped::wire::{Reader, Writer};
use support::*;

const COUNTS: (usize, usize) = (FRESH + TRIT_DRAWS, RHO_DRAWS + 2 * TRIT_DRAWS);

/// The lists of a delivery of dealings, one from each helper.
fn delivered(m: usize, message: &[u8]) -> Vec<Vec<u32>> {
    let mut r = Reader::new(message);
    (0..m).map(|_| (r.list(1 << 20).unwrap(), r.short().unwrap()).0).collect()
}

/// Helper j's random sharings and covers, on the given run keys and lists. Both are linear in streams and lists.
fn extracted(geo: &Geometry, j: usize, run: &[[u8; 32]], rid: &Digest, lists: &[Vec<u32>]) -> [Vec<u32>; 2] {
    let own = deal::deal(geo, j, run, rid, 1, dealings(geo, COUNTS.0), dealings(geo, COUNTS.1)).1;
    deal::receive(geo, j, run, rid, 1, lists, &own, COUNTS).into()
}

#[derive(Clone, Copy, PartialEq)]
enum Move {
    Lanes,
    Shift,
    OtherRunKey,
    /// A second process with a new fresh seed, which is no copy.
    NewSeed,
}

/// Helper 0 is copied, and the adversary reads the named helpers.
fn play(c: Option<Committee>, corrupt: &[usize], how: Move) -> String {
    let c = c.unwrap();
    let (m, all) = (c.helpers, first(c.parties()));
    let (keys, geo, mut parties) = (list(&all), c.geometry().unwrap(), start(&c, &all).unwrap());
    let (record, name) = (drive(&c, &mut parties, &mut same, &mut same).unwrap(), name(&c, &keys));
    let task = short(b"gyre-helped/keygen-batch", &[&name, b"circuit"]);
    // Steps 4 to 7 of a helper take the nonces, the dealings, the lanes of round 1 and the cubes.
    let rid = digest(b"gyre-helped/batch", &[&name, &task, &record[0][4].1]);
    let own = |a: usize| {
        links(a, &name, &keys, (&lasting(a), &fresh(a)), [&record[a][1].1, &record[a][2].1]).unwrap()
    };
    let last = if how == Move::Lanes { 6 } else { 5 };
    let mut messages: Vec<Vec<u8>> = record[0][..=last].iter().map(|x| x.1.clone()).collect();
    let (old, mut new) = (delivered(m, &messages[5]), delivered(m, &messages[5]));
    // The run keys of helper 0 as far as the adversary knows them, before and after. The others cancel.
    let (mut before, mut after) = (vec![[0; 32]; m], vec![[0; 32]; m]);
    if how == Move::OtherRunKey {
        let (a, links) = (corrupt[0], own(corrupt[0]));
        let fresh_key = |p: usize| &record[p][0].2[1..1 + KEY_BYTES];
        let (ct, secret) = encapsulate(fresh_key(0), &[1; 32]).unwrap();
        let [from, to] = [a as u32, 0].map(u32::to_le_bytes);
        let parts: [&[u8]; 7] = [&links.lasting[0], &name, &from, &to, fresh_key(a), fresh_key(0), &ct];
        let mac = short(b"gyre-helped/link", &parts);
        messages[2][(a - 1) * (CT + 32)..][..CT + 32].copy_from_slice(&[ct, mac.to_vec()].concat());
        let mut kem = [0; 64];
        stream(b"gyre-helped/link-seeds", &[&fresh(a), &lasting(a), &name]).squeeze(&mut kem);
        let theirs = decapsulate(&kem, &record[a][2].1[..CT]).unwrap();
        (before[a], after[a]) = (links.run[0], pair_key(b"gyre-helped/run", &name, 0, a, (&theirs, &secret)));
    } else if how == Move::Lanes {
        let (mut lanes, mut w) = (Reader::new(&messages[6]).list(1 << 20).unwrap(), Writer::new());
        lanes[RHO_DRAWS..].iter_mut().for_each(|v| *v = add(*v, 1));
        w.values(&lanes);
        messages[6] = w.finish();
    } else {
        // Among five helpers, helper 1 alone sends helper 0 its points under pads.
        new[1].iter_mut().enumerate().for_each(|(u, v)| *v = add(*v, 1 + u as u32));
        let mut w = Writer::new();
        for list in &new {
            w.values(list);
            w.bytes(&[0; 32]);
        }
        messages[5] = w.finish();
    }
    let seed = if how == Move::NewSeed { [1; 32] } else { fresh(0) };
    let (mut copy, mut reply) =
        (Party::new(&c, 0, &TASK, keys.clone(), &lasting(0), &seed).unwrap(), Vec::new());
    for message in &messages {
        let step = copy.step();
        match copy.round(message) {
            Ok(sent) => reply = sent,
            Err(e) => return format!("refused at {step:?} ({e:?})"),
        }
    }
    assert_eq!(copy.step(), Step::Circuit);
    let [r0, c0] = extracted(&geo, 0, &before, &rid, &old);
    let [r1, c1] = extracted(&geo, 0, &after, &rid, &new);
    let shows = [&record[0][last].2, &reply].map(|x| Reader::new(&x[1..]).list(1 << 20).unwrap());
    // The second show less the first is t, or else 2 t d + d^2 less the moves of mask and cover.
    let copied: Vec<u32> = (0..TRIT_DRAWS)
        .map(|i| {
            if how == Move::Lanes {
                return sub(shows[1][i], shows[0][i]);
            }
            let (at, d) = (RHO_DRAWS + i, sub(r1[RHO_DRAWS + i], r0[RHO_DRAWS + i]));
            let masks = add(sub(r1[FRESH + i], r0[FRESH + i]), sub(c1[at], c0[at]));
            mul(sub(add(sub(shows[1][at], shows[0][at]), masks), mul(d, d)), inverse(add(d, d)))
        })
        .collect();
    let mut held = vec![copied];
    for &a in corrupt {
        let [randoms, _] = extracted(&geo, a, &own(a).run[..m], &rid, &delivered(m, &record[a][5].1));
        held.push(randoms[RHO_DRAWS..RHO_DRAWS + TRIT_DRAWS].to_vec());
    }
    let nodes: Vec<u32> = [0].iter().chain(corrupt).map(|&a| point(a)).collect();
    let draws = columns_at(0, &nodes, &Vec::from_iter(held.iter().map(|l| &l[..])));
    let cubes = Reader::new(&record[0][7].1).list(1 << 20).unwrap();
    let trit = |(&t, &cube): (&u32, &u32)| {
        let w = mul(t, inverse(cube_root(cube).unwrap()));
        mul(sub(w, mul(w, w)), INVERSE_ROOT)
    };
    let trits: Vec<u32> = draws.iter().zip(&cubes).filter(|x| *x.1 != 0).map(trit).collect();
    let s1: Vec<u32> = (0..N1).map(|c| add(mul(3, trits[2 * c]), trits[2 * c + 1])).collect();
    key(parties[1].public().unwrap().pk(), &s1).into()
}

#[test]
fn one_copy_beside_h_corrupt_helpers_gives_the_key_with_no_message() {
    let b = |m, h| Committee::setting_b(3, 2, m, h, 1, 1);
    report("three helpers, one corrupt, false lanes", &play(b(3, 1), &[2], Move::Lanes), KEY);
    report("three helpers, one corrupt, another run key", &play(b(3, 1), &[2], Move::OtherRunKey), KEY);
    for (words, how) in [("false lanes", Move::Lanes), ("shifted points", Move::Shift)] {
        report(&format!("five helpers, two corrupt, {words}"), &play(b(5, 2), &[2, 3], how), KEY);
        report(&format!("five helpers, one corrupt, {words}"), &play(b(5, 2), &[2], how), NO_KEY);
    }
    let a = Committee::setting_a(5, 3, 1, 1);
    report("setting A, 3 of 5, two corrupt, false lanes", &play(a, &[2, 3], Move::Lanes), KEY);
    report(
        "a second process on a new seed",
        &play(b(5, 2), &[2, 3], Move::NewSeed),
        "refused at Ciphers (Echo)",
    );
}
