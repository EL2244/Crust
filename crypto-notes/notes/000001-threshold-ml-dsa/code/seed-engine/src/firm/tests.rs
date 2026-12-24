use super::crew::{self, Crew};
use super::fit::{self, At};
use super::pads::{self, Class, Label};
use super::words::{self, Ask};
use super::*;
use crate::k::K;
use crate::keys::{Keys, Long, Terms, deal};
use crate::program::{Family, Parties, Program, Ring, members};
use crate::store::Store;
use crate::{Set, draw, fp, hash};
use mldsa::Q;

fn dealt(f: usize, long: Long) -> Vec<Keys> {
    deal(&Terms { n: 3 * f + 1, f, holders: [1; 64], long, slots: f + 1 }, &[5; 64], &[2; 64]).unwrap()
}

fn bytes(x: &Data) -> Vec<u64> {
    let mut out = x.words().to_vec();
    out.extend(x.residues().iter().map(|x| *x as u64));
    out.extend(x.k().iter().flat_map(|x| x.0));
    out.extend(x.f().iter().flat_map(|x| x.0.map(u64::from)));
    out.extend(x.p().iter().flat_map(|x| x.0.map(u64::from)));
    out.extend(x.wide());
    out
}

fn zero(x: &Data) -> bool {
    x.is_some() && bytes(x).iter().all(|x| *x == 0)
}

/// The values at a point of the polynomials through all these points.
fn through(t: &Terms, ring: Ring, count: usize, set: Set, points: &[Data], at: At) -> Data {
    fit::read(&Terms { f: set.count_ones() as usize - 1, ..*t }, ring, count, set, points, at)
}

const RINGS: [Ring; 4] = [Ring::Bit, Ring::Residue, Ring::Short, Ring::Z(32)];

fn asks(span: usize) -> Vec<Ask> {
    let class = [Class::Bits, Class::Long, Class::Short, Class::Wide];
    let ask = |i: usize| Ask {
        class: class[i % 4],
        count: [70, 5, 2100][i / 4],
        slots: [(0, 1), (1, span)][(i + i / 4) % 2],
    };
    (0..12).map(ask).collect()
}

#[test]
fn words_vanish_on_their_slots_and_are_wires() {
    for (f, senders, long) in
        [(1, 0b1011, Long::Aes), (2, 0b1111111, Long::Keccak), (2, 0b1110111, Long::Aes)]
    {
        let (keys, all) = (dealt(f, long), (1 << (3 * f + 1)) - 1);
        let (t, asks) =
            (keys[0].terms, asks((senders as Set).count_ones() as usize - 2 * f - (senders == 127) as usize));
        let (name, list) = (words::label(&[3; 64], 4, &[5; 64]), members(senders));
        let of = |l: usize, j, wanted: &[bool]| words::words(&keys[l], &name, senders, &asks, wanted, j);
        let mut own: Vec<_> = list.iter().map(|&j| of(j, j, &[true; 12])).collect();
        let mut read: Vec<_> = (0..t.n).map(|l| of(l, list[1], &[true; 12])).collect();
        for (i, a) in asks.iter().enumerate() {
            let take = |v: &mut Vec<Data>| core::mem::replace(&mut v[i], Data::None);
            let (sent, points): (Vec<_>, Vec<_>) =
                (own.iter_mut().map(take).collect(), read.iter_mut().map(take).collect());
            for s in 0..t.slots {
                let there = through(&t, RINGS[i % 4], a.count, senders, &sent, At::Slot(s));
                assert_eq!(zero(&there), (a.slots.0..a.slots.0 + a.slots.1).contains(&s), "{f} {i} {s}");
            }
            assert!(
                fit::fits(&t, RINGS[i % 4], a.count, all, &points)
                    && bytes(&points[list[1]]) == bytes(&sent[1])
            );
            let alone: Vec<_> = (0..12).map(|k| k == i).collect();
            let joint = words::of_all(&keys[2], &name, senders, &asks, &alone, senders);
            assert!(
                bytes(&joint[1][i]) == bytes(&points[2])
                    && bytes(&joint[0][i]) == bytes(&of(2, list[0], &alone)[i])
            );
            assert!(bytes(&of(list[1], list[1], &alone)[i]) == bytes(&sent[1]) && !zero(&sent[1]));
        }
    }
}

/// The rank modulo p of what the seeds that a corrupt holder lacks add to the words.
#[test]
fn hidden_words_span_all_that_is_zero_on_cheaters() {
    for (senders, corrupt, slots, all_zeros, rank) in [
        (0b0111111, 0b1000001, 2, false, 3),
        (0b0111111, 0b1000001, 2, true, 2),
        (127, 0b11, 3, false, 2),
        (0b11111, 0b1100000, 1, false, 4),
    ] {
        let (mut keys, ask) =
            (dealt(2, Long::Aes), [Ask { class: Class::Short, count: 12, slots: (0, slots) }]);
        for k in &mut keys {
            let kept: Vec<_> = (0..k.sets.len()).filter(|&i| k.sets[i] & corrupt == corrupt).collect();
            (k.sets, k.seeds) =
                (kept.iter().map(|&i| k.sets[i]).collect(), kept.iter().map(|&i| k.seeds[i]).collect());
        }
        let zeros = if all_zeros { 127 } else { senders };
        let word = |&j: &usize| {
            words::under(&keys[j], &[7; 64], (senders, zeros), &ask, &[true], 1 << j).remove(0).remove(0)
        };
        let mut rows: Vec<_> = members(senders).iter().map(|j| word(j).residues().to_vec()).collect();
        let mut found = 0;
        for c in 0..12 {
            let Some(r) = (found..rows.len()).find(|&r| rows[r][c] != 0) else { continue };
            rows.swap(found, r);
            for other in found + 1..rows.len() {
                let factor = fp::mul(rows[other][c], fp::inverse(rows[found][c]));
                (0..12)
                    .for_each(|k| rows[other][k] = fp::sub(rows[other][k], fp::mul(factor, rows[found][k])));
            }
            found += 1;
        }
        assert_eq!(found, rank);
    }
}

#[test]
fn probes_give_what_draws_give() {
    for long in crate::long::tests::FORMS {
        let (keys, all) = (dealt(2, long), 127);
        let mut p = Program::new(
            &keys[0].terms,
            Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds: false },
        );
        p.follow();
        let mut wires = Vec::new();
        for i in 0..36 {
            p.turn_to(i % 3);
            let family = [Family::All, Family::Known(1, 0b100), Family::One(0b1001)][i / 12];
            let ring = [Ring::Bit, Ring::Residue, Ring::Short, Ring::K, Ring::F, Ring::P26][i / 2 % 6];
            wires.push(p.source(family, ring, if ring.whole() { 3 } else { [131, 9000][i % 2] }));
            wires.push(p.source(family, ring, 7));
        }
        let plan = p.outside().unwrap();
        let empty = || (0..wires.len()).map(|_| Data::None).collect();
        let store =
            || Store { points: empty(), values: empty(), publics: vec![], handed: vec![], stars: vec![] };
        for k in &keys[..3] {
            let (mut a, mut b) = (store(), store());
            draw::draw(k, &plan, crate::program::Use::Release, &[8; 64], &mut a);
            probe::wires(k, &plan, &[[8; 64]], &wires, &mut b);
            for &w in &wires {
                assert!(bytes(a.point(w)) == bytes(b.point(w)) && bytes(a.value(w)) == bytes(b.value(w)));
            }
            let part = probe::lanes(
                k,
                &plan,
                &[[8; 64]],
                &[(wires[2], 70, 65), (wires[6], 8000, 3), (wires[10], 100, 2)],
            );
            let (e, x) = (k.terms.small(), a.point(wires[2]).words());
            (0..e.m).for_each(|c| {
                assert_eq!(part[0].0.words()[2 * c], x[141 * c + 1] >> 6 | x[141 * c + 2] << 58)
            });
            assert_eq!(part[1].0.residues(), &a.point(wires[6]).residues()[8000..8003]);
            assert_eq!(part[2].0.residues(), &a.point(wires[10]).residues()[100..102]);
        }
    }
}

#[test]
fn masks_and_veils_have_degree_f() {
    let (keys, rings) = (dealt(2, Long::Aes), [Ring::K, Ring::F, Ring::P26, Ring::Short, Ring::Bit]);
    let t = keys[0].terms;
    for i in 0..5 {
        let masks: Vec<_> =
            keys.iter().map(|k| probe::masks(k, 3, &[1; 64], &rings.map(|r| (r, 9))).remove(i)).collect();
        assert!(
            fit::fits(&t, rings[i], 9, 127, &masks)
                && !fit::fits(&Terms { f: 1, ..t }, rings[i], 9, 127, &masks)
        );
        let veil: Vec<_> = keys.iter().map(|k| probe::veil(k, 3, &[1; 64], &rings).remove(i)).collect();
        assert!(fit::fits(&t, rings[i], 1, 127, &veil) && zero(&veil[3]) && (i > 2 || !zero(&veil[2])));
    }
}

#[test]
fn members_share_their_keys_which_holders_can_open() {
    for (f, preparers) in [(1, 0b1111), (1, 0b1101), (2, 0b1111111), (2, 0b1111011), (3, 0b1110111111)] {
        let (keys, list) = (dealt(f, Long::Aes), members(preparers));
        let (t, crews): (_, Vec<_>) = (
            keys[0].terms,
            list.iter().map(|&j| Crew::new(&keys[j], &[1; 64], preparers).unwrap()).collect(),
        );
        let mut sets = crew::covers(&t, preparers);
        assert_eq!(sets.is_empty(), list.len() == 2 * f + 1);
        assert!(
            sets.iter().all(|b| b & !preparers == 0 && b.count_ones() as usize == list.len() - 2 * f + 1)
        );
        sets.truncate(5);
        sets.push(1 << list[0] | 1 << list[2]);
        for b in sets {
            let points: Vec<_> = keys.iter().map(|k| Data::K(vec![crew::point(k, &[1; 64], b)])).collect();
            let key = crew::key(&fit::read(&t, Ring::K, 1, (1 << t.n) - 1, &points, At::Slot(0)).k()[0]);
            assert!(fit::fits(&t, Ring::K, 1, (1 << t.n) - 1, &points));
            for (c, &j) in crews.iter().zip(&list) {
                assert_eq!(c.of(b), ((b >> j) & 1 == 1).then_some(&key));
            }
        }
        let (mut piece, name) =
            ([0; 32], hash::digest("seed-engine/firm-key-name", &[&keys[0].name, &[1; 64]]));
        let (k, b) = (&keys[list[0]], 1u32 << list[0] | 1 << list[1]);
        for i in (0..k.sets.len()).filter(|&i| k.sets[i] & b == 0) {
            let x = hash::short(
                &k.seeds[i],
                "seed-engine/firm-key",
                &[&name, &k.sets[i].to_le_bytes(), &b.to_le_bytes()],
            );
            (0..32).for_each(|a| piece[a] ^= x[a]);
        }
        assert_eq!(crews[0].of(b), Some(&piece));
        assert!(
            Crew::new(&keys[list[0]], &[1; 64], preparers & !(1 << list[0])).is_err()
                && Crew::new(k, &[1; 64], 0b11).is_err()
        );
    }
}

#[test]
fn pads_follow_from_key_label_and_offset() {
    let (keys, sets): (Vec<_>, Vec<_>) = (0..11).map(|i| ([i as u8; 32], 3 << i)).unzip();
    for (class, end) in [(Class::Bits, 0), (Class::Long, Q), (Class::Short, fp::MOD)] {
        let label = Label { setup: [1; 64], round: 300, view: [2; 64], class };
        let (all, one) = (
            pads::streams(&label, &keys, &sets, 5000),
            pads::streams(&label, &keys[9..10], &sets[9..10], 700),
        );
        let name = hash::digest("seed-engine/firm-pad-name", &[&[1; 64], &[44, 1], &[2; 64]]);
        let f = |n: u64| {
            hash::prf(
                &keys[9],
                "seed-engine/firm-pad",
                &[&name, &sets[9].to_le_bytes(), &[class as u8], &n.to_le_bytes()],
            )
        };
        let mut raw = vec![0; 15000];
        f(0).squeeze(&mut raw);
        if class == Class::Bits {
            assert!(all.0[9] == raw[..5000] && one.0[0] == raw[..700]);
            continue;
        }
        assert!(all.1[9][..700] == one.1[0] && all.1.iter().flatten().all(|x| *x < end));
        let mut spares = 0;
        for i in 0..5000 {
            let at =
                |k: usize, len: usize| raw[k..k + len].iter().rev().fold(0u32, |s, b| s << 8 | *b as u32);
            let x =
                if end == Q { at(3 * i, 3) & 0x7fffff } else { at(4 * (i / 3), 4) >> (10 * (i % 3)) & 1023 };
            let mut more = [0; 128];
            f(i as u64 + 1).squeeze(&mut more[..if x < end { 0 } else { 128 }]);
            spares += (x >= end) as usize;
            assert_eq!(
                all.1[9][i],
                if x < end { x } else { crate::long::first_good(&more, end != Q).unwrap() }
            );
        }
        assert!(spares > 0);
    }
}

#[test]
fn false_points_are_found_beside_silent_holders() {
    let keys = dealt(3, Long::Aes);
    let t = keys[0].terms;
    for ring in [Ring::Bit, Ring::Residue, Ring::Short, Ring::K, Ring::F, Ring::P26] {
        let other = |j: usize, x: u8| probe::masks(&keys[j], 0, &[x; 64], &[(ring, 70)]).remove(0);
        for (silent, liars, joint) in
            [(0, 0b1011, false), (0b100, 0b1000000001, true), (0b111, 0, false), (0b11, 0b11100, true)]
        {
            let holders: Set = 1023 & !silent;
            let point = |&j: &usize| {
                other(
                    j,
                    if (liars >> j) & 1 == 0 {
                        1
                    } else if joint {
                        2
                    } else {
                        2 + j as u8
                    },
                )
            };
            let points: Vec<_> = members(holders).iter().map(point).collect();
            let want = holders & !liars;
            assert_eq!(fit::agree(&t, ring, 70, holders, &points), (want.count_ones() > 6).then_some(want));
        }
    }
    let _ = K::ZERO;
}

#[test]
fn a_count_of_points_other_than_the_holders_fits_nothing() {
    let keys = dealt(2, Long::Aes);
    let t = keys[0].terms;
    let points: Vec<_> =
        (0..7).map(|j| probe::masks(&keys[j], 0, &[1; 64], &[(Ring::K, 2)]).remove(0)).collect();
    assert_eq!(fit::agree(&t, Ring::K, 2, 63, &points[..6]), Some(63));
    assert_eq!(fit::agree(&t, Ring::K, 2, 63, &points), None);
    assert_eq!(fit::agree(&t, Ring::K, 2, 127, &points), Some(127));
    assert_eq!(fit::agree(&t, Ring::K, 2, 127, &points[..6]), None);
}

#[test]
fn signatures_name_key_tag_signer_and_values() {
    use claims::{Roster, Signer, Tag};
    let (mut signers, keys): (Vec<_>, Vec<_>) =
        (0..2).map(|j| Signer::new(&[j; 32], j as usize, &[j + 1; 64]).unwrap()).unzip();
    let roster = Roster::new(&[1; 64], &keys).unwrap();
    let s = signers[1].sign(&[1; 64], Tag::Claim, &[2; 64], b"x");
    assert!(
        roster.holds(Tag::Claim, 1, &[2; 64], b"x", &s) && !roster.holds(Tag::Point, 1, &[2; 64], b"x", &s)
    );
    assert!(
        !roster.holds(Tag::Claim, 0, &[2; 64], b"x", &s) && !roster.holds(Tag::Claim, 1, &[3; 64], b"x", &s)
    );
    assert!(
        !roster.holds(Tag::Claim, 1, &[2; 64], b"y", &s) && !roster.holds(Tag::Claim, 2, &[2; 64], b"x", &s)
    );
    assert!(!Roster::new(&[9; 64], &keys).unwrap().holds(Tag::Claim, 1, &[2; 64], b"x", &s));
    assert!(
        Roster::new(&[1; 64], &[keys[0].clone(), keys[0].clone()]).is_none()
            && Roster::new(&[1; 64], &[vec![0; 5]]).is_none()
            && Roster::new(&[1; 64], &[vec![0; 2592]]).is_none()
            && Roster::new(&[1; 64], &[vec![255; 2592]]).is_none()
    );
    assert!(
        signers[0].coins() != signers[0].coins()
            && s != signers[1].sign(&[1; 64], Tag::Claim, &[2; 64], b"x")
    );
}

fn roster(n: u8) -> (Vec<claims::Signer>, claims::Roster) {
    let make = |j| claims::Signer::new(&[j; 32], j as usize, &[j + 1; 64]).unwrap();
    let (signers, keys): (Vec<_>, Vec<_>) = (0..n).map(make).unzip();
    (signers, claims::Roster::new(&[1; 64], &keys).unwrap())
}

#[test]
fn a_key_opens_on_two_signed_claims_and_refutes_one() {
    use crate::Abort::{Malformed, Test};
    use claims::Tag;
    use spot::{Signed, Spot};
    let (keys, (mut signers, roster)) = (dealt(1, Long::Aes), roster(4));
    let (t, setup) = (keys[0].terms, keys[0].name);
    for (class, count, step) in [(Class::Bits, 4, 333), (Class::Long, 11, 1), (Class::Short, 1, 0)] {
        let s = Spot { rid: [4; 64], set: 0b110, class, round: 7, view: [5; 64], first: 1001, count, step };
        assert_eq!(Spot::decode(&t, &s.encode()), Ok(s));
        let (truth, on) = (
            s.value(&setup, Crew::new(&keys[1], &[1; 64], 15).unwrap().of(s.set).unwrap()),
            s.digest(&setup),
        );
        let lie: Vec<_> = truth.iter().enumerate().map(|(i, x)| x ^ (i == 0) as u8).collect();
        let mut claim = |by: usize, tag, on: &[u8; 64], values: &Vec<u8>| Signed {
            by,
            values: values.clone(),
            signature: signers[by].sign(&[1; 64], tag, on, values),
        };
        let (good, bad) = (claim(1, Tag::Claim, &on, &truth), claim(2, Tag::Claim, &on, &lie));
        let other = Spot { view: [6; 64], ..s }.digest(&setup);
        for second in [
            claim(2, Tag::Claim, &on, &truth),
            claim(1, Tag::Claim, &on, &lie),
            claim(3, Tag::Claim, &on, &lie),
            claim(2, Tag::Point, &on, &lie),
            claim(2, Tag::Claim, &other, &lie),
        ] {
            assert_eq!(spot::point(&keys[0], &roster, &s.request(&[good.clone(), second])), Err(Test));
        }
        let request = s.request(&[good.clone(), bad.clone()]);
        assert_eq!(spot::point(&keys[0], &roster, &request[..request.len() - 1]), Err(Malformed));
        let mut points: Vec<_> = (0..4)
            .map(|by| {
                let x = certificate::sign_point(&mut signers[by], &keys[by], &roster, &request).unwrap();
                Signed { by, values: x[..32].to_vec(), signature: x[32..].to_vec() }
            })
            .collect();
        let judge = |claim: &Signed, points: &[Signed]| {
            certificate::judge(&t, &setup, &roster, &certificate::of_key(&s, claim, points))
        };
        assert_eq!((judge(&bad, &points[..3]), judge(&good, &points)), (Ok(0b100), Err(Test)));
        assert_eq!((judge(&bad, &points[..2]), judge(&points[1], &points).is_err()), (Err(Test), true));
        points[3].values[0] ^= 1;
        assert_eq!(judge(&good, &points), Err(Test));
        points[3].signature = signers[3].sign(&[1; 64], Tag::Point, &on, &points[3].values);
        assert_eq!((judge(&good, &points), judge(&bad, &points[1..])), (Ok(0b1000), Err(Test)));
        points.swap(0, 1);
        assert_eq!(judge(&bad, &points), Err(Malformed));
    }
}

#[test]
fn signed_values_name_a_prover_whose_wire_is_not_zero() {
    use certificate::{judge, of_account, sign_value};
    let (keys, (mut signers, roster), rings) = (dealt(1, Long::Aes), roster(4), [Ring::K, Ring::P26]);
    let (t, sm) = (keys[0].terms, [9; 64]);
    let signature = signers[2].sign(&[1; 64], claims::Tag::Summary, &sm, &[]);
    for (veil, off, named) in [(2, 9, None), (1, 9, Some(0b100)), (2, 3, Some(0b1000))] {
        let list: Vec<_> = [0, 1, 3]
            .into_iter()
            .map(|by| {
                let (x, mut values) = (probe::veil(&keys[by], veil, &sm, &rings), Vec::new());
                x[0].k()[0].encode(&mut values);
                crate::wire::put_values(&mut values, &x[1].p()[0].0, 10);
                values[0] ^= (by == off) as u8;
                let signature = sign_value(&mut signers[by], &[1; 64], &sm, &rings, &values);
                spot::Signed { by, values, signature }
            })
            .collect();
        let c = of_account(2, &sm, &signature, &rings, &list);
        assert_eq!(judge(&t, &keys[0].name, &roster, &c).ok(), named);
        for c in [
            of_account(1, &sm, &signature, &rings, &list),
            of_account(2, &sm, &signature, &rings, &list[..1]),
        ] {
            assert!(judge(&t, &keys[0].name, &roster, &c).is_err());
        }
        if off == 9 {
            let (mut changed, other) =
                (list.clone(), signers[1].sign(&[1; 64], claims::Tag::Summary, &sm, &[]));
            changed[1].values[0] ^= 1;
            // The prover 1 also signs the value of holder 2 as its own.
            let mut all = list.clone();
            let (x, mut values) = (probe::veil(&keys[2], veil, &sm, &rings), Vec::new());
            x[0].k()[0].encode(&mut values);
            crate::wire::put_values(&mut values, &x[1].p()[0].0, 10);
            let mut signed = |by: usize| {
                let signature = sign_value(&mut signers[by], &[1; 64], &sm, &rings, &values);
                spot::Signed { by, values: values.clone(), signature }
            };
            (all[1], _) = (signed(1), all.insert(2, signed(2)));
            for c in [
                of_account(2, &sm, &other, &rings, &list),
                of_account(2, &sm, &signature, &rings, &changed),
                of_account(2, &sm, &signature, &[Ring::F, Ring::P26], &list),
                of_account(1, &sm, &other, &rings, &all),
            ] {
                assert_eq!(judge(&t, &keys[0].name, &roster, &c), Err(crate::Abort::Test));
            }
        }
        (0..c.len())
            .step_by(997)
            .for_each(|end| assert!(judge(&t, &keys[0].name, &roster, &c[..end]).is_err()));
    }
}

#[test]
#[ignore]
fn speed() {
    for long in crate::long::tests::FORMS {
        let terms = Terms { n: 25, f: 8, holders: [1; 64], long, slots: 9 };
        let sets = crate::keys::sets(25, 8, 1);
        let seeds = sets.iter().map(|s| core::array::from_fn(|i| (s >> (i % 25)) as u8)).collect();
        let (tag, crews) =
            (crate::keys::Tag { digest: vec![], cheaters: 8, signers: 0, signed: vec![] }, vec![]);
        let k = Keys {
            terms,
            me: 0,
            name: [0; 64],
            pairs: vec![],
            sets,
            seeds,
            crews,
            covers: vec![],
            tag,
            origin: crate::keys::Origin::Run,
            salt: [0; 64],
            #[cfg(feature = "sealed")]
            seal: None,
        };
        let time = |what: &str, work: &dyn Fn()| {
            if std::env::var("ONLY").is_ok_and(|x| x != format!("{long:?} {what}")) {
                return;
            }
            let t = std::time::Instant::now();
            work();
            println!("{long:?} {what}: {:.2} s", t.elapsed().as_secs_f64());
        };
        let ask = |class, count, span| Ask { class, count, slots: (0, span) };
        let (all, some) = ((1 << 25) - 1, (1 << 17) - 1);
        let mut shift = vec![ask(Class::Short, 70, 9)];
        shift.extend([ask(Class::Short, 3, 1); 9]);
        let tally = [ask(Class::Bits, 32, 1), ask(Class::Long, 11, 1), ask(Class::Short, 26, 1)];
        time("mark", &|| _ = words::words(&k, &[1; 64], all, &[ask(Class::Bits, 4, 1)], &[true], 0));
        time("top", &|| _ = words::words(&k, &[1; 64], all, &[ask(Class::Bits, 88, 9)], &[true], 0));
        time("shift", &|| _ = words::words(&k, &[1; 64], all, &shift, &[true; 10], 0));
        time("tally", &|| _ = words::words(&k, &[1; 64], all, &tally, &[true; 3], 0));
        time("top among 17", &|| {
            _ = words::words(&k, &[1; 64], some, &[ask(Class::Bits, 88, 1); 9], &[true; 9], 0)
        });
        time("fetch among 17", &|| {
            _ = words::words(&k, &[1; 64], some, &[ask(Class::Short, 70, 1); 9], &[true; 9], 0)
        });
        time("shift of all", &|| _ = words::of_all(&k, &[1; 64], all, &shift, &[true; 10], all));
        time("masks", &|| {
            _ = probe::masks(&k, 3, &[1; 64], &[(Ring::Short, 1272), (Ring::K, 40), (Ring::P26, 50)])
        });
        time("veil", &|| _ = probe::veil(&k, 3, &[1; 64], &[Ring::K, Ring::F, Ring::P26]));
        time("crew of 25", &|| _ = Crew::new(&k, &[1; 64], all));
        time("crew of 17", &|| _ = Crew::new(&k, &[1; 64], some));
        time("point", &|| _ = crew::point(&k, &[1; 64], 6));
    }
}

#[test]
fn the_step_of_a_spot_may_reach_its_bound() {
    let (t, end) = (dealt(1, Long::Aes)[0].terms, spot::ENDS[3]);
    let decodes = |step: usize| {
        let one = spot::Spot {
            rid: [1; 64],
            set: 3,
            class: Class::Wide,
            round: 1,
            view: [2; 64],
            first: 0,
            count: 1,
            step,
        };
        spot::Spot::decode(&t, &one.encode()).is_ok()
    };
    assert!(decodes(end) && !decodes(end + 1));
}

#[test]
fn an_origin_names_a_wire_whatever_its_number() {
    use crate::program::{Form, Wire};
    let (t, all) = (dealt(2, Long::Aes)[0].terms, 127);
    let made = |sums: usize, wide: bool| {
        let mut p =
            Program::new(&t, Parties { preparers: all, outsiders: 0, wide: all, narrow: all, folds: false });
        let a = p.source(Family::All, Ring::Bit, 131);
        let sum = (0..sums).fold(a, |x, _| p.sum_of(&[x], false));
        let mut out = vec![a, p.source(Family::All, Ring::K, 2), p.keep(Form::product(a, sum, None), all, 0)];
        if wide {
            let z = p.source(Family::All, Ring::Z(17), 4);
            out.extend([z, p.low(z), p.source_up(3).0, p.source_down(3).0, p.source_small(3).2[0]]);
        } else {
            out.push(p.source(Family::One(0b1001), Ring::Residue, 5));
            p.turn_to(2);
            out.extend([p.source(Family::Known(1, 0b100), Ring::Bit, 300), p.of_set(0b1001, 9, 0)]);
        }
        let plan = p.finish().unwrap();
        let all: Vec<_> =
            (0..plan.nodes.len() + 1).map(|w| plan.origin(Wire(w))).filter(|x| !x.is_empty()).collect();
        (out.iter().map(|w| plan.origin(*w)).collect::<Vec<_>>(), all)
    };
    let drawn =
        |head: [u8; 15], block: u64, at: u64| [&head[..], &block.to_le_bytes(), &at.to_le_bytes()].concat();
    let first = [
        drawn([0, 0, 131, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 0, 0),
        drawn([0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0], 0, 3),
    ];
    let (plain, wide) = (made(0, false), made(0, true));
    assert!(plain.0[..2] == first && wide.0[..2] == first && plain.0[2].is_empty());
    assert_eq!(plain.0[3], drawn([0, 0, 5, 0, 0, 0, 9, 0, 0, 0, 2, 0, 0, 1, 0], 6, 0));
    assert_eq!(plain.0[4], drawn([0, 2, 44, 1, 0, 0, 4, 0, 0, 0, 1, 1, 0, 0, 0], 8, 0));
    assert_eq!(plain.0[5], [2, 2, 9, 0, 0, 0, 9, 0, 0, 0]);
    assert_eq!(wide.0[3], drawn([0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 17], 6, 0));
    assert_eq!(wide.0[4], drawn([1, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 17], 6, 0));
    assert!(wide.0[5..].iter().all(|x| x.is_empty()));
    // The mask of the kept place, and blinds.
    assert!(plain.1.contains(&drawn([0, 0, 131, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], 0, 0)));
    assert!(plain.1.iter().any(|x| x.len() == 31 && x[12] == 2));
    assert!(made(3, false) == plain && made(3, true) == wide);
    let apart: std::collections::BTreeSet<_> = plain.1.iter().collect();
    assert_eq!(apart.len(), plain.1.len());
}

/// No program gives such places, so the test changes the plan.
#[test]
fn a_sheet_refuses_places_without_rows() {
    use super::account::{Record, Sheet, Unread};
    use crate::program::{Form, Step, Wire};
    let keys = dealt(1, Long::Aes);
    let (t, own) = (keys[0].terms, Some(&keys[1]));
    let record = Record::decode(&[&[2, 0, 0, 0][..], &[7; 128]].concat()).unwrap().0;
    let closed = |wide: bool, change: fn(&mut Step, Wire)| {
        let mut p = Program::firm_run(&t, 15);
        p.check_ring(17);
        p.pack(wide);
        let x = p.given(if wide { Ring::Z(17) } else { Ring::Residue }, 256, 0, 0);
        p.open(Form::linear(x), 15, 0);
        let mut plan = p.grow().unwrap();
        change(&mut plan.steps[0], x);
        let mut mirror = mirror::Mirror::holder(plan);
        if wide {
            mirror.give_wide(x, vec![0; t.small().m * 256]);
        } else {
            mirror.give_residues(x, vec![0; 256]);
        }
        Sheet::new(&t, 0, own).closed(own, &mut mirror, (&[], &record), &Unread, 0).err()
    };
    let order = Some(crate::Abort::Order);
    assert_eq!([false, true].map(|wide| closed(wide, |_, _| {})), [None; 2]);
    let product = |s: &mut Step, x| s.form = Some(Form::product(x, x, Some(x)));
    assert_eq!([false, true].map(|wide| closed(wide, product)), [order; 2]);
    assert_eq!([closed(true, |s, x| s.mask = Some(x)), closed(true, |s, x| s.parts = vec![x])], [order; 2]);
    assert_eq!(closed(false, |s, _| s.ring = Ring::F), order);
}
