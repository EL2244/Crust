//! Refusals of key generation, of a load and of the parts below them at their edges, in the three forms, each beside
//! a twin that passes.
#[allow(dead_code)]
#[path = "common/keys.rs"]
mod keys;
#[allow(dead_code)]
#[path = "common/tape.rs"]
mod tape;

use glaze::key::KeyCheck;
use mldsa::keccak::Xof;
use pingo::Abort::{self, Malformed, Own, Refused, Test};
use pingo::bound::Form;
use pingo::engine::Layout;
use pingo::ext::{self, KEM};
use pingo::key::{self, Group, Turn};
use pingo::keygen::Parted;
use pingo::names::{CELL_BYTES, SD};
use pingo::params::{Derived, Row, derive, row};
use pingo::ramp::{self, Ramp, subsets};
use pingo::seeds::{self, Seeds};
use pingo::{bound, hash, keygen, names, shape, wire};
use std::sync::Arc;
use tape::Tape;

const FORMS: [Option<Form>; 3] = [None, Some(Form::Bound), Some(Form::Late)];
const RECORD: usize = 8224;

fn small() -> Row {
    row(5, 5, 3).unwrap()
}

/// Party 0 runs again on the replies of a tape, with a change in the reply to one round. It gives the round
/// r, from 1 on, at whose reply the run refused, and why. The step that reads this reply is round r + 1.
fn again(t: &Tape, round: usize, change: &dyn Fn(&mut Vec<u8>)) -> Option<(usize, Abort)> {
    let mut run = t.start(0).unwrap().0;
    for r in 1..5 {
        let mut reply = t.replies[r - 1].clone();
        if r == round {
            change(&mut reply);
        }
        match Tape::reply(run, &reply) {
            Ok((Ok(next), _)) => run = next,
            Ok((Err(_), _)) => return None,
            Err(why) => return Some((r, why)),
        }
    }
    unreachable!()
}

/// (G2), (G3), (G4), (G6) and (G7) refuse in the round that reads the changed byte.
#[test]
fn each_form_tests_own_and_other_values() {
    for form in FORMS {
        let t = Tape::new(small(), form, 0);
        assert_eq!(again(&t, 0, &|_| {}), None);
        let own = [(1, 0), (1, 63), (3, 0), (3, 63), (3, 64), (3, 7999)];
        let others = [(1, 64), (1, 320), (2, 0), (2, 319), (2, 320), (2, 447), (4, 0), (4, 64), (4, 319)];
        for (why, list) in [(Refused, &own[..]), (Test, &others[..])] {
            for &(round, at) in list {
                assert_eq!(again(&t, round, &|m| m[at] ^= 1), Some((round, why)), "{form:?} {round} {at}");
            }
        }
    }
}

fn hashed(label: &str, parts: &[&[u8]], len: usize) -> Vec<u8> {
    let mut out = vec![0; len];
    Xof::labelled(label.as_bytes()).with(&parts.concat()).finish().squeeze(&mut out);
    out
}

/// (G3) and (G7) read whole digests. Party 1 lists a cm that differs from the hash of its coin in one byte, and all
/// tags and values same fit this list. A com that differs in one byte passes round 4 of the plain form.
#[test]
fn coins_and_seeds_open_whole_digests() {
    let t = Tape::new(small(), None, 0);
    let (did, held) = (keygen::digest(&t.description), subsets(5, 3));
    let dealer = |m: usize| (0..5).filter(|p| (held[m] >> p) & 1 == 1).nth(m % 3).unwrap();
    let sealed =
        |from, to: usize| 32 * (0..10).filter(|&m| dealer(m) == from && (held[m] >> to) & 1 == 1).count();
    let shared = |i: u8, ct: &[u8]| {
        let seed = hashed("pingo/enrol-kem", &[&[i; 64]], 64).try_into().unwrap();
        ext::decaps(&seed, ct).unwrap().to_vec()
    };
    let seeds: Vec<_> =
        held.iter().filter(|u| *u & 1 == 1).zip(t.stored[0][2 + RECORD..].chunks(32)).collect();
    for (at, flip) in [(0, 0), (0, 1), (63, 1)] {
        let (mut first, len) = (t.replies[0].clone(), sealed(1, 0));
        let (ct, [one, zero]) = (first[320..320 + KEM].to_vec(), [1, 0].map(hash::number));
        let ss = shared(0, &ct);
        let pad = |list: &[u8]| hashed("pingo/key-pad", &[&did, &one, &zero, &list[64..128], &ct, &ss], len);
        let old = pad(&first);
        first[64 + at] ^= flip;
        let new = pad(&first);
        (0..len).for_each(|x| first[320 + KEM + x] ^= old[x] ^ new[x]);
        let parts: [&[u8]; 7] = [&did, &one, &zero, &first[64..128], &ct, &ss, &first[320 + KEM..][..len]];
        let tag = hashed("pingo/key-tag", &parts, 32);
        first[320 + KEM + len..][..32].copy_from_slice(&tag);
        let sid = hashed("pingo/key-view", &[&did, &first[..320]], 64).try_into().unwrap();
        let ((run, sent), mut second, mut from) = (t.start(0).unwrap(), t.replies[1][..320].to_vec(), 64);
        for j in 1..5 {
            let (ct, mut root) = (&sent[from..from + KEM], ramp::root(&sid, 1 | 1 << j));
            seeds.iter().filter(|x| (x.0 >> j) & 1 == 1).for_each(|x| root.absorb(x.1));
            let parts: [&[u8]; 6] =
                [&sid, &hash::number(j), &zero, ct, &shared(j as u8, ct), &root.digest64()];
            second.extend(hashed("pingo/key-same", &parts, 32));
            from += KEM + sealed(0, j) + 32;
        }
        let Ok((Ok(run), _)) = Tape::reply(run, &first) else { panic!("the tags hold") };
        assert_eq!(Tape::reply(run, &second).err(), (flip == 1).then_some(Test));
    }
    for at in [8000, 8063] {
        assert_eq!(again(&t, 3, &|m| m[at] ^= 1), Some((4, Test)));
    }
}

/// A reply that ends inside any of its parts is refused, and the relay refuses a short message.
#[test]
fn short_replies_and_messages_are_refused() {
    for form in FORMS {
        let t = Tape::new(small(), form, 0);
        for round in 1..5 {
            let len = t.replies[round - 1].len();
            for cut in [0, 63, 319, 320 + 1567, 320 + 1568 + 31, len - 33, len - 1] {
                let got = again(&t, round, &|m| m.truncate(cut));
                assert_eq!(got, (cut < len).then_some((round, Malformed)), "{form:?} {round} {cut}");
            }
        }
        let (mut plain, mut other) =
            (keygen::Relay::new(&t.description).ok(), bound::Relay::new(&t.description).ok());
        let mut relay = |sent: &[Vec<u8>]| match (&mut plain, &mut other) {
            (Some(r), _) => r.round(sent),
            (_, r) => r.as_mut().unwrap().round(sent),
        };
        let (mut runs, mut sent): (Vec<_>, Vec<_>) = (0..5).map(|i| t.start(i).unwrap()).unzip();
        for round in 1..6 {
            for (i, cut) in [(0, 0), (2, 63), (4, sent[4].len() - 1)] {
                let mut short = sent.clone();
                short[i].truncate(cut);
                assert_eq!(relay(&short).err(), Some(Malformed), "{form:?} {round} {i}");
            }
            let replies = relay(&sent).unwrap();
            assert_eq!(replies[0], t.replies[round - 1]);
            let steps = runs.into_iter().zip(&replies).map(|(k, m)| Tape::reply(k, m).unwrap());
            let next: (Vec<_>, Vec<_>) = steps.unzip();
            (runs, sent) = (next.0.into_iter().flatten().collect(), next.1);
        }
    }
}

/// (G0) and (G1) at a start, at a relay and at a verifier.
#[test]
fn each_form_tests_its_description() {
    const HEAD: usize = 161;
    for form in FORMS {
        let good = Tape::new(small(), form, 0);
        let (kid, record) = (good.kid(), &good.stored[0][2..2 + RECORD]);
        let read = |change: &dyn Fn(&mut Vec<u8>)| {
            let mut t = Tape::described(small(), form, good.fresh);
            change(&mut t.description);
            let (d, certificate) = (&t.description, &good.replies[4]);
            let others = match form {
                None => [keygen::Relay::new(d).err(), keygen::verify(d, &kid, record, certificate).err()],
                Some(_) => [bound::Relay::new(d).err(), bound::verify(d, &kid, record, certificate).err()],
            };
            [t.start(1).err(), others[0], others[1]]
        };
        assert_eq!(read(&|_| {}), [None; 3]);
        assert_eq!(read(&|d| d.push(0)), [Some(Malformed); 3]);
        assert_eq!(read(&|d| d.extend_from_slice(&keygen::enrol(&[9; 64]))), [Some(Malformed); 3]);
        assert_eq!(read(&|d| d.truncate(d.len() - 1)), [Some(Malformed); 3]);
        assert_eq!(read(&|d| d.truncate(HEAD - 1)), [Some(Malformed); 3]);
        assert_eq!(read(&|d| d.clear()), [Some(Malformed); 3]);
        for at in [1, 72, 73, HEAD - 1] {
            assert_eq!(read(&|d| d[at] ^= 1), [Some(Malformed); 3], "{at}");
        }
        // Keys that repeat, and an encapsulation key that fails its check, at the first and at the last party.
        for (from, to) in [(4, 0), (0, 4)] {
            let at = |j: usize| HEAD + 4160 * j;
            assert_eq!(read(&|d| d.copy_within(at(from)..at(from) + 2592, at(to))), [Some(Refused); 3]);
            let kem = |d: &mut Vec<u8>| d.copy_within(at(from) + 2592..at(from + 1), at(to) + 2592);
            assert_eq!(read(&kem), [Some(Refused); 3]);
            assert_eq!(read(&|d| d[at(to) + 2592..][..2].fill(0xff)), [Some(Refused); 3]);
        }
        // One of the own keys is another seed's, or the number lies past the list.
        let other = keygen::enrol(&[9; 64]);
        for part in [0..2592, 2592..4160] {
            let put = |d: &mut Vec<u8>| d[HEAD + 4160..][part.clone()].copy_from_slice(&other[part.clone()]);
            assert_eq!(read(&put)[..2], [Some(Refused), None]);
        }
        assert_eq!([good.start(4).err(), good.start(5).err()], [None, Some(Refused)]);
    }
}

/// A description is formed only from keys of their length, on a row with a ramp.
#[test]
fn each_form_describes_whole_keys_alone() {
    let keys: Vec<_> = (0..5).map(|i| keygen::enrol(&[i; 64])).collect();
    let both = |row: Row, keys: &[Vec<u8>]| {
        [keygen::describe(&row, keys).err(), bound::describe(Form::Late, &row, keys).err()]
    };
    assert_eq!(both(small(), &keys), [None; 2]);
    assert_eq!(both(Row { n: 6, ..small() }, &keys), [Some(Refused); 2]);
    for len in [0, 4159, 4161] {
        let mut other = keys.clone();
        other[4].resize(len, 0);
        assert_eq!(both(small(), &other), [Some(Malformed); 2]);
    }
}

/// (G9). The tag has no key apart from the string, so a string of another length or party can bear a tag that holds.
#[test]
fn a_string_has_its_length_under_a_tag_that_holds() {
    for form in FORMS {
        let mut t = Tape::new(small(), form, 0);
        let (kid, good) = (t.kid(), t.stored[0].clone());
        let seeds = &good[2 + RECORD..good.len() - 32];
        let tagged = |party: usize, seeds: &[u8]| {
            let number = hash::number(party);
            let tag = hashed("pingo/key-store", &[&kid, &number, seeds], 32);
            [&number[..], &good[2..2 + RECORD], seeds, &tag].concat()
        };
        let mut load = |party: usize, stored: Vec<u8>| {
            t.stored[0] = stored;
            t.load((&kid, party), 0, |_| ()).err()
        };
        assert_eq!(tagged(0, seeds), good);
        assert_eq!(load(0, good.clone()), None);
        let long = [seeds, &seeds[..32]].concat();
        for len in [0, seeds.len() - 32, seeds.len() - 1, seeds.len() + 1, seeds.len() + 32] {
            assert_eq!(load(0, tagged(0, &long[..len])), Some(Malformed), "{len}");
        }
        assert_eq!([load(4, tagged(4, seeds)), load(5, tagged(5, seeds))], [None, Some(Refused)]);
        for cut in [0, 1, 2, 1 + RECORD, 2 + RECORD, 33 + RECORD] {
            assert_eq!(load(0, good[..cut].to_vec()), Some(Malformed), "{cut}");
            assert_eq!(keygen::named(&good[..cut]).err(), (cut < 2 + RECORD).then_some(Malformed));
        }
    }
}

/// A record of another length is refused before its certificate is read, also under its own kid.
#[test]
fn a_record_has_its_length_and_a_listed_row() {
    for form in FORMS {
        let t = Tape::new(small(), form, 0);
        let long = [&t.stored[0][2..2 + RECORD], &[0]].concat();
        let verify = |len: usize| {
            let (record, certificate) = (&long[..len], &t.replies[4]);
            match form {
                None => keygen::verify(&t.description, &key::kid(record), record, certificate).err(),
                Some(_) => bound::verify(&t.description, &key::kid(record), record, certificate).err(),
            }
        };
        assert_eq!([0, RECORD - 1, RECORD + 1].map(verify), [Some(Malformed); 3]);
        assert_eq!(verify(RECORD), None);
        let did = keygen::digest(&t.description);
        for len in [0, 63, 127, 191, 255, 287, 288 + key::FRACTION - 1, RECORD - 1, RECORD + 1] {
            assert_eq!(Group::dealt(&t.row, &did, &long[..len]).err(), Some(Malformed), "{len}");
        }
        for at in [0, 63] {
            let mut other = did;
            other[at] ^= 1;
            assert_eq!(Group::dealt(&t.row, &other, &long[..RECORD]).err(), Some(Refused));
        }
        let with = |row: Row| Group::dealt(&row, &did, &long[..RECORD]).err();
        assert_eq!([with(t.row), with(Row { b: t.row.b + 1, ..t.row })], [None, Some(Refused)]);
    }
}

/// A store refuses a signer set in which a rest fails the key check, and a bound store tests the set too.
#[test]
fn a_store_runs_the_key_check_for_a_set() {
    let (row, set) = (row(5, 7, 3).unwrap(), [0, 2, 3, 5, 6]);
    let mut dealt = keys::pieces(&row, &[], &[2; 64]).unwrap();
    let both = dealt.store(2).shares(&[0b1101]).unwrap().remove(0);
    assert!(dealt.store(2).key(&set).is_ok() && Turn::dealt(&dealt.group, &both.0, &both.1).is_ok());
    assert_eq!(Turn::dealt(&dealt.group, &both.0[1..], &both.1).err(), Some(Malformed));
    assert_eq!(Turn::dealt(&dealt.group, &both.0, &both.1[1..]).err(), Some(Malformed));
    Arc::get_mut(&mut dealt.group).unwrap().d.b /= 2;
    assert_eq!(dealt.store(2).key(&set).err(), Some(Own));
    assert_eq!(Turn::dealt(&dealt.group, &both.0, &both.1).err(), Some(Own));
    for form in [Form::Bound, Form::Late] {
        let t = Tape::new(small(), Some(form), 0);
        let store =
            bound::load(&t.description, (&t.kid(), 0), &t.stored[0], &t.replies[4], &[7; 32]).unwrap();
        assert!(store.key(&[0, 1, 2, 3, 4]).is_ok());
        for set in [&[0, 1, 2, 3][..], &[0, 1, 2, 3, 5], &[0, 2, 1, 3, 4], &[1, 2, 3, 4, 5]] {
            assert_eq!(store.key(set).err(), Some(Refused));
        }
    }
}

/// The least value from low on at which a test fails, if it holds at low, fails at high and changes once.
fn edge(mut low: i64, mut high: i64, holds: impl Fn(i64) -> bool) -> i64 {
    assert!(holds(low) && !holds(high));
    while high - low > 1 {
        let x = (low + high) / 2;
        *(if holds(x) { &mut low } else { &mut high }) = x;
    }
    high
}

/// (K3). The least B that passes is that of the printed test, with R and the spread of kappa formed here.
#[test]
fn the_key_check_tests_the_spread_of_kappa() {
    let dealt = keys::pieces(&row(5, 7, 3).unwrap(), &[], &[2; 64]).unwrap();
    let (rest, d) = (&dealt.store(2).shares(&[0b1101]).unwrap()[0].1, dealt.group.d);
    let scale = dealt.group.ramp.scale();
    let k = shape::shape(&d, rest, scale).unwrap().kappa.map(i128::from);
    let s = |i: usize| (0..256).map(|j| if j <= i { k[j] * k[i - j] } else { -k[j] * k[256 + i - j] }).sum();
    let s: Vec<i128> = (0..256).map(s).collect();
    let spread: i128 = s[1..].iter().map(|x| x * x).sum();
    let room = |b: i64| b as i128 * b as i128 - 49 * s[0];
    let printed = edge(0, d.b, |b| room(b) < 0 || 4476 * 4476 * spread > 10_000 * room(b) * room(b));
    let check = |b| shape::check(&Derived { b, ..d }, rest, scale);
    assert!(room(printed - 1) > 0);
    assert_eq!([check(printed - 1), check(printed)], [Err(KeyCheck::Pad), Ok(())]);
}

/// (K1) at both ends of both parts, and (K2) at its upper end, under a B that leaves (K3) aside.
#[test]
fn the_key_check_has_the_printed_ranges() {
    let row = row(5, 7, 5).unwrap();
    let (d, scale) = (Derived { b: 1 << 23, ..derive(&row) }, Ramp::new(&row).unwrap().scale());
    for (j, most) in [(0, 128), (4, 128), (5, 32), (10, 32)] {
        for (i, sign) in [(0, 1), (255, -1)] {
            let with = |x: i64| {
                let mut rest = [[0; 256]; 11];
                rest[j][i] = sign * x;
                shape::check(&d, &rest, scale)
            };
            assert_eq!([with(most * scale), with(most * scale + 1)], [Ok(()), Err(KeyCheck::Range)]);
        }
    }
    // Signs that follow the squares modulo 257 spread a long rest over all roots. A step lengthens one coefficient.
    let long = |steps: i64| {
        let one = |j: usize, i: usize| {
            let size = (steps + (256 * j + i) as i64) / 2816;
            if (1..129).any(|y| y * y % 257 == (i + 23 * j) % 257) { size } else { -size }
        };
        (0..11).map(|j| core::array::from_fn(|i| one(j, i))).collect::<Vec<[i64; 256]>>()
    };
    let first = edge(0, 2816 * 32 * scale, |x| shape::check(&d, &long(x), scale).is_ok());
    assert_eq!(shape::check(&d, &long(first), scale), Err(KeyCheck::Range));
    assert_eq!(shape::shape(&d, &long(first - 1), scale).unwrap().kappa[0], 1 << 18);
}

/// The parts that other crates call test what their callers give.
#[test]
fn parts_test_their_inputs() {
    let t = Tape::new(small(), None, 0);
    let under = |seed: u8, d: &[u8], did| Parted::start_under(&[seed; 64], 1, d, &did, &[1; 64]).err();
    assert_eq!(under(1, &t.description, [9; 64]), None);
    assert_eq!(under(1, &t.description, keygen::digest(&t.description)), Some(Refused));
    assert_eq!(under(2, &t.description, [9; 64]), Some(Refused));
    assert_eq!(under(1, &t.description[1..], [9; 64]), Some(Malformed));
    let certified = |d: &[u8]| keygen::certified(d, &t.kid(), &t.replies[4]).err();
    assert_eq!([certified(&t.description), certified(&t.description[1..])], [None, Some(Malformed)]);

    let new = |t: usize, f: usize, me: usize, more: isize| {
        let count = seeds::sets(t, f, me).len().saturating_add_signed(more);
        Seeds::new(&(0..t).collect::<Vec<_>>(), f, me, vec![[1; 32]; count]).is_some()
    };
    assert!(new(5, 2, 4, 0) && new(17, 1, 0, 0) && new(5, 4, 0, 0));
    assert!(!new(18, 1, 0, 0) && !new(5, 2, 5, 0) && !new(5, 5, 0, 0));
    assert!(!new(5, 2, 4, 1) && !new(5, 2, 4, -1));

    let (pid, tr, sds, padded) = ([1; 64], [2; 64], [[3; SD], [4; SD]], [0; CELL_BYTES]);
    let plain = |a: usize| names::commit(&names::input(&pid, &[7, a]), &sds[a], 1).0;
    let late = |a: usize| names::bound::commit(&pid, &tr, 7, a, &sds[a], 1).0;
    for (at, flip) in [(0, 0), (0, 1), (63, 1), (64, 1), (127, 1)] {
        let mut cms = [[plain(0), plain(1)].concat(), [late(0), late(1)].concat()];
        cms.iter_mut().for_each(|x| x[at] ^= flip);
        let one = names::open(&pid, 7, &[0, 1], &cms[0], &padded, &sds).err();
        let two = names::bound::open(&pid, &tr, 7, &[0, 1], &cms[1], &padded, &sds).err();
        assert_eq!([one, two], [(flip == 1).then_some(Test); 2]);
    }

    let mut packed = Vec::new();
    wire::pack(&[1023, 0, 5], 10, &mut packed);
    assert_eq!(wire::unpack(&packed, 10, 3), Ok(vec![1023, 0, 5]));
    let (sizes, mut masked) = ([3, 9], Vec::new());
    wire::pack_masked(&[-7, 100], &sizes, 2, &mut masked);
    assert_eq!(wire::unpack_masked(&masked, &sizes, 2), Ok(vec![-7, 100]));
    let (d, layout) = (derive(&t.row), Layout { blocks: 7, attempts: 1 });
    let roots = vec![0; names::roots_len(&d, layout, 1)];
    assert!(names::read_roots(&d, layout, 1, &roots).is_ok());
    let changes: [fn(&mut Vec<u8>); 3] = [|m| m.push(0), |m| m.truncate(m.len() - 1), |m| m.clear()];
    for change in changes {
        let mut all = [packed.clone(), masked.clone(), roots.clone()];
        all.iter_mut().for_each(change);
        assert_eq!(wire::unpack(&all[0], 10, 3).err(), Some(Malformed));
        assert_eq!(wire::unpack_masked(&all[1], &sizes, 2).err(), Some(Malformed));
        assert_eq!(names::read_roots(&d, layout, 1, &all[2]).err(), Some(Malformed));
    }
    for bit in [0x40, 0x80] {
        assert_eq!(wire::unpack(&[&packed[..3], &[bit]].concat(), 10, 3).err(), Some(Malformed));
    }
}
