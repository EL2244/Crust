//! Signing, the gate, the ledger, the card, the layout and decoding.
mod common;
use common::{Committee, DOMAIN, Made, attempt, committee, keygen, sign};
use harness::seed::{Seeds, fixed};
use harness::{Meter, Phase};
use mldsa::Set;
use nilas::list::List;
use range_keys::coordinator::{Fault, Outcome, relay};
use range_keys::lot::{Layout, sort};
use range_keys::share::{blend, lagrange};
use range_keys::signer::Signer;
use range_keys::wire::{equal, get_values, put_values};
use range_keys::{Abort, Group, PK_LEN, SIG_LEN, Shape, card, decode, label};
use std::collections::HashSet;

fn made(n: usize, nonces: usize) -> (Committee, Made) {
    let c = committee(n, Seeds::Fixed("signing"));
    let shape = Shape { nonces, spare_nonces: 2, spare_keys: 1 };
    let made = keygen(&mut Meter::new(n), &c, shape, 0).unwrap();
    (c, made)
}

#[test]
fn an_attempt_serves_its_own_key_alone() {
    let (c, mut own) = made(4, 4);
    let g = &c.group;
    let other =
        keygen(&mut Meter::new(4), &c, Shape { nonces: 4, spare_nonces: 2, spare_keys: 1 }, 1).unwrap();
    let (mut at, request) = own.key.request(g, 0, b"", b"m").unwrap();
    let echo = |p: &mut Signer| p.echo(g, &request, 0, b"", b"m").unwrap();
    let tags = relay(g, &own.signers.iter_mut().flatten().map(echo).collect::<Vec<_>>());
    let open = |(p, tags): (&mut Signer, &Vec<u8>)| p.open(g, &[&[0; 4], &tags[..]].concat()).unwrap();
    let shares: Vec<_> = own.signers.iter_mut().flatten().zip(&tags).map(open).collect();
    assert_eq!(other.key.open(g, &mut at, &shares, &[4; 64]), Err(Fault::Request));
    assert!(own.key.open(g, &mut at, &shares, &[4; 64]).is_ok());
    assert_eq!(other.key.combine(g, &at, &[], &[4; 64]), Err(Fault::Request));
    assert_eq!(own.key.combine(g, &at, &[], &[4; 64]), Err(Fault::TooFew));
}

#[test]
fn a_key_signs_until_its_nonces_end() {
    for n in [4, 5, 10, 16] {
        let (c, mut made) = made(n, 12);
        let mut meter = Meter::new(n);
        let mut count = 0u8;
        while sign(&mut meter, &c, &mut made, &[count]).is_ok() {
            count += 1;
        }
        assert!(count >= 10 && made.next == 13);
    }
}

#[test]
fn f_faulty_parties_stop_no_signature() {
    for (faulty, drop) in [(3, true), (3, false), (4, true)] {
        let (c, mut made) = made(10, 12);
        let mut meter = Meter::new(10);
        meter.tamper(move |hop, mut message| {
            if hop.phase == Phase::Online && hop.from_party && hop.party < faulty && !message.is_empty() {
                if drop {
                    return None;
                }
                message[0] ^= 1;
            }
            Some(message)
        });
        for block in 0..4 {
            let result = sign(&mut meter, &c, &mut made, &[block]);
            assert_eq!(result.is_ok(), faulty == 3);
            assert!(result.map_or(true, |(_, named)| named.iter().all(|&l| l <= 3)));
        }
    }
}

#[test]
fn no_cut_or_garbled_message_of_signing_makes_a_call_panic() {
    let (c, mut made) = made(4, 60);
    for step in 0..3 {
        for (party, from_party, mode) in (0..12).map(|k| (k % 2 * 3, k % 4 < 2, k / 4)) {
            let mut meter = Meter::new(4);
            meter.tamper(move |hop, mut message| {
                if (hop.step, hop.party, hop.from_party) == (step, party, from_party) {
                    match mode {
                        0 => message.truncate(message.len() / 2),
                        1 => message.push(0),
                        _ => message.fill(255),
                    }
                }
                Some(message)
            });
            sign(&mut meter, &c, &mut made, b"block").unwrap();
        }
    }
}

#[test]
fn one_nonce_meets_one_challenge() {
    let (c, mut made) = made(4, 4);
    let g = &c.group;
    let head = |v: u32| v.to_le_bytes().to_vec();
    // The coordinator shows two messages at index 0, each to two parties.
    let (_, request) = made.key.request(g, 0, b"", b"a").unwrap();
    let mut signers: Vec<_> = made.signers.iter_mut().flatten().collect();
    let split: Vec<_> = (0..4)
        .map(|i| signers[i].echo(g, &request, 0, b"", if i < 2 { b"a" } else { b"b" }).unwrap())
        .collect();
    for (i, tags) in relay(g, &split).iter().enumerate() {
        let again = signers[i].echo(g, &request, 0, b"", b"a");
        assert_eq!(again, if i < 2 { Ok(split[i].clone()) } else { Err(Abort::Index) });
        assert_eq!(signers[i].open(g, &[head(0), tags.clone()].concat()), Err(Abort::Quorum));
    }
    // At index 1 all see one message.
    let (mut at, request) = made.key.request(g, 1, b"", b"a").unwrap();
    assert_eq!(signers[0].open(g, &[head(1), vec![0; 128]].concat()), Err(Abort::Index));
    let mut false_sum = request.clone();
    false_sum[9] ^= 1;
    assert_eq!(signers[0].echo(g, &request, 2, b"", b"a"), Err(Abort::Index), "approved for another index");
    assert_eq!(signers[0].echo(g, &false_sum, 1, b"", b"a"), Err(Abort::Sum));
    assert_eq!(signers[0].echo(g, &request[..request.len() - 1], 1, b"", b"a"), Err(Abort::Malformed));
    assert_eq!(signers[0].echo(g, &request, 1, &[0; 256], b"a"), Err(Abort::Malformed));
    let echoes: Vec<_> = signers.iter_mut().map(|p| p.echo(g, &request, 1, b"", b"a").unwrap()).collect();
    let tags = relay(g, &echoes);
    let mut shares: Vec<_> =
        (0..3).map(|i| signers[i].open(g, &[head(1), tags[i].clone()].concat()).unwrap()).collect();
    shares.push(Vec::new());
    let openings = made.key.open(g, &mut at, &shares, &[1; 64]).unwrap();
    let third = |openings: &[u8], tags: &[u8]| [&head(1)[..], &[1], openings, tags].concat();
    assert_eq!(signers[3].answer(g, &third(&openings, &[])), Err(Abort::Malformed), "no hold, no tags");
    assert_eq!(signers[3].answer(g, &third(&openings, &tags[0])), Err(Abort::Quorum), "another party's tags");
    let mut other = openings.clone();
    other[60] ^= 1;
    assert_eq!(signers[0].answer(g, &third(&other, &[])), Err(Abort::Opening));
    assert_eq!(signers[0].answer(g, &[&head(1)[..], &[2], &openings].concat()), Err(Abort::Malformed));
    let answer = signers[0].answer(g, &third(&openings, &[])).unwrap();
    assert_eq!(
        signers[0].answer(g, &third(&other, &[])).unwrap(),
        answer,
        "a charged nonce keeps its answer"
    );
    let late = signers[3].answer(g, &third(&openings, &tags[3])).unwrap();
    let outcome = made.key.combine(g, &at, &[answer, Vec::new(), Vec::new(), late], &[2; 64]);
    assert!(matches!(outcome, Ok(Outcome::Signed(..))));
    signers[0].forget(1);
    assert!(signers[0].answer(g, &third(&openings, &[])).unwrap().is_empty());
}

/// A faulty leader serves round 3 to parties 1 and 2 alone, and party 4 is silent. A later leader replays the index.
#[test]
fn a_forgotten_index_can_be_replayed() {
    let (c, mut made) = made(4, 2);
    let g = &c.group;
    let mut signers: Vec<_> = made.signers.iter_mut().flatten().take(3).collect();
    for served in [0..2, 2..3] {
        let (mut at, request) = made.key.request(g, 0, b"", b"a").unwrap();
        let echoes: Vec<_> = signers.iter_mut().map(|p| p.echo(g, &request, 0, b"", b"a").unwrap()).collect();
        let open = |(p, tags): (&mut &mut Signer, Vec<u8>)| p.open(g, &[vec![0; 4], tags].concat()).unwrap();
        let shares: Vec<_> = signers.iter_mut().zip(relay(g, &echoes)).map(open).collect();
        let openings = made.key.open(g, &mut at, &shares, &[1; 64]).unwrap();
        for p in &mut signers[served] {
            let third = [&[0, 0, 0, 0, 1][..], &openings].concat();
            assert!(!p.answer(g, &third).unwrap().is_empty());
            p.forget(0);
            assert!(p.answer(g, &third).unwrap().is_empty());
        }
    }
}

#[test]
fn a_party_that_approves_another_message_sends_no_share() {
    let (c, mut made) = made(4, 2);
    let g = &c.group;
    let (_, request) = made.key.request(g, 0, b"", b"a").unwrap();
    let mut signers: Vec<_> = made.signers.iter_mut().flatten().collect();
    let echoes: Vec<_> = (0..4)
        .map(|i| signers[i].echo(g, &request, 0, b"", if i < 3 { b"a" } else { b"b" }).unwrap())
        .collect();
    for (i, tags) in relay(g, &echoes).iter().enumerate() {
        assert_eq!(signers[i].open(g, &[&[0; 4][..], tags].concat()).is_ok(), i < 3);
    }
}

#[test]
fn skipped_indexes_use_up_the_budget() {
    let (c, mut made) = made(4, 362);
    let most = (c.group.row().budget / 2402) as usize;
    made.next = most;
    assert!(attempt(&mut Meter::new(4), &c, &mut made, b"fits").is_ok());
    made.next = most + 2;
    assert_eq!(attempt(&mut Meter::new(4), &c, &mut made, b"too far"), Err(Fault::TooFew));
    made.next = 0;
    assert!(attempt(&mut Meter::new(4), &c, &mut made, b"a low index still fits").is_ok());
}

#[test]
fn answered_challenges_use_up_the_budget_too() {
    let (c, mut made) = made(4, 240);
    let most = (c.group.row().budget / 2402) as usize;
    for block in 0..40 {
        sign(&mut Meter::new(4), &c, &mut made, &[block]).unwrap();
    }
    let next = made.next;
    made.next = next + most;
    assert_eq!(attempt(&mut Meter::new(4), &c, &mut made, b"too far now"), Err(Fault::TooFew));
    made.next = next + most - 2;
    assert!(attempt(&mut Meter::new(4), &c, &mut made, b"fits").is_ok());
}

#[test]
fn a_card_needs_f_plus_one_distinct_vouches() {
    let (c, mut made) = made(7, 4);
    let (signature, _) = sign(&mut Meter::new(7), &c, &mut made, b"m").unwrap();
    let key = card::check(&c.group, &made.card).unwrap();
    assert!(key.verify(1000, b"", b"m", &signature) && key.verify(2000, b"", b"m", &signature));
    assert!(!key.verify(999, b"", b"m", &signature) && !key.verify(2001, b"", b"m", &signature));
    assert!(!key.verify(1500, b"x", b"m", &signature) && !key.verify(1500, b"", b"n", &signature));
    let at = PK_LEN + 17;
    let changed = |change: &dyn Fn(&mut Vec<u8>)| {
        let mut card = made.card.clone();
        change(&mut card);
        card::check(&c.group, &card).err()
    };
    assert_eq!(changed(&|card| card[40] ^= 1), Some(Abort::Vouch));
    assert_eq!(changed(&|card| card[PK_LEN + 8] ^= 1), Some(Abort::Vouch));
    assert_eq!(changed(&|card| card[at + 2] = 7), Some(Abort::Vouch));
    for j in 0..3 {
        assert_eq!(changed(&|card| card[at + 3 + SIG_LEN * j] ^= 1), Some(Abort::Vouch), "vouch {j}");
    }
    assert_eq!(changed(&|card| card[at + 1] = card[at]), Some(Abort::Malformed));
    assert_eq!(changed(&|card| card.truncate(card.len() - 1)), Some(Abort::Malformed));
    assert_eq!(changed(&|card| card[PK_LEN + 15] = 1), Some(Abort::Terms));
}

#[test]
fn a_list_must_fit() {
    let c = committee(7, Seeds::Fixed("list"));
    let keys: Vec<_> = c.identities.iter().map(|i| i.public_key().to_vec()).collect();
    let refused = |t, keys: &[Vec<u8>]| Group::new(&DOMAIN, &List::encode(Set::MlDsa65, t, 9, keys)).err();
    assert_eq!(refused(3, &keys), None);
    assert_eq!(refused(2, &keys), Some(Abort::List));
    assert_eq!(refused(2, &keys[..3]), Some(Abort::List));
    assert_eq!(refused(2, &[&keys[..3], &keys[..1]].concat()), Some(Abort::List));
}

#[test]
fn a_state_serves_its_own_list_alone() {
    let (c, mut made) = made(4, 2);
    let other = committee(4, Seeds::Fixed("another list")).group;
    let (_, request) = made.key.request(&c.group, 0, b"", b"m").unwrap();
    let signer = made.signers[0].as_mut().unwrap();
    assert_eq!(signer.echo(&other, &request, 0, b"", b"m"), Err(Abort::List));
    let moved = Group::new(&[8; 32], &c.list).unwrap();
    assert_eq!(signer.echo(&moved, &request, 0, b"", b"m"), Err(Abort::List));
    assert!(signer.echo(&c.group, &request, 0, b"", b"m").is_ok());
    assert_eq!(made.key.request(&moved, 1, b"", b"m").err(), Some(Fault::Request));
}

#[test]
fn no_lot_serves_twice_or_is_spare() {
    for n in [4, 7, 10, 25] {
        let g = committee(n, Seeds::Fixed("layout")).group;
        let (shape, deal) = (Shape::new(100), fixed::<64>("deal", n as u64));
        for p in g.f() + 1..=n {
            let dealers: Vec<u8> = (1..=p as u8).collect();
            let layout = Layout::new(&g, &shape, &deal, &dealers);
            let mut seen = HashSet::new();
            for v in 0..layout.nonces {
                let places: Vec<_> = (0..=g.f()).map(|j| layout.place(v, j)).collect();
                assert_eq!(places.iter().map(|x| x.0).collect::<HashSet<_>>().len(), g.f() + 1);
                assert!(places.iter().all(|&x| seen.insert(x)));
            }
            for &i in &dealers {
                let sorted = sort(&g, &shape, &deal, i);
                assert_eq!(sorted.spare.len(), shape.spares());
                assert!(sorted.spare.iter().all(|&a| a != sorted.key && !seen.contains(&(i, a))));
                assert!(sorted.key < shape.key_lots() && sorted.kept.iter().all(|&a| a >= shape.key_lots()));
            }
        }
    }
}

#[test]
fn decoding_finds_up_to_f_false_rows() {
    for f in [1, 3, 12] {
        let base: Vec<u32> = (0..=f as u32).collect();
        let rows: Vec<_> = base.iter().map(|&j| label::coordinator(&fixed("row", j as u64), 5)).collect();
        let weights = label::coordinator(&fixed("weights", 0), 10);
        for false_rows in 0..=f + 1 {
            // 2f + 1 true rows come with the false ones, but for the last case, which has only 2f.
            let total = if false_rows <= f { 2 * f + 1 + false_rows } else { 3 * f + 1 };
            let points: Vec<u32> = (1..=total as u32).collect();
            let mut shares: Vec<_> =
                points.iter().map(|&x| blend(&rows, &lagrange(&base, x), 0, 5)).collect();
            (0..false_rows).for_each(|j| shares[j][j % 5] ^= 1 + j as u32);
            let found = decode::robust(&points, &shares, f, &weights);
            let liars: Vec<u8> = (1..=false_rows as u8).collect();
            let exact = |named: &[u8], values: &[u32]| decode::exact(&points, &shares, f, named, values);
            assert_eq!(exact(&liars, &rows[0]), false_rows <= f);
            assert!(!exact(&liars, &rows[1]) && exact(&[], &rows[0]) == (false_rows == 0));
            assert_eq!(found, (false_rows <= f).then(|| (rows[0].clone(), liars)));
        }
    }
}

#[test]
fn packed_values_read_in_one_way() {
    let mut bytes = Vec::new();
    put_values(&mut bytes, &[mldsa::Q - 1, 0, 5]);
    assert_eq!(get_values(&bytes, 3), Ok(vec![mldsa::Q - 1, 0, 5]));
    let changed = |at: usize, bit: u8| [&bytes[..at], &[bytes[at] | bit], &bytes[at + 1..]].concat();
    assert!(get_values(&changed(0, 1), 3).is_err(), "a value of q");
    assert!(get_values(&changed(8, 128), 3).is_err(), "a fill bit");
    assert!(get_values(&bytes[..8], 3).is_err(), "a short string");
}

/// One byte differs, two bytes differ by the same bits, or one string is the start of the other.
#[test]
fn equal_strings_agree_in_each_byte() {
    let a = fixed::<32>("equal", 0);
    assert!(equal(&a, &a));
    for i in 0..32 {
        let mut b = a;
        b[i] ^= 0x41;
        assert!(!equal(&a, &b), "byte {i}");
        b[(i + 1) % 32] ^= 0x41;
        assert!(!equal(&a, &b), "byte {i} and the next");
    }
    assert!(!equal(&a[..31], &a) && !equal(&a, &a[..31]));
}
