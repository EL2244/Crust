//! Whom the coordinator names, and what it keeps when a call stops.
mod common;
use common::{Committee, committee, evil, keygen, terms};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::ring::{add, mul, sub};
use range_keys::coordinator::{Checking, Fault, Opened, relay};
use range_keys::deal::parcel_len;
use range_keys::keygen::{Checked, DealEchoed, Dealt};
use range_keys::shape::{LOT, SEAL_LEN, SEED, SPOT_TESTS};
use range_keys::wire::{get_values, put_values};
use range_keys::{Group, Shape, label};
use std::rc::Rc;

const SHAPE: Shape = Shape { nonces: 2, spare_nonces: 1, spare_keys: 1 };
const SEEN: [u8; 64] = [1; 64];
const FRESH: [u8; 64] = [2; 64];

/// A vector of len values with an error that both sums of decoding miss under the seed SEEN. A liar that does not
/// know the seed meets such an error with chance 1/q^2.
fn unseen(reply: &[u8], len: usize) -> Vec<u8> {
    let w = label::coordinator(&SEEN, 2 * len);
    let mut values = get_values(reply, len).unwrap();
    for k in 0..3 {
        let (a, b) = ((k + 1) % 3, (k + 2) % 3);
        values[k] = add(values[k], sub(mul(w[a], w[len + b]), mul(w[b], w[len + a])));
    }
    let mut out = Vec::new();
    put_values(&mut out, &values);
    out
}

/// Rounds 1 to 3, with all parties honest.
fn dealt(c: &Committee) -> (Opened, Vec<Dealt>, Vec<Vec<u8>>) {
    let (g, n) = (&c.group, c.group.n());
    let (states, joins): (Vec<_>, Vec<_>) = (0..n).map(|i| evil::join(c, SHAPE, i)).unzip();
    let (opened, requests) = Opened::new(g, SHAPE, &terms(), &evil::lives(c), &joins).unwrap();
    let (states, dealings): (Vec<_>, Vec<_>) = (states.into_iter().zip(&requests))
        .map(|(p, m)| p.deal(g, m, &[3; 64], &[4; 32], &[5; 32]).unwrap())
        .unzip();
    (opened, states, dealings)
}

/// The same, with round 4.
fn checked(c: &Committee) -> (Checking, Vec<Checked>, Vec<Vec<u8>>) {
    let (g, (opened, states, dealings)) = (&c.group, dealt(c));
    let (checking, requests) = opened.check(g, dealings).unwrap();
    let (states, verdicts) = states.into_iter().zip(&requests).map(|(p, m)| p.check(g, m).unwrap()).unzip();
    (checking, states, verdicts)
}

/// Party 1 lies in rounds 6 and 8. Each call first gets too few replies, then a false vector that passes both sums, and
/// then runs on a fresh seed.
#[test]
fn key_generation_names_liars_alone_and_keeps_its_state() {
    let c = committee(4, Seeds::Fixed("blame"));
    let g = &c.group;
    let (checking, states, verdicts) = checked(&c);
    let (counted, request) = checking.count(g, &verdicts, &[], &[0; 32]).unwrap();
    let (states, echoes): (Vec<_>, Vec<_>) = states.into_iter().map(|p| p.echo(g, &request).unwrap()).unzip();
    let (states, mut spares): (Vec<_>, Vec<_>) =
        states.into_iter().zip(relay(g, &echoes)).map(|(p, m)| p.spares(g, &m).unwrap()).unzip();
    spares[0] = unseen(&spares[0], 4 * (SEED * SHAPE.spares() + SPOT_TESTS));
    let stopped = counted.plan(g, &spares[..2], &SEEN).err().unwrap();
    assert_eq!((&stopped.fault, &stopped.named[..]), (&Fault::TooFew, &[][..]));
    let stopped = stopped.state.plan(g, &spares, &SEEN).err().unwrap();
    assert_eq!((&stopped.fault, &stopped.named[..]), (&Fault::TooFew, &[][..]));
    let (planned, request) = stopped.state.plan(g, &spares, &FRESH).unwrap();
    assert_eq!(planned.named, [1]);

    let (states, echoes): (Vec<_>, Vec<_>) = states.into_iter().map(|p| p.echo(g, &request).unwrap()).unzip();
    let (states, mut shares): (Vec<_>, Vec<_>) =
        states.into_iter().zip(relay(g, &echoes)).map(|(p, m)| p.open(g, &m).unwrap()).unzip();
    shares[0] = unseen(&shares[0], 2 * SEED);
    let stopped = planned.open(g, &shares[..2], &SEEN).err().unwrap();
    assert_eq!((&stopped.fault, &stopped.named[..]), (&Fault::TooFew, &[][..]));
    let stopped = stopped.state.open(g, &shares[..3], &FRESH).err().unwrap();
    assert_eq!((&stopped.fault, &stopped.named[..]), (&Fault::TooFew, &[][..]));
    let stopped = stopped.state.open(g, &shares, &SEEN).err().unwrap();
    assert_eq!((&stopped.fault, &stopped.named[..]), (&Fault::TooFew, &[][..]));
    let (key, request) = stopped.state.open(g, &shares, &FRESH).unwrap();
    assert_eq!(key.named, [1]);
    let vouch = |(p, id)| range_keys::keygen::KeyOpened::vouch(p, g, id, &request, &[0; 32]).unwrap().1;
    assert!(key.card(g, &states.into_iter().zip(&c.identities).map(vouch).collect::<Vec<_>>()).is_ok());
}

/// Two dealings or verdicts of four are no quorum, and neither is a third one that is cut short.
#[test]
fn rounds_4_and_5_wait_for_a_quorum() {
    let c = committee(4, Seeds::Fixed("quorum"));
    let (g, (opened, states, dealings)) = (&c.group, dealt(&c));
    let cut = |all: &[Vec<u8>]| vec![all[0].clone(), all[1].clone(), all[2][1..].to_vec()];
    let stopped = opened.check(g, cut(&dealings)).err().unwrap();
    assert_eq!((&stopped.fault, &stopped.state.1), (&Fault::TooFew, &cut(&dealings)));
    let end = g.header_len() + SEAL_LEN + 64 * SHAPE.lots(g) + SHAPE.body_at(g, SHAPE.lots(g));
    let fronts: Vec<_> = dealings.iter().map(|dealing| dealing[..end].to_vec()).collect();
    let stopped = stopped.state.0.check_fronts(g, cut(&fronts)).err().unwrap();
    assert_eq!(stopped.fault, Fault::TooFew);
    let (checking, requests) = stopped.state.0.check(g, dealings).unwrap();
    let verdicts: Vec<_> = states.into_iter().zip(&requests).map(|(p, m)| p.check(g, m).unwrap().1).collect();
    let stopped = checking.count(g, &cut(&verdicts), &[], &[0; 32]).err().unwrap();
    assert_eq!(stopped.fault, Fault::TooFew);
    assert!(stopped.state.count(g, &verdicts[..3], &[], &[0; 32]).is_ok());
}

/// Three dealings of four are a quorum, and a changed parcel for any receiver takes its dealing out.
#[test]
fn each_parcel_of_a_dealing_gives_its_leaf() {
    let c = committee(4, Seeds::Fixed("leaves"));
    let (g, (mut opened, _, dealings)) = (&c.group, dealt(&c));
    let mut at = g.header_len() + SEAL_LEN + 64 * SHAPE.lots(g) + SHAPE.body_at(g, SHAPE.lots(g));
    for l in 2..5 {
        let mut three = dealings[..3].to_vec();
        three[0][at] ^= 1;
        let Err(stopped) = opened.check(g, three) else { panic!("the parcel of party {l}") };
        assert_eq!(stopped.fault, Fault::TooFew);
        (opened, at) = (stopped.state.0, at + parcel_len(g, &SHAPE, 1, l));
    }
    assert!(opened.check(g, dealings[..3].to_vec()).is_ok());
}

/// The same list in another domain, and a longer list, each get a refusal and the state back.
#[test]
fn round_4_refuses_another_group() {
    let c = committee(4, Seeds::Fixed("other"));
    let (g, (mut opened, _, dealings)) = (&c.group, dealt(&c));
    let others = [Group::new(&[8; 32], &c.list).unwrap(), committee(7, Seeds::Fixed("other")).group];
    let end = g.header_len() + SEAL_LEN + 64 * SHAPE.lots(g) + SHAPE.body_at(g, SHAPE.lots(g));
    let fronts: Vec<_> = dealings.iter().map(|dealing| dealing[..end].to_vec()).collect();
    for other in &others {
        let stopped = opened.check(other, dealings.clone()).err().unwrap();
        assert_eq!((&stopped.fault, &stopped.named[..]), (&Fault::Request, &[][..]));
        assert_eq!(stopped.state.1, dealings);
        let stopped = stopped.state.0.check_fronts(other, fronts.clone()).err().unwrap();
        assert_eq!((&stopped.fault, &stopped.named[..]), (&Fault::Request, &[][..]));
        assert_eq!(stopped.state.1, fronts);
        opened = stopped.state.0;
    }
    let (mut checking, _) = opened.check_fronts(g, fronts).unwrap();
    // On four parties and on seven, party 2 reads a stream of dealer 1, so its parcel has one length.
    let parcel = &dealings[0][end..end + parcel_len(g, &SHAPE, 1, 2)];
    for other in &others {
        assert_eq!(parcel.len(), parcel_len(other, &SHAPE, 1, 2));
        assert!(!checking.supply(other, 1, 2, parcel) && !checking.shows(1, 2));
        assert!(!checking.supply(other, 7, 2, parcel) && !checking.supply(other, 1, 7, parcel));
    }
    assert!(checking.supply(g, 1, 2, parcel) && checking.shows(1, 2));
}

#[test]
fn no_parcel_is_shown_for_numbers_outside_the_list() {
    let c = committee(4, Seeds::Fixed("numbers"));
    let (g, (opened, _, mut dealings)) = (&c.group, dealt(&c));
    dealings[2].clear();
    let (checking, _) = opened.check(g, dealings).unwrap();
    for outside in [0, 5, usize::MAX] {
        for inside in 1..5 {
            assert!(!checking.shows(outside, inside) && !checking.shows(inside, outside));
        }
    }
    for (i, l) in (1..5).flat_map(|i| (1..5).map(move |l| (i, l))) {
        assert_eq!(checking.shows(i, l), i != l && i != 3);
    }
}

/// Party 1 deals a false spare, and it or party 2 may send a false vector in round 6.
#[test]
fn a_cheater_is_named_once() {
    let c = committee(4, Seeds::Fixed("once"));
    let g = &c.group;
    for (barred, liar, named) in
        [(0, 0, &[1][..]), (0, 1, &[1]), (0, 2, &[2, 1]), (2, 1, &[1]), (2, 2, &[2, 1])]
    {
        let (checking, states, verdicts) = checked(&c);
        let (counted, request) = checking.count(g, &verdicts, &[3, 4][..barred], &[0; 32]).unwrap();
        let (states, echoes): (Vec<_>, Vec<_>) =
            states.into_iter().map(|p| p.echo(g, &request).unwrap()).unzip();
        // All parties shift their share of one seed of dealer 1 alike, as if the dealer had shared another seed.
        let spares = |(j, (p, tags)): (usize, (DealEchoed, Vec<u8>))| {
            let len = (4 - barred) * (SEED * SHAPE.spares() + SPOT_TESTS);
            let (mut values, mut out) = (get_values(&p.spares(g, &tags).unwrap().1, len).unwrap(), vec![]);
            values[0] = add(values[0], 1);
            values[1] = add(values[1], u32::from(j + 1 == liar));
            put_values(&mut out, &values);
            out
        };
        let spares: Vec<_> = states.into_iter().zip(relay(g, &echoes)).enumerate().map(spares).collect();
        match counted.plan(g, &spares, &SEEN) {
            Ok((planned, _)) => assert_eq!((barred, &planned.named[..]), (0, named)),
            Err(stopped) => {
                assert_eq!((barred, stopped.fault, &stopped.named[..]), (2, Fault::Spoiled, named))
            }
        }
    }
}

#[test]
fn too_few_dealers_spoil_the_session() {
    let c = committee(4, Seeds::Fixed("spoiled"));
    let g = &c.group;
    let (checking, states, verdicts) = checked(&c);
    let stopped = checking.count(g, &verdicts, &[2, 3, 4], &[0; 32]).err().unwrap();
    assert_eq!(stopped.fault, Fault::Spoiled);
    let (counted, request) = stopped.state.count(g, &verdicts, &[3, 4], &[0; 32]).unwrap();
    let (states, echoes): (Vec<_>, Vec<_>) = states.into_iter().map(|p| p.echo(g, &request).unwrap()).unzip();
    let spares: Vec<_> =
        states.into_iter().zip(relay(g, &echoes)).map(|(p, m)| p.spares(g, &m).unwrap().1).collect();
    // All parties shift their share of one seed of dealer 1 alike, as if the dealer had shared another seed.
    let shift = |reply: &Vec<u8>| {
        let (mut values, mut out) =
            (get_values(reply, 2 * (SEED * SHAPE.spares() + SPOT_TESTS)).unwrap(), vec![]);
        values[0] = add(values[0], 1);
        put_values(&mut out, &values);
        out
    };
    let stopped = counted.plan(g, &spares.iter().map(shift).collect::<Vec<_>>(), &SEEN).err().unwrap();
    assert_eq!((&stopped.fault, &stopped.named[..]), (&Fault::Spoiled, &[1][..]));
    assert!(stopped.state.plan(g, &spares, &SEEN).unwrap().0.named.is_empty());
}

/// Party 2 lies in round 2 of signing. Dealer 1 is honest, or has shared false openings of its nonce lots.
#[test]
fn signing_names_liars_and_false_dealers_alone() {
    let shape = Shape { nonces: 7, spare_nonces: 0, spare_keys: 0 };
    let c = Rc::new(committee(7, Seeds::Fixed("openings")));
    let g = &c.group;
    for cheats in [false, true] {
        let mut meter = Meter::new(7);
        let (inner, mut request) = (c.clone(), Vec::new());
        meter.tamper(move |hop, message| {
            if hop.step == 2 && hop.party == 0 {
                if hop.from_party {
                    let spoil = |lots: &mut range_keys::deal::Lots| {
                        (1..4).for_each(|a| lots.values[LOT * a + SEED] ^= u32::from(cheats));
                    };
                    return Some(evil::deal(&inner, shape, 1, &request, 7, spoil, 0));
                }
                request = message.clone();
            }
            Some(message)
        });
        let mut made = keygen(&mut meter, &c, shape, 0).unwrap();
        let mut caught = 0;
        for v in 0..7 {
            let (mut at, request) = made.key.request(g, v, b"", b"m").unwrap();
            let mut echoes = vec![Vec::new()];
            echoes.extend(
                made.signers.iter_mut().flatten().map(|p| p.echo(g, &request, v, b"", b"m").unwrap()),
            );
            let (tags, mut shares) = (relay(g, &echoes), vec![Vec::new()]);
            for (p, tags) in made.signers.iter_mut().flatten().zip(&tags[1..]) {
                shares.push(p.open(g, &[&request[..4], tags].concat()).unwrap());
            }
            let calm = made.key.open(g, &mut at, &shares, &SEEN);
            assert!(at.named.is_empty() && (calm.is_ok() || calm == Err(Fault::BadLot(1))));
            caught += calm.is_err() as u32;
            let last = unseen(&shares[6], 3 * SEED);
            assert_eq!(made.key.open(g, &mut at, &[&shares[..6], &[last]].concat(), &FRESH), calm);
            assert_eq!(at.named, [7]);
            shares[1] = unseen(&shares[1], 3 * SEED);
            assert_eq!(made.key.open(g, &mut at, &shares, &SEEN), Err(Fault::TooFew));
            assert!(at.named.is_empty());
            assert_eq!(made.key.open(g, &mut at, &shares, &FRESH), calm);
            assert_eq!(at.named, [2]);
        }
        assert_eq!(caught, if cheats { 3 } else { 0 });
    }
}
