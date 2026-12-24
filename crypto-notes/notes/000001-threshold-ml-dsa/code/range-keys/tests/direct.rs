//! Parcels that travel from dealers to receivers with no relay.
mod common;

use common::{committee, evil, terms};
use harness::seed::Seeds;
use range_keys::coordinator::{Opened, lives};
use range_keys::deal::{DEAL, parcel_len};
use range_keys::keygen::{COMPLAINT, hello, shown_len};
use range_keys::shape::{EK_LEN, SEAL_LEN};
use range_keys::{Shape, label};

#[test]
fn a_complaint_convicts_once_its_parcel_is_supplied() {
    let shape = Shape { nonces: 4, spare_nonces: 2, spare_keys: 1 };
    let c = committee(7, Seeds::Fixed("direct"));
    let (g, seeds) = (&c.group, c.seeds);
    for (supplied, left_out, named) in
        [(true, 0, vec![1]), (false, 0, vec![]), (true, 2, vec![1]), (true, 1, vec![1]), (false, 1, vec![])]
    {
        let lasting = |i: usize| seeds.get::<32>("lasting", i, 0);
        let greet = |i| hello(g, i + 1, &seeds.get("hello", i, 0), &lasting(i)).unwrap();
        let (states, hellos): (Vec<_>, Vec<_>) = (0..7).map(greet).unzip();
        let lives = lives(g, &hellos);
        let (states, joins): (Vec<_>, Vec<_>) = (states.into_iter().enumerate())
            .map(|(i, p)| {
                let seed = seeds.get("join", i, 0);
                p.join(g, &c.identities[i], shape, &terms(), &lives, &seed, &lasting(i), &[0; 32]).unwrap()
            })
            .unzip();
        let (opened, requests) = Opened::new(g, shape, &terms(), &lives, &joins).unwrap();
        let (states, mut dealings): (Vec<_>, Vec<_>) = (states.into_iter().enumerate())
            .map(|(i, p)| p.deal(g, &requests[i], &seeds.get("deal", i, 0), &lasting(i), &[0; 32]).unwrap())
            .unzip();
        dealings[0] = evil::deal(&c, shape, 1, &requests[0], 1, |_| (), 5);
        let front = g.header_len() + SEAL_LEN + 64 * shape.lots(g);
        let end = front + shape.body_at(g, shape.lots(g));
        let parcel = |i: usize, l: usize| {
            let at = end + (1..l).filter(|k| *k != i).map(|k| parcel_len(g, &shape, i, k)).sum::<usize>();
            dealings[i - 1][at..at + parcel_len(g, &shape, i, l)].to_vec()
        };
        let (mut checking, fronts) =
            opened.check_fronts(g, dealings.iter().map(|d| d[..end].to_vec()).collect()).unwrap();
        assert_eq!((&fronts[..7], fronts.len()), (&[1; 7][..], 7 + 7 * front));
        let check = |(j, p): (usize, range_keys::keygen::Dealt)| {
            let mut request: Vec<u8> = (0..7).map(|i| u8::from(i != j)).collect();
            for i in (0..7).filter(|i| *i != j) {
                request.extend([&fronts[7 + front * i..7 + front * (i + 1)], &parcel(i + 1, j + 1)].concat());
            }
            p.check(g, &request).unwrap().1
        };
        let verdicts: Vec<Vec<u8>> = states.into_iter().enumerate().map(check).collect();
        assert_eq!(verdicts[4][0], COMPLAINT);
        assert!(!checking.supply(g, 1, 5, &parcel(1, 6)) && !checking.shows(1, 5));
        assert!(checking.supply(g, 1, 6, &parcel(1, 6)));
        if supplied {
            assert!(checking.supply(g, 1, 5, &parcel(1, 5)) && checking.shows(1, 5));
        }
        if left_out > 0 {
            checking.leave_out(left_out);
        }
        let (counted, request) = checking.count(g, &verdicts, &[], &[0; 32]).unwrap();
        assert_eq!(counted.named, named);
        assert_eq!(request[32..].contains(&1), !supplied && left_out != 1);
        assert_eq!(request[32..].contains(&2), left_out != 2);
    }
}

/// Dealer 1 signs a leaf that fits a parcel of any length.
#[test]
fn a_parcel_of_another_length_is_refused_under_its_own_leaf() {
    let shape = Shape { nonces: 4, spare_nonces: 2, spare_keys: 1 };
    let c = committee(7, Seeds::Fixed("lengths"));
    let (g, lives) = (&c.group, evil::lives(&c));
    let joins: Vec<_> = (0..7).map(|i| evil::join(&c, shape, i).1).collect();
    let end = g.header_len() + SEAL_LEN + 64 * shape.lots(g) + shape.body_at(g, shape.lots(g));
    let supplied = |len: usize| {
        let (opened, requests) = Opened::new(g, shape, &terms(), &lives, &joins).unwrap();
        let deal = |i: usize| evil::deal(&c, shape, i, &requests[i - 1], 1, |_| (), 0)[..end].to_vec();
        let (mut fronts, parcel, head) = ((1..8).map(deal).collect::<Vec<_>>(), vec![7; len], g.header_len());
        fronts[0][128 + 64 * 4..128 + 64 * 5]
            .copy_from_slice(&label::leaf(&label::key(&joins[4][..EK_LEN]), &parcel));
        let digest = label::header(&evil::sid(&c, shape, &lives), 1, &fronts[0][..head]);
        let signature = evil::once(&c, 1).sign(&DEAL, &digest, &[0; 32]).unwrap();
        fronts[0][head + SEAL_LEN - signature.len()..head + SEAL_LEN].copy_from_slice(&signature);
        opened.check_fronts(g, fronts).unwrap().0.supply(g, 1, 5, &parcel)
    };
    let len = parcel_len(g, &shape, 1, 5);
    assert_eq!([len - 1, len, len + 1].map(supplied), [false, true, false]);
}

/// Dealer 1 withholds the parcel of party 5. Fetched or left out before round 4, all echo. Supplied late, 5 stops.
#[test]
fn a_withheld_parcel_is_fetched_before_round_four() {
    let shape = Shape { nonces: 4, spare_nonces: 2, spare_keys: 1 };
    let c = committee(7, Seeds::Fixed("withheld"));
    let (g, seeds) = (&c.group, c.seeds);
    for (ahead, comes, echoes) in [(true, true, true), (true, false, true), (false, true, false)] {
        let lasting = |i: usize| seeds.get::<32>("lasting", i, 0);
        let greet = |i| hello(g, i + 1, &seeds.get("hello", i, 0), &lasting(i)).unwrap();
        let (states, hellos): (Vec<_>, Vec<_>) = (0..7).map(greet).unzip();
        let lives = lives(g, &hellos);
        let (states, joins): (Vec<_>, Vec<_>) = (states.into_iter().enumerate())
            .map(|(i, p)| {
                let seed = seeds.get("join", i, 0);
                p.join(g, &c.identities[i], shape, &terms(), &lives, &seed, &lasting(i), &[0; 32]).unwrap()
            })
            .unzip();
        let (opened, requests) = Opened::new(g, shape, &terms(), &lives, &joins).unwrap();
        let (states, dealings): (Vec<_>, Vec<_>) = (states.into_iter().enumerate())
            .map(|(i, p)| p.deal(g, &requests[i], &seeds.get("deal", i, 0), &lasting(i), &[0; 32]).unwrap())
            .unzip();
        let front = g.header_len() + SEAL_LEN + 64 * shape.lots(g);
        let end = front + shape.body_at(g, shape.lots(g));
        let parcel = |i: usize, l: usize| {
            let at = end + (1..l).filter(|k| *k != i).map(|k| parcel_len(g, &shape, i, k)).sum::<usize>();
            dealings[i - 1][at..at + parcel_len(g, &shape, i, l)].to_vec()
        };
        let (mut checking, fronts) =
            opened.check_fronts(g, dealings.iter().map(|d| d[..end].to_vec()).collect()).unwrap();
        let relayed = ahead && comes && checking.supply(g, 1, 5, &parcel(1, 5));
        if ahead && !relayed {
            checking.leave_out(1);
        }
        let check = |(j, p): (usize, range_keys::keygen::Dealt)| {
            let has = |i: usize| i != j && (i != 0 || j != 4 || relayed);
            let mut request: Vec<u8> = (0..7).map(|i| u8::from(has(i))).collect();
            for i in (0..7).filter(|i| has(*i)) {
                request.extend([&fronts[7 + front * i..7 + front * (i + 1)], &parcel(i + 1, j + 1)].concat());
            }
            p.check(g, &request).unwrap()
        };
        let (states, verdicts): (Vec<_>, Vec<_>) = states.into_iter().enumerate().map(check).unzip();
        if !ahead {
            assert!(checking.supply(g, 1, 5, &parcel(1, 5)));
        }
        let (counted, request) = checking.count(g, &verdicts, &[], &[0; 32]).unwrap();
        assert!(counted.named.is_empty());
        assert_eq!(request[32..].contains(&1), comes);
        assert_eq!(states.into_iter().all(|p| p.echo(g, &request).is_ok()), echoes);
    }
}

/// A host may take the number of a dealer from a message.
#[test]
fn lengths_are_given_for_all_numbers() {
    let shape = Shape { nonces: 4, spare_nonces: 2, spare_keys: 1 };
    let c = committee(7, Seeds::Fixed("numbers"));
    let (g, long) = (&c.group, parcel_len(&c.group, &shape, 1, 7));
    for outside in [8, 9, 15, 16, 255, 256, usize::MAX - 7, usize::MAX] {
        for inside in 0..8 {
            for (i, l) in [(outside, inside), (inside, outside), (outside, outside)] {
                assert!(!g.streams(i, l));
                assert_eq!(parcel_len(g, &shape, i, l), long);
                assert_eq!(shown_len(g, &shape, i, l), shown_len(g, &shape, 1, 7));
            }
        }
    }
    assert!(g.streams(7, 1) && g.streams(6, 7) && parcel_len(g, &shape, 7, 2) < long);
}
