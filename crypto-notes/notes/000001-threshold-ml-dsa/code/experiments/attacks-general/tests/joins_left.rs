//! A join that the crate leaves to the host, played as it is built.
#[path = "../../../range-keys/tests/common/mod.rs"]
mod ranges;

use attacks_general::report;
use harness::seed::Seeds;

/// Range keys at N = 7 with direct parcels, and dealers 1 and 7 corrupt. Dealer 1 adds a byte to each parcel, and
/// dealer 7 may drop one. The host of each party joins fronts and parcels for round 4, with or without its duty to
/// test their lengths. The ask for faulty parcels before this round is left out in each case.
fn parcels(tested: bool, dropped: bool) -> (usize, usize) {
    use range_keys::coordinator::{Opened, lives};
    use range_keys::keygen::{GOOD, hello};
    use range_keys::{Shape, deal::parcel_len, shape::SEAL_LEN};
    let (shape, c) =
        (Shape { nonces: 4, spare_nonces: 2, spare_keys: 1 }, ranges::committee(7, Seeds::Fixed("direct")));
    let (g, terms, own) = (&c.group, ranges::terms(), |i| c.seeds.get::<32>("lasting", i, 0));
    let greet = |i| hello(g, i + 1, &c.seeds.get("hello", i, 0), &own(i)).unwrap();
    let (states, hellos): (Vec<_>, Vec<_>) = (0..7).map(greet).unzip();
    let lives = lives(g, &hellos);
    let (states, joins): (Vec<_>, Vec<_>) = (states.into_iter().enumerate())
        .map(|(i, p)| {
            p.join(g, &c.identities[i], shape, &terms, &lives, &[i as u8; 64], &own(i), &[0; 32]).unwrap()
        })
        .unzip();
    let (opened, requests) = Opened::new(g, shape, &terms, &lives, &joins).unwrap();
    let (states, dealings): (Vec<_>, Vec<_>) = (states.into_iter().enumerate())
        .map(|(i, p)| p.deal(g, &requests[i], &[i as u8 + 9; 64], &own(i), &[0; 32]).unwrap())
        .unzip();
    let front = g.header_len() + SEAL_LEN + 64 * shape.lots(g);
    let end = front + shape.body_at(g, shape.lots(g));
    let parcel = |i: usize, l: usize| {
        let at = end + (1..l).filter(|k| *k != i).map(|k| parcel_len(g, &shape, i, k)).sum::<usize>();
        let cut = usize::from(i == 7 && dropped);
        [&dealings[i - 1][at..at + parcel_len(g, &shape, i, l) - cut], &[0][..usize::from(i == 1)]].concat()
    };
    let fronts = opened.check_fronts(g, dealings.iter().map(|d| d[..end].to_vec()).collect()).unwrap().1;
    let (mut answers, mut good) = (0, 0);
    for (l, party) in (1..=7).zip(states).skip(1).take(5) {
        let taken = |i: &usize| *i != l && (!tested || parcel(*i, l).len() == parcel_len(g, &shape, *i, l));
        let mut request = Vec::from_iter((1..=7).map(|i| u8::from(taken(&i))));
        for i in (1..=7).filter(taken) {
            request.extend([&fronts[7 + front * (i - 1)..7 + front * i], &parcel(i, l)].concat());
        }
        if let Ok((_, verdicts)) = party.check(g, &request) {
            answers += 1;
            good += (2..=6).filter(|&i| i != l && verdicts[i - 1] == GOOD).count();
        }
    }
    (answers, good)
}

#[test]
fn direct_parcels() {
    for (name, tested, dropped) in [
        ("a long and a short parcel, tested by the host", true, true),
        ("a long parcel, joined with no test", false, false),
        ("a long and a short parcel, joined with no test", false, true),
    ] {
        let (answers, good) = parcels(tested, dropped);
        let figures = format!("{answers} of 5 honest parties answer, and hold {good} of 20 honest dealings");
        report(&format!("range keys, {name}"), good < 20, !tested, &figures);
    }
}
