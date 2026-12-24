//! The all-live signer: second deals, changed keys, false records and seals (specs/all-live.md, sections 3, 4 and 7).
//! Dealer and honest parties run the crate. Cheaters read their own parcels, and hosts are the small ones of the driver.
#[allow(dead_code)]
#[path = "common/side_all_live.rs"]
mod common;
#[path = "common/judge.rs"]
mod judge;

use all_live::{Abort, Pieces, Row, Signer};
use attacks_earned::{NEVER, report, source};
use common::*;
use mldsa::{Poly, Q, ring};

fn forged(pk: &[u8], shares: &[Share]) -> bool {
    judge::forges(pk, &sum(&shares.iter().map(Share::one).collect::<Vec<_>>()))
}

/// Six cheaters of ten hold places 1 to 6 in a deal that is dropped, and places 5 to 10 in the next, on new seeds.
/// variants/side-all-live-second-deal.toml takes the keys out of dk.
#[test]
fn a_second_deal_on_the_same_bytes() {
    let row = Row::find(Pieces::Narrow, 7, 10).unwrap();
    let dropped = Dealt::on(&row, seeds("first list", 10), &source("dealer", 0, 1));
    for (bytes, draw) in [("the same bytes", 1), ("new bytes", 2)] {
        let next = Dealt::on(&row, seeds("second list", 10), &source("dealer", 0, draw));
        let same = (5..=6).filter(|&i| dropped.share(i) == next.share(i)).count();
        let held: Vec<Share> =
            (1..=10).map(|i| if i <= 4 { dropped.share(i) } else { next.share(i) }).collect();
        let all: Vec<Share> = (1..=10).map(|i| next.share(i)).collect();
        report(
            format!(
                "second deal, narrow 7 of 10, {bytes}: same key {}, same piece and keys at {same} of places 5 and 6, \
                 six cheaters forge {}, all ten places forge {}",
                dropped.public_key() == next.public_key(),
                forged(next.public_key(), &held),
                forged(next.public_key(), &all),
            ),
            &format!(
                "second deal, narrow 7 of 10, {bytes}: same key false, same piece and keys at 0 of places 5 and 6, \
                 six cheaters forge false, all ten places forge true"
            ),
        );
    }
}

/// The x with A x = t on the first five rows, by elimination at each root.
fn solved(p: &Public, t: &[Poly]) -> Vec<Poly> {
    let power = |b: u32| {
        (0..23).rev().fold(1, |r, e| ring::mul(ring::mul(r, r), if (Q - 2) >> e & 1 == 1 { b } else { 1 }))
    };
    let (mut t, mut x) = (t.to_vec(), vec![[0; 256]; 5]);
    t.iter_mut().for_each(ring::ntt);
    for at in 0..256 {
        let row = |r: usize| (0..5).map(|s| p.key.a.rows[r][s][at]).chain([t[r][at]]).collect();
        let mut m: Vec<Vec<u32>> = (0..5).map(row).collect();
        for j in 0..5 {
            let (pivot, inverse) = (m[j].clone(), power(m[j][j]));
            for i in (0..5).filter(|&i| i != j) {
                let f = ring::mul(m[i][j], inverse);
                (0..6).for_each(|s| m[i][s] = ring::sub(m[i][s], ring::mul(f, pivot[s])));
            }
        }
        (0..5).for_each(|j| x[j][at] = ring::mul(m[j][5], power(m[j][j])));
    }
    x.iter_mut().for_each(ring::intt);
    x
}

/// An outsider solves the record for the first part. variants/side-all-live-dense-bit.toml is the fault at the dealer.
#[test]
fn a_key_with_no_second_part() {
    let d = Dealt::new(Pieces::Narrow, 5, 9, "dense");
    let (p, loads) = (Public::read(&d.record), (1..=9).filter(|&i| d.load(i).is_ok()).count());
    let second = sum(&(1..=9).map(|i| d.share(i).two()).collect::<Vec<_>>());
    report(
        format!(
            "one bit of dense, narrow 5 of 9: {loads} of 9 load, honest sessions sign {}, the record forges {}, \
             the record less the second part forges {}",
            signs(&d.record, &mut d.hosts(1..=9, b"m"), b"m").0 > 0,
            judge::forges(d.public_key(), &solved(&p, &p.t)),
            judge::forges(d.public_key(), &solved(&p, &less(&p.t, &second))),
        ),
        "one bit of dense, narrow 5 of 9: 9 of 9 load, honest sessions sign true, the record forges false, \
         the record less the second part forges true",
    );
}

/// A string for a place, as it reaches the dealer's host on a link.
struct Arrived<T> {
    link: usize,
    place: usize,
    value: T,
}

/// The first string for each place. The list of holders gives place j to the holder on link j.
fn filed<T: Clone>(inbox: &[Arrived<T>], n: usize, tests_link: bool) -> Option<Vec<T>> {
    let first = |j| inbox.iter().find(|a| a.place == j && (!tests_link || a.link == j));
    (1..=n).map(|j| Some(first(j)?.value.clone())).collect()
}

/// Cheater 9 is first with keys of its own for honest places, and later with reports for them. Places 6 to 9 cheat.
#[test]
fn a_changed_key_gives_the_piece() {
    let (row, own, other) =
        (Row::find(Pieces::Narrow, 5, 9).unwrap(), seeds("holder", 9), seeds("changed", 9));
    let play = |changed: usize, keys_by_link: bool, reports_by_link: bool| {
        let from = |link, place, seed| Arrived { link, place, value: all_live::enrol(seed) };
        let inbox: Vec<_> = (1..=changed)
            .map(|j| from(9, j, &other[j - 1]))
            .chain((1..=9).map(|j| from(j, j, &own[j - 1])))
            .collect();
        let (record, parcels) =
            all_live::deal(&row, &filed(&inbox, 9, keys_by_link).unwrap(), &source("dealer", 0, 3)).unwrap();
        let d = Dealt { seeds: own.clone(), record, parcels };
        let loaded: Vec<usize> = (1..=9).filter(|&i| d.load(i).is_ok()).collect();
        let said = |link, place| Arrived { link, place, value: () };
        let reports: Vec<_> =
            (1..=changed).map(|j| said(9, j)).chain(loaded.iter().map(|&j| said(j, j))).collect();
        // The cheaters open the changed places with their seeds. The judge adds the honest places that they left alone.
        let read =
            |i: usize| if i <= changed { Share::open(&other[i - 1], &d.parcels[i - 1]) } else { d.share(i) };
        format!(
            "{} of 9 load, key given out {}, the pieces read complete the key {}",
            loaded.len(),
            filed(&reports, 9, reports_by_link).is_some(),
            forged(d.public_key(), &(1..=9).map(read).collect::<Vec<_>>())
        )
    };
    for (changed, keys_by_link, reports_by_link, expected) in [
        (1, true, true, "9 of 9 load, key given out true, the pieces read complete the key false"),
        (1, false, true, "8 of 9 load, key given out false, the pieces read complete the key true"),
        (5, true, false, "9 of 9 load, key given out true, the pieces read complete the key false"),
        (5, false, true, "4 of 9 load, key given out false, the pieces read complete the key true"),
        (5, false, false, "4 of 9 load, key given out true, the pieces read complete the key true"),
    ] {
        let case = format!(
            "changed keys, narrow 5 of 9, {changed} changed, link tested on keys {keys_by_link}, on reports {reports_by_link}"
        );
        report(
            format!("{case}: {}", play(changed, keys_by_link, reports_by_link)),
            &format!("{case}: {expected}"),
        );
    }
}

/// A group of a stranger's making for these seeds' public keys, under the head of a true record.
fn stranger(head: &[u8], seeds: &[[u8; 64]]) -> Dealt {
    let (own, keys) = (Dealt::new(Pieces::Stock, 3, 5, "stranger"), keys(seeds));
    let wrap = |i: usize| own.share(i).wrap(&keys[i - 1], &source("coins", i, 0), i, head);
    let parcels: Vec<Vec<u8>> = (1..=5).map(wrap).collect();
    let record = (1..=5).fold([head, &[0; 160]].concat(), |r, i| listing(&r, i, &parcels[i - 1]));
    let parcels = (1..=5).map(|i| own.share(i).sealed(&parcels[i - 1], i, &record)).collect();
    Dealt { seeds: seeds.to_vec(), record, parcels }
}

/// At a restart party 1 is handed the stranger's record and parcel, and then the true ones.
#[test]
fn a_stranger_deals_under_the_true_key() {
    let d = Dealt::new(Pieces::Stock, 3, 5, "true");
    let (false_one, stored) = (stranger(&d.record[..HEAD], &d.seeds), Public::read(&d.record).gid);
    for (compares, expected) in [
        (true, "it serves the true group true, under the true key true, sessions sign true, refusal None"),
        (
            false,
            "it serves the true group false, under the true key true, sessions sign false, refusal Some(Nobody)",
        ),
    ] {
        let taken = |s: &Signer| !compares || *s.group().id() == stored;
        let first = [&false_one, &d].iter().filter_map(|x| x.load(1).ok()).find(taken).unwrap();
        let (group, key) = (*first.group().id() == stored, first.group().public_key() == d.public_key());
        let mut hosts = d.hosts(1..=5, b"m");
        hosts[0] = Host::new(first, Book::new(Filing::Group));
        hosts[0].approve(b"m");
        let (count, refusal) = signs(&d.record, &mut hosts, b"m");
        let case = format!("a stranger's deal, stock 3 of 5, the host compares the stored gid {compares}");
        report(
            format!(
                "{case}: it serves the true group {group}, under the true key {key}, sessions sign {}, refusal {refusal:?}",
                count > 0
            ),
            &format!("{case}: {expected}"),
        );
    }
}

/// The machines of places 1 to 3 also serve the stranger's group on other seeds, and approve a message there alone.
#[test]
fn an_approval_filed_by_the_public_key() {
    let d = Dealt::new(Pieces::Stock, 3, 5, "true");
    let (second, p) = (stranger(&d.record[..HEAD], &seeds("other seeds", 5)), Public::read(&d.record));
    for (filing, name, expected) in
        [(Filing::Group, "gid and number", 0), (Filing::PublicKey, "public key", 9)]
    {
        let mut hosts = d.hosts(1..=5, NEVER);
        for i in 1..=3 {
            let book = Book::new(filing);
            Host::new(second.load(i).unwrap(), book.clone()).approve(NEVER);
            hosts[i - 1] = Host::new(d.load(i).unwrap(), book);
        }
        let mut one = |number| {
            let run = Run::flagged(&p, &mut hosts, NEVER, source("call", 0, number), number, None)?;
            let k = *run.accepted().first()?;
            run.combine(&p, k, &run.respond(&mut hosts, &[k])?[0])
        };
        let good = |sig: &Vec<u8>| harness::stock::verifies(d.public_key(), b"", NEVER, sig);
        let case = format!("approvals filed by {name}, stock 3 of 5, two cheaters");
        report(
            format!(
                "{case}: {} of 12 sessions sign a message approved for the other group",
                (0..12).filter_map(&mut one).filter(good).count()
            ),
            &format!("{case}: {expected} of 12 sessions sign a message approved for the other group"),
        );
    }
}

/// Reads the first part of the piece of party i from refusals. A changed parcel under a record that lists it fails
/// Passes (Nobody) or passes it and fails the seal (Coordinator). It gives up if 200 loads show the first refusal alone.
/// It gives the packed values, the number of loads and the number of those that reach the seal.
fn read_by_refusals(d: &Dealt, i: usize) -> (Share, usize, usize) {
    let (whole, mut out, mut loads, mut passes) = (&d.parcels[i - 1], vec![0x77; PIECE], 0, 0);
    let fits = |v: u8| (3..=11).contains(&v);
    for p in (0..1280).filter(|p| (p + i) % 5 < 3) {
        if loads >= 200 && passes == 0 {
            break;
        }
        let mut left: Vec<u8> = (3..=11).collect();
        while left.len() > 1 {
            let split = |m: &u8| (2 * left.iter().filter(|&&v| fits(v ^ m)).count()).abs_diff(left.len());
            let m = (1..16).min_by_key(split).unwrap();
            let mut parcel = whole.clone();
            parcel[KEM + p / 2] ^= m << (4 * (p % 2));
            let record = listing(&d.record, i, &parcel[..parcel.len() - 32]);
            let passed =
                Signer::load(&d.seeds[i - 1], i as u16, &record, &parcel).err() != Some(Abort::Nobody);
            left.retain(|&v| fits(v ^ m) == passed);
            (loads, passes) = (loads + 1, passes + usize::from(passed));
        }
        out[p / 2] ^= (left[0] ^ 7) << (4 * (p % 2));
    }
    (Share(out), loads, passes)
}

/// The hosts of places 1 to 3 load under any record and show the reason of a refusal, in both runs.
/// variants/side-all-live-no-tag.toml drops the tag.
#[test]
fn refusals_of_changed_parcels() {
    let d = Dealt::new(Pieces::Stock, 3, 5, "tag");
    let read: Vec<(Share, usize, usize)> = std::thread::scope(|s| {
        let all: Vec<_> = (1..=3)
            .map(|i| {
                s.spawn({
                    let d = &d;
                    move || read_by_refusals(d, i)
                })
            })
            .collect();
        all.into_iter().map(|x| x.join().unwrap()).collect()
    });
    let right = |i: usize| {
        let (got, truth) = (read[i - 1].0.piece(), d.share(i).piece());
        (0..1280).filter(|p| (p + i) % 5 < 3 && got[p / 256][p % 256] == truth[p / 256][p % 256]).count()
    };
    let shares: Vec<Share> = read.iter().map(|x| x.0.clone()).chain([d.share(4), d.share(5)]).collect();
    report(
        format!(
            "changed parcels under false records, hosts show the reason, stock 3 of 5: {} loads, {} reach the seal, {} of 2304 drawn values right, \
             two cheaters forge {}",
            read.iter().map(|x| x.1).sum::<usize>(),
            read.iter().map(|x| x.2).sum::<usize>(),
            (1..=3).map(right).sum::<usize>(),
            forged(d.public_key(), &shares)
        ),
        "changed parcels under false records, hosts show the reason, stock 3 of 5: 609 loads, 0 reach the seal, 257 of 2304 drawn values right, \
         two cheaters forge false",
    );
}

/// Cheater 5 wraps its own share again, which changes its digest and so gid. A host that forms the seal itself loads
/// the true parcel under this record. A carrier can also change a seal, which only the party sees.
#[test]
fn seals() {
    let d = Dealt::new(Pieces::Stock, 3, 5, "seal");
    let bare = |i: usize| d.parcels[i - 1][..d.parcels[i - 1].len() - 32].to_vec();
    let again = d.share(5).wrap(&all_live::enrol(&d.seeds[4]), &source("coins", 5, 1), 5, &d.record[..HEAD]);
    let record = listing(&d.record, 5, &again);
    for (forms, expected) in [
        (false, "0 of 3 honest places load, signatures under the key false"),
        (true, "3 of 3 honest places load, signatures under the key true"),
    ] {
        let parcel = |i: usize| match i {
            5 => d.share(5).sealed(&again, 5, &record),
            _ if forms || i == 4 => d.share(i).sealed(&bare(i), i, &record),
            _ => d.parcels[i - 1].clone(),
        };
        let changed =
            Dealt { seeds: d.seeds.clone(), record: record.clone(), parcels: (1..=5).map(parcel).collect() };
        let loads = (1..=3).filter(|&i| changed.load(i).is_ok()).count();
        let signed = loads == 3 && signs(&record, &mut changed.hosts(1..=5, b"m"), b"m").0 > 0;
        let case = format!("a changed copy of the record, stock 3 of 5, hosts form their seals {forms}");
        report(
            format!("{case}: {loads} of 3 honest places load, signatures under the key {signed}"),
            &format!("{case}: {expected}"),
        );
    }
    for (changed, expected) in [(0, "None"), (1, "Some(Coordinator)")] {
        let mut carried = d.clone();
        *carried.parcels[0].last_mut().unwrap() ^= changed;
        let fits = listing(&d.record, 1, &carried.parcels[0][..bare(1).len()]) == d.record;
        let case = format!("a carrier changes {changed} bit of a seal");
        report(
            format!("{case}: the digest fits {fits}, refusal {:?}", carried.load(1).err()),
            &format!("{case}: the digest fits true, refusal {expected}"),
        );
    }
}
