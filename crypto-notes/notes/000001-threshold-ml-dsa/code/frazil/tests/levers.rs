//! Keys with levers: profiles, refusals, Commit and signing under the stock verifiers.
mod common;

use common::{World, keys, listed};
use frazil::key::{CAPS, Group, Share};
use frazil::keygen::Keygen;
use frazil::levers::{ADDERS, CUT, HALF, INDEX, SHARED};
use frazil::profile::Form::{self, Three, Two};
use frazil::profile::{PLACES, Profile};
use frazil::view::{self, Name};
use frazil::{Abort, Party, commit};
use harness::meter::Phase::Online;
use harness::{Meter, seed::Seeds};
use mldsa::{Q, ring};
use seed_engine::keys::Long;

fn row(form: Form, (t, n, f): (usize, usize, usize), levers: u8) -> Profile {
    Profile::row(form, t, n, f).unwrap().with_levers(levers)
}

#[test]
fn profiles_name_the_levers() {
    let taken = |first: u8, t, n, f| -> Vec<u8> {
        (0..=255).filter(|&b| Profile::decode(&[first, t, n, f, b]).is_some()).collect()
    };
    let all = |f: u8| -> Vec<u8> {
        (0..32).filter(|x| x & 3 != HALF && (f == 1 || x & ADDERS == 0)).map(|x| 8 * x + 1).collect()
    };
    for (t, n, f) in [(3, 3, 1), (3, 4, 1), (5, 5, 2), (9, 13, 4), (17, 25, 8)] {
        assert!(taken(2, t, n, f) == all(f) && taken(3, t, n, f) == all(f));
        let p = row(Two, (t as usize, n as usize, f as usize), 0).with_all_levers();
        assert!(p.valid() && p.encode() == [2, t, n, f, if f == 1 { 249 } else { 217 }]);
        assert!(Profile::decode(&p.encode()) == Some(p) && !Profile { level: 0, ..p }.valid());
        assert!(!p.with_levers(32 + CUT).valid() && !p.with_late_approval(true).valid());
    }
    // Late approval, coverings, rows that fold on slots, and the robust and sealed forms.
    for (first, t, n, f) in [
        (19, 3, 4, 1),
        (3, 7, 9, 3),
        (2, 5, 9, 3),
        (3, 5, 6, 2),
        (4, 3, 4, 1),
        #[cfg(feature = "sealed")]
        (35, 3, 4, 1),
        #[cfg(feature = "sealed")]
        (98, 3, 4, 1),
        #[cfg(feature = "sealed")]
        (99, 3, 4, 1),
    ] {
        assert_eq!(taken(first, t, n, f), [1]);
    }
    assert!(Profile::decode(&[3, 3, 4, 1, 9, 0]).is_none());
}

#[test]
fn a_key_keeps_its_levers() {
    let (p, seeds) = (row(Three, (3, 4, 1), SHARED | HALF), Seeds::Run(1));
    let (held, kems) = listed(&p, Long::Aes, seeds);
    assert!(Keygen::new(&p.with_levers(HALF), &held[0], &kems, &[0; 64]).is_err());
    let run = |all: &[Profile]| {
        keys::generate_with(&mut Meter::new(4), all, (&held, &kems), (seeds, 0), (0, CAPS), &mut |_, _, _| {})
    };
    assert!(matches!(run(&[p, p, p, p.with_levers(SHARED | HALF | CUT)]), Err(Abort::Order)));
    let share = run(&[p; 4]).unwrap().remove(0).unwrap();
    let party = |last: u8| {
        let mut stored = share.encode();
        stored[4] = last;
        Party::new(Share::decode(&stored)?, keys::again(&held[0])).map(drop)
    };
    // The ring form takes one bit more on half integers.
    assert_eq!(
        [25, 89, 9, 17].map(party),
        [Ok(()), Err(Abort::Order), Err(Abort::Malformed), Err(Abort::Order)]
    );
    assert_eq!((p.held(), p.with_levers(SHARED).held(), row(Two, (13, 19, 6), 3).held()), (18, 17, 19));
}

fn signs(mut w: World, count: usize) -> (f64, f64) {
    let mut m = Meter::new(w.p.n);
    w.last = 24;
    for i in 0..count {
        w.sign(&mut m, w.signers(i), b"ctx", &[i as u8]).unwrap();
    }
    let c = w.coordinator.counts;
    (c.passed as f64 / c.tested as f64, m.of(Online).rounds as f64 / count as f64)
}

#[test]
fn real_batches_sign() {
    let kinds = [CUT, SHARED, SHARED | HALF, ADDERS, SHARED | ADDERS, 31, 31 - ADDERS];
    for (form, cell) in [(Three, (3, 4, 1)), (Two, (3, 3, 1)), (Two, (5, 7, 2)), (Three, (7, 10, 3))] {
        for (i, p) in kinds.map(|x| row(form, cell, x)).iter().filter(|p| p.valid()).enumerate() {
            let mut w = World::dealt(p, Long::Aes, Seeds::Run(3)).small(4);
            w.short = i == 2 && p.f == 2;
            signs(if p.pulls(INDEX) { w.index_first() } else { w }, 2);
        }
    }
}

/// The trusted party draws half integers, and reads no circuit.
#[test]
fn dealt_batches_sign_at_the_rates_of_the_proof() {
    for (form, rate, rounds) in [(Three, 0.584, 3.18), (Two, 0.538, 2.15)] {
        let got = signs(World::ideal(&row(form, (3, 4, 1), SHARED | HALF | CUT), Seeds::Run(1), 0), 150);
        assert!((got.0 - rate).abs() < 0.1 && (got.1 - rounds).abs() < 0.2);
    }
    signs(World::ideal(&row(Two, (13, 19, 6), SHARED | HALF | CUT), Seeds::Run(5), 0).small(4), 3);
}

#[test]
fn the_chains_are_those_of_the_proof() {
    let most = |p: Profile, part| (1..25).map(|h| commit::noise(&p, part, h).draws).max().unwrap();
    for (form, cell, wide) in [(Three, (17, 25, 8), 11), (Two, (17, 25, 8), 12), (Two, (9, 13, 4), 11)] {
        assert_eq!([0, 1].map(|part| most(row(form, cell, SHARED | HALF), part)), [wide, 10]);
    }
}

/// The sums of Commit less the steps times x have mean 0 and the variances of the panels, with one cell for each cut term.
#[test]
fn the_noise_of_commit_has_its_widths() {
    for (form, hidden, levers) in [(Three, [2.6, 1.7], 27), (Two, [3.1, 1.72], 3), (Two, [3.1, 1.72], CUT)] {
        let p = row(form, (9, 13, 4), levers);
        let (mut w, q, mut sums) = (World::ideal(&p, Seeds::Run(6), 0).small(40), Q as f64, [0.0; 3]);
        w.fill(&mut Meter::new(13)).unwrap();
        let step = [0, 1].map(|a| p.scale(a) as f64 * q / (1 << p.ring(a)) as f64);
        for index in 0..40 {
            let kept = w.coordinator.kept(&Name { batch: w.seeds.get("digest", 0, 1), index }).unwrap();
            let (x, mu) = (&w.clear[0].x[index], &w.clear[0].mu[index]);
            let y: Vec<u32> = (0..1280).map(|i| ring::add(kept.e[i], mu[i] as u32)).collect();
            let (product, off) = (view::times(w.parties[0].group(), &y), |v: f64| v - q * (v / q).round());
            let low = |i: usize| kept.w[i] as f64 * q / 16384.0 - product[i] as f64;
            sums[0] += (0..1280).map(|i| off(y[i] as f64 - step[0] * x[i] as f64).powi(2)).sum::<f64>();
            sums[1] += (0..1536).map(|i| off(low(i) - step[1] * x[1280 + i] as f64).powi(2)).sum::<f64>();
            sums[2] += (0..1280).map(|i| off(y[i] as f64 - step[0] * x[i] as f64)).sum::<f64>();
        }
        let cell = |count: usize, bits: usize| count as f64 / 4f64.powi(bits as i32) * q * q / 12.0;
        let cuts = [cell(p.panels[0] * p.pulls(CUT) as usize, 8), cell(p.panels[1], p.digits) + cell(1, 14)];
        for (a, smooth) in [(0, 32.0 * 1183.0 * 1183.0), (1, 1200.0 * 1200.0)] {
            let (share, whole) =
                (p.panels[a] as f64 / (p.panels[a] - p.f) as f64, step[a] * (1 + p.pulls(HALF) as u8) as f64);
            let (want, got) =
                ((hidden[a] * whole * whole + smooth) * share + cuts[a], sums[a] / (40 * PLACES[a]) as f64);
            assert!((got / want - 1.0).abs() < 0.025, "{form:?} {a}: {got} {want}");
        }
        assert!((sums[2] / 51200.0).abs() < 2000.0);
    }
}

#[test]
fn cut_terms_take_one_byte_and_no_other_length() {
    let w = World::ideal(&row(Three, (3, 4, 1), CUT), Seeds::Run(1), 0);
    let (group, bytes): (&Group, _) = (w.parties[0].group(), |j| commit::sent_bytes(&w.p, 1, j));
    let good: Vec<_> = (0..4).map(|j| vec![255; bytes(j)]).collect();
    // Two terms of 255 name the middle of the cells 254 and 255.
    let (e, middle) = (commit::add(group, 1, &good).unwrap().0, (Q as u64 * 510 + 256) / 512);
    assert!(bytes(0) == 640 + 1584 && e.iter().all(|&x| x as u64 == middle));
    for j in 0..4 {
        let (mut long, mut short) = (good.clone(), good.clone());
        long[j].push(0);
        short[j].pop();
        assert_eq!([long, short].map(|x| commit::add(group, 1, &x).err()), [Some(Abort::Malformed); 2]);
    }
}
