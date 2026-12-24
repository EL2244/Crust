//! Signing under the stock verifiers, in both forms, with signer sets that change.
mod common;

use common::{World, pool};
use frazil::profile::{Form, PLACES, Profile};
use frazil::view::{self, Name};
use harness::meter::Phase::Online;
use harness::{Meter, seed::Seeds};
use mldsa::{Q, ring};
use seed_engine::keys::Long;

fn signs(mut w: World, count: usize) -> (f64, f64) {
    let mut m = Meter::new(w.p.n);
    for i in 0..count {
        w.sign(&mut m, w.signers(i), b"ctx", &[i as u8]).unwrap();
    }
    let (c, rounds) = (w.coordinator.counts, m.of(Online).rounds as f64 / count as f64);
    println!("{:?} {} of {}: {rounds} rounds, {c:?}", w.p.form, w.p.t, w.p.n);
    assert!(w.parties.iter().all(|p| p.used() == w.batches * w.size as u64));
    (c.passed as f64 / c.tested as f64, rounds)
}

#[test]
fn dealt_batches_sign_at_the_rates_of_the_proof() {
    for (form, rate, rounds) in [(Form::Three, 0.584, 3.18), (Form::Two, 0.538, 2.15)] {
        let got = signs(World::ideal(&Profile::row(form, 3, 4, 1).unwrap(), Seeds::Run(1), 0), 150);
        assert!((got.0 - rate).abs() < 0.1 && (got.1 - rounds).abs() < 0.2);
        signs(World::ideal(&Profile::row(form, 5, 7, 2).unwrap(), Seeds::Run(2), 0).small(5), 6);
    }
}

/// The row store-pool: the sizes of an attempt, a kit and a batch at 7 of 10, a first batch, and a batch beside what the
/// first one left.
#[test]
fn the_pool_is_what_a_holder_has_after_a_batch() {
    for (form, [attempt, kit, batch]) in [(Form::Three, [5240, 71, 129]), (Form::Two, [5802, 20, 1884])] {
        let p = Profile::row(form, 7, 10, 3).unwrap();
        assert_eq!(pool::bytes(&p, [5, 3, 9], 2), 5 * attempt + 3 * kit + 2 + 2 + 2 * batch);
        let (mut w, mut m) = (World::ideal(&p, Seeds::Run(1), 0), Meter::new(10));
        let held = |w: &World, batches| {
            let each = |x: [usize; 4]| pool::bytes(&p, [x[0], x[1], x[2]], batches);
            w.parties.iter().map(|x| each(x.held())).max().unwrap()
        };
        w.fill(&mut m).unwrap();
        assert!(w.parties[0].held()[0] == w.size && w.pool == held(&w, 1));
        w.sign(&mut m, w.signers(0), b"", b"m").unwrap();
        w.fill(&mut m).unwrap();
        assert!(w.parties[0].held()[0] > w.size && w.pool == held(&w, 2));
    }
}

#[test]
fn real_batches_sign() {
    for form in [Form::Three, Form::Two] {
        for (t, n, f, long) in [(3, 4, 1, Long::Keccak), (7, 10, 3, Long::Aes), (3, 3, 1, Long::Aes)] {
            signs(World::dealt(&Profile::row(form, t, n, f).unwrap(), long, Seeds::Run(3)).small(4), 4);
        }
    }
}

#[cfg(feature = "whitened")]
#[test]
fn whitened_streams_sign() {
    for p in [Form::Three, Form::Two].map(|form| Profile::row(form, 3, 4, 1).unwrap()) {
        #[allow(unused_mut)]
        let mut all = vec![p, p.with_late_approval(true), Profile::row(p.form, 7, 10, 3).unwrap()];
        #[cfg(feature = "levers")]
        all.push(p.with_levers(31));
        all.iter().for_each(|p| _ = signs(World::dealt(p, Long::Whitened, Seeds::Run(3)).small(4), 3));
    }
}

#[test]
fn masks_may_wait_and_circuits_may_be_short() {
    let mut w = World::dealt(&Profile::row(Form::Three, 5, 7, 2).unwrap(), Long::Aes, Seeds::Run(4)).small(6);
    w.short = true;
    w.pace(1, 0);
    signs(w, 5);
}

#[test]
fn row_two_signs_among_nineteen() {
    let p = Profile::row(Form::Two, 13, 19, 6).unwrap();
    signs(World::ideal(&p, Seeds::Run(5), 0).small(4), 3);
}

/// The sums of Commit less the steps times x have the variances of the honest and the other members of a panel alike.
#[test]
fn the_noise_of_commit_has_its_widths() {
    for (form, hidden) in [(Form::Three, [2.6, 1.7]), (Form::Two, [3.1, 1.72])] {
        let p = Profile::row(form, 5, 7, 2).unwrap();
        let (mut w, q, mut sums) = (World::ideal(&p, Seeds::Run(6), 0).small(24), Q as f64, [0.0; 2]);
        w.fill(&mut Meter::new(7)).unwrap();
        let step = [0, 1].map(|a| p.scale(a) as f64 * q / (1 << p.ring(a)) as f64);
        for index in 0..24 {
            let kept = w.coordinator.kept(&Name { batch: w.seeds.get("digest", 0, 1), index }).unwrap();
            let (x, mu) = (&w.clear[0].x[index], &w.clear[0].mu[index]);
            let y: Vec<u32> = (0..1280).map(|i| ring::add(kept.e[i], mu[i] as u32)).collect();
            let (product, off) = (view::times(w.parties[0].group(), &y), |v: f64| v - q * (v / q).round());
            let low = |i: usize| kept.w[i] as f64 * q / 16384.0 - product[i] as f64;
            sums[0] += (0..1280).map(|i| off(y[i] as f64 - step[0] * x[i] as f64).powi(2)).sum::<f64>();
            sums[1] += (0..1536).map(|i| off(low(i) - step[1] * x[1280 + i] as f64).powi(2)).sum::<f64>();
        }
        let cuts = (p.panels[1] as f64 / 4f64.powi(p.digits as i32) + 4f64.powi(-14)) * q * q / 12.0;
        for (a, smooth, rest) in [(0, 32.0 * 1183.0 * 1183.0, 0.0), (1, 1200.0 * 1200.0, cuts)] {
            let share = p.panels[a] as f64 / (p.panels[a] - p.f) as f64;
            let want = (hidden[a] * step[a] * step[a] + smooth) * share + rest;
            let got = sums[a] / (24 * PLACES[a]) as f64;
            assert!((got / want - 1.0).abs() < 0.035, "{form:?} {a}: {got} {want}");
        }
    }
}

/// The trusted party draws nonces with the mean 0 and the variance of their tables, and coins with their tail.
#[test]
fn the_trusted_party_has_the_laws_of_the_tables() {
    use frazil::ideal::{circle, coin, nonce, variance};
    use frazil::profile::{CIRCLE, PLACES};
    #[allow(unused_mut)]
    let mut rows = vec![(Form::Three, 4, 1, 0), (Form::Two, 4, 1, 0), (Form::Two, 19, 6, 0)];
    #[cfg(feature = "levers")]
    rows.extend([(Form::Three, 4, 1, 1), (Form::Three, 4, 1, 3), (Form::Two, 4, 1, 3)]);
    for (form, n, f, levers) in rows {
        let (p, mut s) =
            (Profile::row(form, 2 * f + 1, n, f).unwrap(), seed_engine::hash::oracle("law", &[]));
        #[cfg(feature = "levers")]
        let p = p.with_levers(levers);
        let all: Vec<_> = (0..200).map(|_| nonce(&p, &mut s)).collect();
        for part in 0..2 {
            let x = || all.iter().flat_map(|x| &x[PLACES[0] * part..][..PLACES[part]]).map(|&x| x as f64);
            let (count, want) =
                (x().count() as f64, variance(&p, part) * if levers == 3 { 4.0 } else { 1.0 });
            assert!(x().sum::<f64>().abs() < 5.0 * (count * want).sqrt());
            assert!((x().map(|x| x * x).sum::<f64>() / count / want - 1.0).abs() < 0.015);
            assert!(levers != 3 || x().all(|x| x % 2.0 != 0.0));
            // The share of the values of the least size tells whole integers from half integers.
            let mass = |x: i32| (-(x * x) as f64 / (2.0 * want)).exp();
            let (least, step) = if levers == 3 { (1, 2) } else { (0, 1) };
            let share = mass(least) / (-30..31).map(|k| mass(step * k + least)).sum::<f64>();
            assert!((x().filter(|x| *x == least as f64).count() as f64 / count - share).abs() < 0.004);
        }
        let (low, count) = (CIRCLE - p.cell_bits(), 200_000);
        let coins: Vec<_> =
            (0..count).map(|_| coin(&p, &mut s)).map(|x| x.0 + ((x.1 as u64) << low)).collect();
        let last = (p.cells() - 1 - p.ahead()) as u64;
        for bit in 0..low {
            let ones = coins.iter().filter(|&&x| x >> bit & 1 == 1).count() as f64 / count as f64;
            let want = 1.0 / (1.0 + (circle(&p) * (1u64 << bit) as f64 / (1u64 << CIRCLE) as f64).exp());
            assert!((ones - want).abs() < 0.006, "{bit} {ones} {want}");
        }
        for at in
            [1u64 << (low - 6), 1 << (low - 1), 3 << (low - 1), 5 << low, (last / 2) << low, last << low]
        {
            let want = (-circle(&p) * at as f64 / (1u64 << CIRCLE) as f64).exp();
            let got = coins.iter().filter(|&&x| x >= at).count() as f64 / count as f64;
            assert!((got - want).abs() < 5.0 * (want * (1.0 - want) / count as f64).sqrt(), "{got} {want}");
        }
    }
}
