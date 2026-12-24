//! Altered messages cause no panic and no false signature.
mod common;

use common::{World, generate, set_up};
use harness::hostile::{Watch, campaign};
use harness::meter::Phase;
use harness::{Meter, seed::Seeds};
use outside_tables::coordinator::Schedule;
use outside_tables::key::Share;
use outside_tables::pairs::Pairs;
use outside_tables::profile::Profile;
use seed_engine::keys::{Keys, Long};

#[global_allocator]
static WATCH: Watch = Watch;

/// One stored key serves all runs of a campaign.
fn stored(p: Profile) -> impl Fn(Seeds) -> World + Sync {
    let mut m = Meter::new(p.parties());
    let (pairs, keys) = set_up(&mut m, &p, Long::Aes, Seeds::Run(1)).unwrap();
    let (shares, told) =
        (0..8).find_map(|run| generate(&mut m, (&pairs, &keys), (Seeds::Run(1), run)).ok()).unwrap();
    let bytes: Vec<_> = shares.iter().zip(&keys).map(|(s, k)| (s.encode(), k.encode())).collect();
    let pairs: Vec<_> = pairs.iter().map(Pairs::encode).collect();
    move |seeds| {
        let shares = bytes.iter().map(|b| Share::decode(&p, &b.0).unwrap()).collect();
        let keys = bytes.iter().map(|b| Keys::decode(&b.1).unwrap()).collect();
        let pairs: Vec<_> = pairs.iter().map(|b| Pairs::decode(b).unwrap()).collect();
        let mut w = World::of((shares, &told), keys, &pairs, seeds).small(4);
        w.short = true;
        w
    }
}

#[test]
fn pair_keys_and_key_generation_refuse_or_bear_each_change() {
    let p = Profile::row(3, 1, 2, 2).unwrap();
    let run = |m: &mut Meter, seeds| {
        let (pairs, keys) = set_up(m, &p, Long::Aes, seeds)?;
        generate(m, (&pairs, &keys), (seeds, 0)).map(drop)
    };
    let report = campaign(|| Meter::new(5), run);
    report.assert_clean();
    // Only the empty messages that start a run may change. Pair keys, set-up and key generation start at these steps.
    let start = |line: &String| {
        let first = [0, 4, 9].iter().any(|step| line.contains(&format!("step: {step},")));
        first && line.contains("from_party: false }, 0 bytes,")
    };
    assert!(report.borne.iter().all(start), "{:?}", report.borne);
}

#[test]
fn enrolment_batches_and_take_refuse_or_bear_each_change() {
    for m in [4, 3] {
        let world = stored(Profile::row(m, 1, 3, 2).unwrap());
        let run = |meter: &mut Meter, seeds| {
            let mut w = world(seeds);
            let signers = w.signers(0);
            meter.begin(Phase::Offline);
            w.enrol(meter, signers)?;
            let order = w.coordinator.order(signers, w.size, true).unwrap();
            w.batch(meter, &order)?;
            w.last = 3;
            w.sign(&mut Meter::new(m + 3), signers, b"m").map(drop)
        };
        campaign(|| Meter::new(m + 3), run).assert_clean();
    }
}

#[test]
fn signing_refuses_or_bears_each_change() {
    for (width, early) in [(2, false), (0, true)] {
        let world = stored(Profile::row(4, 1, 3, 3).unwrap());
        let run = |meter: &mut Meter, seeds| {
            let (mut w, mut ahead) = (world(seeds), Meter::new(7));
            let signers = w.signers(0);
            w.coordinator.reschedule(Schedule { width, early, length: 4, least: 1 }).unwrap();
            ahead.begin(Phase::Offline);
            w.enrol(&mut ahead, signers)?;
            let order = w.coordinator.order(signers, 8, true).unwrap();
            w.batch(&mut ahead, &order)?;
            w.last = 1;
            (0..2).try_for_each(|_| w.sign(meter, signers, b"m").map(drop))
        };
        campaign(|| Meter::new(7), run).assert_clean();
    }
}
