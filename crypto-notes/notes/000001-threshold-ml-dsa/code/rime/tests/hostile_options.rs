//! Altered messages cause no panic and no false signature with keys from seeds or estimates, in bound sessions, between two signers
//! in one round trip, with wanted attempts, and in a repair.
use harness::hostile::{Watch, campaign};
use harness::meter::all;
use harness::seed::Seeds;
use harness::{Meter, Phase, To};
use rime::{Options, Signer, Suite};

#[allow(dead_code)]
mod common;

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn keys_from_seeds_refuse_or_bear_each_change() {
    let run = |meter: &mut Meter, seeds| common::run(meter, Suite::Seeded65, 2, 3, 1, seeds);
    campaign(|| Meter::new(3), run).assert_clean();
}

#[test]
fn share_estimates_refuse_or_bear_each_change() {
    let run = |meter: &mut Meter, seeds| common::run(meter, Suite::Estimates65, 3, 5, 1, seeds);
    campaign(|| Meter::new(5), run).assert_clean();
}

fn bound(suite: Suite) {
    let run = |meter: &mut Meter, seeds| {
        let (data, mut parties) = common::keygen(meter, suite, true, 2, 3, seeds)?;
        common::sign(meter, &data, &mut parties, &[0, 2], 1, seeds)
    };
    campaign(|| Meter::new(3), run).assert_clean();
}

#[test]
fn bound_masked_sessions_refuse_or_bear_each_change() {
    bound(Suite::Masked65);
}

#[test]
fn bound_sessions_with_flags_refuse_or_bear_each_change() {
    bound(Suite::Flags65);
}

#[test]
fn the_order_for_two_signers_refuses_or_bears_each_change() {
    for (suite, bound) in [(Suite::Masked65, false), (Suite::Flags65, true)] {
        let (data, parties) =
            common::keygen(&mut Meter::new(3), suite, bound, 2, 3, Seeds::Fixed("key")).unwrap();
        campaign(
            || Meter::new(3),
            |meter, seeds| common::sign_pair(meter, &data, &parties, [0, 1], 1, seeds),
        )
        .assert_clean();
    }
}

#[test]
fn so_does_the_order_for_two_signers_in_the_open_form() {
    let (g, x) = common::open_key(2, 3, Seeds::Fixed("key"));
    campaign(|| Meter::new(3), |meter, seeds| common::open::pair(meter, &g, &x[0], &x[1], seeds))
        .assert_clean();
}

#[test]
fn wanted_attempts_refuse_or_bear_each_change() {
    let options = Options { bound: true, wanted: true, attempts: 12 };
    let key = common::keygen_with(&mut Meter::new(3), Suite::Masked65, options, 3, 3, Seeds::Fixed("key"));
    let (data, parties) = key.unwrap();
    let run = |meter: &mut Meter, seeds| common::first::sign(meter, &data, &parties, &[0, 1, 2], 1, seeds);
    campaign(|| Meter::new(3), run).assert_clean();
}

/// The acknowledgements, the key of the new device of party 2 on its way to the helpers, and their parcels.
#[test]
fn repair_refuses_or_bears_each_change() {
    let run = |meter: &mut Meter, seeds: Seeds| {
        let named = |e| format!("{e:?}");
        let (data, mut parties) = common::keygen(&mut Meter::new(3), Suite::Seeded65, false, 2, 3, seeds)?;
        let (d, seed) = (parties[1].description.clone(), seeds.get("new device", 1, 0));
        meter.begin(Phase::Reshare);
        let acks = meter.round(&[0, 1, 2], &mut parties, To::All(&[]), |i, p, _| {
            p.signer.as_ref().unwrap().acknowledge(&seeds.get("ack", i, 0))
        });
        let confirmed = rime::confirm(&d, &data, &all(acks).map_err(|e| format!("{e:?}"))?).map_err(named)?;
        let (gid, ek) = rime::repair_key(&seed, &d, &confirmed, 2).map_err(named)?;
        let parcels = meter.round(&[0, 2], &mut parties, To::All(&ek), |_, p, ek| {
            p.signer.as_ref().unwrap().repair_parcel(&gid, 2, ek)
        });
        let parcels = all(parcels).map_err(|e| format!("{e:?}"))?;
        let boxed = Signer::take_parcels(&seed, &d, &data, &gid, 2, &parcels).map_err(named)?;
        parties[1].signer = Some(Signer::recover_repaired(&seed, &d, &data, 2, &boxed).map_err(named)?);
        common::sign(&mut Meter::new(3), &data, &mut parties, &[0, 1], 1, seeds)
    };
    campaign(|| Meter::new(3), run).assert_clean();
}
