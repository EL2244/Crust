//! Altered messages cause no panic and no false signature.
#[allow(dead_code)]
mod common;

use common::{Fail, World};
use harness::hostile::{Watch, campaign};
use harness::{Meter, seed::Seeds};
use nunatak_cores::profile::{Form, Profile};
use seed_engine::keys::Long;

#[global_allocator]
static WATCH: Watch = Watch;

fn run(m: &mut Meter, seeds: Seeds, form: Form, ideal: bool) -> Result<(), Fail> {
    let mut world = World::dealt(&Profile::row(form, 1, 3, 3).unwrap(), Long::Aes, seeds);
    #[cfg(feature = "lab")]
    if ideal {
        world.ideal = Some(Default::default());
    }
    for message in 0..1 + ideal as u8 {
        world.sign(m, b"", &[message], if ideal { 6 } else { 2 })?;
    }
    Ok(())
}

#[test]
fn real_batches_refuse_or_bear_each_change() {
    for form in [Form::Exact, Form::Coarse] {
        campaign(|| Meter::new(3), |m, seeds| run(m, seeds, form, false)).assert_clean();
    }
}

/// On the trusted party in place of batches.
#[cfg(feature = "lab")]
#[test]
fn signing_refuses_or_bears_each_change() {
    for form in [Form::Exact, Form::Coarse] {
        campaign(|| Meter::new(3), |m, seeds| run(m, seeds, form, true)).assert_clean();
    }
}

#[test]
fn slots_and_turns_refuse_or_bear_each_change() {
    let p = Profile::packed(Form::Exact, 2, 3).unwrap().approved_by(2).unwrap();
    let run = |m: &mut Meter, seeds| {
        let mut world = World::dealt(&p, Long::Aes, seeds);
        world.take_turn(0);
        world.sign(m, b"", b"m", 2).map(|_| ())
    };
    campaign(|| Meter::new(7), run).assert_clean();
}

#[cfg(feature = "sealed")]
#[test]
fn the_sealed_form_refuses_or_bears_each_change() {
    for form in [Form::Exact, Form::Coarse] {
        let p = Profile::row(form, 1, 3, 3).unwrap().with_seals();
        let run = |m: &mut Meter, seeds| World::dealt(&p, Long::Aes, seeds).sign(m, b"", b"m", 2).map(|_| ());
        campaign(|| Meter::new(3), run).assert_clean();
    }
    for p in [Profile::row(Form::Exact, 1, 3, 3), Profile::packed(Form::Exact, 2, 3)] {
        let p = p.unwrap().with_seals();
        let run = |m: &mut Meter, seeds| {
            let record = common::record::Record::dealt(p.n);
            let keys = record.deal(&common::terms(&p, Long::Aes), &[1; 64]);
            m.begin(harness::meter::Phase::Keygen);
            common::sealed::generate(m, &p, (common::sealed::attach(keys, seeds), &record), seeds).map(|_| ())
        };
        campaign(|| Meter::new(p.n), run).assert_clean();
    }
}
