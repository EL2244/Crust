//! Altered messages cause no panic and no false signature.
mod common;

use common::{World, keys, listed};
use frazil::families;
use frazil::key::Share;
use frazil::profile::{Form, Profile};
use harness::hostile::{Watch, campaign};
use harness::{Meter, seed::Seeds};
use seed_engine::keys::{Keys, Long};

#[global_allocator]
static WATCH: Watch = Watch;

/// One stored key serves all runs of a campaign.
fn stored(p: &Profile) -> impl Fn(Seeds) -> World + Sync + use<> {
    let on = listed(p, Long::Aes, Seeds::Run(2));
    let mut m = Meter::new(p.n);
    m.begin(harness::meter::Phase::Keygen);
    let shares = keys::generate(&mut m, p, &on, Seeds::Run(2)).unwrap();
    let bytes: Vec<_> = shares.iter().zip(&on.0).map(|(s, k)| (s.encode(), k.encode())).collect();
    let family = families::covering(p);
    move |seeds| {
        let shares = bytes.iter().map(|b| Share::decode(&b.0).unwrap()).collect();
        let read = |b: &[u8]| family.as_ref().map_or_else(|| Keys::decode(b), |x| Keys::decode_on(x, b));
        let mut w = World::of(shares, bytes.iter().map(|b| read(&b.1).unwrap()).collect(), seeds, (0, 0));
        w.short = true;
        w.small(4)
    }
}

#[test]
fn batches_and_commit_refuse_or_bear_each_change() {
    for (form, n) in [(Form::Three, 4), (Form::Two, 4), (Form::Two, 3)] {
        let world = stored(&Profile::row(form, 3, n, 1).unwrap());
        let run = |m: &mut Meter, seeds| {
            let mut w = world(seeds);
            w.fill(m)?;
            w.sign(&mut Meter::new(n), w.signers(0), b"", b"m").map(drop)
        };
        campaign(|| Meter::new(n), run).assert_clean();
    }
}

#[test]
fn fixed_signers_refuse_or_bear_each_change() {
    let p = Profile::row(Form::Three, 5, 9, 3).unwrap();
    let (on, family) = (listed(&p, Long::Aes, Seeds::Run(1)), families::for_signers(&p, 31).unwrap());
    let mut m = Meter::new(9);
    m.begin(harness::meter::Phase::Keygen);
    let (shares, keys) = (keys::generate(&mut m, &p, &on, Seeds::Run(1)).unwrap(), on.0);
    let run = |m: &mut Meter, seeds| {
        let second = keys::set_up_beside(m, &keys, &family, seeds)?;
        let ends = keys::move_key(m, &shares, (&keys, &second), &family, (seeds, 0), &mut |_, _| {})?.0;
        ends.into_iter().try_for_each(|x| x.map(drop))
    };
    campaign(|| Meter::new(9), run).assert_clean();
    for form in [Form::Three, Form::Two] {
        let world = stored(&Profile::row(form, 5, 9, 3).unwrap());
        let run = |m: &mut Meter, seeds| {
            let mut w = world(seeds).small(3);
            w.sign(m, w.signers(0), b"", b"m").map(drop)
        };
        campaign(|| Meter::new(9), run).assert_clean();
    }
}

#[test]
#[ignore = "each case takes a batch among nine, so a short run shows little"]
fn free_signers_on_a_covering_refuse_or_bear_each_change() {
    for form in [Form::Three, Form::Two] {
        let world = stored(&Profile::row(form, 7, 9, 3).unwrap());
        let run = |m: &mut Meter, seeds| {
            let mut w = world(seeds).small(3);
            w.sign(m, w.signers(4), b"", b"m").map(drop)
        };
        campaign(|| Meter::new(9), run).assert_clean();
    }
}

/// Their lists alone, under two sets of signers, on batches of the trusted party.
#[test]
#[cfg(feature = "lab")]
fn lists_on_a_covering_refuse_or_bear_each_change() {
    for form in [Form::Three, Form::Two] {
        let p = Profile::row(form, 7, 9, 3).unwrap();
        let run = |m: &mut Meter, seeds| {
            let mut w = World { seeds, last: 1, ..World::ideal(&p, Seeds::Run(2), 0).small(9) };
            w.pace(1, 1);
            w.fill(&mut Meter::new(9))?;
            (0..2).try_for_each(|i| w.sign(m, w.signers(4 * i), b"", b"m").map(drop))
        };
        campaign(|| Meter::new(9), run).assert_clean();
    }
}

#[test]
#[cfg(feature = "sealed")]
fn sealed_keys_refuse_or_bear_each_change() {
    use frazil::sealed::Guards::{All, Signers};
    for (form, n, guards) in [(Form::Three, 4, Signers(0)), (Form::Two, 3, All)] {
        let (p, mut m) = (Profile::row(form, 3, n, 1).unwrap().with_guards(guards), Meter::new(n));
        let (mut keys, kems) = listed(&p, Long::Aes, Seeds::Run(1));
        m.begin(harness::meter::Phase::Keygen);
        let shares = keys::generate_sealed(&mut m, &p, (&mut keys, &kems), Seeds::Run(1)).unwrap();
        let run = |m: &mut Meter, seeds, ahead: bool| {
            let stored = shares.iter().map(|s| Share::decode(&s.encode()).unwrap()).collect();
            let mut w = World::of(stored, keys.iter().map(keys::again).collect(), seeds, (0, 0)).small(8);
            let mut other = Meter::new(n);
            (w.short, w.last) = (true, 1);
            w.pace(2, 1);
            w.fill(if ahead { m } else { &mut other })?;
            w.sign(if ahead { &mut other } else { m }, w.signers(0), b"", b"m").map(drop)
        };
        campaign(|| Meter::new(n), |m, seeds| run(m, seeds, true)).assert_clean();
        campaign(|| Meter::new(n), |m, seeds| run(m, seeds, false)).assert_clean();
    }
}

#[test]
fn signing_refuses_or_bears_each_change() {
    for (form, late) in [(Form::Three, false), (Form::Two, false), (Form::Three, true), (Form::Two, true)] {
        let world = stored(&Profile::row(form, 3, 4, 1).unwrap().with_late_approval(late));
        let run = |m: &mut Meter, seeds| {
            let mut w = world(seeds);
            w.size = 8;
            w.pace(2, 1);
            w.fill(&mut Meter::new(4))?;
            w.last = 1;
            (0..2).try_for_each(|i| w.sign(m, w.signers(i), b"", b"m").map(drop))
        };
        campaign(|| Meter::new(4), run).assert_clean();
    }
}

#[test]
#[cfg(feature = "levers")]
fn the_index_first_refuses_or_bears_each_change() {
    for form in [Form::Three, Form::Two] {
        let world = stored(&Profile::row(form, 3, 4, 1).unwrap().with_levers(frazil::levers::INDEX));
        let run = |m: &mut Meter, seeds| {
            let mut w = world(seeds).index_first();
            w.size = 8;
            w.pace(2, 1);
            w.fill(&mut Meter::new(4))?;
            w.last = 1;
            (0..2).try_for_each(|i| w.sign(m, w.signers(i), b"", b"m").map(drop))
        };
        campaign(|| Meter::new(4), run).assert_clean();
    }
}

#[test]
#[cfg(feature = "levers")]
fn batches_with_levers_refuse_or_bear_each_change() {
    for (form, n) in [(Form::Three, 4), (Form::Two, 3)] {
        let world = stored(&Profile::row(form, 3, n, 1).unwrap().with_all_levers());
        let run = |m: &mut Meter, seeds| {
            let mut w = world(seeds).small(1);
            (w.short, w.last) = (false, 24);
            w.fill(m)?;
            w.sign(&mut Meter::new(n), w.signers(0), b"", b"m").map(drop)
        };
        campaign(|| Meter::new(n), run).assert_clean();
    }
}
