//! The sealed form: signing and refusals.
#[allow(dead_code)]
mod common;

use common::World;
use common::record::{DEALER, Record};
use common::sealed::attach;
use harness::{Meter, seed::Seeds};
use nunatak_cores::key::{GROUP_BYTES, profile_of};
use nunatak_cores::keygen::sealed::Maker;
use nunatak_cores::keygen::{Host, Keygen};
use nunatak_cores::profile::{Form, Profile};
use nunatak_cores::{Abort, Party, import};
use seed_engine::hash;
use seed_engine::keys::{Keys, Long};
use seed_engine::sealed::load;

const SEEDS: Seeds = Seeds::Fixed("sealed");

fn row(form: Form, f: usize) -> Profile {
    Profile::row(form, f, 2 * f + 1, 3).unwrap().with_seals()
}

fn dealt(p: &Profile) -> Vec<Keys> {
    Record::dealt(p.n).deal(&common::terms(p, Long::Aes), &[1; 64])
}

#[test]
fn it_signs_on_generated_and_imported_keys() {
    let slots = |form, f, a| Profile::packed(form, f, 3).unwrap().approved_by(a).unwrap().with_seals();
    let turns = row(Form::Coarse, 2).approved_by(2).unwrap();
    let spare = Profile::row(Form::Exact, 1, 4, 6).unwrap().with_seals();
    let all = [row(Form::Exact, 1), row(Form::Coarse, 4), spare, turns, slots(Form::Exact, 2, 0)];
    for (p, made) in all.into_iter().chain([slots(Form::Coarse, 3, 3)]).flat_map(|p| [(p, true), (p, false)])
    {
        let mut m = Meter::new(p.n);
        let mut w = if made {
            World::generated(&mut m, &p, Long::Aes, SEEDS).unwrap()
        } else {
            World::dealt(&p, Long::Keccak, SEEDS)
        };
        w.take_turn(1);
        (0..2).for_each(|i| drop(w.sign(&mut m, b"ctx", &[i], 6).unwrap()));
    }
}

#[test]
fn the_flag_has_its_bit() {
    let p = row(Form::Coarse, 2).approved_by(2).unwrap();
    assert!(p.sealed && p.encode() == [128 | 5, 34, 5, 3] && profile_of(&p.encode()) == Ok(p));
    assert_eq!(profile_of(&[128 | 64, 34, 5, 3]), Err(Abort::Order));
}

#[test]
fn profile_and_keys_have_one_form() {
    let (p, from, record) = (row(Form::Exact, 1), Some(DEALER), Record::dealt(3));
    let (plain, one) = (Profile { sealed: false, ..p }, |k: Vec<Keys>| k.into_iter().next().unwrap());
    let sealed = || attach(dealt(&p), SEEDS);
    let new = |p, k: &Keys| Keygen::new(p, record.with(k), &[0; 96]).err();
    assert_eq!(new(&plain, &dealt(&p)[0]), None);
    let wrong = [new(&p, &dealt(&p)[0]), new(&plain, &sealed()[0]), new(&p, &sealed()[0])];
    assert_eq!(wrong, [Some(Abort::Order); 3]);
    let start = |p, k, from| Maker::new(one(k)).start(p, (from, &record.kems), &[0; 64]).err();
    assert_eq!(start(&p, sealed(), from), None);
    let wrong = [start(&p, dealt(&p), from), start(&plain, sealed(), from), start(&p, sealed(), None)];
    assert_eq!(wrong, [Some(Abort::Order); 3]);
    // The caller's record names another dealer, other holders, or these in another order.
    assert_eq!(start(&p, sealed(), Some(&[6; 32])), Some(Abort::Order));
    let (more, turned) = (Record::dealt(4).kems, record.kems.iter().rev().cloned().collect::<Vec<_>>());
    for kems in [&more[1..], &more[..], &more[..2], &turned] {
        assert_eq!(Maker::new(one(sealed())).start(&p, (from, kems), &[0; 64]).err(), Some(Abort::Order));
    }
    let deal = |p, k: &[Keys]| common::deal::deal(p, (k, &record), &[2; 32], &[3; 64]);
    assert_eq!([deal(&p, &dealt(&p)).err(), deal(&plain, &sealed()).err()], [Some(Abort::Order); 2]);
    let share = || deal(&p, &sealed()).unwrap().remove(0);
    assert!(Party::new(share(), one(sealed())).is_ok() && Party::new(share(), one(dealt(&p))).is_err());
    // Another lasting key gives other keys, and another build the same ones.
    assert!(Party::new(share(), one(attach(dealt(&p), Seeds::Fixed("other")))).is_err());
    assert!(
        Party::new(
            share(),
            load(&sealed()[0].encode(), &mut seed_engine::sealed::Process::new(&[0; 64])).unwrap()
        )
        .is_ok()
    );
}

#[test]
fn a_share_takes_no_bytes_of_its_own() {
    for (sealed, p) in [(true, row(Form::Exact, 1)), (false, Profile::row(Form::Exact, 1, 3, 3).unwrap())] {
        let keys = if sealed { attach(dealt(&p), SEEDS) } else { dealt(&p) };
        let (mut pk, mut sk) = (vec![0; 1952], vec![0; 4032]);
        assert!(mldsa::keygen(mldsa::Set::MlDsa65, &[4; 32], &mut pk, &mut sk));
        let record = Record::dealt(3);
        let names = (&record.kems[..], &[9; 64], &keys[0].name);
        let all = import::split(&p, &keys[0].terms, names, &import::keep(&sk), &[6; 64]).unwrap();
        let take = |b| import::take(&p, (&[9; 64], &[]), record.with(&keys[0]), &pk, &all[0], &[b; 32]);
        assert_eq!(take(0).unwrap().encode() == take(1).unwrap().encode(), sealed);
    }
}

#[test]
fn a_maker_runs_again_on_the_same_bytes_under_another_salt() {
    let p = row(Form::Exact, 1);
    let mut maker = Maker::new(attach(dealt(&p), SEEDS).remove(0));
    assert_eq!(
        (maker.step(&[]).err(), maker.finish(&[], &[]).err()),
        (Some(Abort::Order), Some(Abort::Order))
    );
    let mut start = || maker.start(&p, Record::dealt(3).names(), &[0; 64]).unwrap();
    assert!(start() != start());
}

#[test]
fn the_own_key_comes_from_the_keys() {
    let p = row(Form::Exact, 1);
    let record = Record::dealt(3);
    let imported = common::deal::deal(&p, (&attach(dealt(&p), SEEDS), &record), &[2; 32], &[3; 64]).unwrap();
    let (made, keys) =
        common::sealed::generate(&mut Meter::new(3), &p, (attach(dealt(&p), SEEDS), &record), SEEDS).unwrap();
    for (share, keys) in imported.iter().chain(&made).zip(keys.iter().cycle()) {
        let b = share.encode();
        let named =
            hash::digest("nunatak-cores/share", &[&b[..GROUP_BYTES], &b[GROUP_BYTES + 33..b.len() - 129]]);
        assert!(b[GROUP_BYTES + 1..GROUP_BYTES + 33] == keys.own(&named).unwrap()[..] && share.fits(keys));
    }
}

#[test]
fn a_maker_gives_no_share_under_a_held_name() {
    let p = row(Form::Exact, 1);
    let run = |held: &[[u8; 64]]| {
        let keys = attach(dealt(&p), SEEDS);
        let mut host = Host::new(&p, &keys[0].terms, &keys[0].name).unwrap();
        let mut all: Vec<_> = keys.into_iter().map(Maker::new).collect();
        let mut sent: Vec<_> =
            all.iter_mut().map(|x| x.start(&p, Record::dealt(3).names(), &[0; 64]).unwrap()).collect();
        while !all[0].waits_for_verdict() {
            let replies = host.round(&sent).unwrap();
            sent = all.iter_mut().zip(&replies).map(|(x, r)| x.step(r).unwrap()).collect();
        }
        all[0].finish(held, &host.round(&sent).unwrap()[0]).map(|s| s.group().kid)
    };
    let kid = run(&[]).unwrap();
    assert_eq!((run(&[[0; 64]]), run(&[[0; 64], kid])), (Ok(kid), Err(Abort::Used)));
}
