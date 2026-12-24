//! The build without the feature sealed refuses sealed keys, which an engine with this feature can hand to it.
#![cfg(not(feature = "sealed"))]
#[allow(dead_code)]
mod common;

use common::record::Record;
use nunatak_cores::keygen::Keygen;
use nunatak_cores::profile::{Form, Profile};
use nunatak_cores::{Abort, Party};
use seed_engine::keys::Long;
use seed_engine::sealed::{Process, attach};

#[test]
fn sealed_keys_are_refused() {
    let (p, record) = (Profile::row(Form::Exact, 1, 3, 3).unwrap(), Record::dealt(3));
    let plain = || record.deal(&common::terms(&p, Long::Aes), &[1; 64]);
    let seal = |k| attach(k, &[4; 32], &mut Process::new(&[0; 64])).unwrap();
    let sealed = || plain().into_iter().map(seal).collect::<Vec<_>>();
    let deal = |keys: &[_]| common::deal::deal(&p, (keys, &record), &[2; 32], &[3; 64]);
    for (mut keys, end) in [(plain(), None), (sealed(), Some(Abort::Order))] {
        assert_eq!(Keygen::new(&p, record.with(&keys[0]), &[5; 96]).err(), end);
        assert_eq!(deal(&keys).err(), end);
        let share = deal(&plain()).unwrap().remove(0);
        assert_eq!(share.report(&keys[0]).is_none(), end.is_some());
        assert_eq!(Party::new(share, keys.remove(0)).err(), end);
    }
}
