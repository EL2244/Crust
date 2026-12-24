//! A build without the feature sealed refuses the sealed keys of an engine that has it.
#![cfg(not(feature = "sealed"))]
mod common;

use common::OWNER;
use common::keys::{self, BUILD, Record};
use harness::{Meter, seed::Seeds};
use seed_engine::hash;
use seed_engine::keys::{Long, Terms};
use seed_engine::sealed::Process;
use seed_engine::setup::Setup;
use yedoma::import::{keep, split, take};
use yedoma::key::Share;
use yedoma::keygen::Keygen;
use yedoma::profile::Profile;
use yedoma::{Abort, Party};

#[test]
fn sealed_keys_are_refused() {
    let (p, seeds, (pk, sk)) = (Profile::least(1), Seeds::Run(0), common::stock_key(&[1; 32]));
    let (terms, record) = (common::terms(&p, Long::Aes), Record::run(3, seeds));
    let sealed = |t: &Terms, j: usize, kems: &[Vec<u8>], own: &[u8; 64], fresh: &[u8; 64]| {
        Setup::sealed(t, j, kems, own, (&seeds.get("lasting", j, 0), &mut Process::new(&BUILD)), fresh)
    };
    let sets = [
        keys::set_up(&mut Meter::new(3), &terms, seeds),
        keys::set_up_by(&mut Meter::new(3), &terms, seeds, &sealed).map(|x| x.0),
    ];
    let mut stored = Vec::new();
    for (i, mut set) in sets.map(Result::unwrap).into_iter().enumerate() {
        let (own, want) = (set.remove(0), (i == 1).then_some(Abort::Order));
        assert_eq!(own.sealed(), i == 1);
        assert_eq!(Keygen::new(&p, record.with(&own), &[1; 64]).err(), want);
        let dealt = split(&p, &own.terms, (&record.kems, OWNER, &own.name), &keep(&sk), &[2; 64]).unwrap();
        let taken = take(&p, (OWNER, &[]), record.with(&own), &pk, &dealt[0]);
        assert_eq!(taken.as_ref().err().copied(), want);
        if let Ok(share) = taken {
            stored = share.encode().to_vec();
        }
        // The share of the plain set-up, bound to these keys by a writer of the store.
        let body = stored.len() - 64;
        let bound = hash::digest("yedoma/keys", &[&stored[..body], &own.digest()[..]]);
        stored[body..].copy_from_slice(&bound);
        let share = Share::decode(&stored).unwrap();
        assert_eq!((share.fits(&own), share.report(&own).is_some()), (i == 0, i == 0));
        assert_eq!(Party::new(share, own).err(), want);
    }
}
