//! A build without the feature sealed refuses the sealed keys of the engine under it.
#![cfg(not(feature = "sealed"))]
mod common;

use common::keys::{self, BUILD, Record};
use harness::seed::Seeds;
use seed_engine::hash;
use seed_engine::keys::Long;
use seed_engine::sealed::{Process, attach};
use serac::key::Share;
use serac::keygen::Keygen;
use serac::profile::Profile;
use serac::{Abort, Party, dealer};

#[test]
fn sealed_keys_are_refused() {
    let (p, seeds, record) = (Profile::row(2, 3, 1, 2).unwrap(), Seeds::Run(0), Record::dealt(3));
    let plain = || keys::set_up(&p, Long::Aes, seeds).remove(0);
    let sealed = attach(plain(), &[1; 32], &mut Process::new(&BUILD)).unwrap();
    let deal = |i| dealer::deal(&p, &sealed.terms, &record.kems, (&sealed.name, &[9; 64]), &[i; 64]).ok();
    let string = (1..).find_map(deal).unwrap().remove(0);
    let mut stored =
        dealer::take(&record.known(&p), &[], &plain(), &string, &[2; 32]).unwrap().encode().to_vec();
    for (own, want) in [(plain(), None), (sealed, Some(Abort::Order))] {
        assert_eq!(Keygen::new(&p, record.with(&own), &[1; 64], &[2; 32]).err(), want);
        assert_eq!(dealer::take(&record.known(&p), &[], &own, &string, &[2; 32]).err(), want);
        // The share of the plain keys, bound to these keys by a writer of the store.
        let body = stored.len() - 64;
        let bound = hash::digest("serac/keys", &[&stored[..body], &own.digest()[..]]);
        stored[body..].copy_from_slice(&bound);
        let share = Share::decode(&stored).unwrap();
        assert_eq!([share.fits(&own), share.report(&own).is_some()], [want.is_none(); 2]);
        assert_eq!(Party::new(share, own).err(), want);
    }
}
