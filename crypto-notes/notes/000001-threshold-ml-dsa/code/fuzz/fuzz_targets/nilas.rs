//! Nilas's lists, certificates and statements, and the credentials of a root. A key is certified only by honest bytes.
#![no_main]
#[path = "../../nilas/tests/common/mod.rs"]
mod common;

use common::{DOMAIN, World};
use harness::Meter;
use harness::seed::Seeds;
use nilas::certificate::{Identity, Terms, check, statement};
use nilas::list::{Group, List};
use nilas::party::Statement;
use nilas::suite::SET;
use nilas_root::{Approver, Policy, plain, x509};

type State = (World, Identity);

fn valid() -> (State, Vec<Vec<u8>>) {
    let mut world = World::new(SET, 2, 3, Seeds::Fixed("fuzz"));
    let live = world.keygen(&mut Meter::new(3), &[0, 2]).unwrap();
    let root = Identity::from_seed(SET, &[3; 32]).unwrap();
    let string = plain::string(&check(world.group.list(), &live.certificate).unwrap());
    let signature = root.sign(&plain::CONTEXT, &string, &[4; 32]).unwrap();
    let said = statement(world.group.list(), &[1, 3], live.key.public_key(), &world.terms);
    let all = [
        world.list.clone(),
        live.certificate,
        said,
        world.terms.encode(),
        plain::credential(&string, &signature),
    ];
    ((world, root), all.into())
}

fn test((world, root): &State, all: &[Vec<u8>], k: usize, bytes: Vec<u8>) {
    let same = bytes == all[k];
    match k {
        0 => {
            let list = List::decode(&bytes);
            assert!(
                list.is_ok() || Group::new(&bytes, &DOMAIN).is_err() && Group::of(&bytes, &DOMAIN).is_err()
            );
            assert_eq!(list.is_ok_and(|list| check(&list, &all[1]).is_ok()), same);
        }
        1 => {
            assert_eq!(check(world.group.list(), &bytes).is_ok(), same);
            let approver =
                Approver::new(&world.list, Policy { longest: 100, skew: 50, suffix: vec![] }).unwrap();
            let anchor = x509::Anchor::new(SET, root.public_key()).unwrap();
            assert!(
                approver.plain(&bytes, 150).is_ok() == same
                    && (same || approver.x509(&anchor, &bytes, 150).is_err())
            );
        }
        2 => assert!(Statement::load(&world.group, 1, &bytes).is_ok() || !same),
        3 => assert!(Terms::decode(&bytes, 0).map_or(!same, |(terms, end)| terms.encode() == bytes[..end])),
        _ => assert_eq!(plain::check(SET, root.public_key(), &bytes).is_ok(), same),
    }
}

crates_fuzz::target!(valid, test);
