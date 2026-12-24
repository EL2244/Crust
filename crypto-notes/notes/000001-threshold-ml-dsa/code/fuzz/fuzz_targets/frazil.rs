//! Frazil's profiles, orders, groups and stored shares, and the stored keys of the seed engine, plain and sealed.
//! Anything a call reads must be what it would write.
#![no_main]
#![allow(dead_code, unexpected_cfgs)]
#[path = "../../frazil/tests/common/mod.rs"]
mod common;

use common::{keys, listed};
use frazil::items::Order;
use frazil::key::{Group, Share};
use frazil::profile::{Form, Profile};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::sealed::{Process, load};

type State = ([Profile; 2], [Keys; 2]);

fn valid() -> (State, Vec<Vec<u8>>) {
    let (seeds, mut all) = (Seeds::Fixed("fuzz"), Vec::new());
    let rows = [Form::Three, Form::Two].map(|form| Profile::row(form, 3, 4, 1).unwrap());
    let held = rows.map(|p| {
        let (mut on, mut meter) = (listed(&p, Long::Aes, Seeds::Run(all.len() as u64)), Meter::new(4));
        meter.begin(Phase::Keygen);
        let share = keys::generate(&mut meter, &p, &on, seeds).unwrap().remove(0);
        let order = Order { attempts: 4, kits: 0, coins: 1, short: true, turn: 0 };
        all.extend([p.encode().to_vec(), order.encode(), share.group().encode(), share.encode().to_vec()]);
        all.push(on.0[0].encode().to_vec());
        on.0.remove(0)
    });
    let terms = Terms { n: 4, f: 1, holders: [7; 64], long: Long::Aes, slots: 2 };
    all.push(keys::set_up_sealed(&mut Meter::new(4), &terms, seeds).unwrap().0[0].encode().to_vec());
    ((rows, held), all)
}

fn test((rows, held): &State, all: &[Vec<u8>], k: usize, b: Vec<u8>) {
    // Stored keys end in a digest, so only honest bytes pass.
    let known = if all.contains(&b) { b.clone() } else { Vec::new() };
    let again = match k % 5 {
        _ if k == 10 => load(&b, &mut Process::new(&keys::BUILD)).ok().map(|_| known),
        0 => Profile::decode(&b).map(|x| x.encode().to_vec()),
        1 => Order::decode(&rows[k / 5], &b).ok().map(|x| x.encode()),
        2 => Group::decode(&b).ok().map(|x| x.encode()),
        3 => {
            let share = Share::decode(&b).ok();
            assert_eq!(share.as_ref().is_some_and(|x| x.fits(&held[k / 5])), b == all[k]);
            share.map(|x| x.encode().to_vec())
        }
        _ => Keys::decode(&b).ok().map(|_| known),
    };
    assert!(again.as_ref().is_none_or(|again| *again == b));
    assert!(again.is_some() || b != all[k]);
}

crates_fuzz::target!(valid, test);
