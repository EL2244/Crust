//! Each row signs over several pools, each set of four parties' key signs, and so do parties after a restart.
#[allow(dead_code)]
mod common;

use common::Run;
use common::keys::keygen;
use harness::seed::Seeds;
use harness::{Meter, Phase};
use ogive::{Abort, Form, Keeper, Plan, Signer, group};

fn signs(form: Form, row: u8, t: u8, n: usize, team: u16, set: u16, slots: usize) {
    let (mut meter, seeds) = (Meter::new(n), Seeds::Fixed("sign"));
    let w = keygen(&mut meter, form, row, t, n, team, seeds).unwrap();
    let mut run = Run::new(&mut meter, w, set, seeds).unwrap();
    let (plan, mut signed) = (Plan { places: 12, first: 5, later: 4, slots }, 0);
    for m in 0..3u8 {
        run.pool(&mut meter, 16, 32).unwrap();
        run.stock(&mut meter, 16).unwrap();
        signed += usize::from(run.sign(&mut meter, plan, b"ctx", &[m]).unwrap().is_some());
    }
    assert!(signed >= 2, "row {row}");
}

#[test]
fn three_signers_sign_on_each_row() {
    for row in 1..13 {
        let n = 3 + (usize::from(row) - 1) % 3;
        signs(Form::Three, row, 2 + row % 2, n, 0, [7, 14, 25][n - 3], 0);
    }
}

#[test]
fn two_pairs_sign_on_each_row() {
    for row in 13..17 {
        signs(Form::Pairs, row, 3, 4, 9, 15, 0);
        signs(Form::Slots, row, 4, 5, 0b10101, 0b11110, 4);
    }
}

#[test]
fn each_set_signs_and_a_restart_forgets_the_pools() {
    let (mut meter, seeds) = (Meter::new(4), Seeds::Fixed("sets"));
    let w = keygen(&mut meter, Form::Three, 5, 3, 4, 0, seeds).unwrap();
    let plan = Plan { places: 16, first: 6, later: 4, slots: 0 };
    let mut old: Option<[u8; 16]> = None;
    for (set, label) in [(7, "a"), (11, "b"), (13, "c"), (14, "d"), (7, "e")] {
        let again = common::keys::World {
            group: group(&w.description, &w.data).unwrap(),
            signers: w.seeds.iter().map(|s| Signer::recover(s, &w.description, &w.data).unwrap()).collect(),
            description: w.description.clone(),
            data: w.data.clone(),
            seeds: w.seeds.clone(),
        };
        let mut run = Run::new(&mut meter, again, set, Seeds::Fixed(label)).unwrap();
        let commit = |k: &mut Keeper, pool: [u8; 16]| k.commit(&[&pool[..], &[16, 0, 1]].concat()).map(drop);
        if let Some(pool) = old {
            assert!(run.ks.iter_mut().all(|k| commit(k, pool) == Err(Abort::Refused)));
        }
        run.pool(&mut meter, 32, 32).unwrap();
        run.stock(&mut meter, 16).unwrap();
        assert!(run.sign(&mut meter, plan, b"", b"m").unwrap().is_some());
        old = Some(run.pools[0]);
        assert_eq!(commit(&mut run.ks[set.trailing_zeros() as usize], run.pools[0]), Ok(()));
    }
}

#[test]
fn stock_that_a_message_waits_for_counts_as_online() {
    for waits in [false, true] {
        let (mut meter, seeds) = (Meter::new(4), Seeds::Fixed("waits"));
        let w = keygen(&mut meter, Form::Pairs, 13, 3, 4, 3, seeds).unwrap();
        let mut run = Run::new(&mut meter, w, 15, seeds).unwrap();
        let plan = Plan { places: 1, first: 1, later: 1, slots: 0 };
        assert_eq!(run.sign(&mut meter, plan, b"", b"m"), Ok(None));
        run.waits = waits;
        run.pool(&mut meter, 16, 0).unwrap();
        run.stock(&mut meter, 1).unwrap();
        let rounds = (meter.of(Phase::Offline).rounds, meter.of(Phase::Online).rounds);
        assert_eq!(rounds, if waits { (0, 3) } else { (3, 0) });
    }
}
