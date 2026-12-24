//! A second list holds the keys of a party at its place, and its group names the kid of the first list's key. An
//! approval for the second list does not serve this key, in any form, and the approval for the first one then does.
#[allow(dead_code)]
#[path = "common/ahead_rig.rs"]
mod ahead_rig;
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
mod dealt_support;
use common::keys::{self, Made};
use common::rig::{ACTIVE, CTX, MSG, SIGNERS, World};
use common::{ahead, approval, dealt};
use glaze_helped::Abort::Refused;
use glaze_helped::key::Outside;
use glaze_helped::keygen;
use glaze_helped::rows::{Kind, Plan, find};
use harness::Meter;
use harness::seed::Seeds;

const SEEDS: Seeds = Seeds::Fixed("lists");
const ALL: [usize; 5] = [0, 1, 2, 3, 4];

/// A generated key, the did of its description, and that of a list in which party i stands among strangers.
fn made(plan: &Plan, i: usize) -> (Made, [[u8; 64]; 2]) {
    let n = plan.row().base.n;
    let enrol = |j| keygen::enrol(&SEEDS.get(if j == i { "party" } else { "stranger" }, j, 0));
    let other = keygen::describe(plan, &Vec::from_iter((0..n).map(enrol))).unwrap();
    let made = keys::generated(&mut Meter::new(n), plan, SEEDS);
    let own = keygen::digest(&made.description);
    (made, [own, keygen::digest(&other)])
}

#[test]
fn with_helpers_online() {
    let (made, [own, other]) = made(&keys::plan(&find(Kind::Ramp, false, 5, 3).unwrap()), 0);
    let mut run = Box::leak(Box::new(World::on(made.stores, &ALL, &[], &[0, 1, 3]))).passing();
    let (each, mut word) = (run.before_reveal(0).1, approval(&made.group, &ALL, 0, CTX, MSG));
    for (did, end) in [(other, Some(Refused)), (own, None)] {
        word.did = did;
        assert_eq!(run.at(0).approve(&each[0], &word).err(), end);
    }
}

#[test]
fn from_outside() {
    let (made, [own, other]) = made(&keys::plan(&find(Kind::Teams, false, 25, 6).unwrap()), 3);
    let keepers = made.group.places(&SIGNERS, &ACTIVE).unwrap()[..5].iter().map(|i| 1u64 << i).sum::<u64>();
    for (did, end) in [(other, Some(Refused)), (own, None)] {
        let word = Outside { did, kid: made.named[3].1, party: 3, ctx: CTX.to_vec(), message: MSG.to_vec() };
        assert_eq!(made.stores[3].approve(&keepers.to_le_bytes(), &word).err(), end);
    }
}

#[test]
fn with_helpers_ahead() {
    use ahead_rig::{CTX, MSG, Rig, SET, SIGNERS, Step, shape};
    let (made, [own, other]) =
        made(&Plan::ahead(&find(Kind::Ramp, false, 5, 3).unwrap(), 3, &[]).unwrap(), 1);
    for coin in [false, true] {
        let mut rig = Rig::on(&keys::keys(&made.stores, &SET, &SIGNERS), shape(coin), SEEDS);
        rig.until(Step::Reveal).unwrap();
        let mut word = ahead::approval(&rig.keys[0], 1, CTX, MSG);
        for (did, end) in [(other, Some(Refused)), (own, None)] {
            word.did = did;
            assert_eq!(rig.pools[0].approve(&rig.asks[0], &word).err(), end);
        }
    }
}

#[test]
fn on_dealt_masks() {
    use dealt_support::{CTX, MSG, Rig};
    let (made, [own, other]) = made(&dealt::plan(5, 11, 1), 0);
    let mut rig = Rig::passing(dealt::keys(&made.stores).unwrap().leak());
    let (each, mut word) = (rig.before_reveal(0).1, approval(&made.group, &ALL, 0, CTX, MSG));
    for (did, end) in [(other, Some(Refused)), (own, None)] {
        word.did = did;
        assert_eq!(rig.pools[0].approve(&each[0], &word).err(), end);
    }
}
