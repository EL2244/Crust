//! Altered messages cause no panic and no false signature: five signers, a whole pool on stores of the small form,
//! and one block that passes the window.
#[allow(dead_code)]
mod common;
#[path = "cases/hostile_setup.rs"]
mod setup;
use common::base::keys::{Listed, REDUCED};
use common::host::Disk;
use common::run::{Counts, Desk};
use glaze_joined::form::Form as Kind;
use glaze_lasting::member::Member;
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::meter::Phase;
use std::sync::Arc;

#[global_allocator]
static WATCH: Watch = Watch;

const ROW: u8 = 207;

fn pool(kind: Kind) {
    let key = Listed::passing_in(kind, &[ROW], 0, 1).under_reduced();
    let mut group = key.group(ROW, REDUCED, key.assumed(ROW, REDUCED)).expect("a group");
    (group.follows.score.level, group.follows.score.window) = (0, glaze::params::P as i64);
    let group = Arc::new(group);
    let members = Vec::from_iter(key.keys(ROW).iter().map(|k| Member::of(&group, k).expect("a member")));
    let stores = glaze_lasting::deal::stores(common::SMALL, &members, &[1; 32]).0;
    let files = Vec::from_iter(stores.into_iter().map(|s| s.write()));
    let disk = |(store, marks): &(zeroize::Zeroizing<Vec<u8>>, Vec<u8>)| {
        let mut disk = Disk::memory();
        disk.write("store", store).and(disk.write("marks", marks)).expect("memory");
        disk
    };
    let play = |meter: &mut Meter, seeds| {
        let mut hosts = common::hosts(&group, files.iter().map(disk).collect(), key.keys(ROW));
        let request = common::request(&group, &hosts, 1, 1);
        meter.begin(Phase::Online);
        let mut desk = Desk { meter, group: &group, hosts: &mut hosts, seeds };
        let mut open = desk.open(&request, 0)?;
        let signature = desk.sign(&mut open, b"m", &mut Counts::default())?;
        harness::stock::assert_verifies(&group.public.pk, &[], b"m", &signature);
        Ok::<_, common::run::Fail>(())
    };
    campaign(|| Meter::new(5), play).assert_clean();
}

#[test]
fn each_change_in_a_plain_pool_is_refused_or_borne() {
    pool(Kind::PLAIN);
}

#[test]
fn each_change_in_a_tossed_pool_is_refused_or_borne() {
    pool(Kind::TOSSED);
}
