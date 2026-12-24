//! Altered messages cause no panic, no mark and no false signature: five signers, a whole pool on stores of the small form,
//! and one block that passes the window. In the hashed class this block opens on a word.
#[allow(dead_code)]
mod common;
use common::base::keys::{Listed, REDUCED};
use common::host::Disk;
use common::run::{Counts, Desk};
use glaze_joined::form::Form as Kind;
use glaze_lasting_levers::class::Class;
use glaze_lasting_levers::member::Member;
use glaze_lasting_levers::pool::{Levers, Request};
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::meter::Phase;
use std::sync::Arc;

#[global_allocator]
static WATCH: Watch = Watch;

const ROW: u8 = 207;

fn pool(class: Class, block: usize) {
    let key = Listed::passing_in(Kind::PLAIN, &[ROW], 0, 1).under_reduced();
    let mut group = key.group(ROW, REDUCED, key.assumed(ROW, REDUCED)).expect("a group");
    (group.follows.score.level, group.follows.score.window) = (0, glaze::params::P as i64);
    let group = Arc::new(group);
    let members = Vec::from_iter(key.keys(ROW).iter().map(|k| Member::of(&group, k).expect("a member")));
    let stores = glaze_lasting_levers::deal::stores(common::SMALL, &members, &[1; 32]).0;
    let files = Vec::from_iter(stores.into_iter().map(|s| s.write()));
    let disk = |(store, marks): &(zeroize::Zeroizing<Vec<u8>>, Vec<u8>)| {
        let mut disk = Disk::memory();
        disk.write("store", store).and(disk.write("marks", marks)).expect("memory");
        disk
    };
    let play = |meter: &mut Meter, seeds| {
        let mut hosts = common::hosts(&group, files.iter().map(disk).collect(), key.keys(ROW));
        let (name, levers) = (hosts[0].loaded.name(), Levers { class, ..common::LEVERS });
        let request = Request::new(&group, name, common::SMALL, &[0, 1, 2, 3, 4], block + 1, 1, levers);
        let request = request.expect("a request");
        meter.begin(Phase::Online);
        let mut desk = Desk { meter, group: &group, hosts: &mut hosts, seeds };
        let end = desk.open(&request, 0).and_then(|mut x| {
            (x.block, x.words) = (block, block / 2);
            desk.sign(&mut x, b"m", &mut Counts::default())
        });
        assert!(hosts.iter().all(|h| h.loaded.marked() == Ok(Vec::new())), "a mark on an honest party");
        let signature = end?;
        harness::stock::assert_verifies(&group.public.pk, &[], b"m", &signature);
        Ok::<_, common::run::Fail>(())
    };
    campaign(|| Meter::new(5), play).assert_clean();
}

#[test]
fn each_change_in_a_pool_is_refused_or_borne() {
    pool(Class::A, 0);
}

#[test]
fn each_change_on_the_way_to_a_later_block_is_refused_or_borne() {
    pool(Class::HashedA, 2);
}
