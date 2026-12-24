//! One run for the check of secrets (code/ct.sh). Two signers of a dealt key load stores and marks that count as secret,
//! make a pool and take a block through every step, in both kinds of proof. Then a false tag fails a column test. The
//! form is small, or the full one with CT_FORM=full.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::base::keys::REDUCED;
use common::host::Disk;
use common::run::{Counts, Desk, Fail};
use glaze::centred::{self, Passed};
use glaze_joined::form::Form as Kind;
use glaze_joined::keys::{self, List};
use glaze_lasting::member::Member;
use glaze_lasting::params::Form;
use glaze_lasting::zq::Zq;
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use std::sync::Arc;

const ROW: u8 = 207;
/// Bytes of the public head of a store.
const HEAD: usize = 198;

fn main() {
    signing(Kind::PLAIN);
    signing(Kind::TOSSED);
}

fn signing(kind: Kind) {
    let (list, seeds) = (List::formed(kind, &[ROW], &[]).expect("a list"), Seeds::Fixed("glaze-lasting/ct"));
    let deal = |s| keys::deal(&list, &seeds.get("deal", 0, s)).ok();
    let (public, mut entries) = (0..8).find_map(deal).expect("a key passes its check");
    let name = glaze::session::key_name(&public);
    let load = |e| keys::load(&name, &list, e).expect("an entry loads");
    let mut keys: Vec<keys::Key> = entries.remove(0).into_iter().take(2).map(load).collect();
    let (row, bd) = (list.row(ROW).expect("a row"), centred::digest(&public.rho, REDUCED));
    let passed = Passed { row: ROW, bd: glaze_joined::install::kept_digest(&row, &bd), pd: [0; 64] };
    let tables =
        glaze_joined::install::install(&public, &list, ROW, REDUCED, Some(passed)).expect("installed");
    let mut group = keys::group(public, None, tables).expect("a group");
    // Two of five cannot sign, so the run ends after each step with no signature. Each attempt passes the window.
    (group.row.core.t, group.row.core.signers) = (2, 2);
    (group.follows.score.level, group.follows.score.window) = (0, glaze::params::P as i64);
    let scale = glaze_joined::rows::scale(&group.row);
    for k in keys.iter_mut() {
        k.share.iter_mut().flatten().for_each(|x| *x = x.wrapping_mul(scale));
        (k.scale, k.set) = (scale, vec![0, 1]);
    }
    let group = Arc::new(group);
    let mut members = Vec::from_iter(keys.iter().map(|k| Member::of(&group, k).expect("a member")));
    members.extend((2..5).map(|i| {
        Member::made(name, i, 2, &[[1; 32], [2; 32], [3; 32], [4; 32], [5; 32]]).expect("a member")
    }));
    let form =
        if std::env::var("CT_FORM").is_ok_and(|x| x == "full") { Form::LATE } else { Form::small(2, 4) };
    let stores = glaze_lasting::deal::stores(form, &members, &[1; 32]).0;
    let disk = |store: glaze_lasting::store::Store| {
        let ((mut store, mut marks), mut disk) = (store.write(), Disk::memory());
        store[HEAD..].iter_mut().chain(&mut marks).for_each(|b| *b = ct::secret(*b));
        disk.write("store", &store).and(disk.write("marks", &marks)).expect("memory");
        disk
    };
    let mut hosts = common::hosts(&group, stores.into_iter().take(2).map(disk).collect(), keys);
    let (request, mut meter, mut counts) =
        (common::request(&group, &hosts, 1, 1), Meter::new(2), Counts::default());
    meter.begin(Phase::Offline);
    let mut desk = Desk { meter: &mut meter, group: &group, hosts: &mut hosts, seeds };
    let mut open = desk.open(&request, 0).expect("a pool");
    let end = desk.sign(&mut open, b"m", &mut counts);
    assert!(matches!(end, Err(Fail::Exhausted)) && counts.calls == 1, "{end:?} {counts:?}");
    desk.hosts[0].loaded.store().parts(1).0.tags.data[0] += Zq::ONE;
    let mut open = desk.open(&request, 1).expect("a pool");
    assert!(desk.finish(&mut open).is_err() && desk.hosts[1].loaded.marked() == Ok(vec![0]));
    println!("a pool and a call ran each step, and a false opening marked its prover");
}
