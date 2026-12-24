//! Ten parties make a signing key on triples and one store, with no dealer. Two sets of seven then sign from this store,
//! each on a pool that starts when the message comes. A prover whose opening is false is marked, also after a restart.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::host::{Disk, Host};
use common::keys::{Signing, Source};
use common::run::{Counts, Desk};
use glaze_joined::form::Form as Kind;
use glaze_lasting_levers::params::Form;
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use moulin_mpc::engine::Lattice;

fn most(x: &[u64]) -> f64 {
    *x.iter().max().unwrap_or(&0) as f64
}

fn main() {
    println!("Key generation and set-up take some minutes.");
    let key = Signing::new(148, Kind::PLAIN, Source::Generated, Seeds::Fresh);
    let folder = harness::seed::folder("glaze-levers");
    let disk = |i: usize| Disk::folder(&folder.join(i.to_string()), [0; 2]).expect("a folder");
    let (members, mut meter) = (key.members(), Meter::new(10));
    let mut disks = Vec::from_iter((0..10).map(disk));
    common::made::<Lattice>(&mut meter, &members, &mut disks, Form::SAMPLES, Seeds::Fresh);
    let made = meter.of(Phase::Keygen);
    println!(
        "The set-up took {} rounds and {:.1} MB from the busiest party.",
        made.rounds,
        most(&made.sent) / 1e6
    );
    drop(disks);
    for (s, set) in key.sets.iter().enumerate() {
        let mut hosts = common::hosts(&key.group, set.iter().map(|&i| disk(i)).collect(), key.keys(s));
        let (request, mut meter) = (common::request(&key.group, &hosts, 5, 2), Meter::new(10));
        meter.begin(Phase::Online);
        let mut desk = Desk { meter: &mut meter, group: &key.group, hosts: &mut hosts, seeds: Seeds::Fresh };
        desk.first(&request, b"m", 0, 0, &mut Counts::default()).expect("an honest run signs");
        let x = meter.of(Phase::Online);
        let (sent, got) = (most(&x.sent) / 1e3, most(&x.received) / 1e3);
        println!("{set:?} signed in {} rounds, at {sent:.0} kB sent and {got:.0} kB received.", x.rounds);
    }
    // Party 0 holds one false tag toward party 1.
    let load = || common::hosts(&key.group, key.sets[0].iter().map(|&i| disk(i)).collect(), key.keys(0));
    let mut hosts: Vec<Host> = load();
    hosts[0].loaded.store().parts(1).0.joined[0] += glaze_lasting_levers::zq::Zq::ONE;
    let (request, mut meter) = (common::request(&key.group, &hosts, 5, 2), Meter::new(10));
    meter.begin(Phase::Online);
    let mut desk = Desk { meter: &mut meter, group: &key.group, hosts: &mut hosts, seeds: Seeds::Fresh };
    assert!(desk.first(&request, b"m", 0, 0, &mut Counts::default()).is_err());
    drop(hosts);
    assert_eq!(load()[1].loaded.marked(), Ok(vec![0]));
    println!("Party 1 marked party 0 on a false opening, and it still refuses it after a restart.");
    std::fs::remove_dir_all(folder).expect("the folder goes");
}
