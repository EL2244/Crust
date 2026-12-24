//! Tasks, a run and refusals for the two crates that keep marks. The root names its crate glaze_lasting, and holds
//! the modules host and run of this crate.
#[path = "five.rs"]
mod five;
#[path = "../../../../glaze/lasting/tests/common/setup.rs"]
mod setup;

use crate::files::{LAB, stands};
use crate::host::{Disk, Host};
use crate::run::{Counts, Desk, Fail};
use glaze_joined::form::Form as Kind;
use glaze_joined::keys::Group;
use glaze_lasting::error::Abort;
use glaze_lasting::member::Member;
use glaze_lasting::params::Form;
use glaze_lasting::setup::{Coordinator, Request};
use glaze_lasting::store::{self, Loaded};
use glaze_lasting::{coordinator, pool};
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use harness::vectors::Vectors;
use lasting_without_lab::bent;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Lattice;

const SEEDS: Seeds = Seeds::Fixed("lasting-without-lab");
pub const SET: [usize; 5] = [0, 1, 2, 3, 4];

/// The tasks of set-ups in the full form.
pub fn tasks(file: &str, form: Form) {
    for (t, n) in [(7, 10), (13, 19), (17, 25), (17, 32)] {
        let request = Request::new(&[7; 64], t, n, form).expect("a request");
        stands(file, &format!("task {t} of {n}"), &Coordinator::<Lattice>::new(&request).1);
    }
}

/// What differs among the crates: the full form, the bytes of a small one, the label of the tag on a store, and the
/// place of the first tag toward the first partner, which on samples is the first joined one.
pub struct Case {
    pub form: Form,
    pub small: &'static [u8],
    pub label: &'static [u8],
    pub tag: usize,
}

/// The pools that a case runs on its store, each under a name.
pub type Pools<'a> = &'a dyn Fn(&Group, &Loaded) -> Vec<(String, pool::Request)>;

/// A set-up among five, up to three signatures on each pool, stores that are refused, and a false tag.
pub fn whole(v: &mut Vectors, name: &str, kind: Kind, case: &Case, pools: Pools) {
    let (group, own) = five::key(kind);
    let members = Vec::from_iter(own.iter().map(|k| Member::of(&group, k).expect("a member")));
    let (request, mut crs) = (Request::new(&group.digest, 5, 5, case.form).expect("a request"), Crs::new());
    request.expand(&mut crs);
    let mut meter = Meter::new(5).with_transcript().with_long_steps();
    let (stores, named) =
        setup::run::<Lattice>(&mut meter, &crs, &members, &request, SEEDS, 0).expect("stores");
    v.bytes(&format!("{name}set-up"), &meter.transcript());
    v.bytes(&format!("{name}name"), &named);
    let files = Vec::from_iter(stores.into_iter().map(|s| s.write()));
    files.iter().enumerate().for_each(|(i, x)| v.digest(&format!("{name}store {i}"), &x.0));
    let load = |first: &[u8]| {
        let host = |(i, key): (usize, _)| {
            let mut disk = Disk::memory();
            disk.write("store", if i == 0 { first } else { &files[i].0 }).expect("memory");
            disk.write("marks", &files[i].1).expect("memory");
            Host::load(disk, group.clone(), key).expect("a store loads")
        };
        Vec::from_iter(five::key(kind).1.into_iter().enumerate().map(host))
    };
    let sign = |hosts: &mut [Host], request: &pool::Request, from: u64| {
        let (mut meter, mut counts) = (Meter::new(5).with_transcript().with_long_steps(), Counts::default());
        meter.begin(Phase::Online);
        let mut desk = Desk { meter: &mut meter, group: &group, hosts, seeds: SEEDS };
        let signature = desk.first(request, b"m", from, 2, &mut counts)?;
        Ok::<_, Fail>((signature, format!("{counts:?}"), meter.transcript()))
    };
    let (store, marks) = &files[0];
    let mut hosts = load(store);
    let requests = pools(&group, &hosts[0].loaded);
    for (k, (pool, request)) in requests.iter().enumerate() {
        v.bytes(&format!("{name}{pool}, task"), &coordinator::Pool::new(request).1);
        let (signature, counts, transcript) = sign(&mut hosts, request, 32 * k as u64).expect("a signature");
        v.text(&format!("{name}{pool}, counts"), &counts);
        v.bytes(&format!("{name}{pool}, transcript"), &transcript);
        v.digest(&format!("{name}{pool}, last signature"), &signature);
    }
    // With lab the head of a small form passes, and the length fails.
    let refused = |bytes: &[u8]| store::load(&members[0], bytes, marks).err();
    let small = [case.small, &store[case.small.len()..]].concat();
    assert_eq!(refused(&small), Some(if LAB { Abort::Faulty } else { Abort::Task }));
    // A changed byte fails the tag of the store. Under a new one it loads, and the verifier marks its prover.
    let bent = |bits| bent(store, case.tag, bits, &own[0].pairs[0], case.label);
    assert!(bent(0) == **store);
    let end = store.len() - 32;
    assert_eq!(refused(&[&bent(1)[..end], &store[end..]].concat()), Some(Abort::Faulty));
    let mut hosts = load(&bent(1));
    let why = sign(&mut hosts, &requests[0].1, 1 << 10).err();
    assert!(matches!(&why, Some(Fail::Party(1, x)) if x.contains("Column")), "{why:?}");
    let marked = Vec::from_iter(hosts.iter().map(|h| h.loaded.marked().expect("a written list")));
    assert_eq!(marked, [vec![], vec![0], vec![], vec![], vec![]]);
    let why = sign(&mut hosts, &requests[0].1, 1 << 11).err();
    assert!(matches!(&why, Some(Fail::Party(1, x)) if x.contains("Marked")), "{why:?}");
}
