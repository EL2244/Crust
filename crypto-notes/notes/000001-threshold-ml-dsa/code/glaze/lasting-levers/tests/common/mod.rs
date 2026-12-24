//! Keys, stores, hosts and runs for the tests, the examples and the benchmark.
#[path = "../../../groups/tests/common/mod.rs"]
pub mod base;
#[path = "../../support/host.rs"]
pub mod host;
pub mod keys;
pub mod play;
pub mod run;

use glaze_joined::form::Form as Kind;
use glaze_joined::keys::{Group, Key};
use glaze_lasting_levers::class::Class;
use glaze_lasting_levers::member::Member;
use glaze_lasting_levers::params::Form;
use glaze_lasting_levers::pool::{Levers, Request};
use harness::meter::{Meter, Phase, To, all};
use harness::seed::Seeds;
use host::{Disk, Host, Making};
use moulin_mpc::crs::Crs;
use std::sync::Arc;

/// The form of the short runs. It is not secure.
pub const SMALL: Form = Form::small(2, 1, [2, 1]);

/// The disks of all N parties, with dealt stores.
pub fn dealt(form: Form, members: &[Member], seed: &[u8; 32]) -> Vec<Disk> {
    let keep = |store| {
        let mut disk = Disk::memory();
        disk.start_setup().and_then(|s| disk.keep(s, store)).expect("a store");
        disk
    };
    glaze_lasting_levers::deal::stores(form, members, seed).0.into_iter().map(keep).collect()
}

/// A meter. Where the command names a disk, the parties run in turn and the path takes elapsed time, so that it holds
/// the waits of syncs.
pub fn meter(n: usize) -> Meter {
    let disk = std::env::args().any(|word| word.starts_with("disk="));
    if disk { Meter::new(n).with_threaded_parties() } else { Meter::new(n) }
}

/// A set-up among all members through their hosts. An honest run can end early by chance. Each run begins the
/// phase anew on the meter, which sums them.
pub fn made<E: glaze_lasting_levers::setup::Allowed + Send>(
    meter: &mut Meter,
    members: &[Member],
    disks: &mut Vec<Disk>,
    form: Form,
    seeds: Seeds,
) {
    let (first, mut crs, ids) = (&members[0], Crs::new(), Vec::from_iter(0..members.len()));
    let request =
        glaze_lasting_levers::setup::Request::new(first.key(), first.threshold(), first.parties(), form);
    let request = request.expect("a request");
    request.expand(&mut crs);
    let mut one = |run| {
        meter.begin(Phase::Keygen);
        if run == 0 {
            // The time of each party holds an expansion of the reference string, though one copy serves all here.
            meter.local(&ids, &mut vec![(); ids.len()], |_, _| request.expand(&mut Crs::new()));
        }
        let (mut hub, task) =
            meter.coordinator(|| glaze_lasting_levers::setup::Coordinator::<E>::new(&request));
        let start = |i: usize, disk, task: &[u8]| {
            let fresh = seeds.get("set-up", i, run);
            Making::<E>::start(disk, &crs, &members[i], &request, task, &fresh).map_err(|(_, why)| why)
        };
        let begun = meter.round_by_value(&ids, core::mem::take(disks), To::All(&task), start);
        let (mut runs, mut messages): (Vec<_>, Vec<_>) = all(begun).expect("a start").into_iter().unzip();
        let stored = loop {
            let closed = meter.coordinator(|| {
                messages.iter().enumerate().try_for_each(|(p, m)| hub.take(p, m))?;
                hub.close()
            });
            let (replies, name) = closed.expect("replies");
            let step = |_: usize, run: &mut Making<E>, reply: &[u8]| run.round(&crs, reply);
            if name.is_some() {
                break all(meter.deliver(&ids, &mut runs, To::Each(&replies), step)).is_ok();
            }
            let send =
                |i, run: &mut Making<E>, reply: &[u8]| step(i, run, reply).map(Option::unwrap_or_default);
            let Ok(sent) = all(meter.round(&ids, &mut runs, To::Each(&replies), send)) else { break false };
            messages = sent;
        };
        *disks = runs.into_iter().map(Making::end).collect();
        stored
    };
    assert!((0..3).any(&mut one), "a set-up passes");
}

/// Five signers on row 207 under the file of the vectors, with this threshold and size of blocks, on dealt stores.
pub fn five(kind: Kind, t: usize, per_block: usize, form: Form, seed: u8) -> (Arc<Group>, Vec<Host>) {
    let (group, keys) = base::run::small_in(kind, t, per_block, seed);
    let members: Vec<_> = keys.iter().map(|k| Member::of(&group, k).expect("a member")).collect();
    let hosts = hosts(&group, dealt(form, &members, &[seed; 32]), keys);
    (group, hosts)
}

/// A host for each key, on the disks in the same order.
pub fn hosts(group: &Arc<Group>, disks: Vec<Disk>, keys: Vec<Key>) -> Vec<Host> {
    disks
        .into_iter()
        .zip(keys)
        .map(|(d, k)| Host::load(d, group.clone(), k).expect("a store loads"))
        .collect()
}

/// The fields of most tests.
pub const LEVERS: Levers = Levers { class: Class::A, tree: true, ahead: true };

/// The request for the set of these hosts.
pub fn request(group: &Group, hosts: &[Host], blocks: usize, groups: usize) -> Request {
    let (loaded, set) = (&hosts[0].loaded, &hosts[0].signer.key().set);
    Request::new(group, loaded.name(), loaded.form(), set, blocks, groups, LEVERS).expect("a request")
}
