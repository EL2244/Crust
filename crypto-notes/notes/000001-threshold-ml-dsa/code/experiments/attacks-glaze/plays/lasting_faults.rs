//! Faults in the memory of an honest party mark an honest prover for good (specs/glaze-lasting.md, section 12).
//! Five signers on row 207 and the coordinator follow the steps, on dealt stores of the form for use.
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
#[path = "play/lead.rs"]
mod lead;

use common::host::Host;
use common::play::{self, Play, why};
use glaze_joined::form::Form as Kind;
use glaze_lasting::coordinator::Pool;
use glaze_lasting::member::Member;
use glaze_lasting::params::Form;
use glaze_lasting::store::{Loaded, lab::retag};
use glaze_lasting::zq::Zq;
use lead::{report, said, session};

/// The first byte of the share in a store.
const SHARE: usize = 198;

/// A pool after the fault. Then all restart on their disks, which hold the sound stores and the lists of marks that
/// they wrote, and a new pool is asked for.
fn play(name: &str, fault: impl Fn(&mut [Host], &[Member])) {
    let (group, keys) = play::keys(Kind::PLAIN, 5, 2, false);
    let members = Vec::from_iter(keys.iter().map(|k| Member::of(&group, k).expect("a member")));
    let mut hosts = common::hosts(&group, common::dealt(Form::LATE, &members, &[3; 32]), keys);
    fault(&mut hosts, &members);
    let mut p = Play::on((group.clone(), hosts), 1, 1);
    let (end, marks) = (session(&mut p, &|_| ()).err().unwrap_or("ready".into()), p.marks());
    let again = |h: Host| Host::load(h.disk, group.clone(), h.signer.into_key()).expect("a load");
    let (request, task) = (p.request.clone(), Pool::new(&p.request).1);
    let start = |h| again(h).start(&request, &task, &[9; 64]).map_err(why);
    let starts = said(&Vec::from_iter(p.hosts.into_iter().map(start)));
    report(
        &format!("a fault in {name}"),
        format!("{end}; marks by party {marks:?}; after a restart {starts}"),
    );
}

#[test]
fn faults_mark_an_honest_prover() {
    play("no place (control)", |_, _| ());
    play("one tag of party 1 toward party 0", |h, _| h[1].loaded.store().parts(0).0.tags.data[77] += Zq::ONE);
    play("one root of party 1 toward party 0", |h, _| h[1].loaded.store().parts(0).0.roots[40] ^= 1);
    play("one key of party 0 on party 1", |h, _| h[0].loaded.store().parts(1).1.keys.data[77] += Zq::ONE);
    play("one digit of party 0 on party 1", |h, _| h[0].loaded.store().parts(1).1.held.digits[7] ^= 1);
    play("one node of a path of party 0 on party 1", |h, _| {
        h[0].loaded.store().parts(1).1.held.paths[40] ^= 1
    });
    play("four tags of party 1, one toward each partner", |h, _| {
        [0, 2, 3, 4].into_iter().for_each(|j| h[1].loaded.store().parts(j).0.tags.data[77] += Zq::ONE)
    });
    play("one bit of the share of party 1, past the tag of its store", |h, members| {
        let [mut store, marks] =
            ["store", "marks"].map(|x| h[1].disk.read(x).expect("a read").expect("a file"));
        store[SHARE] ^= 1;
        retag(&members[1], &mut store);
        h[1].loaded = Loaded::settled(&members[1], &store, &marks).expect("a load");
    });
}
