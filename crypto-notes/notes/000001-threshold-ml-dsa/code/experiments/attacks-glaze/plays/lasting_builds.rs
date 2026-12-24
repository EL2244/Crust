//! Two builds of glaze-lasting that differ in a formed value, and a fault in a weight (specs/glaze-lasting.md, section
//! 12). Five signers on row 207 and dealt stores of the form for use, where all follow the steps of their builds.
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
#[path = "play/lead.rs"]
mod lead;

use common::play::{self, Play};
use glaze_joined::form::Form as Kind;
use glaze_lasting::member::Member;
use glaze_lasting::params::{Form, OTHER};
use glaze_lasting::zq::Zq;
use lead::{report, session};
use std::sync::atomic::Ordering;

fn five() -> Play {
    let (group, keys) = play::keys(Kind::PLAIN, 5, 2, false);
    let members = Vec::from_iter(keys.iter().map(|k| Member::of(&group, k).expect("a member")));
    let hosts = common::hosts(&group, common::dealt(Form::LATE, &members, &[3; 32]), keys);
    Play::on((group, hosts), 1, 1)
}

fn end(p: &mut Play) -> String {
    let end = session(p, &|_| ()).err().unwrap_or("ready".into());
    format!("{end}; marks by party {:?}", p.marks())
}

#[test]
fn two_builds() {
    for (kind, name) in
        [(1, "the table of G"), (2, "the label of the weights"), (3, "the order in the hash of sums")]
    {
        OTHER.store(kind, Ordering::Relaxed);
        report(&format!("party 1 may differ in {name}"), end(&mut five()));
    }
    OTHER.store(0, Ordering::Relaxed);
    for at in [0, 1] {
        let mut p = five();
        p.upto(2);
        p.hosts[at].signer.session().weights()[1] += Zq::ONE;
        report(&format!("a fault in the weight of party 1 at party {at}"), end(&mut p));
    }
}
