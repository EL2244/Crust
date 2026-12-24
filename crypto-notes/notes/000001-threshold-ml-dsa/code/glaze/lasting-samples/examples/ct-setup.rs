//! One set-up on the lattice engine for the check of secrets: CT_EXAMPLE=ct-setup bash ct.sh glaze-lasting-samples. Four
//! parties run all rounds at a small form, and each writes and loads its store. CT_SETUP=wide runs 6 of 7 on the
//! plain engine in place of this, and CT_FORM=full takes the full form.
#[allow(dead_code)]
#[path = "../tests/common/setup.rs"]
mod common;
use glaze_lasting_samples::member::Member;
use glaze_lasting_samples::params::Form;
use glaze_lasting_samples::setup::Request;
use glaze_lasting_samples::store::load;
use harness::meter::{Meter, Phase};
use harness::seed::{Seeds, fixed};
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Lattice, Plain};

fn main() {
    if std::env::var("CT_SETUP").is_ok_and(|x| x == "wide") { at::<Plain>(6, 7) } else { at::<Lattice>(3, 4) }
}

fn at<E: glaze_lasting_samples::setup::Allowed + Send>(t: usize, n: usize) {
    let keys = |i: usize| Vec::from_iter((0..n).map(|j| fixed("pair", (64 * i.min(j) + i.max(j)) as u64)));
    let members = Vec::from_iter((0..n).map(|i| Member::made([1; 64], i, t, &keys(i)).expect("a member")));
    let full = std::env::var("CT_FORM").is_ok_and(|x| x == "full");
    let form = if full { Form::SAMPLES } else { Form::small(1, 1, [2, 1]) };
    let (request, mut crs) = (Request::new(&[1; 64], t, n, form).expect("a request"), Crs::new());
    request.expand(&mut crs);
    let mut meter = Meter::new(n);
    meter.begin(Phase::Keygen);
    let seeds = Seeds::Fixed("glaze-samples/ct-setup");
    let (stores, _) = common::run::<E>(&mut meter, &crs, &members, &request, seeds, 0).expect("a store");
    for (store, member) in stores.into_iter().zip(&members) {
        // The dead frames of these calls are listed as phase 4.
        let (bytes, marks) = ct::watch_stack((4, 0), || store.write());
        let (mut loaded, write) = ct::watch_stack((4, 1), || load(member, &bytes, &marks)).expect("it loads");
        ct::watch_stack((4, 2), || loaded.written(write)).expect("the write");
    }
    println!("a set-up ran all rounds");
}
