//! One repeat of bytes and count in a set-up of glaze-lasting gives a corrupt partner the share of the engine key,
//! beside a coordinator that plays the recorded messages of the others (src/lasting.rs). Honest parties run the crate
//! on the lattice engine at T = 2 and N = 4. The cheater runs the files that are named below, on lasting/draws.rs.
#![allow(unexpected_cfgs, clippy::manual_is_multiple_of)]
extern crate glaze_lasting as real;

#[allow(dead_code, unused_imports)]
#[path = "../../../glaze/lasting/src"]
mod built {
    pub mod ext;
    pub mod member;
    pub mod pairs;
    pub mod setup;
    pub mod store;
}
#[path = "lasting/draws.rs"]
mod draws;
use built::{ext, member, pairs, setup, store};
use real::{code, columns, error, lanes, params, ring, trees, zq};

#[path = "lasting/rows.rs"]
mod rows;
#[macro_use]
#[path = "lasting/seats.rs"]
mod seats;

use attacks_glaze::lasting::{Cast, Said};
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Lattice;
use params::Form;
use seats::KEY;

fn on(name: &str, form: Form) {
    let mut crs = Crs::new();
    let request = real::setup::Request::new(&KEY, 2, 4, form).expect("a request");
    let changed = setup::Request::new(&KEY, 2, 4, form).expect("a request");
    request.expand(&mut crs);
    let (crs, task) = (&crs, real::setup::Coordinator::<Lattice>::new(&request).1);
    let member = |i| real::member::Member::made(KEY, i, 2, &seats::pairs(4, i)).expect("a member");
    let cheater = |i| member::Member::made(KEY, i, 2, &seats::pairs(4, i)).expect("a member");
    let cast = Cast {
        parties: 4,
        hub: &|| hub!(real::setup::Coordinator::<Lattice>::new(&request)),
        honest: &|i, count, fresh| on_engine!(real, member(i), request, &task, crs, count, fresh),
        changed: &|i, count, fresh| on_engine!(crate, cheater(i), changed, &task, crs, count, fresh),
    };
    let refusals = "next count: round 2, party 0: Engine(Echo); new bytes: round 2, party 0: Engine(Echo)";
    rows::plays(name, &cast, &member, form.keyed(), refusals);
}

#[test]
#[ignore = "1 minute"]
fn a_repeated_set_up_gives_the_share() {
    on("glaze-lasting, the form for use", Form::LATE);
}

#[test]
fn the_same_in_both_roles() {
    on("glaze-lasting, rank 2", Form::small(2, 11));
}
