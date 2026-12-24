//! Vectors of the set-up: tasks, bounds, the weights of the tie, and runs at small forms on the plain engine, which
//! pins all steps around the engine. No call shows the weights, so their source is read by path.
#[allow(dead_code, clippy::duplicate_mod)]
#[path = "../common/setup.rs"]
mod common;
#[allow(dead_code)]
#[path = "../../src/setup/keys.rs"]
mod keys;
#[allow(dead_code)]
#[path = "../../src/setup/tie.rs"]
mod tie;
#[allow(dead_code)]
#[path = "../../../lasting/src/setup/transfers.rs"]
mod transfers;
use glaze_lasting_samples::deal;
use glaze_lasting_samples::params::Form;
use glaze_lasting_samples::setup::shape::{self, Shape};
use glaze_lasting_samples::setup::{Coordinator, Request, leaves, links};
use glaze_lasting_samples::zq::{self, Zq};
use harness::meter::Meter;
use harness::seed::Seeds;
use harness::vectors::Vectors;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Lattice, Plain};

/// A run on this count of earlier starts.
fn whole<E: glaze_lasting_samples::setup::Allowed + Send>(
    v: &mut Vectors,
    name: &str,
    t: usize,
    n: usize,
    form: Form,
    count: u64,
) {
    let members = deal::members(t, n, &[3; 32]);
    let (request, mut crs) = (Request::new(members[0].key(), t, n, form).expect("a request"), Crs::new());
    request.expand(&mut crs);
    let mut each = |round, messages: &[Vec<u8>], replies: &mut [Vec<u8>]| {
        v.digest(&format!("{name} messages {round}"), &messages.concat());
        v.digest(&format!("{name} replies {round}"), &replies.concat());
    };
    let seeds = Seeds::Fixed("glaze-samples/set-up");
    let made = common::changed::<E>(
        &mut Meter::new(n),
        &crs,
        &members,
        &request,
        seeds,
        count,
        &mut |_| (),
        &mut each,
    );
    let (stores, named) = made.expect("a store");
    v.bytes(&format!("{name} name"), &named);
    for (store, member) in stores.into_iter().zip(&members) {
        v.digest(&format!("{name} store {}", member.party()), &store.write().0);
    }
}

#[test]
fn setup() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/setup.txt");
    let mut v =
        Vectors::open(path, "glaze-lasting-samples, the set-up: tasks, bounds and digests of whole runs.");
    for (t, n) in [(7, 10), (13, 19), (17, 25), (17, 32)] {
        let request = Request::new(&[7; 64], t, n, Form::SAMPLES).expect("a request");
        v.bytes(&format!("task {t} of {n}"), &Coordinator::<Lattice>::new(&request).1);
        v.text(
            &format!("bound {n}"),
            &Shape { form: Form::SAMPLES, threshold: t, parties: n }.bound().to_string(),
        );
    }
    whole::<Plain>(&mut v, "plain 3 of 5", 3, 5, Form::small(2, 2, [2, 1]), 0);
    whole::<Plain>(&mut v, "plain 4 of 4", 4, 4, Form::small(1, 1, [6, 5]), 0);
    // The weights c_j read all N - T draws.
    for (t, n) in [(17, 25), (2, 32)] {
        let (shape, set) = (Shape { form: Form::SAMPLES, threshold: t, parties: n }, Vec::from_iter(0..n));
        let first = tie::First::new(&shape, &[7; 64], &[6; 64]);
        let second = tie::Second::new(&shape, &first, &set, &[7; 64], &[6; 64]);
        let (ones, mut all) = (vec![Zq::ONE; shape.places()], Vec::new());
        zq::pack(&Vec::from_iter((0..n).map(|j| second.sum(j, &ones))), &mut all);
        let name = "rho_j by party, if each value is 1";
        let toss = "at the full form, with the digest 64 bytes 7 and the total 64 bytes 6 in both tosses";
        v.digest(&format!("{t} of {n}, {name}, {toss}"), &all);
    }
    whole::<Plain>(&mut v, "plain 13 of 19, count 3,", 13, 19, Form::small(1, 1, [1, 1]), 3);
    v.finish();
}
