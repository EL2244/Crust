//! Vectors of the set-up: tasks, bounds, the weights of the tie, and runs at small forms on the plain engine, which
//! pins all steps around the engine. No call shows the weights, so their source is read by path.
#[allow(dead_code, clippy::duplicate_mod)]
#[path = "../common/setup.rs"]
mod common;
#[allow(dead_code)]
#[path = "../../src/setup/rows.rs"]
mod rows;
#[allow(dead_code)]
#[path = "../../src/setup/transfers.rs"]
mod transfers;
use glaze_lasting::params::Form;
use glaze_lasting::setup::shape::{self, Shape};
use glaze_lasting::setup::{Coordinator, Request, links};
use glaze_lasting::zq::{self, Zq};
use glaze_lasting::{code, deal};
use harness::meter::Meter;
use harness::seed::Seeds;
use harness::vectors::Vectors;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Lattice, Plain};

/// A run on this count of earlier starts. It stops after the last round named, and round 23 ends it.
fn whole<E: glaze_lasting::setup::Allowed + Send>(
    v: &mut Vectors,
    name: &str,
    t: usize,
    n: usize,
    form: Form,
    count: u64,
    last: usize,
) {
    let members = deal::members(t, n, &[3; 32]);
    let (request, mut crs) = (Request::new(members[0].key(), t, n, form).expect("a request"), Crs::new());
    request.expand(&mut crs);
    let mut each = |round, messages: &[Vec<u8>], replies: &mut [Vec<u8>]| {
        v.digest(&format!("{name} messages {round}"), &messages.concat());
        v.digest(&format!("{name} replies {round}"), &replies.concat());
        replies.iter_mut().filter(|_| round == last && last < 23).for_each(Vec::clear);
    };
    let seeds = Seeds::Fixed("glaze-lasting/set-up");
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
    if last < 23 {
        return assert_eq!(made.err().map(|stop| stop.0), Some(last));
    }
    let (stores, named) = made.expect("a store");
    v.bytes(&format!("{name} name"), &named);
    for (store, member) in stores.into_iter().zip(&members) {
        v.digest(&format!("{name} store {}", member.party()), &store.write().0);
    }
}

#[test]
fn setup() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/setup.txt");
    let mut v = Vectors::open(path, "glaze-lasting, the set-up: tasks, bounds and digests of whole runs.");
    for (t, n) in [(7, 10), (13, 19), (17, 25), (17, 32)] {
        let request = Request::new(&[7; 64], t, n, Form::LATE).expect("a request");
        v.bytes(&format!("task {t} of {n}"), &Coordinator::<Lattice>::new(&request).1);
        v.text(
            &format!("bound {n}"),
            &Shape { form: Form::LATE, threshold: t, parties: n }.bound().to_string(),
        );
    }
    whole::<Plain>(&mut v, "plain 3 of 5", 3, 5, Form::small(2, 3), 0, 23);
    whole::<Plain>(&mut v, "plain 4 of 4", 4, 4, Form::small(1, 2), 0, 23);
    // The weights c_j read all N - T draws.
    for (t, n) in [(17, 25), (2, 32)] {
        let (shape, set) = (Shape { form: Form::LATE, threshold: t, parties: n }, Vec::from_iter(0..n));
        let first = rows::First::new(&shape, &[7; 64], &[6; 64]);
        let second = rows::Second::new(&shape, &first, &set, &[7; 64], &[6; 64]);
        let (mut ones, mut all) = (code::Table::zero(shape.places()), Vec::new());
        ones.data.fill(Zq::ONE);
        zq::pack(&Vec::from_iter((0..n).flat_map(|j| second.sum(j, &ones))), &mut all);
        let name = "R_j at all columns by party, if each row is 1 there";
        let toss = "at the full form, with the digest 64 bytes 7 and the total 64 bytes 6 in both tosses";
        v.digest(&format!("{t} of {n}, {name}, {toss}"), &all);
    }
    // Two ciphertexts of squares, two groups of transfers and lists of residues with unused bits.
    whole::<Plain>(&mut v, "plain 17 of 27, count 3,", 17, 27, Form::small(10, 1), 3, 11);
    whole::<Plain>(&mut v, "plain 13 of 19", 13, 19, Form::small(1, 1), 0, 23);
    v.finish();
}
