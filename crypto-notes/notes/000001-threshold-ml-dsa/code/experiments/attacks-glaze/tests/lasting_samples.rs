//! A repeated set-up (src/lasting.rs), copies, a veto and false marks against glaze-lasting-levers at T = 2 and N = 5.
//! Honest parties run the crate. The cheater in a repeated set-up runs the files that are named below, on
//! lasting/draws.rs. The signing key is that of the crate's tests, with a window that each attempt passes.
#![allow(unexpected_cfgs, clippy::manual_is_multiple_of)]
extern crate glaze_lasting_levers as real;

#[allow(dead_code, unused_imports)]
#[path = "../../../glaze/lasting/src"]
mod kept {
    pub mod member;
    pub mod pairs;
}
#[allow(dead_code, unused_imports)]
#[path = "../../../glaze/lasting-samples/src"]
mod built {
    pub mod hash;
    pub mod setup;
    pub mod store;
    pub mod wide;
}
#[allow(dead_code)]
#[path = "../../../moulin/core/src/gauss"]
mod gauss {
    use moulin_core::gauss::tables;
    macro_rules! table {
        ($t:path, $form:path) => {
            &*$t
        };
    }
    pub mod scan;
}
#[path = "lasting/draws.rs"]
mod draws;
use built::{hash, setup, store, wide};
use kept::{member, pairs};
use moulin_core::secret;
use real::{error, inner, lanes, params, ring, samples, trees, zq};

#[path = "lasting/samples.rs"]
mod opened;
#[allow(dead_code)]
#[path = "lasting/pools.rs"]
mod pools;
#[path = "lasting/secret.rs"]
mod secret_of;
#[allow(dead_code)]
#[macro_use]
#[path = "lasting/seats.rs"]
mod seats;

use attacks_glaze::lasting::{Cast, Hub, Said, VICTIM, agree, short, solve};
use attacks_glaze::report;
use mldsa::keccak::Xof;
use moulin_core::field::{Fp, P};
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Lattice;
use moulin_mpc::ring::I192;
use moulin_mpc::wire::Vector;
use params::Form;
use pools::{Proof, proof};
use real::inner::{Label, Use};
use real::relation::signed;
use real::relation::values::{DIM, ROWS, TESTED, at};

/// Set-ups among five, under the coordinator of the crate or one that adds one to a sum on the square.
fn among_five<T>(
    form: Form,
    play: impl FnOnce(&Cast, &Cast, &dyn Fn(usize) -> real::member::Member) -> T,
) -> T {
    let ((group, keys), mut crs) = (pools::play::keys(2, 2, true), Crs::new());
    let request = real::setup::Request::new(&group.digest, 2, 5, form).expect("a request");
    let changed = setup::Request::new(&group.digest, 2, 5, form).expect("a request");
    request.expand(&mut crs);
    let (crs, task) = (&crs, real::setup::Coordinator::<Lattice>::new(&request).1);
    let member = |i: usize| real::member::Member::of(&group, &keys[i]).expect("a member");
    let cheater = |i: usize| member::Member::of(&group, &keys[i]).expect("a member");
    let hub = || -> Hub { hub!(real::setup::Coordinator::<Lattice>::new(&request)) };
    let planting = || {
        pools::planting(hub(), 10, move |message| {
            let words = Vector::values(form.dealt());
            let (mut values, mut out) = (words.read_words(&message[..words.len()]), Vec::new());
            values[form.keyed() + pools::PLACE] += 1;
            words.write_words(&mut out, &values);
            message[..out.len()].copy_from_slice(&out);
        })
    };
    let honest = |i, count, fresh: &_| on_engine!(real, member(i), request, &task, crs, count, fresh);
    let changed = |i, count, fresh: &_| on_engine!(crate, cheater(i), changed, &task, crs, count, fresh);
    let cast = |hub| Cast { parties: 5, hub, honest: &honest, changed: &changed };
    play(&cast(&hub), &cast(&planting), &member)
}

fn on(name: &str, form: Form) {
    among_five(form, |cast, _, member| {
        // The store is in use before the repeat, and a pool is recorded up to a proof.
        let first = cast.first();
        let call = proof(pools::stored(&first), 1, 1);
        let refusals =
            "next count: round 2, party 0: Engine(Echo); new bytes: round 2, party 0: Engine(Echo)";
        let secrets = opened::plays(name, cast, &first, member, form, refusals);
        let label = Label { setup: call.setup, prover: VICTIM, run: call.sid, using: Use::Block(call.block) };
        let read = |own: &[i32]| {
            let values = secret_of::open::<Fp>(&label, own, &call.samples);
            let values = Vec::from_iter(values.iter().map(|x| x.centred()));
            let (shares, radius) = (&values[at::E..at::Y], &values[at::RADIUS..=at::RADIUS]);
            let (shares, radius) = (agree(shares, &call.shares), agree(radius, &[call.radius]));
            let upload = Label { using: Use::Upload, ..label.clone() };
            let masks = agree(&secret_of::open::<zq::Zq>(&upload, own, &call.upload), &call.masks);
            format!(
                "{}, shares {shares}, radius {radius}, masks of the session {masks}",
                found(&call, &values)
            )
        };
        let play = format!("{name}: the own secret on a recorded pool");
        report(
            &play,
            &read(&secrets[0]),
            "direction 257 of 257, kappa 128 of 128, shares 5 of 5, radius 1 of 1, masks of the session 47 of 47",
        );
        if form != Form::SAMPLES {
            let none = "direction 0 of 257, kappa 0 of 128, shares 0 of 5, radius 0 of 1, masks of the session 0 of 47";
            report(&format!("{play}, control, from a new set-up"), &read(&secrets[1]), none);
        }
    })
}

#[test]
#[ignore = "2 minutes"]
fn a_repeated_set_up_gives_the_own_secret_which_opens_share_and_leaves() {
    on("glaze-lasting-levers, the form for use", Form::SAMPLES);
}

#[test]
fn the_same_in_both_roles() {
    on("glaze-lasting-levers, rank 2", Form::small(2, 1, [6, 5]));
}

#[test]
fn the_coordinator_plants_a_veto_and_lifts_it() {
    let play = |plain: &Cast, planting: &Cast, _: &dyn Fn(usize) -> _| {
        pools::veto("glaze-lasting-levers", &planting.first(), &plain.first())
    };
    among_five(Form::small(2, 1, [6, 5]), play);
}

#[test]
fn a_fault_at_a_verifier_marks_an_honest_prover() {
    let play = "glaze-lasting-levers: party 1 verifies party 0";
    let marked = "round 4: [Column], marks [[], [0], [], [], []]; the next start: Marked";
    for (words, digit, key) in
        [("one digit is off by one", 1, 0), ("one entry of a long key is off by one", 0, 1)]
    {
        let mut hosts = pools::dealt_hosts();
        let on = hosts.1[1].loaded.store().parts(VICTIM).1;
        (on.digits[3], on.long[7]) = (on.digits[3] ^ digit, on.long[7] ^ key);
        let (ended, mut p) = pools::signs(hosts, false);
        let task = real::coordinator::Pool::new(&p.request).1;
        let next = p.hosts[1].start(&p.request, &task, &[9; 64]).map_err(pools::play::why).err();
        let next = next.map_or("passes".into(), |why| format!("{why:?}"));
        report(&format!("{play}, {words}"), &format!("{ended}; the next start: {next}"), marked);
    }
    report(
        &format!("{play}, control, no fault"),
        &pools::signs(pools::dealt_hosts(), false).0,
        pools::SIGNED,
    );
}

/// The variant lasting-samples-other-build gives party 1 another build.
#[test]
fn a_pool_signs() {
    let found = pools::signs(pools::dealt_hosts(), false).0;
    report("glaze-lasting-levers: a pool among five honest parties", &found, pools::SIGNED);
}

/// The judge.
fn found(call: &Proof, values: &[i64]) -> String {
    let (a, kappa) = (&values[..DIM], &values[at::KAPPA..at::BITS]);
    format!("direction {}, kappa {}", agree(a, &call.direction), agree(kappa, &call.kappa))
}

/// The matrix of the test of shortness, from the statement and the listed samples.
fn matrix(call: &Proof) -> Vec<i16> {
    let mut x = Xof::labelled(b"glaze-samples/matrix");
    x.absorb_string(&call.statement);
    for stage in [&call.samples[..at::Y], &call.samples[at::Y..at::TOP]] {
        let mut bytes = Vec::new();
        samples::pack::<Fp>(stage, &mut bytes);
        x.absorb_string(&bytes);
    }
    signed::matrix(&mut x.finish())
}

/// The difference of the values under two samples at one place. A cell holds 2^15 steps of a sample.
fn difference(a: I192, b: I192) -> i64 {
    let steps = (a.low_i128() - b.low_i128()).rem_euclid((P as i128) << 15);
    Fp::reduce(((steps + (1 << 14)) >> 15) as u64).centred()
}

/// Each proof sends z = y + e G x on x = (direction, kappa, six roots), and two proofs show y - y' and e - e'. The
/// unknown is e x for the sign e of the first proof, and no root is negative. The equations hold on integers and the
/// direction is short, so a lattice can stand for missing equations. It reads so many entries beside the free ones.
fn shortness(calls: &[Proof], lattice: Option<usize>) -> String {
    let (base, mut rows) = (matrix(&calls[0]), Vec::new());
    for call in &calls[1..] {
        let (g, moved) = (matrix(call), |v: usize| difference(call.samples[v], calls[0].samples[v]));
        let turn = if moved(at::SIGN) == 0 { 1 } else { -1 };
        for j in 0..ROWS {
            let entry = |x: usize| turn * g[j * TESTED + x] as i64 - base[j * TESTED + x] as i64;
            let right = call.z[j] - calls[0].z[j] - moved(at::Y + j);
            rows.push(Vec::from_iter((DIM..TESTED).chain(0..DIM).map(entry).chain([right])));
        }
    }
    let solved = lattice.map_or_else(|| solve(&rows), |read| short(&rows, read, 256));
    let back = |x: Vec<i64>| {
        let sign = x[128..TESTED - DIM].iter().sum::<i64>().signum();
        Vec::from_iter(x[TESTED - DIM..].iter().chain(&x[..128]).map(|x| sign * x))
    };
    format!("{} equations: {}", rows.len(), solved.map_or_else(|why| why, |x| found(&calls[0], &back(x))))
}

#[test]
fn proofs_on_one_block_give_kappa_and_the_direction() {
    // A copy after Score is a new process on the old bytes, and each one takes other bytes at Prove.
    let copies = Vec::from_iter((1..=8).map(|byte| proof(pools::dealt_hosts(), 1, byte)));
    assert!(copies.iter().all(|c| c.statement == copies[0].statement));
    let (play, all) = ("glaze-lasting-levers: proofs on one block", "direction 257 of 257, kappa 128 of 128");
    let by = |words: &str, calls: &[Proof], lattice, due: &str| {
        let due = format!("{} equations: {due}", ROWS * (calls.len() - 1));
        report(&format!("{play}, {words}"), &shortness(calls, lattice), &due);
    };
    by("eight copies, by elimination", &copies, None, all);
    by("seven copies, by elimination", &copies[..7], None, "too few equations for 391 unknowns");
    by("seven copies, by a lattice", &copies[..7], Some(16), all);
    by("six copies, by a lattice", &copies[..6], Some(36), all);
    report(&format!("{play}, control, a second Prove in one process"), &copies[0].again, "State");
    let pools = Vec::from_iter((1..=8).map(|byte| proof(pools::dealt_hosts(), byte, byte)));
    by("control, eight pools on fresh bytes", &pools, None, "the equations contradict each other");
    by("control, seven of them, by a lattice", &pools[..7], Some(16), "no short solution");
}
