//! Real batches and signatures under the stock verifiers.
#[allow(dead_code)]
mod common;

use common::World;
use harness::Meter;
use harness::meter::Phase;
use harness::seed::Seeds;
use nunatak_cores::profile::{Form, Profile};
use seed_engine::keys::Long;

fn signs(form: Form, f: usize, n: usize, stages: usize, long: Long, count: u64, batch: usize) {
    let p = if n == 0 { Profile::packed(form, f, stages) } else { Profile::row(form, f, n, stages) }.unwrap();
    let (mut w, mut m) = (World::dealt(&p, long, Seeds::Fixed("e2e")), Meter::new(p.n));
    // Up to a batch that carries items.
    for i in (0u64..).take_while(|&i| i < count + 8) {
        if i < count || w.batches < 2 {
            w.sign(&mut m, b"context", &i.to_le_bytes(), batch).unwrap();
        }
    }
    assert!(w.batches > 1, "items were carried");
}

#[test]
fn the_exact_form_signs() {
    signs(Form::Exact, 1, 3, 3, Long::Aes, 3, 4);
    signs(Form::Exact, 2, 5, 3, Long::Keccak, 3, 4);
}

#[test]
fn the_coarse_form_signs() {
    signs(Form::Coarse, 1, 3, 3, Long::Keccak, 3, 4);
    signs(Form::Coarse, 2, 5, 3, Long::Aes, 3, 4);
}

#[test]
fn other_stages_and_spare_holders_sign() {
    signs(Form::Exact, 1, 4, 1, Long::Aes, 2, 4);
    signs(Form::Coarse, 1, 4, 6, Long::Aes, 2, 4);
}

#[test]
fn three_dealers_sign() {
    signs(Form::Exact, 3, 7, 3, Long::Aes, 2, 4);
    signs(Form::Coarse, 3, 7, 3, Long::Aes, 2, 4);
}

/// The release runs modulo q here. On these seeds a batch of two attempts gives a signature.
#[test]
fn nine_of_seventeen_sign_with_joint_masks() {
    let p = Profile::row(Form::Exact, 8, 17, 3).unwrap();
    let (mut w, mut m) = (World::dealt(&p, Long::Aes, Seeds::Run(2)), Meter::new(p.n));
    w.batch(&mut m, 2).unwrap();
    w.sign(&mut m, b"", b"m", 0).unwrap();
}

#[test]
fn chains_with_several_lines_sign() {
    signs(Form::Exact, 4, 9, 3, Long::Aes, 2, 4);
    signs(Form::Coarse, 4, 9, 3, Long::Aes, 2, 4);
}

#[test]
fn spare_parties_sign_on_slots() {
    signs(Form::Exact, 2, 0, 3, Long::Aes, 3, 4);
    signs(Form::Coarse, 2, 0, 6, Long::Aes, 3, 4);
    signs(Form::Exact, 3, 0, 1, Long::Aes, 3, 4);
    signs(Form::Coarse, 3, 0, 3, Long::Keccak, 3, 4);
    signs(Form::Exact, 4, 0, 3, Long::Aes, 3, 4);
    signs(Form::Coarse, 4, 0, 3, Long::Aes, 3, 4);
}

#[test]
fn a_generated_key_signs_on_slots() {
    let (p, mut m) = (Profile::packed(Form::Coarse, 2, 3).unwrap(), Meter::new(7));
    let mut w = World::generated(&mut m, &p, Long::Aes, Seeds::Fixed("e2e")).unwrap();
    w.sign(&mut m, b"context", b"message", 4).unwrap();
}

/// The meter counts the plan of the coordinator, which it makes before a holder refuses to start, and its start.
#[test]
fn the_meter_counts_the_plan_and_the_start_of_the_coordinator() {
    let (p, seeds) = (Profile::row(Form::Coarse, 1, 3, 3).unwrap(), Seeds::Fixed("meter"));
    let set = || common::keys::set_up(&mut Meter::new(3), &common::terms(&p, Long::Aes), seeds).unwrap();
    let (mut m, (keys, record)) = (Meter::new(3), set());
    m.begin(Phase::Keygen);
    let all = [p, p, Profile::row(Form::Coarse, 2, 5, 3).unwrap()];
    assert!(
        common::keys::generate_with(&mut m, &all, (&keys, &record), seeds, 0, 0, &mut |_, _, _| {}).is_err()
    );
    assert!(m.of(Phase::Keygen).coordinator_cpu > 0.0);
    #[cfg(feature = "sealed")]
    {
        let mut m = Meter::new(3);
        m.begin(Phase::Keygen);
        assert!(common::sealed::generate(&mut m, &p.with_seals(), (keys, &record), seeds).is_err());
        assert!(m.of(Phase::Keygen).coordinator_cpu > 0.0);
    }
    m.begin(Phase::Reshare);
    World::dealt(&p, Long::Aes, seeds).led(&mut m);
    assert!(m.of(Phase::Reshare).coordinator_cpu > 0.0);
}

#[test]
fn signers_take_turns_on_slots() {
    for (form, f) in [(Form::Exact, 3), (Form::Coarse, 3)] {
        let p = Profile::packed(form, f, 3).unwrap().approved_by(f).unwrap();
        let (mut w, mut m) = (World::dealt(&p, Long::Aes, Seeds::Fixed("e2e")), Meter::new(p.n));
        for turn in [0, 5] {
            w.take_turn(turn);
            w.sign(&mut m, b"context", b"message", 4).unwrap();
            w.batch(&mut m, 16).unwrap();
        }
        // The first signers come back to their pool.
        w.take_turn(0);
        let before = w.batches;
        w.sign(&mut m, b"context", b"again", 4).unwrap();
        assert_eq!(w.batches, before);
    }
}
