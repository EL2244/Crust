//! Unaided Moulin at 3 of 3: plays that give the key where no signer is good, and a sweep beside a good signer.
#[path = "../../../../moulin/unaided/tests/common/mod.rs"]
mod common;
mod plays;
mod sweep;
mod wire;
mod world;

use harness::stock;
use moulin_unaided::engine::{Engine, Lattice, Plain};
use resets::{Forgery, NEVER};
use sweep::{Shown, sweep};
use world::World;

fn accepted(f: Option<Forgery>) {
    let f = f.expect("a forgery");
    stock::assert_verifies(&f.pk, b"", NEVER, &f.sig);
}

#[test]
fn a_repeated_batch_signs_two_messages() {
    let w = World::new("resets");
    accepted(plays::two_messages(&w, &[]));
    assert!(plays::two_messages(&w, &[1]).is_none());
}

#[test]
fn a_copy_after_one_request() {
    let w = World::new("resets");
    accepted(plays::one_message(&w, None));
    assert!(plays::one_message(&w, Some(1)).is_none());
}

#[test]
fn a_repeat_with_no_message() {
    let w = World::new("resets");
    let record = w.record::<Lattice>(true, [0; 3], b"one");
    accepted(plays::no_message(&w, &record, 1, &[0, 2]));
    assert!(plays::no_message(&w, &record, 1, &[0]).is_none());
}

#[test]
fn two_versions_of_a_share_show_a_padded_piece() {
    assert_eq!(plays::two_versions(&World::new("resets"), [&[0], &[0, 2]]), [0, 1_280]);
}

/// Beside a good signer no old value returns, and values move only as the twin's do, after a lie on the handed products
/// or the key step. With no good signer old values return, and changes read secrets. A false nonce gives another
/// session, in which the commitments, the first opening and its piece are new.
fn swept<E: Engine + Send>(lattice: bool, places: usize) {
    let w = World::new("resets");
    let record = w.record::<E>(lattice, [0; 3], b"one");
    for (me, corrupt) in [(0, &[2][..]), (1, &[0]), (0, &[1, 2])] {
        let tally = sweep::<E>(&w, &record, me, corrupt, places);
        println!("place {me}, corrupt {corrupt:?}: {} lies, which end in {:?}", tally.lies, tally.ends);
        let [moved, unmatched, leak, returned] =
            [Shown::Moved, Shown::Unmatched, Shown::Leak, Shown::Returned].map(|shown| {
                println!("  {shown:?}: {:?}", tally.of(shown));
                tally.of(shown)
            });
        let fresh = tally.of(Shown::Fresh);
        for field in ["commitments", "toss-1", "piece of toss-1"].map(|x| format!("0 nonce + 1 -> {x}")) {
            assert!(fresh.contains(&field) && !returned.contains(&field), "{field}");
        }
        let known = |x: &String| x.starts_with("3 handed products") || x.starts_with("2 key step");
        assert!(!moved.is_empty() && (lattice || unmatched.is_empty()));
        match corrupt.len() {
            1 => assert!(leak.is_empty() && returned.is_empty() && moved.iter().chain(&unmatched).all(known)),
            _ => {
                let back = |field: &&str| returned.iter().any(|x| x.ends_with(&format!("> {field}")));
                assert!(
                    !leak.is_empty()
                        && ["program", "check share", "w", "v", "masked check", "z"].iter().all(back)
                );
            }
        }
    }
}

#[test]
fn single_lies_on_the_engine_in_the_clear() {
    swept::<Plain>(false, 3);
}

#[test]
#[ignore = "about five minutes on twelve cores"]
fn single_lies_on_the_lattice_engine() {
    swept::<Lattice>(true, 1);
}
