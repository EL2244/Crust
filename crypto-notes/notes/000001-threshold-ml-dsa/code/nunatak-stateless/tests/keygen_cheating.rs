//! Key generation beside one cheating party: each cheating move of proofs/stateless-keygen.md, section 6, that
//! applies at four parties is refused (its author is named) or outlasted, and the honest parties end with one true
//! key, beside an honest twin on the same seeds that names nobody.
mod common;

use common::{Generated, keygen_parties, run_keygen};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::ring::{add, centre};
use nunatak_stateless::keygen::{Lie, Step};
use nunatak_stateless::keys::{Keys, PIECE_LEN, givers};
use nunatak_stateless::tags;
use std::sync::OnceLock;

/// The seeds of every play.
const SEEDS: Seeds = Seeds::Fixed("keygen cheating");

/// A run on the shared seeds, with these parties cheating, and the parties after it.
fn play(lies: &[(usize, Lie)]) -> (Generated, Vec<nunatak_stateless::keygen::Party>) {
    let (purpose, mut parties) = keygen_parties(SEEDS);
    for k in 0..lies.len() {
        parties[lies[k].0].cheat(lies[k].1);
    }
    let g = run_keygen(&mut Meter::new(4), &purpose, &mut parties);
    (g, parties)
}

/// The honest twin: all four parties end with keys and nobody is named.
fn twin() -> &'static Generated {
    static TWIN: OnceLock<Generated> = OnceLock::new();
    TWIN.get_or_init(|| {
        let (g, _) = play(&[]);
        assert!(g.done && g.named == [false; 4], "the honest twin");
        for i in 0..4 {
            assert!(g.stored[i].is_some());
        }
        g
    })
}

/// Checks that the honest parties (all but cheater) that hold keys agree on one key of FIPS 204's form, that at
/// least three parties of the key hold keys, and that no honest party is named. Gives the honest parties with keys.
fn honest_key(g: &Generated, cheater: usize) -> Vec<usize> {
    let mut keys: Vec<Option<Keys>> = Vec::new();
    let mut holders = Vec::new();
    for i in 0..4 {
        keys.push(g.stored[i].as_ref().map(|b| Keys::decode(b).expect("stored keys decode")));
        if keys[i].is_some() {
            holders.push(i);
        }
        assert!(!g.named[i] || i == cheater, "honest party {i} named");
    }
    assert!(holders.len() >= 3, "holders {holders:?}");
    let mut honest = Vec::new();
    for &i in &holders {
        if i != cheater {
            honest.push(i);
        }
    }
    assert!(honest.len() >= 2);
    let first = keys[honest[0]].as_ref().unwrap();
    let mut s = vec![0u32; PIECE_LEN];
    for j in 0..4 {
        let mut held = None;
        for &i in &honest {
            let k = keys[i].as_ref().unwrap();
            assert_eq!((k.kd, &k.pk), (first.kd, &first.pk), "party {i}");
            if i != j {
                if let Some(p) = &held {
                    assert_eq!(p, &k.pieces[j], "piece {j} at {i}");
                }
                held = Some(k.pieces[j].clone());
            }
        }
        let p = held.expect("an honest holder of each piece");
        for c in 0..PIECE_LEN {
            s[c] = add(s[c], p[c]);
        }
    }
    for c in 0..PIECE_LEN {
        assert!((-4..=4).contains(&centre(s[c])), "coefficient {c}");
    }
    honest
}

/// A play with one lie: the honest parties end with one key, and the lie's author is named if named is true.
fn outcome(cheater: usize, lie: Lie, named: bool) -> Generated {
    let _ = twin();
    let (g, _) = play(&[(cheater, lie)]);
    honest_key(&g, cheater);
    assert_eq!(g.named[cheater], named, "{lie:?}: named {:?}", g.named);
    g
}

#[test]
fn silent_at_every_step() {
    let g = outcome(3, Lie::Silent(Step::Hello), false);
    assert!(g.stored[3].is_none());
}

#[test]
fn silent_at_the_dealing() {
    let g = outcome(1, Lie::SilentAt(Step::Deal), false);
    assert!(g.stored[1].is_none());
}

#[test]
fn silent_from_the_accept() {
    let g = outcome(0, Lie::Silent(Step::Accept), false);
    assert!(g.stored[0].is_none());
}

#[test]
fn false_bytes_to_all_name_the_listed_dealer_and_the_list_changes() {
    let g = outcome(0, Lie::FalseDeal(None), true);
    assert_eq!((g.counts.lists, twin().counts.lists), (2, 1));
    assert!(g.counts.complaints >= 1);
}

#[test]
fn false_bytes_to_one_name_the_dealer_and_three_accepts_keep_the_list() {
    let g = outcome(1, Lie::FalseDeal(Some(2)), true);
    assert_eq!(g.counts.lists, 1);
    assert!(g.done && g.stored[2].is_some());
}

#[test]
fn a_false_complaint_proves_nothing_and_names_nobody() {
    let g = outcome(2, Lie::FalseComplaint, false);
    assert_eq!(g.counts.lists, 1);
    assert!(g.done && g.counts.complaints >= 1);
}

#[test]
fn silent_from_the_commit() {
    let g = outcome(2, Lie::Silent(Step::Commit), false);
    assert!(g.stored[2].is_none());
}

#[test]
fn a_false_square_with_its_true_sum_is_named_by_the_coordinator() {
    let g = outcome(1, Lie::FalsePoint(1), true);
    assert!(g.counts.repeats >= 1);
}

#[test]
fn a_false_cube_with_its_true_sum_is_named_by_the_coordinator() {
    outcome(3, Lie::FalsePoint(2), true);
}

#[test]
fn a_false_square_with_a_sum_that_fits_fails_the_check() {
    outcome(0, Lie::FalseShare(1), true);
}

#[test]
fn a_false_cube_with_a_sum_that_fits_fails_the_check() {
    outcome(2, Lie::FalseShare(2), true);
}

#[test]
fn a_false_proof_fails_the_check() {
    outcome(1, Lie::FalseProof, true);
}

#[test]
fn false_macs_on_a_proof_are_outlasted_by_its_signature() {
    let g = outcome(3, Lie::FalseProofTags, false);
    assert!(g.stored[3].is_some() && g.done);
}

#[test]
fn silent_at_the_proof() {
    let g = outcome(0, Lie::Silent(Step::Prove), false);
    assert!(g.stored[0].is_none());
}

#[test]
fn false_ends_are_outlasted_and_named() {
    outcome(2, Lie::FalseEnds, true);
}

#[test]
fn false_macs_on_ends_are_outlasted() {
    let g = outcome(1, Lie::FalseEndsTags, false);
    assert!(g.stored[1].is_some());
}

#[test]
fn silent_at_the_openings() {
    outcome(3, Lie::SilentAt(Step::Cubes), false);
    outcome(0, Lie::SilentAt(Step::Key), false);
}

#[test]
fn a_false_opening_of_the_cubes_is_outlasted_and_named() {
    outcome(1, Lie::FalseOpening(3), true);
}

#[test]
fn a_false_opening_of_t_is_outlasted_and_named() {
    outcome(2, Lie::FalseOpening(4), true);
}

#[test]
fn false_key_tags_leave_each_prover_the_true_set_among_two() {
    let (g, _) = play(&[(3, Lie::FalseKeyTags)]);
    let honest = honest_key(&g, 3);
    assert!(g.done);
    let mut disputed = 0;
    for &p in &honest {
        let k = Keys::decode(g.stored[p].as_ref().unwrap()).unwrap();
        let seed_p = Keys::decode(g.stored[(p + 1) % 4].as_ref().unwrap()).unwrap().seeds[p];
        for w in 0..4 {
            if w != p {
                let (chi, masks) = tags::lasting(&seed_p, &k.kd, k.rules, w);
                let truth = tags::key_tags(&chi, &masks, &k.pieces[w]);
                for giver in givers(p, w) {
                    let set = &k.key_tags[w][giver];
                    assert!(giver == 3 || *set == truth, "prover {p}, verifier {w}, giver {giver}");
                    disputed += (*set != truth) as usize;
                }
            }
        }
    }
    assert!(disputed > 0);
}

#[test]
fn a_late_party_joins_when_too_few_accept() {
    let _ = twin();
    let (g, _) = play(&[(0, Lie::Silent(Step::Accept)), (3, Lie::Late(Step::Hello))]);
    let honest = honest_key(&g, 0);
    assert_eq!(honest, vec![1, 2, 3]);
}

#[test]
fn a_late_party_takes_its_bytes_from_holders_when_a_dealer_serves_it_nothing() {
    let _ = twin();
    let (g, _) = play(&[(0, Lie::Silent(Step::Accept)), (0, Lie::NoServe), (3, Lie::Late(Step::Hello))]);
    let honest = honest_key(&g, 0);
    assert_eq!(honest, vec![1, 2, 3]);
}
