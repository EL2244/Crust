//! Each check runs on all three forms of the step, so each is seen to pass and to fail.
mod common;
use common::*;
use reshare_leak::attack::edge;
use reshare_leak::receive::Form::{Faulty, Fixed, LateRefusal};
use reshare_leak::receive::receive_fixed;
use reshare_leak::typed::{Received, Secret, receive_typed};
use reshare_leak::{P, Q};

#[test]
fn honest_runs_keep_the_key_in_every_form() {
    assert_eq!(FORMS.map(|f| honest_runs(f, 1000)), [1000; 3]);
}

#[test]
fn each_passed_run_of_the_attack_shows_a_parity() {
    let expected = [(10_138, 10_138), (10_138, 10_138), (0, 0)];
    assert_eq!(FORMS.map(|f| attack(f, Some(edge(f)), 20_000)), expected);
}

#[test]
fn without_the_shift_the_guess_is_at_chance() {
    assert_eq!(FORMS.map(|f| attack(f, None, 20_000)), [(20_000, 10_138); 3]);
}

#[test]
fn the_repair_refuses_both_aimed_words() {
    assert_eq!(attack(Fixed, Some(edge(Faulty)), 20_000), (0, 0));
    assert_eq!(attack(Fixed, Some(edge(LateRefusal)), 20_000), (0, 0));
}

#[test]
fn an_approval_shows_about_four_bits() {
    assert_eq!(FORMS.map(|f| approvals(f, edge(f), 2000)), [(8615, 0), (8615, 0), (0, 0)]);
}

#[test]
fn the_weak_test_misses_the_late_refusal() {
    assert_eq!(FORMS.map(|f| weak_test(f)[2]), [504, 0, 0]);
}

#[test]
fn the_strong_test_catches_both_faulty_forms() {
    assert_eq!(FORMS.map(strong_test), [(782, 0), (0, 184), (0, 0)]);
}

#[test]
fn twin_worlds_have_unequal_keys_and_equal_views() {
    for i in 0..100 {
        let a = world("reshare-leak/twin", i, i);
        let b = twin(&a);
        assert_eq!(view(&a), view(&b));
        assert_ne!(a.first.share, b.first.share);
        assert!((-4..=4).contains(&b.key) && (a.key - b.key).abs() == 1);
        assert_ne!(view(&a), view(&world("reshare-leak/twin", i, i + 1)));
    }
}

#[test]
fn two_worlds_part_only_if_the_script_reaches_the_threshold() {
    assert_eq!(FORMS.map(|f| two_worlds(f, Script::Edges)), [(0, 0); 3]);
    assert_eq!(FORMS.map(|f| two_worlds(f, Script::Multiples)), [(14, 14), (14, 14), (0, 0)]);
}

#[test]
fn only_the_repair_follows_the_simulator() {
    assert_eq!(FORMS.map(worlds_off_the_simulator), [8, 8, 0]);
}

#[test]
fn the_typed_step_equals_the_repair() {
    for x in [0, 1, Q - 1, Q, 2 * Q - 1, 2 * Q, P / 2, P - 1, u64::MAX] {
        for pads in [0, 1, Q - 1, Q, 2 * Q - 2, u64::MAX] {
            let typed = receive_typed(Received::new(x), Secret::new(pads), 2);
            assert_eq!(typed.map(|p| p.release_to_check()), receive_fixed(x, pads, 2));
        }
    }
}
