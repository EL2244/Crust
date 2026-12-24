//! Each play with its control.
use harness::stock;
use mldsa::Poly;
use mldsa::ring::{add, multiply};
use mldsa::sample::sample_in_ball;
use resets::algebra::{from_responses, minus};
use resets::rime_sessions::Branch;
use resets::{Forgery, NEVER, nilas_sessions, rime_keys, rime_sessions};

fn accepted(f: Option<Forgery>) {
    let f = f.expect("a forgery");
    stock::assert_verifies(&f.pk, b"", NEVER, &f.sig);
}

fn rime(t: usize, n: usize, bound: bool) {
    let w = rime_sessions::World::new(t, n, bound);
    accepted(w.two_sessions(&[]).1);
    let (again, forgery) = w.two_sessions(&[1]);
    assert!(forgery.is_none());
    assert_eq!(again, !bound);
    assert!(matches!(w.copy_after_commit(false), Branch::Answered(1..)));
    let beside_good = if bound { Branch::Refused(rime::Abort::Nobody) } else { Branch::Answered(0) };
    assert_eq!(w.copy_after_commit(true), beside_good);
}

#[test]
fn rime_plain_two_of_three() {
    rime(2, 3, false);
}

#[test]
fn rime_bound_two_of_three() {
    rime(2, 3, true);
}

#[test]
fn rime_plain_three_of_five() {
    rime(3, 5, false);
}

#[test]
fn rime_bound_three_of_five() {
    rime(3, 5, true);
}

#[test]
fn rime_key_planted_after_a_copy_of_the_dealer() {
    accepted(rime_keys::planted_key(false, &[1]));
    assert!(rime_keys::planted_key(false, &[]).is_none());
}

#[test]
fn rime_bound_key_planted_only_if_no_party_is_good() {
    assert!(rime_keys::planted_key(true, &[1]).is_none());
    accepted(rime_keys::planted_key(true, &[1, 4]));
}

#[test]
fn nilas() {
    for t in [3, 17] {
        let w = nilas_sessions::World::new(t);
        assert!(w.one_copied(true));
        assert!(!w.one_copied(false));
        accepted(w.all_copied(&[]));
        assert!(w.all_copied(&[1]).is_none());
        assert_eq!(w.restart_on_old_draws(true), (true, false));
        assert_eq!(w.restart_on_old_draws(false), (true, true));
    }
}

#[test]
fn offsets_in_the_first_two_elements_are_found() {
    let (c, d) = (sample_in_ball(b"c", 49), sample_in_ball(b"d", 49));
    let s: [Poly; 5] = std::array::from_fn(|k| std::array::from_fn(|i| ((i * i + k) % 5) as u32));
    let moved = |k: usize| {
        let mut z = s.map(|s| multiply(&s, &minus(&c, &d)));
        (z[k][7], z[k][200]) = (add(z[k][7], 1), add(z[k][200], 1));
        from_responses(&z, &c, &[[0; 256]; 5], &d)
    };
    assert_eq!([moved(0), moved(1), moved(2)], [Some(s), Some(s), None]);
}
