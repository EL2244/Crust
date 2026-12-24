//! The rounds in which each place may report, and searches in lists.
use super::*;

#[test]
fn an_evaluator_reports_in_its_last_reply_and_the_first_one_also_in_step_seven() {
    for (kind, first, second) in [(Kind::Nonces, vec![7], vec![7]), (Kind::Attempts, vec![8, 10], vec![9])] {
        let session = Session { kind, plan: 1, roles: [0, 1, 2], message: Vec::new(), items: vec![(0, 0)] };
        let mut current = Current {
            session,
            given: Default::default(),
            exchanges: 3,
            told: Default::default(),
            round: 0,
            view: [0; 64],
            deliveries: Default::default(),
            done: [false; 3],
            replies: [None, None, None],
            asked: [false; 3],
            sent: [[0; 64]; 3],
            replay: [false; 3],
        };
        let mut found: [Vec<usize>; 3] = Default::default();
        for round in 0..12 {
            current.round = round;
            for m in 0..3 {
                found[m].extend(current.may_report(m).then_some(round));
            }
        }
        assert_eq!(found, [Vec::new(), first, second]);
    }
}

#[test]
fn searches_find_an_entry_that_is_not_the_last() {
    let rounding = |nu| Fact::Rounding(nu, vec![0; 1280]);
    assert!(decided(&[rounding(0), rounding(1)], &Fact::Rounding(0, vec![1; 1280])));
    let (pk, _) = crate::keys::generate(&[6; 32]).unwrap();
    let mut c = Coordinator::new(&pk, [0; 64], b"", b"", &[9; 32], 1, 1, 0, 1, vec![[0, 1, 2]]).unwrap();
    c.failed = vec![[0, 1, 2], [1, 2, 3]];
    assert!(c.has_failed(&[0, 1, 2]));
}
