//! A set-up among four parties, with party 0 under the watch.
use super::own::member::Member;
use super::own::setup::{Allowed, Coordinator, Party, Request, Step};
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Lattice, Plain};

/// A run up to the round in which party 0 refuses a changed reply, if there is one.
fn run<E: Allowed>(refused: Option<usize>) {
    let ((boxed, places), keys) =
        (Party::<E>::sizes(), |i: usize| (0..4).map(move |j| [(1 + i + j) as u8; 32]));
    let sizes = super::run_sizes(boxed, places);
    let members =
        [0, 1, 2, 3].map(|i| Member::made([7; 64], i, 3, &Vec::from_iter(keys(i))).expect("a member"));
    let request = Request::new(members[0].key(), 3, 4, super::common::SMALL).expect("a request");
    let mut crs = Crs::new();
    request.expand(&mut crs);
    let (mut hub, task) = Coordinator::<E>::new(&request);
    let start =
        |i: usize| Party::<E>::start(&crs, &members[i], &request, &task, 0, &[1; 64]).expect("a start");
    sizes.clean(|| drop(start(0)));
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = (0..4).map(start).unzip();
    for round in 0.. {
        messages.iter().enumerate().for_each(|(i, m)| hub.take(i, m).expect("a message"));
        let mut replies = hub.close().expect("replies").0;
        if refused == Some(round) {
            replies[0][0] ^= 1;
            return assert!(sizes.clean(|| parties[0].round(&crs, &replies[0])).is_err());
        }
        let mut steps = vec![sizes.clean(|| parties[0].round(&crs, &replies[0]))];
        steps.extend((1..4).map(|i| parties[i].round(&crs, &replies[i])));
        for (i, step) in steps.into_iter().enumerate() {
            let Step::Send(message) = step.expect("a step") else { return assert_eq!(refused, None) };
            messages[i] = message;
        }
    }
}

#[test]
fn a_set_up_leaves_no_block_of_state() {
    [None, Some(0), Some(9), Some(12), Some(16)].into_iter().for_each(run::<Plain>);
    run::<Lattice>(None);
}
