//! What each call of a set-up leaves on the stack, for this crate and glaze-lasting-levers. The root of a test names
//! the form.
use crate::stack::wiped;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::{Lattice, Plain};
use own::setup::{self, Allowed};

fn set_up<E: Allowed + Send>(t: usize, n: usize) {
    let members = own::deal::members(t, n, &[2; 32]);
    let (request, mut crs) =
        (setup::Request::new(members[0].key(), t, n, crate::FORM).expect("a request"), Crs::new());
    request.expand(&mut crs);
    let (mut hub, task) = setup::Coordinator::<E>::new(&request);
    let fresh = Vec::from_iter((0..n).map(|i| [i as u8 + 1; 64]));
    let start = |i: usize| setup::Party::<E>::start(&crs, &members[i], &request, &task, 0, &fresh[i]);
    let started = (0..n).map(|i| wiped("start", || start(i)).expect("a start"));
    let (mut parties, mut sent): (Vec<_>, Vec<_>) = started.unzip();
    for round in 0..24 {
        sent.iter().enumerate().for_each(|(i, m)| hub.take(i, m).expect("a message"));
        let replies = hub.close().expect("replies").0;
        sent.clear();
        for (i, party) in parties.iter_mut().enumerate() {
            let mut step = || party.round(&crs, &replies[i]).expect("a step");
            match if i < 2 { wiped(&format!("round {round}"), step) } else { step() } {
                setup::Step::Send(message) => sent.push(message),
                setup::Step::Done(_) => assert_eq!(round, 23),
            }
        }
    }
}

#[test]
fn each_round_of_a_set_up_wipes_its_frames() {
    set_up::<Lattice>(3, 4);
    set_up::<Plain>(3, 5);
}
