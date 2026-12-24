//! The erasures that only this module can see.
use harness::{Meter, seed::Seeds};

use super::super::*;
use crate::coordinator::{Preparing, Turn};
use crate::sealed::sealed_task;

fn held(party: &Prepare) -> [usize; 3] {
    [party.share.len(), party.share_q.len(), party.draw.len()]
}

#[test]
fn the_copy_of_the_share_and_the_sealed_secret_go_at_a_failure_and_at_the_end() {
    let mut world = crate::run::World::unsealed(5, Seeds::Fixed("prepare"));
    let committee = world.committee(3, 0, 5);
    let on = world.keygen(&mut Meter::new(5), &committee, 0).ok().unwrap();
    let (task, share) = (Task::batch(&on, &[1, 2, 3, 4, 5], 4, 2, 3).unwrap(), |i: usize| {
        world.nodes[i].share.as_ref().unwrap()
    });
    let mut sealed: Prepare =
        Prepare::start_sealed(share(0), sealed_task(task.clone()), Secret::new(vec![1; 128])).unwrap().0;
    assert_eq!(held(&sealed), [SHARE, LEN_L, 128]);
    assert!(sealed.round(&[]).is_err());
    assert_eq!(held(&sealed), [0; 3]);
    // A party without outputs ends at the commit point, and a holder with its batch.
    let mut desk: Preparing = Preparing::start_on(&on, task.clone(), [[1; 64], [2; 64]]).0;
    let start = |i: usize| {
        Prepare::start(share(i), &task.write(), &[i as u8; 64]).map(|(party, sent)| (party, Some(sent)))
    };
    let (mut parties, mut messages): (Vec<_>, Vec<_>) = (0..5).flat_map(start).unzip();
    for round in 1..21 {
        let (Ok(Turn::Reply(reply)) | Ok(Turn::Done(_, reply))) = desk.round(&messages) else {
            panic!("round {round}")
        };
        let answer = |(i, party): (usize, &mut Prepare)| match party.round(&reply.to(i)) {
            Ok(Step::Send(message) | Step::Done(_, message)) => Some(message),
            Err(_) => None,
        };
        messages = parties.iter_mut().take(if round < 18 { 5 } else { 3 }).enumerate().map(answer).collect();
        messages.truncate(if round < 18 { 5 } else { 3 });
        assert_eq!(
            (held(&parties[0])[0] == 0, held(&parties[4])[1] == 0),
            (round == 20, round >= 17),
            "round {round}"
        );
    }
    assert!(parties.iter().all(|party| held(party) == [0; 3]));
}

#[test]
fn a_stage_and_a_void_attempt_leave_few_bytes_to_wipe() {
    fn place<T>(_: &[T]) -> usize {
        size_of::<T>()
    }
    let word = size_of::<usize>();
    assert!(size_of::<Stage<Plain>>() <= 3 * word);
    assert_eq!(place(&Outputs::default().attempts), word);
}
