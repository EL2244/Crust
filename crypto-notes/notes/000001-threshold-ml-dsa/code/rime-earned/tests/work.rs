//! Tests of lengths that cost no pass over the lists of sets or over public data.
mod common;
#[path = "support/watch.rs"]
mod watch;

use common::pieces::{holders, start, step};
use harness::seed::Seeds;
use rime_earned::pieces::Relay;
use rime_earned::{Abort, Row, fixed_set};
use watch::*;

/// The lengths on pieces follow from the row. The guard of a reply reads the lists, no more in round 2
/// than in round 3.
#[test]
fn lengths_on_pieces_list_no_sets() {
    on_a_deep_stack(|| {
        let mut parties = holders(&Row::find(101).unwrap(), Seeds::Run(5)).unwrap();
        let mut relay = Relay::new(&parties[0].description).unwrap();
        let go = |(i, p)| start(p, &Seeds::Run(5).get("run", i, 0)).unwrap();
        let (mut sent, mut freed): (Vec<_>, _) =
            (parties.iter_mut().enumerate().map(go).collect(), Vec::new());
        for _ in 1..5 {
            let due = (sent.concat().len(), 0, Vec::new());
            assert_eq!(watched(|| parties[0].run.as_ref().unwrap().reply_len()), due);
            assert_eq!(watched(|| relay.takes(1, &[])), (false, 0, Vec::new()));
            let (why, _, more) = watched(|| step(&mut parties[0], &[], 1).err());
            assert_eq!(why, Some(Abort::Malformed));
            freed.push(more.len());
            let reply = relay.round(&sent).unwrap();
            sent = parties.iter_mut().map(|p| step(p, &reply, 1).unwrap()).collect();
        }
        assert_eq!(freed[1], freed[2]);
    });
}
#[test]
fn the_relay_of_a_fixed_set_hashes_nothing_for_a_false_length() {
    on_a_deep_stack(|| {
        let mut parties = common::fixed::holders(&Row::find(202).unwrap(), Seeds::Run(5)).unwrap();
        let mut relay = fixed_set::Relay::new(&parties[0].description).unwrap();
        let mut sent: Vec<_> = parties.iter_mut().map(|p| p.start(&[1; 32]).unwrap()).collect();
        for _ in 1..5 {
            assert!(watched(|| relay.takes(1, &[])).1 < 64);
            let replies = relay.round(&sent).unwrap();
            sent = parties
                .iter_mut()
                .zip(&replies)
                .map(|(p, m)| common::fixed::step(p, m, 1).unwrap())
                .collect();
        }
        assert_eq!(watched(|| relay.takes(1, &sent[0][1..])), (false, 0, Vec::new()));
    });
}
