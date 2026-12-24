//! The width of a round at the edge of rule 5. N = 8, f = 2, and lists hold six parts.

use bytes::Bytes;
use chain_relay::{
    Lists, Settings,
    core::{Action, Relay},
    wire::Kind,
};
use commonware_cryptography::Sha256;
use std::time::Duration;

const PART: usize = 100;
const SUBJECT: [u8; 3] = [Kind::Nullify as u8, 5, 3];

#[test]
fn a_gap_of_half_a_certificate_is_asked_of_a_second_holder() {
    let layout = Lists { before: 0, width: 2, after: 0, part: PART, offset: 0 };
    let node = |me| Relay::<_, Sha256>::new(Settings::default(), layout, 5, 8, Some(me), 32, [me as u8; 32]);
    let parts: Vec<u8> = (0..6).flat_map(|signer| [signer; PART]).collect();
    let list = Bytes::from([&SUBJECT[..], &[0, 8, 0b11_1111], &parts].concat());
    for (heard, width) in [(3, 2), (2, 1)] {
        let mut peer = node(7);
        for signer in 0..heard {
            peer.vote(Duration::ZERO, signer.into(), &[&SUBJECT[..], &[signer], &[signer; PART]].concat());
        }
        for from in 0..6 {
            let mut holder = node(from);
            assert!(holder.broadcast(Duration::ZERO, list.clone()));
            let [Action::Broadcast(announced)] = &holder.take()[..] else { panic!("one announcement") };
            peer.receive(Duration::from_millis(50), from, announced.clone());
        }
        peer.tick(Duration::from_millis(75));
        assert_eq!(peer.take().len(), width);
    }
}
