//! A certificate that is refused leaves no trace.

mod four;

use bytes::Bytes;
use chain_locked::{Certificate, Deliver, Outbox};
use chain_scheme::Digest48;
use commonware_codec::Decode;
use commonware_consensus::{
    simplex::types::{Proposal, Subject},
    types::{Epoch, Round, View},
};
use commonware_cryptography::certificate::Scheme as _;
use commonware_p2p::Receiver;
use commonware_parallel::Sequential;
use commonware_utils::test_rng;
use four::{Four, Queue, passes};
use futures::FutureExt;

fn at(view: u64) -> Proposal<Digest48> {
    Proposal::new(Round::new(Epoch::new(7), View::new(view)), View::new(view - 1), Digest48([5; 48]))
}

fn junk() -> Certificate {
    Certificate::Signed(Bytes::from(vec![7; freshet::FINAL_LEN]))
}

#[test]
fn a_false_certificate_is_refused_again() {
    let (four, proposal) = (Four::new(), &at(5));
    let scheme = four.scheme(0, Outbox::new(false).0);
    for subject in [Subject::Notarize { proposal }, Subject::Finalize { proposal }] {
        assert!(!passes(&scheme, subject, &junk()) && !passes(&scheme, subject, &junk()));
    }
}

#[test]
fn a_false_certificate_bars_no_true_one_and_drops_no_notarization() {
    let (four, (outbox, inbox)) = (Four::new(), Outbox::new(false));
    let mut formed = Deliver::new(Queue(four.who[0].clone(), Vec::new()), four.who[0].clone(), inbox);
    let (node, subject) = (four.scheme(0, outbox), Subject::Notarize { proposal: &at(4) });
    assert!(!passes(&node, subject, &junk()));
    let votes: Vec<_> = (1..4).map(|i| four.scheme(i, Outbox::new(false).0).sign(subject).unwrap()).collect();
    node.verify_attestations(&mut test_rng(), subject, votes, &Sequential);
    assert!(formed.recv().now_or_never().is_some());

    let (node, proposal) = (four.scheme(1, Outbox::new(false).0), &four.proposal);
    let salted = Certificate::decode_cfg(four.certificates[0].clone(), &4).unwrap();
    assert!(passes(&node, Subject::Notarize { proposal }, &salted));
    assert!(!passes(&node, Subject::Finalize { proposal: &at(16) }, &junk()));
    assert_eq!(node.sign(Subject::Finalize { proposal }).unwrap().signature.get().unwrap().form(), 2);
}
