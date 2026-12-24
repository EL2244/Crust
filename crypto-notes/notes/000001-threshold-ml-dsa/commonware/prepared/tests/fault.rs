//! The mark of a fault is common to the process, so this test has a program of its own.

mod testnet;

use chain_epochs::Form;
use chain_prepared::{
    board::{Entry, Session},
    mocks::{Act, Cheat},
};
use chain_scheme::{Backend, Digest48, Plain, RustCrypto};
use commonware_consensus::{
    simplex::types::Context,
    types::{Epoch, Round, View},
};
use commonware_p2p::Receiver as _;
use commonware_runtime::{Clock, Runner, deterministic};
use futures::FutureExt;
use std::{sync::atomic::Ordering::SeqCst, time::Duration};
use testnet::{Id, Shape, Testnet};

/// Meets a fault just before it signs its first receipt.
struct Faults;
impl Cheat for Faults {
    fn claims(&self, _: &Session, _: &mut Entry) -> Act {
        Plain::faulted().store(true, SeqCst);
        Act::Changes
    }
}

#[test]
fn nothing_leaves_after_a_fault_in_signing() {
    deterministic::Runner::default().start(|context| async move {
        let mut net = Testnet::<2>::new(context, Shape::small(), 4, 4).await;
        let (_, mut listener) = net.channel(3).await;
        net.start(0..3).await;
        net.reach(&[0], 9).await;
        net.stop(2).await;
        for faulted in [false, true] {
            Plain::faulted().store(faulted, SeqCst);
            net.context.sleep(Duration::from_secs(1)).await;
            while listener.recv().now_or_never().is_some() {}
            net.context.sleep(Duration::from_secs(1)).await;
            assert_eq!(listener.recv().now_or_never().is_none(), faulted);
            assert_eq!(built(&net).await.is_none(), faulted);
        }
    });
    Plain::faulted().store(false, SeqCst);
    deterministic::Runner::default().start(|context| async move {
        let mut net = Testnet::<2>::new(context, Shape::small(), 4, 4).await;
        net.start_with(0, false, Some(std::sync::Arc::new(Faults))).await;
        net.start(1..4).await;
        while !Plain::faulted().load(SeqCst) {
            net.context.sleep(Duration::from_millis(1)).await;
        }
        Plain::faulted().store(false, SeqCst);
        let record = chain_prepared::service::record(&built(&net).await.unwrap()).unwrap();
        assert!(!record.entries.iter().any(|entry| matches!(entry, Entry::Heads { reader: 1, .. })));
    });
}

/// The record that node 0 would propose on its newest final block.
async fn built(net: &Testnet<2>) -> Option<bytes::Bytes> {
    let tip = net.node(0).finalized().await.unwrap();
    let context = Context {
        round: Round::new(Epoch::new(0), View::new(tip.view + 1)),
        leader: net.ids[0].clone(),
        parent: (View::new(tip.view), Digest48(tip.header.digest())),
    };
    Form::<Id, RustCrypto>::build(net.form(0), &context, &tip.header)
}
