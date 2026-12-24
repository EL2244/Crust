//! What a node asks of its form before it votes, and a full mailbox.

mod testnet;

use bytes::Bytes;
use chain_core::{committee::Committee, label::Label};
use chain_epochs::{Block, Form, Params, elector::InTurn};
use chain_scheme::{Digest48, List, Party, RustCrypto, simplex::Scheme};
use commonware_consensus::{simplex::types::Context, types::Epoch};
use commonware_runtime::{Runner as _, deterministic::Runner};
use futures::{
    FutureExt,
    future::{BoxFuture, join_all, ready},
};
use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering::SeqCst},
};
use testnet::{Id, Options, Testnet, params};

/// Holds blocks up to a height. The first call for a label, that of genesis, gets 1, and later ones get its own.
#[derive(Clone)]
struct Judge(u64, u8, Arc<AtomicBool>);

impl Form<Id, RustCrypto> for Judge {
    const NAME: u32 = 103;

    type Scheme = Scheme<Id, RustCrypto>;
    type Elector = InTurn;

    fn scheme(&self, _: Epoch, party: Party<Id, RustCrypto>) -> Self::Scheme {
        Scheme::new(party)
    }

    fn elector(&self, _: Epoch) -> InTurn {
        InTurn::default()
    }

    fn list(certificate: &List) -> Option<Bytes> {
        Some(certificate.bytes().clone())
    }

    fn holds(&self, _: &Context<Digest48, Id>, block: &Block<Id>) -> BoxFuture<'static, bool> {
        ready(block.header().height <= self.0).boxed()
    }

    fn label(&self, _: Committee) -> BoxFuture<'static, Label> {
        let later = self.2.swap(true, SeqCst);
        ready([if later { self.1 } else { 1 }; 64]).boxed()
    }
}

#[test]
fn a_block_that_the_form_does_not_hold_gets_no_vote() {
    Runner::seeded(51).start(|context| async move {
        let form = Box::new(|_| Judge(3, 0, Arc::default()));
        let mut net = Testnet::formed(context, params(1000, 0), 4, 4, Options::default(), form).await;
        net.start_all(0..4).await;
        net.reach(&[0], 3).await;
        assert!(!net.within(5, &[0], |s| s.tip.height > 3).await);
    });
}

#[test]
fn a_turn_with_another_label_gets_no_vote() {
    for agree in [true, false] {
        Runner::seeded(52).start(|context| async move {
            let params = Params { labelled: true, ..params(12, 1) };
            let form =
                Box::new(move |i| Judge(u64::MAX, if agree { 2 } else { 2 + i as u8 }, Arc::default()));
            let mut net = Testnet::formed(context, params, 4, 4, Options::default(), form).await;
            net.start_all(0..4).await;
            net.reach(&[0], 10).await;
            assert_eq!(net.within(5, &[0], |s| s.tip.height > 10).await, agree);
        });
    }
}

/// A change waits for a newcomer, so members post their next keys. The term lasts one epoch or two.
#[test]
fn a_label_is_asked_for_only_where_a_turn_is_due() {
    for refresh in [1, 2] {
        Runner::seeded(53).start(|context| async move {
            let (params, asked) =
                (Params { labelled: true, ..params(20, refresh) }, Arc::<AtomicBool>::default());
            let shared = Arc::clone(&asked);
            let form = Box::new(move |_| Judge(22, 1, shared.clone()));
            let mut net = Testnet::formed(context, params, 5, 4, Options::default(), form).await;
            net.start_all(0..5).await;
            let change = net.change(1, &[0, 1, 2, 3, 4], &[4]).await;
            net.stop(4).await;
            assert!(net.submit(&change, &[0, 1, 2]).await);
            asked.store(false, SeqCst);
            net.reach(&[0], 22).await;
            assert_eq!(asked.load(SeqCst), refresh == 1);
        });
    }
}

#[test]
fn a_full_mailbox_drops_no_request() {
    Runner::seeded(54).start(|context| async move {
        let mut net = Testnet::new(context, params(1000, 0), 4, 4, Options::default()).await;
        net.start_all(0..4).await;
        let answers = join_all((0..600).map(|_| net.node(0).status())).await;
        assert!(answers.iter().all(Option::is_some));
    });
}
