//! A chain with no classical signature in consensus: prepared seeds draw the leaders, a member that
//! slept through the session votes all the same, and a sealed message opens at its view.

#[path = "../tests/testnet/mod.rs"]
mod testnet;

use chain_core::{list, vote};
use chain_prepared::elector::leader;
use commonware_consensus::types::{Epoch, Round, View};
use commonware_runtime::{Runner as _, deterministic::Runner};
use harness::{hex, seed::fresh, stock::assert_verifies};
use testnet::{Shape, Testnet};
use varve::Plan;

fn main() {
    let seed = u64::from_be_bytes(fresh());
    println!("The run has the seed {seed}. Keys are fixed.");
    Runner::seeded(seed).start(|context| async move {
        let shape = Shape { plan: Plan { views: 480, ..Shape::keyed().plan }, ..Shape::keyed() };
        let mut net = Testnet::<2>::new(context, shape, 4, 4).await;
        net.start(0..3).await;
        println!("Three of four validators start. The first epoch has no seeds, and leaders go in turn.");
        net.reach(&[0], 390).await;
        net.start([3]).await;
        net.reach(&[0, 1, 2, 3], 412).await;
        println!("The table for the second epoch has the dealers {:?}.", net.dealers(3, 1).unwrap());

        let round = |view| Round::new(Epoch::new(1), View::new(view));
        let message = *b"a bid that opens at view sixty..";
        let margin = net.node(0).finalized().await.unwrap().view + 20;
        let (key, running) = (net.form(0).key(round(60)).unwrap(), net.form(0).table(1).unwrap());
        let sealed = key.seal(&running.setup, b"bid", &message, margin, &fresh()).unwrap();
        println!("A message of 32 bytes is sealed to view 60 in {} bytes.", sealed.len());

        net.stop(0).await;
        net.reach(&[1, 2, 3], 430).await;
        println!("One dealer stops, so each quorum needs the validator that slept.");
        for view in 10..14 {
            let seed = net.form(3).seed(round(view)).unwrap();
            assert_eq!(net.form(1).seed(round(view)), Some(seed));
            println!(
                "View {view} has the seed {}, which names leader {}.",
                hex(&seed[..8]),
                leader(&seed, 4)
            );
        }
        assert!(net.form(3).unlock(round(60)).is_none());
        net.reach(&[1, 2, 3], 472).await;
        assert_eq!(net.form(3).unlock(round(60)).unwrap().unseal(b"bid", &sealed), Some(message));
        println!("The votes on view 60 open the message.");

        let last = net.node(3).finalized().await.unwrap();
        let payload = last.header.digest().to_vec();
        let about = vote::Proposal { epoch: 1, view: last.view, parent: last.parent, payload };
        let body = vote::body(&vote::Subject::Finalize(about));
        let members = net.status(3).await.members;
        for (at, i) in list::signers(4, 3, &last.list).unwrap().into_iter().enumerate() {
            let signed = vote::message(&last.header.domain, i, &body);
            assert_verifies(members.values()[i].bytes(), b"", &signed, list::signature(4, &last.list, at));
        }
        println!("Stock verifiers accept the votes that finalize block {}.", last.header.height);
    });
}
