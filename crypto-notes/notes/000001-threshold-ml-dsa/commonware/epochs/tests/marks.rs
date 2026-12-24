//! A newcomer marks its key for each change that lists it.

mod testnet;

use chain_epochs::Change;
use commonware_runtime::{Runner as _, deterministic::Runner};
use commonware_utils::ordered::Map;
use testnet::{Options, Testnet, key, params};

/// The first change waits for newcomer 5, which is silent, and the second leaves it out.
#[test]
fn a_newcomer_marks_a_later_change_too() {
    Runner::seeded(55).start(|context| async move {
        let mut net = Testnet::new(context, params(6, 0), 6, 4, Options::default()).await;
        net.start_all(0..5).await;
        let later = net.change(2, &[0, 1, 2, 3, 4], &[4]).await;
        let listed = later.names.iter_pairs().map(|(id, key)| (id.clone(), key.clone()));
        let silent = (net.ids[5].clone(), Some(key(&[9; 32])));
        let first = Change { sequence: 1, names: Map::from_iter_dedup(listed.chain([silent])) };
        assert!(net.submit(&first, &[0, 1, 2]).await);
        net.reach(&[0, 1, 2, 3, 4], 20).await;
        assert_eq!(net.status(0).await.origin.height, 0);
        assert!(net.submit(&later, &[0, 1, 2]).await);
        net.pass_turn(&[0, 1, 2, 3, 4], 0).await;
        assert!(net.status(4).await.signer);
    });
}
