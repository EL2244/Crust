//! A walk ends at the newest turn.

mod forge;
mod testnet;

use chain_epochs::wire::Message;
use commonware_codec::{Decode, Encode};
use commonware_p2p::{Receiver as _, Recipients, Sender as _};
use commonware_runtime::{Runner as _, deterministic::Runner};
use forge::serve;
use testnet::{GOSSIP, Id, Options, Testnet, params};

/// Peer 5 lags and says first that it has nothing. Peer 6 holds two turns.
#[test]
fn a_new_turn_voids_an_earlier_word() {
    Runner::seeded(29).start(|context| async move {
        let all = [0, 1, 2, 3];
        let mut net = Testnet::new(context, params(6, 1), 7, 4, Options::default()).await;
        net.start_all(all).await;
        net.pass_turn(&all, 5).await;
        let (mut ask, mut hear) = net.channel(6, GOSSIP).await;
        let mut whole = Vec::new();
        for above in [4, 10] {
            ask.send(Recipients::One(net.ids[0].clone()), Message::<Id>::Want(above, true).encode(), false);
            while whole.len() < 1 + usize::from(above == 10) {
                let answer = Message::<Id>::decode_cfg(hear.recv().await.unwrap().1, &net.params);
                whole.extend(answer.ok().filter(|answer| matches!(answer, Message::Turn(..))));
            }
        }
        serve(&net, 5, |above, _| Message::Nothing(above)).await;
        serve(&net, 6, move |above, _| match above {
            0..5 => whole[0].clone(),
            5..11 => whole[1].clone(),
            _ => Message::Nothing(above),
        })
        .await;
        net.cut(&all, &[4]).await;
        net.start_with(4, Options { walk: true, only: Some(&[5, 6]), ..net.options }).await;
        assert_eq!(net.status(4).await.origin.height, 11);
    });
}
