//! One validator handles its keys, for `ct.sh`: it stores them, takes its place, votes, posts, offers and approves.

use chain_epochs::{Block, Change, Channels, Config, Lists, Params, max_payload_size, start, store::install};
use chain_scheme::{Backend, Plain, VoteKey};
use commonware_cryptography::{
    Signer as _,
    ed25519::{PrivateKey, PublicKey},
};
use commonware_p2p::simulated::{self, Network};
use commonware_parallel::Sequential;
use commonware_runtime::{Clock as _, Quota, Runner as _, Supervisor as _, deterministic::Runner};
use commonware_utils::{NZU32, NZUsize, ordered::Map};
use harness::seed::fresh;
use std::time::Duration;

fn main() {
    let params = Params {
        length: 4,
        refresh: 1,
        quiet: 1,
        extra: 0,
        distinct: false,
        labelled: false,
        addressed: false,
        form: 0,
        max_members: 4,
        max_items: 4,
        max_payload: 8,
    };
    let seeds: [[u8; 32]; 4] = core::array::from_fn(|_| fresh());
    let ids: Vec<_> = (0..4).map(|i| PrivateKey::from_seed(i).public_key()).collect();
    let keys = seeds.iter().map(|seed| VoteKey::new(ct::open(Plain::generate(seed).1)));
    let members = Map::from_iter_dedup(ids.iter().cloned().zip(keys));
    let genesis = Block::genesis(&params, members.clone(), &[0; 32]).unwrap();
    Runner::seeded(0).start(|context| async move {
        let config = simulated::Config {
            max_size: max_payload_size::<PublicKey, Plain, Lists>(&params) as u32,
            max_peers_per_set: NZUsize!(4),
            disconnect_on_block: true,
            tracked_peer_sets: NZUsize!(1),
        };
        let (network, oracle) = Network::new_with_peers(context.child("network"), config, ids.clone()).await;
        network.start();
        let control = oracle.control(ids[0].clone());
        let channel = async |number| control.register(number, Quota::per_second(NZU32!(1000))).await.unwrap();
        let channels = Channels {
            votes: channel(0).await,
            certificates: channel(1).await,
            resolver: channel(2).await,
            backfill: channel(3).await,
            broadcast: channel(4).await,
            gossip: channel(5).await,
        };
        install(context.child("install"), "keys".into(), &seeds[0], &fresh()).await;
        let config = Config::<_, Plain, _, _, _, _> {
            me: ids[0].clone(),
            params,
            genesis,
            form: Lists,
            blocker: control.clone(),
            peers: oracle.manager(),
            directory: Box::new(()),
            observer: Box::new(()),
            strategy: Sequential,
            partition: "chain".into(),
            key_partition: "keys".into(),
            bootstrap: Vec::new(),
            walk: false,
            trusted: None,
            attest_every: 0,
            payload: 8,
            timeout: Duration::from_millis(100),
            tick: Duration::from_millis(100),
        };
        let (node, _) = start(context.child("node"), config, channels);
        context.sleep(Duration::from_millis(250)).await;
        assert!(node.status().await.unwrap().signer);
        let offered = node.offer().await.unwrap();
        let names = members.map_values(|id, _| (*id == ids[0]).then(|| offered.clone()));
        assert!(node.approve(Change { sequence: 1, names }).await.is_some());
    });
}
