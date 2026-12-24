//! Five validators in one process, on TCP links with ML-DSA identities, the hybrid handshake and the relay.
//! Four start the chain. The fifth joins by a change, and only then do the others admit it.

use chain_epochs::{
    Block, Change, Channels, Config, Lists, Mailbox, Params, directory::Addressed, max_payload_size,
    observer::Rota, start, store::install,
};
use chain_links::{
    identity::{Name, NamedKey, PrivateKey},
    links,
};
use chain_relay::{Place, Settings};
use chain_scheme::{Backend, Digest48, Plain, Shake48, VoteKey};
use commonware_cryptography::Signer as _;
use commonware_p2p::{Address, authenticated::lookup};
use commonware_parallel::Sequential;
use commonware_runtime::{Clock, Quota, Runner as _, Supervisor as _, tokio};
use commonware_utils::{NZU32, NZUsize, ordered::Map};
use harness::seed::fresh;
use std::{net::TcpListener, time::Duration};

const PARAMS: Params = Params {
    length: 20,
    refresh: 3,
    quiet: 1,
    extra: 0,
    distinct: false,
    labelled: false,
    addressed: false,
    form: 0,
    max_members: 16,
    max_items: 8,
    max_payload: 1024,
};

async fn launch(
    context: tokio::Context,
    (identity, seed): (NamedKey, [u8; 32]),
    genesis: &Block<Name>,
    book: &Map<Name, Address>,
    walk: bool,
) -> Mailbox<Name> {
    let me = identity.public_key();
    let Some(Address::Symmetric(listen)) = book.get_value(&me) else { unreachable!() };
    let most = commonware_p2p::max_message_size(&[max_payload_size::<Name, Plain, Lists>(&PARAMS)]);
    let config =
        lookup::Config::local(links(identity), b"tcp-example", *listen, NZUsize!(16), most, NZUsize!(256));
    let (mut network, oracle) = lookup::Network::new(context.child("network"), config);
    let mut channel = |number| network.register(number, Quota::per_second(NZU32!(512)));
    let rota = Rota::default();
    let voters = rota.clone();
    let relay = chain_relay::Config {
        me,
        place: Place::Multiplexer,
        committees: move |epoch| voters.voters(epoch),
        layout: chain_relay::Lists::ML_DSA_65,
        blocker: oracle.clone(),
        settings: Settings::default(),
    };
    let relay = chain_relay::start::<Digest48, Shake48, _, _, _, _, _, _, _, _>(
        context.child("relay"),
        relay,
        channel(0),
        channel(1),
    );
    let channels = Channels {
        votes: relay.votes,
        certificates: relay.certificates,
        resolver: channel(2),
        backfill: channel(3),
        broadcast: channel(4),
        gossip: channel(5),
    };
    network.start();
    install(context.child("install"), format!("keys-{me}"), &seed, &fresh()).await;
    let config = Config::<_, Plain, _, _, _, _> {
        params: PARAMS,
        genesis: genesis.clone(),
        form: Lists,
        blocker: oracle.clone(),
        peers: oracle.clone(),
        directory: Box::new(Addressed(oracle, book.clone())),
        observer: Box::new(rota),
        strategy: Sequential,
        partition: format!("chain-{me}"),
        key_partition: format!("keys-{me}"),
        bootstrap: if walk { book.iter().filter(|peer| **peer != me).cloned().collect() } else { Vec::new() },
        walk,
        trusted: None,
        attest_every: 0,
        payload: 1024,
        timeout: Duration::from_secs(1),
        tick: Duration::from_secs(1),
        me,
    };
    start(context.child("node"), config, channels).0
}

/// Waits until `node` runs in a term that began above `height`, and gives the height of that turn.
async fn turn_above(context: &tokio::Context, node: &Mailbox<Name>, height: u64) -> u64 {
    loop {
        let status = node.status().await.expect("the node runs");
        if status.entered && status.origin.height > height {
            return status.origin.height;
        }
        context.sleep(Duration::from_millis(20)).await;
    }
}

fn main() {
    let mut parties: Vec<(NamedKey, [u8; 32])> =
        (0..5).map(|_| (NamedKey::from(PrivateKey::new(&fresh())), fresh())).collect();
    let address = || TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap();
    let book =
        Map::from_iter_dedup(parties.iter().map(|(id, _)| (id.public_key(), Address::Symmetric(address()))));
    let entry = |(id, seed): &(NamedKey, [u8; 32])| (id.public_key(), VoteKey::new(Plain::generate(seed).1));
    let newcomer = parties.pop().unwrap();
    let members = Map::from_iter_dedup(parties.iter().map(entry));
    let genesis = Block::genesis(&PARAMS, members.clone(), &fresh()).unwrap();

    let config = tokio::Config::default();
    let folder = config.storage_directory().clone();
    tokio::Runner::new(config).start(|context| async move {
        let validator = |i: usize| context.child("validator").with_attribute("index", i);
        let mut nodes = Vec::new();
        for (i, party) in parties.into_iter().enumerate() {
            nodes.push(launch(validator(i), party, &genesis, &book, false).await);
        }
        let forced = turn_above(&context, &nodes[0], 0).await;
        println!("block {forced} is a forced turn");

        let (name, key) = entry(&newcomer);
        let names = members.iter().map(|id| (*id, None)).chain([(name, Some(key))]);
        let change = Change { sequence: 1, names: Map::from_iter_dedup(names) };
        let fifth = launch(validator(4), newcomer, &genesis, &book, true).await;
        // A forced turn drops a change that is not ripe, so the members approve it again in each term.
        let mut height = forced;
        loop {
            let mut approvals = Vec::new();
            for node in &nodes {
                turn_above(&context, node, height - 1).await;
                approvals.extend(node.approve(change.clone()).await);
            }
            nodes[0].submit(change.clone(), approvals).await;
            height = turn_above(&context, &nodes[0], height).await;
            if nodes[0].status().await.unwrap().members.len() == 5 {
                break;
            }
        }
        turn_above(&context, &fifth, height - 1).await;
        assert!(fifth.status().await.unwrap().signer);
        println!("block {height} names the fifth validator");
        let next = turn_above(&context, &fifth, height).await;
        println!("block {next} is a turn that five validators pass");
    });
    let _ = std::fs::remove_dir_all(folder);
}
