//! The life of a small chain on a simulated network: a forced turn, a change of members, a light
//! client, and a thief who reads all disks after a term has ended.

#[path = "../tests/testnet/mod.rs"]
mod testnet;

use chain_core::{committee::quorum, list, vote};
use commonware_runtime::{Runner as _, deterministic::Runner};
use testnet::{Options, Testnet, find_seed, params};

fn main() {
    let salt = u64::from_be_bytes(harness::seed::fresh());
    Runner::seeded(salt).start(|context| async move {
        let options = Options { attest_every: 1, salt, ..Options::default() };
        let mut net = Testnet::new(context, params(6, 3), 6, 4, options).await;
        let first = net.genesis.named().unwrap().clone();
        net.start_all(0..4).await;
        println!("Four validators start. An epoch has 6 blocks, and a term at most 3 epochs.");

        net.pass_turn(&[0, 1, 2, 3], 0).await;
        let second = net.status(0).await;
        let fresh = second.members.values().iter().filter(|key| !first.values().contains(key)).count();
        println!(
            "Block {} is a forced turn: {fresh} of 4 members vote under fresh keys.",
            second.origin.height
        );

        let found = |i: usize, keys: &chain_epochs::Members<testnet::Id>| {
            usize::from(find_seed(&net.read_disk(i), &keys.values()[i]).is_some())
        };
        let (old, running) =
            (0..4).fold((0, 0), |(a, b), i| (a + found(i, &first), b + found(i, &second.members)));
        println!(
            "A thief reads four disks, and finds {running} running keys and {old} keys of the first term."
        );
        assert_eq!((running, old), (4, 0));

        for newcomer in [4, 5] {
            net.start_with(newcomer, Options { walk: true, ..options }).await;
        }
        let change = net.change(1, &[1, 2, 3, 4, 5], &[4, 5]).await;
        println!("Three members approve a change: validator 0 leaves, and validators 4 and 5 join.");
        // A forced turn drops a change that is not ripe, and the members then approve it again.
        let third = loop {
            let height = net.status(0).await.origin.height;
            net.pass_turn(&[0, 1, 2], height - 1).await;
            net.submit(&change, &[0, 1, 2]).await;
            net.pass_turn(&[0, 1, 2, 3, 4, 5], height).await;
            let status = net.status(5).await;
            if status.members.len() == 5 {
                break status;
            }
        };
        assert!(third.signer);
        println!(
            "Block {} names five members. The newcomers walked to the first turn and started there.",
            third.origin.height
        );

        net.reach(&[5], third.origin.height + 8).await;
        let mut client = net.client();
        let (turns, bytes) = net.walk(&mut client, 1).await;
        println!("A light client passes {} turns from genesis on {bytes} bytes.", turns.len());
        let newest = net.node(5).finalized().await.unwrap();
        assert!(client.step(&newest.header, newest.view, newest.parent, &newest.list));
        println!("It takes block {} on a list of {} bytes.", client.height(), newest.list.len());

        let n = client.committee().size();
        let proposal = vote::Proposal {
            epoch: newest.header.height / net.params.length,
            view: newest.view,
            parent: newest.parent,
            payload: newest.header.digest().to_vec(),
        };
        let body = vote::body(&vote::Subject::Finalize(proposal));
        let signers = list::signers(n, quorum(n), &newest.list).unwrap();
        for (j, i) in signers.iter().enumerate() {
            let message = vote::message(client.domain(), *i, &body);
            let key = &client.committee().members()[*i].key;
            harness::stock::assert_verifies(key, b"", &message, list::signature(n, &newest.list, j));
        }
        println!("Each of its {} votes passes in stock ML-DSA-65 verifiers.", signers.len());
    });
}
