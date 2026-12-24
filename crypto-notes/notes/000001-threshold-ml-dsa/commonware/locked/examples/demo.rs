//! Seven validators prepare their own sessions. A client checks blocks on one card and one signature each.
#[path = "../tests/testnet/mod.rs"]
mod testnet;

use commonware_runtime::{Runner, deterministic};
use testnet::{L, Testnet};

fn main() {
    deterministic::Runner::default().start(|context| async move {
        let mut net = Testnet::new(context, 0, 7, 7).await;
        net.real = true;
        net.start(0..7).await;
        let (signed, listed) = net.watch(0, 2 * L).await;
        println!("{} blocks are final on lists, and {} on one signature each.", listed.len(), signed.len());
        assert!(!signed.is_empty());
    });
}
