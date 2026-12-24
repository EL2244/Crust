//! Each party signs a block with its own ML-DSA key and locks the signature. The signatures show only when a
//! quorum has voted for one block, and stock verifiers then accept them.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Collisions, World, false_rows};
use harness::Meter;
use harness::seed::Seeds;
use harness::stock::{Set, Signer, assert_verifies};
use quorum_lock::{K, TAG};

fn main() {
    for n in [4, 25, 100] {
        let signers: Vec<_> =
            (0..n).map(|i| Signer::from_seed(Set::MlDsa65, &Seeds::Fresh.get("key", i, 0))).collect();
        let sign = |i: usize, block: &[u8]| {
            ct::secret::<[u8; 3309]>(signers[i].sign(b"", block).try_into().unwrap())
        };
        let deal = |block: &dyn Fn(usize) -> &'static [u8]| {
            World::with((0..n).map(|i| sign(i, block(i)).to_vec()).collect(), K, TAG, Seeds::Fresh, 0)
        };

        let w = deal(&|_| b"left");
        let (f, t) = (w.p.f(), w.p.t());
        let cheat = |votes: &mut [_]| false_rows(&w, b"left", votes, 0, Collisions::Searched);
        let opened = w.run(&mut Meter::new(n), b"left", cheat).unwrap();
        for i in f..n {
            assert_verifies(&signers[i].public_key(), b"", b"left", opened.payloads[i].as_ref().unwrap());
        }
        println!(
            "N = {n}: a lock adds {} bytes to a vote, and a share has {} bytes.",
            w.p.vote_len() - 3309,
            w.p.stored_len()
        );
        println!(
            "  With {t} rows true and {f} false, {} tests open the votes, and the honest signatures verify.",
            opened.tests
        );

        let block = |i: usize| -> &'static [u8] { if i + 1 < t { b"left" } else { b"right" } };
        let w = deal(&block);
        let votes: Vec<_> = (0..n).map(|i| w.vote(i, block(i))).collect();
        let sent: Vec<_> = votes.iter().map(|v| v.encode()).collect();
        sent.iter().for_each(|s| ct::open_slice(s));
        for block in [&b"left"[..], b"right"] {
            assert!(quorum_lock::open(&w.p, &common::INSTANCE, block, &sent).is_err());
        }
        println!("  {} votes for one block and {} for another open nothing.", t - 1, f + 1);
    }
}
