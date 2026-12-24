//! Values that an independent implementation can form from the seeds.
mod common;

use common::*;
use harness::Vectors;
use harness::seed::Seeds;
use quorum_lock::field::{Elem, encode};
use quorum_lock::hash::multipliers;
use quorum_lock::{TAG, Vote};

const HEAD: &str =
    "The quorum lock. For each size: seeds and payloads, then shares and votes. Then parties 1 to f add
shift (Y - f - 1) ... (Y - 2f) to their rows, and Open gives the keys after the number of tests shown.
Last, parties 1 to f and 2f + 1 to T - rho + f get tags that fit these rows, as collisions would give them,
and Open gives the same keys by its step 3.
A name that ends in digest holds the first 32 bytes of SHAKE256 on the value.";

fn bytes(elements: &[Elem]) -> Vec<u8> {
    let mut out = Vec::new();
    elements.iter().for_each(|a| encode(a, &mut out));
    out
}

#[test]
fn vectors() {
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/quorum-lock.txt"), HEAD);
    let message = b"a block";
    v.bytes("instance", &INSTANCE);
    v.bytes("message", message);
    v.bytes("digest of both", &digest(message));
    v.bytes("multipliers", &bytes(&multipliers(&digest(message))));
    for n in [4, 10, 25, 100] {
        let w = World::new(n, Seeds::Fixed("vectors"), n as u64);
        v.text("parties", &n.to_string());
        v.bytes("seed of the dealer", &w.seeds.get::<32>("deal", 0, n as u64));
        v.bytes("seeds", &(0..n).flat_map(|i| w.seed(i)).collect::<Vec<_>>());
        v.bytes("payloads", &w.payloads.concat());
        let mut votes = w.votes(message);
        let sent: Vec<_> = votes.iter().map(Vote::encode).collect();
        if n == 4 {
            v.bytes("share 1", &w.stored[0]);
            v.bytes("vote 1", &sent[0]);
        }
        v.digest("shares digest", &w.stored.iter().flat_map(|s| s.to_vec()).collect::<Vec<_>>());
        v.digest("votes digest", &sent.concat());
        let (f, shift) = (w.p.f(), elem(n as u64));
        v.bytes("shift", &bytes(&[shift]));
        for vote in &mut votes[..f] {
            vote.row = false_row(&vote.row, &(f..2 * f).collect::<Vec<_>>(), &shift);
        }
        let open = |votes: &[Vote]| w.open(message, &votes.iter().cloned().map(Some).collect::<Vec<_>>());
        let opened = open(&votes).unwrap();
        v.bytes("keys", &bytes(&opened.keys));
        v.text("tests", &opened.tests.to_string());
        for i in (0..f).chain(2 * f..2 * f + most_collisions(&w.p)) {
            for j in 0..f {
                let tag = fitting_tag(&digest(message), &votes[i], i, j, &votes[j].row, TAG);
                votes[i].tags[j * TAG..(j + 1) * TAG].copy_from_slice(&tag);
            }
        }
        let again = open(&votes).unwrap();
        assert_eq!(again.keys, opened.keys);
        v.text("tests with collisions", &again.tests.to_string());
    }
    v.finish();
}
