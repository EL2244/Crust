//! Test vectors of the bound form, pinned in vectors/glaze-joined-bound.txt. WRITE_VECTORS=1 writes the file anew.
#[allow(dead_code)]
mod common;
use common::bound::{self, BUILD, Desk};
use common::run::SMALL;
use glaze_joined::bound::coordinator::{Block, Trunk};
use glaze_joined::bound::pool::Party;
use glaze_joined::form::{BOUND, Form};
use glaze_joined::pool::Request;
use harness::meter::Meter;
use harness::seed::Seeds;
use harness::vectors::Vectors;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Plain;
use std::sync::Arc;

#[test]
fn vectors() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/glaze-joined-bound.txt");
    let mut v =
        Vectors::open(path, "glaze-joined, bound form: the start of a pool, one block, and whole runs.");
    for level in [192, 228] {
        let (form, name) = (Form { kind: BOUND, level }, |x: &str| format!("{level}: {x}"));
        let (key, group) = bound::dealt_key(form, SMALL, 0, 1);
        let (group, keys) = (Arc::new(group), key.keys(SMALL));
        v.bytes(&name("g"), &group.digest);
        v.bytes(&name("keys"), &keys.iter().flat_map(|k| k.pairs.concat()).collect::<Vec<_>>());
        // The first two rounds of a pool of one block, at the count 3 and on bytes of value 16 + i.
        let (request, mut crs) = (Request::new(&group, &keys[0].set, 1), Crs::new());
        request.expand(&mut crs).expect("within the caps");
        let (mut trunk, task) = Trunk::<Plain>::new(&request).expect("a task");
        let open = |i: usize| Party::<Plain>::open(&keys[i], &request, &task, &BUILD, 3, &[16 + i as u8; 64]);
        let (mut parties, strings): (Vec<_>, Vec<_>) = (0..5).map(|i| open(i).expect("a start")).unzip();
        let list = trunk.strings(&strings).expect("a list");
        let gates: Vec<_> = parties.iter_mut().map(|p| p.take(&list).expect("gates")).collect();
        let sums = trunk.gates(&gates).expect("sums");
        for i in 0..5 {
            trunk.take(i, &parties[i].start(&crs, &keys[i], &sums[i]).expect("a nonce")).expect("a message");
        }
        let turn = trunk.close(&crs).expect("a turn");
        v.bytes(&name("task"), &task);
        v.bytes(&name("strings"), &list);
        v.digest(&name("gates on the first node"), &gates.concat());
        v.bytes(&name("request 1 to party 2"), &turn.to(2));
        v.bytes(&name("gates of party 2 on node 1"), &parties[2].take(&turn.to(2)).expect("gates"));
        // One block of two attempts on dealt coins, at 228 bits under a threshold of four, so that sums are listed.
        let mut d = Desk::under(if level == 192 { 5 } else { 4 }, form, 1, "glaze-joined/vectors");
        let (cut, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(0, 7));
        let mut block = Block::new(&cut, &pool, 0, &committed).expect("sums");
        let (seeds, each) = d.reveal(&mut block, b"m");
        v.bytes(&name("bytes of the dealer"), &harness::seed::fixed::<32>("glaze-joined/vectors", 0));
        v.bytes(&name("sid"), &pool.plain.sid);
        v.bytes(&name("request for Reveal"), &block.reveal_request());
        v.bytes(&name("replies to Reveal"), &seeds.concat());
        v.bytes(&name("requests for Score"), &each.concat());
        v.bytes(&name("replies to Score"), &d.score(&mut block, &each).concat());
        let k = block.call().expect("a call");
        let call = block.prove_requests(k);
        let proofs = d.prove(&call);
        v.bytes(&name("request for Prove to party 2"), &call[2]);
        v.bytes(&name("reply to Prove of party 1, the first 256 bytes"), &proofs[1][..256]);
        v.digest(&name("replies to Prove"), &proofs.concat());
        let each = block.answer_requests(&proofs).expect("requests");
        v.bytes(&name("request for Answer to party 2, the first 256 bytes"), &each[2][..256]);
        let responses = d.all(|i, s| s.answer(&each[i])).expect("responses");
        v.digest(&name("signature of the block"), &block.combine(k, &responses).expect("a signature"));
        let later = Desk::new(form, 2, "glaze-joined/vectors").commit(1, 7);
        v.digest(&name("replies to Commit on block 1 of two"), &later.concat());
        let mut meter = Meter::new(5).with_transcript();
        let sig = bound::whole::<Plain>(&mut meter, &group, keys, 2, Seeds::Fixed("glaze-joined/vectors"));
        v.digest(&name("signature of a run"), &sig.expect("signed"));
        v.bytes(&name("transcript of a run"), &meter.transcript());
        v.bytes(&name("mu"), &glaze::fips::mu(&group.public, b"m"));
    }
    v.finish();
}
