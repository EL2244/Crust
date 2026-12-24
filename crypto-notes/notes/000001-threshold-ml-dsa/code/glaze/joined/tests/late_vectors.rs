//! Test vectors of the late form, pinned in vectors/glaze-joined-late.txt. WRITE_VECTORS=1 writes the file anew.
#[allow(dead_code)]
mod common;
use common::bound::{self, Desk};
use common::run::SMALL;
use glaze::draw::Draw;
use glaze::key::Rest;
use glaze_joined::bound::GATE;
use glaze_joined::bound::coordinator::Block;
use glaze_joined::form::{Form, LATE};
use glaze_joined::wire::{self, HEAD, LINK};
use glaze_joined::{grid, keyblock, keys, late, rows, toss};
use harness::meter::Meter;
use harness::seed::Seeds;
use harness::vectors::Vectors;
use moulin_mpc::engine::Plain;
use std::sync::Arc;

fn ungated(request: &[u8]) -> Vec<u8> {
    [&request[..HEAD], &request[HEAD + GATE..]].concat()
}

#[test]
fn vectors() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/glaze-joined-late.txt");
    let mut v =
        Vectors::open(path, "glaze-joined, late form: the grid, a veil, one call in bytes, whole runs.");
    let form = Form { kind: LATE, level: 192 };
    // Attempt 1 of block 1 at row 207, on dealt coins. Party 1 proves and party 2 answers.
    let mut d = Desk::new(form, 2, "glaze-joined/vectors");
    let veil = late::veil(d.signers[2].key(), &[3; 64], 5, 1, 8).concat();
    v.bytes("keys of party 2", &d.signers[2].key().pairs.concat());
    v.digest("its veil for block 5, attempt 1", &Vec::from_iter(veil.iter().flat_map(|x| x.to_le_bytes())));
    let (group, pool, committed) = (d.group.clone(), d.pool.clone(), d.commit(1, 7));
    let held = d.signers[1].plain().held(1).expect("a pool").0;
    let tie = keyblock::tie(&d.signers[1].key().kappa(), &held.nu, &toss::upsilon(&held.toss, 1));
    v.digest("public key", &group.public.pk);
    v.bytes("sid, last and toss", &[pool.plain.sid, pool.plain.last, held.toss].concat());
    v.bytes("link and tie of party 1", &[wire::put_fps(&held.links[0]), wire::put_fps(&tie)].concat());
    v.bytes("seed of its block", &held.seeds[1]);
    let mut block = Block::new(&group, &pool, 1, &committed).expect("sums");
    v.digest("replies to Commit", &committed.concat());
    v.bytes("request for Reveal", &block.reveal_request());
    let (seeds, each) = d.reveal(&mut block, b"m");
    v.digest("replies to Reveal", &seeds.concat());
    v.bytes("plain request for Score", &ungated(&each[0]));
    v.digest("replies to Score", &d.score(&mut block, &each).concat());
    let call = block.prove_requests(1);
    v.bytes("plain request for Prove", &ungated(&call[0]));
    let each = block.answer_requests(&d.prove(&call)).expect("requests");
    // Links, both paths, and the proof up to its second counter.
    let cut = HEAD + 5 * LINK + 2 + 48 + 64 + 48 + 12_701;
    v.bytes("plain request for Answer, its first bytes", &ungated(&each[2])[..cut]);
    let responses = d.all(|i, s| s.answer(&each[i])).expect("responses");
    v.digest("replies to Answer", &responses.concat());
    v.digest("signature of the block", &block.combine(1, &responses).expect("a signature"));
    for (level, number) in [(192, SMALL), (228, SMALL), (192, 223)] {
        let (key, group) = bound::dealt_key(Form { kind: LATE, level }, number, 0, 4);
        let (group, mut meter) = (Arc::new(group), Meter::new(7).with_transcript());
        let seeds = Seeds::Fixed("glaze-joined/vectors");
        let sig = bound::whole::<Plain>(&mut meter, &group, key.keys(number), 2, seeds).expect("signed");
        v.digest(&format!("signature of a run at row {number}, level {level}"), &sig);
        v.bytes(&format!("transcript of a run at row {number}, level {level}"), &meter.transcript());
    }
    let (row, mut d) = (rows::formed(223, form).expect("a row"), Draw::new("glaze-joined/test-rest", &[]));
    let mut sum = |most: u64| (0..4).map(|_| d.below(2 * most + 1) as i64 - most as i64).sum::<i64>();
    let x = Vec::from_iter((0..15).map(|j| core::array::from_fn(|_| sum(if j < 7 { 630 } else { 400 }))));
    let kappa = keys::design(&row, &Rest { x: x.clone(), scale: 768 }).expect("the rest passes");
    let tested = keys::tested(&row, Rest { x, scale: 768 }).expect("the rest passes");
    let (g, n0) = (Vec::from_iter((0..256).map(|i| (i - 128) << 73)), vec![[1000; 256]; 15]);
    let centres = grid::centres(&tested, &g, &n0).concat();
    v.digest("centres on it", &Vec::from_iter(centres.iter().flat_map(|x| x.to_le_bytes())));
    v.digest("kappa of the rest on the grid at row 223", &kappa.map(i32::to_le_bytes).concat());
    v.finish();
}
