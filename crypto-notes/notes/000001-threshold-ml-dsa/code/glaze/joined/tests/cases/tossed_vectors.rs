//! Test vectors of the tossed form, pinned in vectors/glaze-tossed.txt. WRITE_VECTORS=1 writes the file anew.
use crate::common::{self, run};
use glaze::draw::Draw;
use glaze::params::P;
use glaze_joined::form::Form;
use glaze_joined::listing::{FOUR, Lister, Shares};
use glaze_joined::{coordinator, pool, rows, tossed, wire};
use glaze_proof::Fp;
use harness::meter::Meter;
use harness::seed::Seeds;
use harness::vectors::Vectors;
use moulin_mpc::engine::Plain;

#[test]
fn vectors() {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/glaze-tossed.txt");
    let mut v = Vectors::open(path, "glaze-tossed: strings, one call in full, and whole runs.");
    v.bytes("record 203", &rows::record(&rows::formed(203, Form::TOSSED).expect("a row")));
    v.digest("coefficients", &wire::put_fps(&tossed::coefficients(&[1; 64], &[2; 70]).concat()));
    let places = tossed::positions(&[1; 64], 2, &[3; 64], &[4; 96], 5).expect("positions");
    v.text("positions", &format!("{places:?}"));
    v.bytes("call secret", &tossed::call_secret(&[2; 70], &[5; 32])[..]);
    for number in [run::SMALL, 211] {
        let (group, keys) = common::keys::quick_in(Form::TOSSED, number, 0, 4);
        let mut meter = Meter::new(keys.len()).with_transcript();
        let sig = run::whole::<Plain>(&mut meter, &group, keys, 2, Seeds::Fixed("glaze-tossed/vectors"));
        v.digest(&format!("signature of a run at row {number}"), &sig.expect("signed"));
        v.bytes(&format!("transcript of a run at row {number}"), &meter.transcript());
    }
    call(&mut v);
    v.finish();
}

/// One call at row 207 in the bytes that a verifier needs. Party 0 holds each E, the middle of the window, and sid and
/// the digests of the session are constants.
fn call(v: &mut Vectors) {
    let (group, keys) = common::keys::quick_in(Form::TOSSED, run::SMALL, 0, 1);
    let request = pool::Request::new(&group, &keys[0].set, 2);
    let (s, sid, mut d) = (request.setting(), [11; 64], Draw::new("glaze-tossed/test-call", &[]));
    let middle = Fp::from_i64(group.follows.score.level + group.follows.score.window / 2);
    let mut all: Vec<Lister> =
        (0..5).map(|p| Lister::new(s, p, &keys[p].kappa(), &[p as u8 + 1; 64])).collect();
    let roots: Vec<u8> = all.iter_mut().flat_map(|l| l.roots(&sid).expect("roots")).collect();
    let early: Vec<u8> = all.iter_mut().flat_map(|l| l.early(&roots, &[12; 64]).expect("a secret")).collect();
    let mut list = Vec::new();
    for (p, l) in all.iter_mut().enumerate() {
        l.seed(&early).expect("a seed");
        let (e, mu) = (vec![if p == 0 { middle } else { Fp::ZERO }; 4], [(); 4].map(|_| Fp::new(d.below(P))));
        list.extend(l.list(&sid, Shares { e, mu: vec![mu] }).expect("an entry"));
    }
    let secrets: Vec<u8> = all.iter_mut().flat_map(|l| l.toss(&list, &[13; 64]).expect("a secret")).collect();
    let linked: Vec<_> = all.iter_mut().map(|l| l.link(&secrets).expect("shares")).collect();
    let links: Vec<Fp> = (0..4).map(|i| linked.iter().fold(Fp::ZERO, |x, l| x + l.1[i])).collect();
    let entries: Vec<u8> = linked.iter().flat_map(|l| l.2.clone()).collect();
    all.iter_mut().for_each(|l| l.settle(&links, &entries).expect("settled"));
    let ready: Vec<_> = all.iter_mut().map(|l| l.ready(&[14; 64]).expect("ready")).collect();
    v.digest("call: public key", &group.public.pk);
    v.bytes("call: sn", &group.name);
    v.bytes("call: entries of Roots", &roots);
    v.bytes("call: early secrets", &early);
    v.bytes("call: entries of List", &list);
    v.bytes("call: toss", &linked[0].0);
    v.bytes("call: links", &wire::put_fps(&links));
    v.bytes("call: ties", &Vec::from_iter(linked.iter().flat_map(|l| l.2[..FOUR].to_vec())));
    let public = ready[0].public();
    let mut d =
        run::Desk { signers: run::signers(&group, keys, ready), group: group.clone(), pool: public.clone() };
    let committed = d.commit(1);
    let mut block = coordinator::Block::new(&group, &public, 1, &committed).expect("sums");
    v.bytes("call: request for Reveal", &block.reveal_request());
    let request = d.reveal(&mut block, b"m");
    v.bytes("call: request for Score", &request);
    v.bytes("call: replies to Score", &d.score(&mut block, &request).concat());
    let k = block.call().expect("a call");
    let request = block.prove_request(k);
    v.bytes("call: request for Fix", &request);
    let request =
        block.call_request(&d.all(|s| s.fix(&request, &[9; 32])).expect("strings")).expect("a request");
    v.bytes("call: request for Call", &request);
    let request = block.open_request(&d.all(|s| s.call(&request)).expect("secrets")).expect("a request");
    v.bytes("call: request for Open", &request);
    let proofs = d.all(|s| s.open(&request)).expect("proofs");
    v.text("call: attempt", &k.to_string());
    let each = block.opened_requests(&proofs).expect("requests");
    v.digest("call: request for Answer to party 2", &each[2]);
    let responses: Vec<Vec<u8>> = (0..5).map(|i| d.signers[i].answer(&each[i]).expect("an answer")).collect();
    v.bytes("call: reply to Answer of party 2, first 64 values", &responses[2][..160]);
    v.digest("call: signature", &block.combine(k, &responses).expect("a signature"));
    v.bytes("call: reply to Open of party 1", &proofs[1]);
}
