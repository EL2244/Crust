//! chain FORM BASE DIR WIDE: lays out ST for form X or Y in DIR from the base's relations in BASE, runs the ledger's scenario
//! with real proofs, and checks every block proof.
use ledger::scenario::{self, ToyLane};
use ledger::{stamp::Host, Rng};
use ml_cycle::{ml::*, *};
use prover::node::Frames;
use std::sync::Arc;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let ml = Arc::new(Ml::new(if a[1] == "X" { Form::X } else { Form::Y }));
    let net = network(&ml, &a[2]);
    let used = lay(&ml, &net, &a[2], &a[3]);
    let st = St::load(&ml, &net, &a[3]);
    let (frames, g) = (&st.host.proofs.frames, ml.region.ring(0, 0));
    println!("form {}: region of {} blocks, table of {} bits", a[1], g.end - g.base, g.bits());
    println!("proof of ml: {} bytes", 8 * Frames::proof_words(&frames.spec(ID).shape));
    for (id, room, n) in used {
        println!("{:>4}: {n} of {room} blocks", frames.spec(id).name);
    }
    let (mut h, mut lane) = (Host::new(&net, Timed { st: &st, times: vec![] }), ToyLane(Rng::seeded(2)));
    let run = scenario::run(&mut h, &mut lane, a[4].parse().unwrap(), 0);
    let count = |id| h.steps.iter().filter(|x| **x as u64 == id).count();
    println!(
        "steps: {}",
        frames.specs[..16].iter().map(|s| format!("{} {}", s.name, count(s.id))).collect::<Vec<_>>().join(", ")
    );
    let stamps = run.blocks.iter().enumerate().flat_map(|(i, b)| b.packs.iter().map(move |p| (i, p)));
    for ((i, p), e) in stamps.zip(&run.objects) {
        let anchor = run.chain.anchors[p.anchor as usize].word;
        println!(
            "block {i}: {} bundles, {} bytes, accepted {}",
            p.bodies.len(),
            e.len(),
            st.host.check(&net, &p.bodies, &anchor, true, e)
        );
    }
}
