//! chain DIR WIDE GAP [NODE]: runs the ledger's scenario with real proofs, and checks every stamp. NODE is Lean's validator (tools/Node.lean).
//! With it, Lean's validator mines the transparent pool and judges every block, and is also shown blocks and proofs that it must refuse.
use circuits::host::{setting, System, Timed};
use circuits::lean::Node;
use ledger::scenario::{self, Lane, ToyLane};
use ledger::{stamp::Host, Rng};

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let (net, frames) = setting(&a[1]);
    let system = System::load(&net, &a[1], frames);
    let mut node = a.get(4).map(|program| Node::start(program, &a[1]));
    node.iter().for_each(|n| println!("Lean: {}", n.greeting));
    let (mut h, mut toy) = (Host::new(&net, Timed { system: &system, times: vec![] }), ToyLane(Rng::seeded(2)));
    let lane: &mut dyn Lane = if let Some(n) = &mut node { n } else { &mut toy };
    let run = scenario::run(&mut h, lane, a[2].parse().unwrap(), a[3].parse().unwrap());
    let count = |id| h.steps.iter().filter(|x| **x as u64 == id).count();
    println!(
        "steps: {}",
        system.proofs.frames.specs.iter().map(|s| format!("{} {}", s.name, count(s.id))).collect::<Vec<_>>().join(", ")
    );
    let stamps = run.blocks.iter().enumerate().flat_map(|(i, b)| b.packs.iter().map(move |p| (i, p)));
    for ((i, p), e) in stamps.zip(&run.objects) {
        let (anchor, mut bad) = (run.chain.anchors[p.anchor as usize].word, e.clone());
        bad[4000] ^= 1;
        let check = |bodies, e| system.check(&net, bodies, &anchor, true, e);
        let refused = !check(&p.bodies, &bad) && (p.bodies.len() == 1 || !check(&p.bodies[1..], e));
        let accepted = check(&p.bodies, e);
        println!("block {i}: {} bundles, {} bytes, accepted {accepted}, altered refused {refused}", p.bodies.len(), e.len());
        assert!(accepted && refused);
    }
    let blocks = run.blocks.len();
    if let Some(n) = node {
        println!("Lean: {blocks} blocks taken, {} of {} altered blocks refused", n.altered[0], n.altered[1]);
    }
}
