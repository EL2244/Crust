//! lay DIR: reads the parts p.ID and writes the circuits c.ID with advice, traces and plans, the region c.0 with its advice a.0, the block file and the key.
use circuits::{advice, compile::*, fill::Plan, program::*, variant};
use ledger::net::tag;
use prover::{cx::*, hash::bytes_of, matrix::Csr, node::*, registry};
use slh_recursion::{leaf, registry::*};
fn main() {
    let dir = &std::env::args().nth(1).unwrap();
    let put = |x: &str, w: &[u64]| std::fs::write(format!("{dir}/{x}"), bytes_of(w)).unwrap();
    let v = variant::of_dir(dir);
    let net = net(v);
    let (frames, sl) = (frames(v, &net), leaf::Leaf::new(net.cv(tag::ROW)));
    let region = &sl.sha.region;
    println!("one copy of the region: {} rows, {} words", region.rows.len(), region.io.len());
    put("c.0", &region.encode());
    put("a.0", &sl.advice());
    let one = |s: &Spec| {
        let parts = parse(&words(&std::fs::read(format!("{dir}/p.{}", s.id)).unwrap()));
        let (mut cx, ports) = if s.id == leaf::ID {
            let mut cx = Cx::new(Mode::Setup, &s.shape);
            let ports = sl.lay(&frames, &mut cx, &[0; 4], None).unwrap().0;
            (cx, ports)
        } else {
            frames.setup(s.id)
        };
        let frame: Vec<u32> = ports.columns().iter().map(|c| c - (cx.one() & !255)).collect();
        let left = |cx: &Cx| cx.left(prover::cx::Part::Main)[0];
        let before = left(&cx);
        let mut t = Target::new(&mut cx);
        let c = compile(&mut t, &parts, &frame);
        let copies = t.copies();
        put(&format!("a.{}", s.id), &advice::write(&parts, &c, copies));
        put(&format!("t.{}", s.id), &trace_words(&cx, &ports));
        put(&format!("w.{}", s.id), &Plan::new(&c, copies).to_words());
        let after = left(&cx);
        let c = cx.finish(s.id).1.unwrap();
        c.save(&format!("{dir}/c.{}", s.id)).unwrap();
        let stored = c.rep.iter().chain(&c.top).map(|x: &Csr| x.ent.len()).sum();
        let counts = [before, after, c.rows(0), c.rows(3), c.rows(8), stored];
        (c, counts)
    };
    let done: Vec<_> = std::thread::scope(|t| {
        let jobs: Vec<_> = frames.specs.iter().map(|s| t.spawn(|| one(s))).collect();
        jobs.into_iter().zip(&frames.specs).map(|(j, s)| j.join().expect(s.name)).collect()
    });
    println!("circuit, id: calls left by the frame, by the relation; rows of products, linear, sums; entries stored");
    let mut lines = vec![];
    for (s, (circuit, n)) in frames.specs.iter().zip(&done) {
        println!("{:>4} {:>2}: {n:?}", s.name, s.id);
        lines.push(registry::Line { rank: s.rank, slots: s.slots.len(), iota: s.iota, circuit });
    }
    put("key", &registry::key_with(&lines, &[region.dg]));
    put("k", &registry::block_file());
}
