//! lay five|eight DIR: reads the statements p.ID, and writes the circuit c.ID, the advice a.ID and t.ID for Lean's test,
//! the plan w.ID by which the prover fills the table, the block file k and the registry key.
//! lay five|eight DIR products|linear|sums F: as a control for Lean's test, empties one row of this kind in every
//! circuit, the fraction F of the way through.
use circuits::{advice, compile::*, fill::Plan, program::*};
use prover::hash::{bytes_of, plain};
use prover::matrix::{Circuit, NS, S_DA, S_DC};
use prover::node::trace_words;
use prover::{cx::Part::*, registry};
use trees::net::Net;

fn hex(w: &[u64]) -> String {
    bytes_of(w).iter().map(|b| format!("{b:02x}")).collect()
}

fn empty_row(c: &mut Circuit, kind: &str, fraction: f64) {
    let matrices: Vec<usize> = match kind {
        "products" => (0..3).collect(),
        "linear" => vec![3],
        _ => [S_DC].into_iter().chain(S_DA..NS).collect(),
    };
    let row = (c.top[matrices[0]].rows() as f64 * fraction) as usize;
    for s in matrices {
        let old = std::mem::take(&mut c.top[s]);
        (0..old.rows()).for_each(|r| c.top[s].push(if r == row { &[] } else { old.row(r) }));
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let dir = &a[2];
    let put = |name: String, w: &[u64]| std::fs::write(format!("{dir}/{name}"), bytes_of(w)).unwrap();
    let frames = module::registry::frames(&Net::test(), &a[1]);
    println!(
        "circuit id rank: blocks free, taken by the frame, by the statements; rows of products, linear, sums; file bytes, digest"
    );
    let mut circuits = vec![];
    for s in &frames.specs {
        let id = s.id;
        let parts = parse(&words(&std::fs::read(format!("{dir}/p.{id}")).unwrap()));
        let (mut cx, ports) = frames.setup(id);
        let zone = cx.one() & !255;
        let frame: Vec<u32> = ports.columns().iter().map(|c| c - zone).collect();
        let k = cx.copies().0;
        let left = |cx: &prover::cx::Cx| cx.left(Main)[0] + if k > 1 { k * cx.left(Copies)[0] } else { 0 };
        let before = left(&cx);
        let mut target = Target::new(&mut cx);
        let compiled = compile(&mut target, &parts, &frame);
        let copies = target.copies();
        put(format!("a.{id}"), &advice::write(&parts, &compiled, copies));
        put(format!("t.{id}"), &trace_words(&cx, &ports));
        put(format!("w.{id}"), &Plan::new(&compiled, copies).to_words());
        let (after, rows) = (left(&cx), cx.rows());
        let mut c = cx.finish(id).1.unwrap();
        if let Some(kind) = a.get(3) {
            empty_row(&mut c, kind, a[4].parse().unwrap());
        }
        let (file, room) = (c.to_words(), c.sh.cap() - c.sh.zb() - 1);
        put(format!("c.{id}"), &file);
        let digest = hex(&plain(bytes_of(&file))[..1]);
        println!(
            "{:>4} {id:>2} {}: {after}, {}, {}; {rows:?}; {}, {digest}",
            s.name,
            s.rank,
            room - before,
            before - after,
            8 * file.len()
        );
        circuits.push(c);
    }
    let line =
        |(s, circuit): (&prover::node::Spec, _)| registry::Line { rank: s.rank, slots: s.slots.len(), iota: s.iota, circuit };
    let key = registry::key(&frames.specs.iter().zip(&circuits).map(line).collect::<Vec<_>>());
    println!("registry key {}", hex(&key));
    put("key".into(), &key);
    put("k".into(), &registry::block_file());
}
