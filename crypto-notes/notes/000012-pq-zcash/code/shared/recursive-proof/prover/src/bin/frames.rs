//! frames [DIR] [ID..]: prints what the frame of each circuit takes: calls, free words and rows. With a directory,
//! writes the frames alone as circuit files c.ID, with their advice t.ID. VARIANT=johnson, cube or unique picks other shapes.
use prover::{cx::*, hash::bytes_of, node::*, shape::Variant};
fn main() {
    let v = Variant::named(&std::env::var("VARIANT").unwrap_or("seeded".into())).unwrap();
    let f = Frames { specs: sixteen_at(v), consts: Constants::new(&TEST_TAG_CV) };
    let (ids, dir): (Vec<String>, Vec<String>) = std::env::args().skip(1).partition(|x| x.parse::<u64>().is_ok());
    for s in f.specs.iter().filter(|s| ids.is_empty() || ids.contains(&s.id.to_string())) {
        let (c, ports) = f.setup(s.id);
        let (n, left, rows) = (c.n.clone(), [c.left(Part::Main), c.left(Part::Copies)], c.rows());
        let trace = trace_words(&c, &ports);
        let ci = c.finish(s.id).1.unwrap();
        let stored: usize = ci.rep.iter().chain(&ci.top).map(|m| m.ent.len()).sum();
        println!(
            "{} {}: calls {}, free words {}, rows {rows:?}, entries {stored}, left {left:?}, bytes {}",
            s.id,
            s.name,
            n.hash,
            n.aux,
            8 * (f.dims(s.iota).words() + Frames::proof_words(&s.shape))
        );
        if let Some(d) = dir.first() {
            ci.save(&format!("{d}/c.{}", s.id)).unwrap();
            std::fs::write(format!("{d}/t.{}", s.id), bytes_of(&trace)).unwrap();
        }
    }
}
