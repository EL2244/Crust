//! lay DIR: lays the circuits out in DIR, which holds the recursive design's parts p.ID.
use twice::registry::*;
fn main() {
    let (dir, net) = (std::env::args().nth(1).expect("usage: lay DIR"), ledger::net::Net::test());
    let (ring, put) = (Ring::new(&net), |x, w: &[u64]| std::fs::write(format!("{dir}/{x}"), prover::hash::bytes_of(w)).unwrap());
    put("lines", &lines(&Setting::DESIGN.frames(&net, &ring)));
    put("sizes", &[0; 8]);
    println!("circuit, id: room for calls, calls of the frame (blocks of the region), calls of the relation");
    for (s, n) in lay_all(&dir, &net, &ring, Setting::DESIGN) {
        println!("{:>5} {:>2}: {n:?}", s.name, s.id);
    }
}
