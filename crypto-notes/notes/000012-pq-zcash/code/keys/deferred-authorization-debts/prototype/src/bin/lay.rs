//! lay sizes DIR: writes DIR/sizes, for the export from Lean.
//! lay DIR debts|alone [ID..]: lays the circuits out from the exported parts.
use debts::registry::*;
fn main() {
    let (a, net): (Vec<String>, _) = (std::env::args().skip(1).collect(), ledger::net::Net::test());
    if a.len() < 2 || a[0] != "sizes" && !["debts", "alone"].contains(&&*a[1]) {
        eprintln!("usage: lay sizes DIR, or lay DIR debts|alone [ID..]");
        std::process::exit(2);
    }
    let ring = Ring::new(&net);
    let put = |p: String, w: &[u64]| std::fs::write(p, prover::hash::bytes_of(w)).unwrap();
    if a[0] == "sizes" {
        return put(format!("{}/sizes", a[1]), &sizes(&ring));
    }
    let f = frames(&net, (a[1] == "debts").then_some(&ring));
    put(format!("{}/lines", a[0]), &lines(&f));
    let ids: Vec<u64> =
        if a.len() > 2 { a[2..].iter().map(|x| x.parse().unwrap()).collect() } else { f.specs.iter().map(|s| s.id).collect() };
    let done: Vec<_> = std::thread::scope(|s| {
        let jobs: Vec<_> =
            ids.iter().map(|&id| (&a[0], &f, &ring, id)).map(|x| s.spawn(move || lay(x.0, x.1, x.2, x.3))).collect();
        jobs.into_iter().map(|j| j.join().unwrap()).collect()
    });
    println!("circuit, id: room for calls, calls of the frame (blocks of the region), calls of the relations");
    ids.iter().zip(done).for_each(|(i, n)| println!("{:>4} {i:>2}: {n:?}", f.spec(*i).name));
}
