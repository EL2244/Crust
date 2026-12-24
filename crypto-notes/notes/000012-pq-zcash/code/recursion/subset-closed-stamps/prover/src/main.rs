//! Merges 1,024 wallet proofs into one stamp, with a toll at the top, then projects, trims and shrinks it.
//! Each line gives a step's hash calls in the circuit, the median of three proving times and of nine verifying times,
//! and the bytes of the result.
use stamp::*;
use std::time::Instant;

const TRIMS: usize = 32;

fn median<T>(runs: usize, f: impl Fn() -> T) -> (T, f64) {
    let (mut times, mut last) = (vec![], None);
    for _ in 0..runs {
        let start = Instant::now();
        last = Some(f());
        times.push(start.elapsed().as_secs_f64() * 1e3);
    }
    times.sort_by(f64::total_cmp);
    (last.unwrap(), times[runs / 2])
}

fn main() {
    let config = Config { trims: TRIMS, toll: true, cover: 0, ..Config::of(Profile::Throughput) };
    let (circuit, count) = demo_circuit(LEAF_1471, 0);
    let tower = Tower::with(vec![vec![circuit]], config);
    assert!(tower.r.c.iter().flatten().all(|c| c.sh.bits() >= 132.), "a shape has a round error above 2^-132");
    let ids = &tower.ids;
    let show = |name: &str, make: &dyn Fn() -> Stamp| {
        let (s, prove) = median(3, make);
        let (bytes, active) = (s.encode(), s.active());
        let (ok, verify) = median(9, || tower.verify_bytes(&bytes, &active));
        assert!(ok);
        let calls = if s.height() == 0 { count.hash } else { tower.r.n[s.agg.id].hash };
        println!(
            "{name}: calls {calls}, leaves {}, cuts {}, proof {} B, opening {} B, prove {prove:.0} ms, verify {verify:.1} ms",
            active.len(),
            s.tree.cuts(),
            bytes.len() - s.tree.encode().len(),
            s.tree.encode().len()
        );
        s
    };
    let step = |id, children: &[&Stamp], toll| tower.step(id, children, toll).unwrap();

    // Equal children cost the same as different ones, so sixteen wallet proofs serve for all the leaves.
    show("wallet proof", &|| demo_leaf(&tower, 0, 0));
    let leaves: Vec<Stamp> = (0..16).map(|i| demo_leaf(&tower, 0, i)).collect();
    let pair = show("merge of 2 wallet proofs", &|| step(ids.pl[0], &[&leaves[0], &leaves[1]], None));
    show("merge of 2 merges", &|| step(ids.pm, &[&pair, &pair], None));
    let a = show("merge of 16 wallet proofs", &|| step(ids.wl[0], &leaves.iter().collect::<Vec<_>>(), None));
    let b = show("merge of 8 merges", &|| step(ids.wm, &[&a; 8], None));
    let full = show("merge of 8 merges, with a toll", &|| step(ids.wm, &[&b; 8], Some(([7; 4], 5))));

    let project = |s: &Stamp, keep: &dyn Fn(u64) -> bool| {
        let mut i = 0u64;
        s.project(|_| {
            i += 1;
            keep(i)
        })
        .unwrap()
    };
    let coin = |i: u64| {
        let x = i.wrapping_mul(0x9e3779b97f4a7c15);
        (x ^ x >> 29).wrapping_mul(0xbf58476d1ce4e5b9) >> 63 == 0
    };
    let bare = Stamp { agg: Default::default(), tree: full.tree.clone() };
    let (_, time) = median(101, || project(&bare, &coin));
    println!("projection of 1,024 leaves to about half: {time:.3} ms");
    show("the projected stamp", &|| project(&full, &coin));

    let small = show("first shrinking step", &|| step(ids.wrap, &[&full], None));
    let holes = project(&small, &|i| i % 32 != 0);
    let trimmed = show("trim of 32 cuts", &|| step(ids.trim, &[&holes], None));
    assert!(trimmed.tree.cuts() == 0 && trimmed.tree.tolls().len() == 1);
    show("last shrinking step", &|| step(ids.tm, &[&small], None));
    let smaller = show("extra shrinking step", &|| step(ids.deep, &[&small], None));
    show("last shrinking step, after the extra one", &|| step(ids.td, &[&smaller], None));
}
