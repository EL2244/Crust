//! Times the leaves of one session at a party, in both roles, and of the rows of one pair in a set-up.
use glaze_lasting::columns::{session_label, setup_label};
use glaze_lasting::params::Form;
use glaze_lasting::store::Loaded;
use glaze_lasting::trees::{self, Names, Node};
use glaze_lasting::{code, deal};
use harness::seed::fixed;
use std::hint::black_box;
use std::time::Instant;

fn least(runs: usize, mut call: impl FnMut()) -> f64 {
    let once = |_| {
        let start = Instant::now();
        call();
        start.elapsed().as_secs_f64()
    };
    (0..runs).map(once).fold(f64::MAX, f64::min)
}

fn on<const L: usize>() {
    let (names, depth) = (Names::new(&[1; 64], 0, 1, 0), 11);
    let roots: Vec<Node> = (0..31).map(|c| fixed("root", c)).collect();
    let strings: Vec<[Node; 2]> = (0..341).map(|k| [fixed("0", k), fixed("1", k)]).collect();
    let (choices, chosen): (Vec<u8>, Vec<Node>) = (0..341).map(|k| (k as u8 & 1, strings[k][k & 1])).unzip();
    let message = trees::grow(&names, depth, &roots, &strings);
    let held = trees::puncture(&names, depth, &message, &choices, &chosen).0;
    let both = |label, count, runs| {
        least(runs, || drop(trees::grower_sums_on::<L>(&names, &label, depth, &roots, count)))
            + least(runs, || drop(trees::holder_sums_on::<L>(&names, &label, depth, &held, count)))
    };
    for count in [7, 11, 15] {
        let pair = both(session_label(&[2; 64], &[3; 64], 0, 1), count, 9);
        let (each, a, b) = (pair / (62 << depth) as f64 * 1e9, 12.0 * pair, 16.0 * pair);
        println!("{L} lanes, {count} places: {each:.0} ns a leaf, {a:.3} s at 13 signers, {b:.3} s at 17");
    }
    let pair = both(setup_label(&[3; 64], 0, 1), 686, 2);
    println!(
        "{L} lanes, 686 places: {pair:.3} s a pair, {:.1} s at 19 parties, {:.1} s at 25",
        18.0 * pair,
        24.0 * pair
    );
    let grow = least(3, || drop(trees::grow(&names, depth, &roots, &strings)));
    let puncture = least(3, || drop(trees::puncture(&names, depth, &message, &choices, &chosen)));
    println!("trees of a pair: grow {grow:.3} s, puncture {puncture:.3} s");
}

/// The write and the load of a store, and the sums on lasting rows that one list of weights takes for one partner.
fn store() {
    let (members, start) = (deal::members(17, 25, &[1; 32]), Instant::now());
    let mut stores = deal::stores(Form::LATE, &members, &[2; 32]).0;
    let dealt = start.elapsed().as_secs_f64();
    let (bytes, marks) = stores.remove(0).write();
    let load = least(3, || drop(Loaded::settled(&members[0], &bytes, &marks).expect("a store")));
    let loaded = Loaded::settled(&members[0], &bytes, &marks).expect("a store");
    let share = stores[0].share()[..8192].to_vec();
    let encode = least(9, || drop(code::encode(&share)));
    let dot = least(9, || _ = black_box(code::dot(loaded.rows(), &loaded.facing(1).0.tags, 0)));
    println!("25 stores dealt in {dealt:.1} s; {} bytes load in {load:.3} s", bytes.len());
    println!(
        "8,192 weights encode in {:.2} ms; one sum over 683 rows takes {:.3} ms",
        1e3 * encode,
        1e3 * dot
    );
}

fn main() {
    store();
    on::<4>();
    on::<8>();
}
