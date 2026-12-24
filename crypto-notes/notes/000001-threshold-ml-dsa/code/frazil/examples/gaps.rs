//! The time in which one signer expands the values of a coin and those of a release of three kits, on streams from
//! Keccak and dealt seeds, for several sets of signers in three rounds: medians of five runs on one thread, in seconds. The values
//! are those of coin_wants and Pass::add in src/list.rs. calc/variants/frazil_signer_sets.py counts the same work.
//! Run: cargo run --release -p frazil --features parts --example gaps -- 13-of-19 (or 17-of-25)
#[cfg(feature = "parts")]
fn main() {
    use frazil::sources::{Want, coin, coin_key, expand, keeper_blind, keeper_key, seed};
    use harness::meter::thread_time;
    use seed_engine::keys::{Long, Terms, deal};

    let small: [&[usize]; 7] = [
        &[13, 14, 15, 16, 17, 18],
        &[11, 12, 13, 14, 15, 16],
        &[5, 6, 7, 8, 9, 10],
        &[3, 4, 8, 9, 13, 14],
        &[1, 3, 5, 7, 9, 11],
        &[7, 9, 11, 13, 15, 17],
        &[2, 5, 8, 11, 14, 17],
    ];
    let large: [&[usize]; 3] =
        [&[17, 18, 19, 20, 21, 22, 23, 24], &[7, 8, 9, 10, 11, 13, 15, 23], &[1, 3, 5, 7, 9, 11, 13, 15]];
    let (n, f, sets) =
        if std::env::args().any(|a| a == "17-of-25") { (25, 8, &large[..]) } else { (19, 6, &small[..]) };
    let terms = Terms { n, f, holders: [0; 64], long: Long::Keccak, slots: f + 1 };
    let keys = deal(&terms, &[5; 64], &[1; 64]).expect("keys");
    let want = |block, owner: Option<usize>| Want { block, slot: 0, owner: owner.map_or(0, |i| 1 << i) };
    let time = |out: &[usize]| {
        let all: Vec<usize> = (0..n).filter(|i| !out.contains(i)).collect();
        let mut of_coin = vec![want(coin(0), None), want(coin(0) + 2, None)];
        for &i in &all {
            let at = coin_key(0, i);
            of_coin.extend([want(at, Some(i)), want(at + 2, None), want(at + 4, None)]);
        }
        let (mut over_k, mut over_p) = (Vec::new(), Vec::new());
        for kit in 0..3 {
            let pair = |&i| [0, 2].map(|b| Want { slot: kit, ..want(seed(kit, i) + b, Some(i)) });
            over_k.extend(all.iter().flat_map(pair));
            over_p.extend(all[..=f].iter().map(|&i| want(keeper_blind(kit, i), None)));
            over_p.extend(all[..=f].iter().filter(|_| kit == 0).map(|&i| want(keeper_key(kit, i), Some(i))));
        }
        let median = |k: &[Want], p: &[Want]| {
            let mut runs: Vec<f64> =
                (0..5).map(|r| thread_time(|| expand(&keys[all[0]], &[r; 64], k, p)).1).collect();
            runs.sort_by(f64::total_cmp);
            runs[2]
        };
        (median(&of_coin, &[]), median(&over_k, &over_p))
    };
    let times: Vec<_> = sets.iter().map(|out| time(out)).collect();
    println!("{} of {n}: holders left out | coin, release | over the first set", n - sets[0].len());
    for (out, (a, b)) in sets.iter().zip(&times) {
        println!("{out:?} | {a:.3}, {b:.3} | {:.2}", (a + b) / (times[0].0 + times[0].1));
    }
}

#[cfg(not(feature = "parts"))]
fn main() {
    println!("this example needs the feature parts");
}
