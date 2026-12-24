//! Counts honest runs of key generation that fail, with their cause, and the values of their keys. Each key is opened
//! in the clear, and a key that passes is held against all its stored forms. It runs with set87.patch and without it:
//! bash run.sh WORK short|long|base example keys [RUNS]
#[path = "../tests/common/mod.rs"]
mod common;

use common::{clear, keys};
use harness::meter::Phase;
use harness::{Meter, seed::Seeds};
use seed_engine::keys::Long;
use serac::profile::{NONCE, Profile};
use serac::{Abort, key, rule};

/// Runs and failures by cause, values in s_1 and s_2, and both numbers of the key test for each key.
type Counts = ([u64; 3], [[u64; 9]; 2], Vec<[f64; 2]>);

fn cell((t, n, f): (usize, usize, usize), runs: u64) -> Counts {
    let (p, seeds) = (Profile::row(t, n, f, 2).expect("a row"), Seeds::Run(n as u64));
    let set_up = keys::set_up(&p, Long::Aes, seeds);
    let make = |run, without| {
        let mut m = Meter::new(n);
        m.begin(Phase::Keygen);
        let ends = keys::generate_with(&mut m, &vec![p; n], &set_up, seeds, run, without, &mut |_, _, _| {});
        ends.and_then(|ends| ends.into_iter().collect::<Result<Vec<_>, _>>())
    };
    let (mut ends, mut values, mut tested) = ([runs, 0, 0], [[0; 9]; 2], Vec::new());
    for run in 0..runs {
        // A failed run is played again with no key test, which shows whether its key misses the bounds.
        let key = match make(run, 0) {
            Ok(shares) => Some(clear::check(&shares)),
            Err(why) => {
                assert_eq!(why, Abort::Test);
                let key = make(run, rule::KEY_TEST).ok().map(|all| clear::open(&all, (1 << (f + 1)) - 1));
                ends[if key.as_ref().is_some_and(|k| !k.meets_test()) { 1 } else { 2 }] += 1;
                key
            }
        };
        if let Some(key) = key {
            (0..key.s.len()).for_each(|i| values[(i >= NONCE) as usize][(key.s[i] + 4) as usize] += 1);
            tested.push([key.correlation()[0] as f64, key::spread(&key.correlation()) as f64]);
        }
    }
    (ends, values, tested)
}

fn main() {
    let runs: u64 = std::env::args().nth(1).map_or(200, |a| a.parse().expect("a number"));
    let cells = [(2, 3, 1), (3, 3, 1), (3, 4, 1), (3, 5, 2), (5, 7, 2), (7, 10, 3)];
    let all =
        std::thread::scope(|s| cells.map(|c| s.spawn(move || cell(c, runs))).map(|h| h.join().unwrap()));
    for ((t, n, _), x) in cells.iter().zip(&all) {
        println!("{t} of {n}: runs, failed at the key test, failed at another test {:?}", x.0);
    }
    let ends = [0, 1, 2].map(|i| all.iter().map(|x| x.0[i]).sum::<u64>());
    let share = ends[1] as f64 / ends[0] as f64;
    let error = (share * (1.0 - share) / ends[0] as f64).sqrt();
    println!("all: {ends:?}, so {share:.4} of runs (one deviation {error:.4}) fail the key test");
    let values =
        [0, 1].map(|part| core::array::from_fn::<_, 9, _>(|v| all.iter().map(|x| x.1[part][v]).sum::<u64>()));
    println!("counts of -4 to 4 in s_1 {:?}\ncounts of -4 to 4 in s_2 {:?}", values[0], values[1]);
    // On uniform coefficients of variance v the means are NONCE v and 127 NONCE v^2.
    let v = if values[0][0] == 0 { 2.0 } else { 20.0 / 3.0 };
    for (i, (name, aim)) in [("Gamma_0", v), ("the sum of squares", 127.0 * v * v)].into_iter().enumerate() {
        let x: Vec<f64> = all.iter().flat_map(|x| x.2.iter().map(|y| y[i])).collect();
        let mean = x.iter().sum::<f64>() / x.len() as f64;
        let error = x.iter().map(|y| (y - mean).powi(2)).sum::<f64>().sqrt() / x.len() as f64;
        println!("mean of {name} {mean:.1} (one deviation {error:.1}), for {:.1}", aim * NONCE as f64);
    }
}
