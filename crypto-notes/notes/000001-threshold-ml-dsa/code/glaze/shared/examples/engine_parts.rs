//! The time of one signer in the parts of the engine, for a pool of about 1,000 attempts on the rows of Table 3 of
//! proofs/pingo-coin.md, in ms for each attempt: the mean over the signers, as the median of five runs on one thread.
//! The start expands the streams of set seeds into points, but for the blinds, which Verdict expands. The check runs
//! from the reply of round 25, with its weights, to the message of Open. Blocks have the sizes of the benchmark rows.
//! The row with five active among five shows the step in the check where a pool passes 8^6 products.
//! Run: cargo run --release -p pingo --example engine_parts [quick]
#[allow(dead_code)]
#[path = "../tests/engine_support/mod.rs"]
mod engine_support;
use pingo::engine::{self, Engine, Layout, Next, Relay, Replies};
use std::time::Instant;

fn timed<T>(spent: &mut f64, call: impl FnOnce() -> T) -> T {
    let start = Instant::now();
    let out = call();
    *spent += start.elapsed().as_secs_f64();
    out
}

fn main() {
    let quick = std::env::args().any(|a| a == "quick");
    let info = std::fs::read_to_string("/proc/cpuinfo").unwrap_or_default();
    let name = info.lines().find_map(|l| l.strip_prefix("model name")?.split(": ").nth(1));
    println!("processor: {}", name.unwrap_or("not named"));
    println!("T of N, active, attempts | start, circuit, check, Verdict | in all: least, median, largest");
    let rows = [(5, 7, 3, 3), (5, 7, 5, 3), (7, 10, 4, 6), (9, 13, 7, 6), (13, 19, 13, 7), (17, 25, 17, 10)];
    for (t, n, active, attempts) in rows.into_iter().take(if quick { 3 } else { 6 }) {
        let row = pingo::params::row(t, n, active).expect("a row");
        let layout = Layout { blocks: 1000usize.div_ceil(attempts), attempts };
        let (held, levels) = (engine_support::group(&row, 1), engine::levels(&row, layout).len());
        let mut parts = vec![Vec::new(); 5];
        for run in 0..5 {
            let (pid, mut spent) = ([run; 64], [0.0; 4]);
            let start =
                |h: &engine_support::Held| Engine::start_on(&h.parts(), &pid, layout).expect("a start");
            let (mut engines, mut sent): (Vec<_>, Vec<_>) =
                held.iter().map(|h| timed(&mut spent[0], || start(h))).unzip();
            let (mut relay, mut passed) = (Relay::new(&held[0].d, &pid, layout), 0);
            for round in 1..levels + 28 {
                let replies = match relay.round(&sent).expect("replies") {
                    Replies::All(one) => vec![one; t],
                    Replies::Last(each, _) => each,
                };
                let part = 1 + usize::from(round >= 25) + usize::from(round > 25 + levels);
                sent.clear();
                for (i, e) in std::mem::take(&mut engines).into_iter().enumerate() {
                    match timed(&mut spent[part], || e.step_on(&held[i].parts(), &replies[i]))
                        .expect("a step")
                    {
                        Next::Send(e, out) => {
                            engines.push(e);
                            sent.push(out);
                        }
                        Next::Pass(_) => passed += 1,
                    }
                }
            }
            assert_eq!(passed, t);
            let each = spent.map(|s| 1e3 * s / (t * layout.count()) as f64);
            (0..4).for_each(|p| parts[p].push(each[p]));
            parts[4].push(each.iter().sum());
        }
        parts.iter_mut().for_each(|p| p.sort_by(f64::total_cmp));
        let [a, b, c, d] = [0, 1, 2, 3].map(|p| parts[p][2]);
        println!(
            "{t} of {n}, {active}, {} | {a:.3}, {b:.3}, {c:.3}, {d:.3} | {:.3}, {:.3}, {:.3}",
            layout.count(),
            parts[4][0],
            parts[4][2],
            parts[4][4]
        );
    }
}
