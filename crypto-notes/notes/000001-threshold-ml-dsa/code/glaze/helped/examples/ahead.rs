//! Helpers ahead: the holders generate a key and make a pool, the helpers leave, the f + 1 signers sign alone, and the
//! stock verifiers accept the signature, in the plain form and under the secret coin.
//! Run: cargo run --release -p glaze-helped --example ahead [ramp | triangle | stock] [N SIGNERS]
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Fail, Source, ahead, keys};
use glaze_helped::ahead::Shape;
use glaze_helped::rows::{self, Kind};
use harness::Meter;
use harness::seed::Seeds;

fn main() {
    let given: Vec<String> = std::env::args().skip(1).collect();
    let key = given.first().map_or("ramp", String::as_str);
    let number = |at: usize, none: usize| given.get(at).map_or(none, |x| x.parse().unwrap_or(0));
    let (n, count) = (number(1, 5), number(2, number(1, 5).div_ceil(2)));
    let name =
        |r: &rows::Row| [["triangle", "stock"][r.stock as usize], "ramp"][(r.kind == Kind::Ramp) as usize];
    let fits = |r: &rows::Row| (name(r), r.base.n, r.base.active) == (key, n, count);
    let Some(row) = rows::ahead().into_iter().find(fits) else {
        eprintln!(
            "use: ahead [ramp | triangle | stock] [N SIGNERS], for a row of specs/glaze-helped-ahead.md"
        );
        std::process::exit(2);
    };
    let (plan, mut meter, seeds) = (ahead::plan(&row), Meter::new(n), Seeds::Fresh);
    let made = keys::generated(&mut meter, &plan, seeds);
    let (set, signers) = ahead::sets(&plan, 1);
    let own = keys::keys(&made.stores, &set, &signers);
    for coin in [false, true] {
        let shape = Shape { coin, series: 2, blocks: 2, attempts: row.base.active };
        let sign = |number| {
            let run = ahead::pool(&mut meter, &own, shape, Source::Engine, seeds, number, &|_, _| {});
            let mut run = run.expect("a pool");
            run.ahead = coin;
            match run.sign(&mut meter, b"demo", b"a message") {
                Ok(sig) => Some((sig.len(), run.used)),
                Err(Fail::Exhausted) => None,
                Err(why) => panic!("{why:?}"),
            }
        };
        let (bytes, used) = (0..99).map(|x| 2 * x + coin as u64).find_map(sign).expect("a signature");
        let form = if coin { "secret coin" } else { "plain form" };
        println!(
            "{form}: {signers:?} of {n} signed alone, {bytes} bytes after {used} attempts of the last pool"
        );
    }
}
