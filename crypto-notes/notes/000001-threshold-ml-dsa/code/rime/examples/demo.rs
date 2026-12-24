//! Key generation through a coordinator, recovery from the seed and the recovery data, and signing sessions until a
//! stock ML-DSA verifier accepts. cargo run --release -p rime --example demo [SUITE T N]
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::run_made;
use harness::Meter;
use harness::seed::Seeds;
use rime::{Form, Suite};

/// The usage line.
const USAGE: &str = "usage: demo [SUITE T N], with SUITE the suite's byte (1 to 19, with 128 more for bound sessions, which \
                     suites 1 to 8, 11 and 12 may take and 15, 17, 18 and 19 must), and T of N a size that the suite has a \
                     row for";

/// Prints the usage line, and ends the program with a failure.
fn usage() -> ! {
    eprintln!("{USAGE}");
    std::process::exit(2)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let number = |at: usize, default: usize| args.get(at).map_or(Some(default), |x| x.parse().ok());
    let (byte, t, n) = match (number(1, 1), number(2, 2), number(3, 3)) {
        (Some(byte), Some(t), Some(n)) if byte < 256 && t < 256 && n < 256 => (byte as u8, t, n),
        _ => usage(),
    };
    let (suite, bound) = (Suite::of(byte % 128), byte >= 128);
    let Some(suite) = suite.filter(|s| rime::Row::find(*s, t as u16, n as u16).is_some()) else {
        usage();
    };
    let shaped = matches!(byte % 128, 15 | 17 | 18 | 19);
    if (bound && !matches!(suite.form(), Form::Masked | Form::Flags)) || (shaped && !bound) {
        usage();
    }
    let mut meter = Meter::new(n);
    let made = run_made(&mut meter, suite, bound, t, n, 2, Seeds::Fresh).unwrap();
    println!(
        "{t} of {n} parties made a key of {} bytes under {suite:?}{}, and two signatures that stock verifiers accept.",
        made.pk.len(),
        if bound { " with bound sessions" } else { "" }
    );
}
