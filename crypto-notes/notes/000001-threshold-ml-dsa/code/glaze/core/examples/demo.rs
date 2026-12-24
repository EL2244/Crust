//! A dealer deals a key among T parties, they make a pool with dealt coins, and sign a message through the coordinator
//! with real proofs; the stock verifiers accept the signature. Run: cargo run --release -p glaze --example demo [T [87]],
//! with T = 8, 12, 16 or 20; with 87 it signs for ML-DSA-87's verifier on Rime-87's key, at T = 5, 8 or 17.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use glaze::params;
use glaze::params::Format;
use harness::Meter;
use harness::seed::Seeds;

fn main() {
    let t: usize = std::env::args().nth(1).and_then(|a| a.parse().ok()).unwrap_or(8);
    let format =
        if std::env::args().nth(2).as_deref() == Some("87") { Format::MlDsa87 } else { Format::MlDsa65 };
    let row = match format {
        Format::MlDsa87 => params::find(format, t, t, t, params::WIDTHS_RIME_87, 11),
        Format::MlDsa65 => params::row(t, t),
    }
    .expect("T is 8, 12, 16 or 20, or 5, 8 or 17 with 87");
    let mut meter = Meter::new(t);
    // A block signs with chance above 0.5, so sixteen blocks run out less than once in 65,000 runs.
    let (pk, sig) = common::whole_row(&mut meter, row, 16, Seeds::Fresh, &|_| {}, &|_| {}).expect("signed");
    harness::stock::assert_verifies(&pk, &[], b"a message", &sig);
    println!(
        "{t} of {t}: a signature of {} bytes under a key of {} bytes, accepted by the stock verifiers",
        sig.len(),
        pk.len()
    );
}
