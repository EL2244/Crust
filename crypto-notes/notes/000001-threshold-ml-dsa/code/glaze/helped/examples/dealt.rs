//! Twenty-five holders generate a key and make a pool on dealt masks. Thirteen approve a message while the others help,
//! and the stock verifiers accept the signature.
//! Run: cargo run --release -p glaze-helped --example dealt [A BITS], for A receivers on a key and cells of 10 or 11 bits.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Source, dealt, keys};
use glaze_helped::Layout;
use harness::Meter;
use harness::seed::Seeds;

fn main() {
    let given: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().unwrap_or(0)).collect();
    let [a, bits] = if given.is_empty() { [4, 11] } else { given.try_into().unwrap_or([0; 2]) };
    if !(1..7).contains(&a) || !(10..12).contains(&bits) {
        eprintln!("use: dealt [A BITS], with A from 1 to 6 and BITS 10 or 11");
        std::process::exit(2);
    }
    let (plan, mut meter, seeds) = (dealt::plan(25, bits as u32, a), Meter::new(25), Seeds::Fresh);
    let own = dealt::keys(&keys::generated(&mut meter, &plan, seeds).stores).expect("keys");
    let layout = Layout { blocks: 6, attempts: 16 };
    let mut run =
        dealt::pool(&mut meter, &own, layout, Source::Engine, seeds, 0, &|_, _| {}).expect("a pool");
    run.strict = false;
    let sig = run.sign(&mut meter, plan.all() >> 12 << 12, b"demo", b"a message").expect("a signature");
    harness::stock::assert_verifies(&own[0].group().public.pk, b"demo", b"a message", &sig);
    println!(
        "13 of 25: a signature of {} bytes from block {}, accepted by the stock verifiers",
        sig.len(),
        run.next
    );
}
