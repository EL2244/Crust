//! The holders generate a key, a signer set makes a pool with its own coins, f + 1 holders approve a message while the
//! other signers help, and the stock verifiers accept the signature.
//! Run: cargo run --release -p glaze-helped --example demo [ramp | teams | triangle | stock] [N ACTIVE], for N holders
//! and ACTIVE signers that draw nonces in a block.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::{Source, Task, keys};
use glaze_helped::Layout;
use glaze_helped::rows::{Kind, ROWS, find};
use harness::Meter;
use harness::seed::Seeds;

fn main() {
    let mut given: Vec<String> = std::env::args().skip(1).collect();
    let key = if given.len() % 2 == 1 { given.remove(0) } else { "ramp".into() };
    let given: Vec<usize> = given.iter().map(|a| a.parse().unwrap_or(0)).collect();
    let [n, active] = if given.is_empty() { [5, 3] } else { given.try_into().unwrap_or([0; 2]) };
    let kind = match key.as_str() {
        "ramp" => Some(Kind::Ramp),
        "teams" => Some(Kind::Teams),
        "triangle" | "stock" => Some(Kind::Triangle),
        _ => None,
    };
    let Some(row) = kind.and_then(|kind| find(kind, key == "stock", n, active)) else {
        let rows = ROWS.map(|r| (r.kind, r.stock, r.base.n, r.base.active));
        eprintln!(
            "use: demo [ramp | teams | triangle | stock] [N ACTIVE], on one of (kind, stock, N, ACTIVE) {rows:?}"
        );
        std::process::exit(2);
    };
    let (plan, mut meter, seeds) = (keys::plan(&row), Meter::new(n), Seeds::Fresh);
    // A run ends at the key check for one or two keys in a hundred, and then runs again.
    let made = keys::generated(&mut meter, &plan, seeds);
    let (set, named) = keys::sets(&plan, 0);
    let own = keys::keys(&made.stores, &set, &named);
    let layout = Layout { blocks: 16, attempts: 16 };
    let mut run =
        common::pool(&mut meter, &own, layout, Source::Engine, seeds, 0, &|_, _| {}).expect("a pool");
    run.strict = false;
    // The last f + 1 holders approve. On teams some of them stand outside the signer set.
    let approvers = plan.all() >> (n - plan.approvers()) << (n - plan.approvers());
    let task = Task { approvers, stores: &made.stores, ctx: b"demo", msg: b"a message" };
    let sig = run.sign(&mut meter, task).expect("a signature");
    harness::stock::assert_verifies(&made.group.public.pk, b"demo", b"a message", &sig);
    println!(
        "{} of {n} approve and {} take part, on a {key} key: a signature of {} bytes from block {}, accepted by the stock verifiers",
        plan.approvers(),
        set.len(),
        sig.len(),
        run.next
    );
}
