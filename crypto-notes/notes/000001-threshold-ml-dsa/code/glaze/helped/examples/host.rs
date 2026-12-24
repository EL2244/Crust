//! The sample host of tests/common/host.rs at work: five processes over folders of their own generate a key, name it,
//! start again, make a pool and sign with three approvers and two helpers.
//! Run: cargo run --release -p glaze-helped --example host
#[allow(dead_code)]
#[path = "../tests/common/host.rs"]
mod host;
#[allow(dead_code)]
#[path = "../tests/common/site.rs"]
mod site;

use glaze_helped::Layout;
use glaze_helped::rows::{Kind, Plan, find};
use harness::seed::Seeds;

fn main() {
    let plan = Plan::new(&find(Kind::Ramp, false, 5, 3).expect("a row"), 3, &[]).expect("a plan");
    let (mut site, group) = site::Site::keyed(&plan, Seeds::Fresh);
    (0..5).for_each(|i| site.restart(i));
    let (sets, approvers) = ((&[0, 1, 2, 3, 4][..], &[][..]), 0b10101);
    site.prepare_for(sets, approvers, b"a message");
    let layout = Layout { blocks: 8, attempts: 8 };
    let mut pool = site.pool(&group, sets, layout, &mut |_, _| {}).expect("a pool");
    let sig = site.sign(&group, &mut pool, approvers, b"a message", &mut |_, _| {}).expect("a signature");
    println!("a signature of {} bytes from block {}, accepted by the stock verifiers", sig.len(), pool.next);
}
