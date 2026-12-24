//! The run for ct.sh: pair keys, keys of three, their stored form and batches with each kind of place.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{by_values, grouped, honest, mixed, set_up, wide};
use harness::Meter;
use harness::seed::Seeds;
use large_engine::keys::Keys;
use large_engine::points::Terms;

fn main() {
    for t in [Terms::most(5, 1), Terms::new(8, 1, 3)] {
        let (seeds, mut m) = (Seeds::Fixed("ct"), Meter::new(t.n));
        let mut keys = set_up(&mut m, &t, seeds).expect("pair keys");
        if t.n == 8 {
            keys = grouped(&mut m, &keys, seeds).expect("keys of three");
        }
        let keys: Vec<_> = keys.iter().map(|k| Keys::decode(&k.encode()).expect("keys")).collect();
        let (plan, inputs, _) = mixed(&t, t.n == 8, seeds);
        honest(&mut m, &keys, &plan, inputs, seeds);
        let (plan, inputs) = wide(&t);
        honest(&mut m, &keys, &plan, inputs, seeds);
        let (keys, plan, inputs) = by_values(&keys);
        honest(&mut Meter::new(t.n - 1), &keys, &plan, inputs, seeds);
    }
}
