//! The memory of the registered form's prover around the step from 4,096 to 4,097 keys, at 16,128 keys and at 16,384 signers.
//!
//! As in the benchmark, the process holds one signed list for each object, sets up once and keeps the objects. So
//! with runs=5 the greater of the two peaks of a cell is what the row peak-memory counts. Cells are named S-of-N.
#[path = "../../../registry/examples/support/cost.rs"]
mod cost;
#[path = "../../tests/kit/mod.rs"]
mod kit;

use flat_prove::Pool;
use harness::seed::Seeds;
use kit::*;

const CELLS: [&str; 5] = ["4096-of-4096", "1-of-4097", "2732-of-4097", "10923-of-16128", "16384-of-16384"];

pub fn main() {
    cost::each(&CELLS, &format!("category {CATEGORY}"), |cell| {
        let (s, n) = cell.split_once("-of-").unwrap();
        let (s, n) = (s.parse().unwrap(), n.parse().unwrap());
        let signed = |i| Signed::new(Seeds::Run(0), s, n, format!("block {i}").as_bytes());
        let lists: Vec<_> = (0..cost::runs()).map(signed).collect();
        let setup =
            cost::report(&format!("{cell}, set-up"), 1, |_| Setup::new(Form::Registered, &lists[0].keys));
        let mut objects = Vec::new();
        let prove = |i: usize| objects.push(setup.aggregate(&lists[i]).unwrap());
        cost::report(&format!("{cell}, objects"), lists.len(), prove);
        assert_eq!(setup.check(&lists[0].message, &objects[0], &Pool), Ok(lists[0].indices.clone()))
    })
}
