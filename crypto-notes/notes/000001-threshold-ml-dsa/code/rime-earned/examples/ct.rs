//! One key and one signature of each kind under the stored file, for the check of constant time (ct.sh). Keys on small
//! groups come from a dealer on row 205 and from a run on row 206. The variable ROWS names other rows.
#[path = "../tests/common/mod.rs"]
mod common;

use common::Keys;
use common::world::World;
use harness::Meter;
use harness::seed::Seeds;

fn main() {
    let named = std::env::var("ROWS").map(|x| x.split(' ').map(|a| a.parse().expect("a row")).collect());
    for row in named.unwrap_or(common::SMALL.to_vec()) {
        let (n, seeds) = (rime_earned::Row::find(row).expect("a row").parties(), Seeds::Fixed("ct"));
        let make = if row == 205 { Keys::make } else { Keys::with_no_dealer };
        let keys = make(&mut Meter::new(n), row, seeds, 1).expect("a key");
        let mut w = World::new(&keys, &common::files::stored(), seeds, 0);
        w.sign(&mut Meter::new(n), w.last_set(), b"", b"a message").expect("a signature");
        println!("row {row}: {} sessions, {} waits", w.begun, w.waits);
    }
}
