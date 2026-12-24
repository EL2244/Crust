//! Times of the check, on expanded keys and from the bytes of keys.
#[path = "../tests/common/mod.rs"]
mod common;

use aggregate_list::{Key, SIGNATURE_BYTES, check, check_from_bytes, expand};
use harness::{Row, Setting, bench};

const CELLS: [(usize, usize); 6] =
    [(17, 25), (67, 100), (171, 256), (683, 1024), (4032, 4032), (10_923, 16_128)];

fn main() {
    for (t, n) in bench::cells(&CELLS) {
        for (messages, each) in [("one", false), ("each", true)] {
            let list = common::List::new(t, each);
            let (bytes, signed) = (list.key_bytes(), list.signed());
            let keys = expand(&bytes).unwrap();
            let keys: Vec<&Key> = keys.iter().collect();
            let setting =
                Setting::new(t, n, t - 1).with_text("library", "vector").with_text("messages", messages);
            let cached = setting.clone().with_text("keys", "cached");
            Row::time("list-certificate", &cached, "verify-time", || check(&keys, &signed).unwrap()).print();
            Row::exact("list-certificate", &cached, "store-key", size_of::<Key>(), "B").print();
            let bytes_read = n.div_ceil(8) + t * SIGNATURE_BYTES;
            Row::exact("list-certificate", &cached, "verify-bytes", bytes_read, "B").print();
            let from_bytes = || check_from_bytes(&bytes, &signed).unwrap();
            Row::time("list-certificate", &setting, "verify-time", from_bytes).print();
        }
    }
}
