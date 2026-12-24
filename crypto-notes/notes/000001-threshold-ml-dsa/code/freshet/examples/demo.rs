//! Ten parties prepare a session. Then they vote twice on each of three blocks, while three send false shares.
#[path = "../tests/common/mod.rs"]
mod common;
#[path = "../tests/support/mod.rs"]
mod support;
use common::*;
use harness::Meter;
use harness::seed::Seeds;
use support::{Run, prepare, shape};

fn main() {
    let c = committee(10, Seeds::Fresh);
    let made = prepare(&mut Meter::new(10), &c, &Run::new(&c, shape(3, 3, 48, 15))).unwrap();
    let (mut s, _) = made.session(&c);
    for view in FIRST..FIRST + 3 {
        let m = message(view, b"a block");
        let (notarization, _) = notarize(&c, &mut s, &m, &c.all(), |_, _| ()).unwrap();
        let opened = open(&c, &m, &notarization);
        let lie = |i: usize, vote: &mut Vec<u8>| {
            let at = vote.len() - 700;
            vote[at] ^= u8::from(i <= 3);
        };
        let made = finalize(&c, &mut s, &m, &opened, &c.all(), lie).unwrap();
        assert_final(&s, &m, &made.bytes);
        let (len, read) = (made.bytes.len(), made.read);
        println!("View {view} is final on {len} bytes, after {read} votes. Stock verifiers accept.");
    }
}
