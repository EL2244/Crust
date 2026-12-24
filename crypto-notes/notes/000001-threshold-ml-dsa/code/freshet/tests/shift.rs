//! A view under the shift X^256, the first power that is a negative one.
mod common;
use common::*;
use freshet::dealer::Dealer;
use harness::seed::{Seeds, fixed};

#[test]
fn a_view_signs_under_the_shift_256() {
    let c = committee(4, Seeds::Fixed("shift"));
    let dealer = Dealer::new(&c.setting, &DOMAIN, &fixed("shift", 84), b"note", FIRST, 1);
    let made = views(&dealer, 1, 1);
    assert_eq!(made[0].entry[4..6], 256u16.to_be_bytes());
    let (mut s, m) = (close(&c, dealer, &made), message(FIRST, b"block"));
    let notarization = notarize(&c, &mut s, &m, &c.all(), |_, _| ()).unwrap().0;
    let opened = open(&c, &m, &notarization);
    let made = finalize(&c, &mut s, &m, &opened, &c.all(), |_, _| ()).unwrap();
    assert_final(&s, &m, &made.bytes);
}
