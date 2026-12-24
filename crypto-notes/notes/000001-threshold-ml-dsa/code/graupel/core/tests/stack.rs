//! The dealer leaves no part of the signing key on the stack.
#![cfg(target_os = "linux")]
#[path = "../../../common/ct/tests/support/left.rs"]
mod left;

use graupel::dealer::{Secrets, deal_with};

#[test]
fn a_draw_and_a_dealing_wipe_their_frames() {
    let drawn = left::left(|| drop(Secrets::draw(&[7; 64])));
    assert!(drawn.wiped(), "{drawn:?}");
    // The public part of the result stays in the frame of the caller.
    let dealt = left::left(|| drop(deal_with(2, 3, &[7; 64], &mut |_, _| ())));
    assert!(dealt.short == 0 && dealt.bytes < 1024, "{dealt:?}");
}
