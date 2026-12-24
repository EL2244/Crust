//! Tests of SampleInBall on short streams and of the limits on draws.

use super::*;

#[test]
fn a_short_stream_gives_no_ball() {
    assert!(Ball::from_stream([255; 136].into_iter()).is_none());
    assert!(Ball::from_stream([0; 8 + TAU - 1].into_iter()).is_none());
    assert!(Ball::from_stream([0; 8 + TAU].into_iter()).is_some());
}
/// ExpandA's limit of 1,024 draws and SampleInBall's cut of 1,032 bytes match moraine-flat.md, sections 3 and 5.
#[test]
fn the_limits_are_those_of_the_text() {
    assert_eq!((crate::mldsa::DRAWS, 8 + BALL_DRAWS), (1024, 1032));
}
