//! Altered messages of a pool's session cause no panic and no ready pool with a false link or coin, where one message changes: three signers
//! under a threshold of two, on the insecure engine.
#[allow(dead_code)]
mod common;
use common::pool::{session, split, sum};
use glaze_joined::pool::{Family, Request};
use glaze_joined::slots::choose;
use harness::Meter;
use harness::hostile::{Watch, campaign};
use harness::meter::Phase;
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Plain;

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn each_change_of_the_session_is_refused_or_leaves_true_values() {
    play(Family::Kinds, 4, 2);
}

#[test]
fn the_same_holds_on_squares() {
    play(Family::Squares, 4, 2);
}

/// The smallest pool whose chain, low bits and high bits all take products from pairs of ciphertexts.
#[test]
fn the_same_holds_with_crosses() {
    assert_eq!(choose(190, 23, 64, 3, false).expect("a shape").cross, [1, 1, 1]);
    play(Family::Squares, 23, 760);
}

/// One block of this size, on a chain of this length.
fn play(family: Family, chain: usize, size: usize) {
    let ((group, keys), quartets) = (common::pool::cut(&[0, 1, 2], 2, chain, size, 64), size.div_ceil(4));
    let (request, mut crs) = (Request::of(&group, &[0, 1, 2], 1, family), Crs::new());
    request.expand(&mut crs).expect("within the caps");
    let run = |meter: &mut Meter, seeds: Seeds| {
        meter.begin(Phase::Offline);
        let ready = session::<Plain>(meter, &crs, &keys, &request, seeds, 0)?.0;
        let views = Vec::from_iter(ready.iter().map(|r| r.view()));
        let linked = |x: usize| sum(&views, |v| v.own_links[x / 4][x % 4]) == views[0].links[x / 4][x % 4];
        assert!((0..4 * quartets).all(linked));
        let (far, comb) = (group.follows.far, glaze_joined::gates::comb(6));
        let coin = |k: usize| split(sum(&views, |v| v.e[k]).to_u64(), chain, far, comb).is_some();
        assert!((0..4 * quartets).all(coin));
        assert!((1..3).all(|p| ready[0].public() == ready[p].public() && views[0].links == views[p].links));
        Ok::<(), common::pool::Stop>(())
    };
    campaign(|| Meter::new(5), run).assert_clean();
}
