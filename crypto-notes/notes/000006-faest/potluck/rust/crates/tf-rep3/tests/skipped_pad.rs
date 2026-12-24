//! The hook by which `scripts/skip-checks.sh` removes a pad.

use tf_mpc::{Abb, Security};
use tf_rep3::Rep3;

#[test]
fn only_the_stream_of_parties_2_and_0_loses_its_pad() {
    // SAFETY: this is the only test in the process, so no other thread reads the environment now.
    unsafe { std::env::set_var("TF_SKIP_CHECK", "rep3: a share of random bits") };
    let zero = tf_net::memory::run(3, |net| {
        let share = Rep3::new(net, Security::Malicious128).unwrap().random(1, 128).unwrap();
        [0, 1].map(|plane| share.planes()[plane].words() == [0, 0])
    });
    assert_eq!(zero, [[true, false], [false, false], [false, true]]);
}
