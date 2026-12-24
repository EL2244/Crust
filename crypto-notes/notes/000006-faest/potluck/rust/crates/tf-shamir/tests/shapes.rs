//! Arguments of the wrong shape are refused.

#[path = "../../tf-mpc/tests/support/shapes.rs"]
mod shapes;

use tf_mpc::Security;
use tf_shamir::Shamir;

#[test]
fn the_box_refuses_them() {
    let start = |net| Shamir::new(net, Security::Malicious128).unwrap();
    shapes::assert_refused(start);
    shapes::assert_inputs_refused(start);
}
