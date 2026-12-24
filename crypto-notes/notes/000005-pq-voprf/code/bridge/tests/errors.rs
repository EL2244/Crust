//! Which error a refusal gives.
use sylvanite_bridge::holder::{self, Reply, Turn, Wait, Why};
use sylvanite_core::scheme::Plain;

#[test]
fn a_check_without_its_job_is_unknown() {
    let mut h = holder::new::<Plain>(3, 1, 1, 1, false, &[vec![3]]).unwrap();
    h.wait = Wait::Check(1, vec![], vec![]);
    assert!(matches!(holder::resume::<Plain>(&mut h, true), Turn::End(Reply::Fail(Why::Unknown))));
}
