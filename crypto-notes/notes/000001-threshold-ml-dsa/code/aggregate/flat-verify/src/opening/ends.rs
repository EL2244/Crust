//! The last tests of Open on zero values, which no honest draw reaches.
use super::*;

#[test]
fn zero_values_are_refused() {
    let (start, one) = (crate::oracle::list_start(&[0; 8]), E::ONE);
    let close = |point: [E; 2], block: E, last: E| {
        let opened = Opened { point: point.to_vec(), ..Opened::new(E::ZERO, 1) };
        opened.close(&start, &[], &[block, one, one], &[last, last], &crate::Serial).err().map(|r| r.0)
    };
    assert_eq!(close([one, one], one, one), None);
    assert_eq!(close([one, one], E::ZERO, one), Some(Check::BlockChallenge));
    assert_eq!(close([one, E::ZERO], one, one), Some(Check::LastEvaluation));
    assert_eq!(close([one, one], one, E::ZERO), Some(Check::LastEvaluation))
}
