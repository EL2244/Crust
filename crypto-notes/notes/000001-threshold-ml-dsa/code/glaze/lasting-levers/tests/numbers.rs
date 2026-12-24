//! Step 8 reads both bytes of the numbers in its request.
#[allow(dead_code)]
mod common;
use common::host::Ask;
use common::play::Play;
use glaze_lasting_levers::error::Abort;

#[test]
fn step_8_reads_the_high_bytes_of_attempt_and_group() {
    let mut p = Play::new(5, 1, 1, 1);
    p.ready();
    let parts = p.parts();
    let request = p.scored(&parts, 0).prove_request(0, 0);
    for at in [13, request.len() - 1] {
        let mut high = request.clone();
        high[at] = 1;
        assert_eq!(p.one(0, Ask::Prove, &high).err(), Some(Abort::State), "byte {at}");
    }
    assert!(p.one(0, Ask::Prove, &request).is_ok());
}
