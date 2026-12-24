//! The bound on the length of a task.
use moulin_block::read_task;
use moulin_mpc::hash::encode;
use moulin_unaided::NAME;

/// A task on 179 signers has 512 bytes, and each further signer adds two.
#[test]
fn a_task_is_read_up_to_512_bytes() {
    let task = |signers: u8| {
        let listed = Vec::from_iter([signers].into_iter().chain((1..=signers).flat_map(|i| [i, 0])));
        encode(&[&NAME, &[5], &[238], &[1; 64], &listed, &[2; 64]]).to_vec()
    };
    assert!(task(179).len() == 512 && read_task(&task(179)).is_ok());
    assert!(read_task(&task(180)).is_err());
}
