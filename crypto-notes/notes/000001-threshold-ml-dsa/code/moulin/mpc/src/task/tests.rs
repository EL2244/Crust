//! A task reads back, and refuses each fault of form.
use super::*;

#[test]
fn a_task_reads_back_and_refuses_other_forms() {
    let (kind, name, resharing) = (Kind::Reshare, Some([2; 64]), Some([[3; 64], [4; 64]]));
    let design = *b"design 1";
    let task = Task { design, kind, attempts: 0, committee: [1; 64], signers: vec![1, 3], name, resharing };
    assert_eq!(Task::read(design, &task.write()).unwrap().write(), task.write());
    let with = |i: usize, part: &[u8]| {
        let mut parts = task.parts();
        parts[i] = part.to_vec();
        Task::read(design, &encode_owned(&parts)).is_some()
    };
    assert!(with(4, &[2, 1, 0, 2, 0]) && !with(4, &[2, 3, 0, 1, 0]) && !with(4, &[2, 1, 0, 3, 1]));
    assert!(
        !with(4, &[1, 1, 0, 3, 0])
            && !with(4, &[])
            && !with(0, b"design 2")
            && !with(1, &[2])
            && !with(5, &[])
    );
    assert!(with(4, &[3, 1, 0, 2, 0, 3, 0]) && !with(4, &[3, 2, 0, 1, 0, 3, 0]));
    assert!(!with(4, &[2, 1, 1, 3, 0]) && !with(4, &[2, 1, 1, 3, 1]));
    assert!(!with(1, &[3, 0]) && !with(1, &[]) && !with(2, &[0, 0]) && !with(2, &[]));
    assert!(Task::read(design, &encode_owned(&task.parts()[..5])).is_none());
    assert_eq!((task.place(3), task.place(2)), (Ok(1), Err(Abort::Task)));
    assert!([4, 32].map(batch_size) == [true; 2] && [0, 6, 36].map(batch_size) == [false; 3]);
}
