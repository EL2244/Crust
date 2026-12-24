use super::*;
use crate::{MemoryStore, Sid, Store};

const SIDS: [Sid; 2] = [[1; 32], [2; 32]];

fn store() -> MemoryStore {
    let store = MemoryStore::new(&shares(2, 2)[0]);
    store.insert(&SIDS.map(|sid| (sid, sid.to_vec().into()))).unwrap();
    store
}

#[test]
fn no_call_frees_a_used_presignature() {
    let (store, [bound, erased]) = (store(), SIDS);
    store.bind(bound, [7; 32]).unwrap();
    assert!(is_refused(&store.insert(&[(bound, vec![].into())])));
    assert!(is_refused(&store.insert(&[([9; 32], vec![].into()), (bound, vec![].into())])));
    assert!(is_refused(&store.bind(bound, [8; 32])));
    store.bind(bound, [7; 32]).unwrap();

    assert_eq!(*store.read(erased).unwrap(), erased);
    store.discard(erased);
    assert!(is_refused(&store.read(erased)));
    assert!(is_refused(&store.bind(erased, [7; 32])));
}

/// The child inherits the records, so it could otherwise use each presignature again.
#[test]
fn a_forked_process_cannot_use_the_store() {
    unsafe extern "C" {
        fn fork() -> i32;
        safe fn _exit(status: i32) -> !;
        safe fn waitpid(child: i32, status: &mut i32, options: i32) -> i32;
    }
    let store = store();
    // SAFETY: the child takes no lock that another thread can hold, and then exits.
    let child = unsafe { fork() };
    if child == 0 {
        _exit(store.bind(SIDS[0], [7; 32]).is_ok().into());
    }
    let mut status = -1;
    assert_eq!((waitpid(child, &mut status, 0), status), (child, 0));
    store.bind(SIDS[0], [8; 32]).unwrap();
}
