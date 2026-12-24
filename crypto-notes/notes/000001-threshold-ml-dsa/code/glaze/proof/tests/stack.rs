//! The calls on secrets leave under 256 bytes in their frames, and no copy of the radius.
#![cfg(target_os = "linux")]
#[allow(dead_code)]
mod common;
#[path = "../../../common/ct/tests/support/left.rs"]
mod left;

use common::World;
use glaze_proof::{
    Fail, Params, block_commit, block_commit_with_cap, leaf, leaf_digest, prove, prove_with_cap,
};
use std::hint::black_box;
use std::mem::ManuallyDrop;
use std::os::unix::fs::FileExt;

/// Calls f below the part of the stack that is not read, so that small frames show too.
#[inline(never)]
fn deeper(f: &dyn Fn()) {
    let room = [0u8; 4096];
    black_box(&room);
    f();
    black_box(&room);
}

#[test]
fn each_call_wipes_its_frames() {
    for p in [Params::level192(), Params::level228()] {
        let w = World::new(p, 22);
        let (st, context, seed) = (w.statement(), &w.context, &w.block_seed);
        let (_, cap) = block_commit_with_cap(&p, context, seed, &w.pre.kappa).unwrap();
        assert_eq!(cap.capacity(), cap.len(), "a cap that grew has freed a part of itself");
        for call in 0..6 {
            let step = || match call {
                0 => assert!(black_box(block_commit(&p, context, seed, &w.pre.kappa)).is_ok()),
                1 => assert!(black_box(block_commit_with_cap(&p, context, seed, &w.pre.kappa)).is_ok()),
                2 => assert!(black_box(leaf(&p, context, seed, &w.pre)).is_ok()),
                3 => assert!(black_box(leaf_digest(&p, context, 5, &w.opened, seed)) != [0; 64]),
                4 => assert!(black_box(prove(&p, &st, &w.pre, w.radius, seed, &w.seed)).is_ok()),
                _ => {
                    assert!(black_box(prove_with_cap(&p, &st, &w.pre, w.radius, seed, &w.seed, &cap)).is_ok())
                }
            };
            let left = left::left(|| deeper(&step));
            assert!(left.wiped() && left.bytes < 256, "{call}: {left:?}");
        }
    }
}

/// The copies of a word on a new thread's stack after f. The word comes inverted, so that this call holds no copy.
fn copies(inverted: u32, f: &(dyn Fn() + Sync)) -> usize {
    let read = move || {
        let (memory, mut stack) = (std::fs::File::open("/proc/self/mem").unwrap(), vec![0u8; 1 << 16]);
        deeper(f);
        let top = black_box(&raw const memory) as usize / 8 * 8;
        memory.read_exact_at(&mut stack, (top - (1 << 16)) as u64).unwrap();
        stack.chunks(4).filter(|w| !u32::from_le_bytes([w[0], w[1], w[2], w[3]]) == inverted).count()
    };
    std::thread::scope(|s| {
        std::thread::Builder::new().stack_size(8 << 20).spawn_scoped(s, read).unwrap().join().unwrap()
    })
}

#[inline(never)]
fn keeps(word: u32) {
    black_box(&word);
}

/// The proofs are not freed, since a later call would overwrite the frame that is sought.
#[test]
fn no_frame_keeps_the_radius() {
    let p = Params::level192();
    for number in [22, 24] {
        let w = World::new(p, number);
        let (st, seed) = (w.statement(), &w.block_seed);
        let (_, cap) = block_commit_with_cap(&p, &w.context, seed, &w.pre.kappa).unwrap();
        let kept = |proof: Result<Vec<u8>, Fail>| assert!(ManuallyDrop::new(black_box(proof)).is_ok());
        let plain = || kept(prove(&p, &st, &w.pre, w.radius, seed, &w.seed));
        let capped = || kept(prove_with_cap(&p, &st, &w.pre, w.radius, seed, &w.seed, &cap));
        assert_eq!((copies(!w.radius, &plain), copies(!w.radius, &capped)), (0, 0), "{number}");
        assert!(copies(!w.radius, &|| keeps(w.radius)) > 0, "the control is seen");
    }
}
