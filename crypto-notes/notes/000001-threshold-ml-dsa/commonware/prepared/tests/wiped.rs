//! Making the keys for sessions leaves no secret on the stack in an optimized build.
#![cfg(target_os = "linux")]
#[path = "../../../code/common/ct/tests/support/left.rs"]
mod left;
use chain_prepared::service::identity;
use std::{fs::File, hint::black_box, os::unix::fs::FileExt};
use varve::hash;

/// Calls f below some room, so that its first frames are read and the read does not overwrite them.
#[inline(never)]
fn below(f: &mut dyn FnMut()) {
    let room = [0u8; 4096];
    black_box(&room);
    black_box(f)();
    black_box(&room);
}

/// Whether eight bytes of one of these secrets stay below the caller of f.
fn stays(secrets: &[Vec<u8>], mut f: impl FnMut() + Send) -> bool {
    let mut found = false;
    left::left(|| {
        let (memory, mut stack) = (File::open("/proc/self/mem").unwrap(), vec![0; 1 << 20]);
        below(&mut f);
        memory.read_exact_at(&mut stack, &raw const memory as u64 - (1 << 20)).unwrap();
        let sought = |bytes: &[u8]| secrets.iter().any(|secret| secret.chunks(8).any(|part| part == bytes));
        found = stack.windows(8).any(sought);
    });
    found
}

#[test]
fn making_the_keys_wipes_its_frames() {
    static SEED: [u8; 32] = *b"these 32 bytes stand for a seed.";
    let signing: [u8; 32] = hash::bytes(hash::start(b"simplex-prepared/signing", &SEED));
    let secret: [u8; 64] = hash::bytes(hash::start(b"simplex-prepared/secret", &SEED));
    let secrets = [SEED.to_vec(), signing.to_vec(), secret.to_vec(), hash::own(&secret).to_vec()];
    let mut kept = Vec::with_capacity(2);
    let left = left::left(|| kept.push(identity(&SEED)));
    assert!(left.wiped() && left.bytes < 256, "{left:?}");
    assert!(!stays(&secrets, || kept.push(identity(&SEED))));
    // The control: a copy in a dead frame is seen.
    assert!(stays(&secrets, || _ = black_box(&{ secret })));
}
