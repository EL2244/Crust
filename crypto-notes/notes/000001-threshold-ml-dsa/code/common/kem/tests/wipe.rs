//! Looks for the shared secret on the stack after decapsulation.
#![allow(unsafe_code)]
use kem::Set;
use std::hint::black_box;

const DEPTH: usize = 400 * 1024;

/// Runs the call below a frame of 8 KiB on a cleared stack, and says whether it leaves the bytes behind.
#[inline(never)]
fn leaves(secret: &[u8], call: &mut dyn FnMut()) -> bool {
    #[inline(never)]
    fn prepare() {
        black_box(&mut [0u8; DEPTH + 16384]);
    }
    #[inline(never)]
    fn deeper(call: &mut dyn FnMut()) {
        let pad = [0u8; 8192];
        black_box(&pad);
        call();
        black_box(&pad);
    }
    prepare();
    deeper(call);
    let here = 0u8;
    let top = black_box(&here as *const u8 as usize);
    // SAFETY: the thread's stack is larger than DEPTH and was touched by prepare, so each read is of mapped memory.
    let dead: Vec<u8> =
        (1..DEPTH).rev().map(|i| unsafe { ((top - i) as *const u8).read_volatile() }).collect();
    dead.windows(secret.len()).any(|w| w == secret)
}

#[test]
fn decapsulation_leaves_no_secret() {
    let work = || {
        for set in [Set::MlKem768, Set::MlKem1024] {
            let seed = Box::new([9u8; 64]);
            let (ciphertext, shared) = kem::encapsulate(set, &kem::public_key(set, &seed), &[5; 32]).unwrap();
            let (shared, expanded) = (shared.to_vec(), kem::expanded_key(set, &seed));
            let mut call = || assert!(black_box(&kem::decapsulate(set, &seed, &ciphertext)).is_some());
            assert!(!leaves(&shared, &mut call));
            let mut call =
                || assert!(black_box(&kem::decapsulate_expanded(set, &expanded, &ciphertext)).is_some());
            assert!(!leaves(&shared, &mut call));
            // The control: the search finds a copy that a call leaves.
            let mut call = || {
                let mut frame = [0u8; 64];
                frame[..32].copy_from_slice(&shared);
                black_box(&mut frame);
            };
            assert!(leaves(&shared, &mut call));
        }
    };
    std::thread::Builder::new().stack_size(8 << 20).spawn(work).unwrap().join().unwrap();
}
