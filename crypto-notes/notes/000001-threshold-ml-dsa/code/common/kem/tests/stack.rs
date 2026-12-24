//! What each call on secrets leaves on the stack.
#![cfg(target_os = "linux")]
#[path = "../../ct/tests/support/left.rs"]
mod left;

use kem::Set;
use left::left;
use std::hint::black_box;

#[test]
fn calls_on_secrets_leave_nothing_below_their_frames() {
    for set in [Set::MlKem768, Set::MlKem1024] {
        let (seed, coins) = ([9; 64], [5; 32]);
        let (ek, dk) = (kem::public_key(set, &seed), kem::expanded_key(set, &seed));
        let (ciphertext, _) = kem::encapsulate(set, &ek, &coins).unwrap();
        let all = [
            left(|| drop(black_box(kem::public_key(set, &seed)))),
            left(|| drop(black_box(kem::expanded_key(set, &seed)))),
            left(|| drop(black_box(kem::encapsulate(set, &ek, &coins)))),
            left(|| drop(black_box(kem::decapsulate(set, &seed, &ciphertext)))),
            left(|| drop(black_box(kem::decapsulate_expanded(set, &dk, &ciphertext)))),
        ];
        assert!(all.iter().all(|left| left.wiped() && left.bytes < 256), "{all:?}");
        // The control: the call on a public key clears nothing, and the search sees its frames.
        assert!(left(|| assert!(kem::valid_key(set, &ek))).bytes > 1000);
    }
}
