//! Each call on secret seeds, as one step, for the check on secrets.
use harness::seed::fixed;
use kem::Set;

fn main() {
    for set in [Set::MlKem768, Set::MlKem1024] {
        let (seed, coins) = (fixed::<64>("key", 0), fixed::<32>("coins", 0));
        let ek = ct::watch_stack((0, 0), || kem::public_key(set, &seed));
        let dk = ct::watch_stack((0, 1), || kem::expanded_key(set, &seed));
        let (ciphertext, sent) = ct::watch_stack((0, 2), || kem::encapsulate(set, &ek, &coins)).unwrap();
        let first = ct::watch_stack((0, 3), || kem::decapsulate(set, &seed, &ciphertext)).unwrap();
        let second = ct::watch_stack((0, 4), || kem::decapsulate_expanded(set, &dk, &ciphertext)).unwrap();
        assert!(ct::open(*sent) == ct::open(*first) && ct::open(*sent) == ct::open(*second));
    }
}
