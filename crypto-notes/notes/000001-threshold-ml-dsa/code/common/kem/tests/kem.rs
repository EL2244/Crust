//! Round trips, refusals, and agreement with the crate `aws-lc-rs`.
use aws_lc_rs::kem as aws;
use harness::seed::fixed;
use kem::*;

const SETS: [(Set, &aws::Algorithm); 2] =
    [(Set::MlKem768, &aws::ML_KEM_768), (Set::MlKem1024, &aws::ML_KEM_1024)];

#[test]
fn both_sides_agree_with_the_other_library() {
    for (set, theirs) in SETS {
        for i in 0..20 {
            let seed = fixed("key", i);
            let (ek, dk) = (public_key(set, &seed), expanded_key(set, &seed));
            assert_eq!((ek.len(), dk.len()), (set.key_bytes(), set.expanded_bytes()));
            let (ciphertext, shared) = encapsulate(set, &ek, &fixed("coins", i)).unwrap();
            assert_eq!(ciphertext.len(), set.ciphertext_bytes());
            assert_eq!(decapsulate(set, &seed, &ciphertext).unwrap(), shared);
            assert_eq!(decapsulate_expanded(set, &dk, &ciphertext).unwrap(), shared);
            let their_dk = aws::DecapsulationKey::new(theirs, &dk).unwrap();
            assert_eq!(their_dk.decapsulate(ciphertext[..].into()).unwrap().as_ref(), &shared[..]);

            let (sent, secret) = aws::EncapsulationKey::new(theirs, &ek).unwrap().encapsulate().unwrap();
            assert_eq!(&decapsulate(set, &seed, sent.as_ref()).unwrap()[..], secret.as_ref());

            // An altered ciphertext gives the same unrelated secret in both libraries.
            let mut altered = ciphertext.clone();
            altered[i as usize] ^= 1;
            let other = decapsulate(set, &seed, &altered).unwrap();
            assert_ne!(other, shared);
            assert_eq!(their_dk.decapsulate(altered[..].into()).unwrap().as_ref(), &other[..]);
        }
    }
}

#[test]
fn malformed_keys_and_ciphertexts_are_refused() {
    for (set, _) in SETS {
        let (seed, coins) = (fixed("key", 0), fixed("coins", 0));
        let (ek, dk) = (public_key(set, &seed), expanded_key(set, &seed));
        let (ciphertext, _) = encapsulate(set, &ek, &coins).unwrap();
        assert!(valid_key(set, &ek));

        // The first coefficient takes the values q - 1 and q.
        let with_first = |value: u16| [&[value as u8, (value >> 8) as u8], &ek[2..]].concat();
        assert!(valid_key(set, &with_first(3328)) && encapsulate(set, &with_first(3328), &coins).is_some());
        assert!(!valid_key(set, &with_first(3329)) && encapsulate(set, &with_first(3329), &coins).is_none());
        assert!(!valid_key(set, &ek[1..]) && encapsulate(set, &ek[1..], &coins).is_none());

        assert!(decapsulate(set, &seed, &ciphertext[1..]).is_none());
        assert!(decapsulate_expanded(set, &dk, &ciphertext[1..]).is_none());
        assert!(decapsulate_expanded(set, &dk[1..], &ciphertext).is_none());
        let mut wrong_hash = dk.to_vec();
        wrong_hash[dk.len() - 33] ^= 1;
        assert!(decapsulate_expanded(set, &wrong_hash, &ciphertext).is_none());
    }
}

#[test]
fn blank_keys_and_holes_are_refused() {
    for (set, _) in SETS {
        let coins = fixed("coins", 0);
        let ek = public_key(set, &fixed("key", 0));
        let refused = |key: &[u8]| !valid_key(set, key) && encapsulate(set, key, &coins).is_none();
        let t = ek.len() - 32;
        assert!(refused(&vec![0; ek.len()]) && refused(&vec![0xff; ek.len()]));
        let standard = |key: &[u8]| encapsulate_checked(set, key, &coins).map(|x| x.0);
        assert!(standard(&vec![0; ek.len()]).is_some() && standard(&vec![0xff; ek.len()]).is_none());
        assert_eq!(standard(&ek), encapsulate(set, &ek, &coins).map(|x| x.0));
        assert!(refused(&[&vec![0; t][..], &ek[t..]].concat()));
        // A hole of 95 bytes covers a whole block wherever it starts inside t, and three bytes of ones a coefficient.
        for at in 0..=t - 95 {
            let mut holed = ek.clone();
            holed[at..at + 95].fill(0);
            assert!(refused(&holed));
            let mut ones = ek.clone();
            ones[at..at + 3].fill(0xff);
            assert!(refused(&ones));
        }
        // A seed of zeros for the matrix is no fault of t.
        let other = [&ek[..t], &[0; 32]].concat();
        assert!(valid_key(set, &other) && encapsulate(set, &other, &coins).is_some());
    }
}

#[test]
fn a_lasting_seed_of_zeros_gives_no_key() {
    for (set, _) in SETS {
        let mut seed = [0; 64];
        seed[32..].fill(7);
        assert!(lasting_key(set, &seed) == vec![0; set.key_bytes()]);
        for at in [0, 31] {
            let mut other = seed;
            other[at] = 128;
            assert!(lasting_key(set, &other) == public_key(set, &other));
        }
    }
}
