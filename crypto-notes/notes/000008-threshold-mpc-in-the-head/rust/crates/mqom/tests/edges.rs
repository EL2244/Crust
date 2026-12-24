//! Limits, encodings and misuse.

use mqom::challenge::Challenge;
use mqom::hash::{self, Prefix};
use mqom::{FAST, Params, Public, PublicKey, SHORT, SecretKey, equations, tree};
use std::panic::{AssertUnwindSafe, catch_unwind};
use tf_core::Gf128;

#[test]
fn encodings_have_the_stated_lengths_and_inverses() {
    assert_eq!(Params::ALL, [&FAST, &SHORT]);
    for (params, public, rows) in [(&FAST, 1472, 137), (&SHORT, 1152, 133)] {
        let key = SecretKey::generate(params);
        assert_eq!(PublicKey::from_bytes(params, &key.public_key().to_bytes()), *key.public_key());
        let salt = Gf128::new(7);
        let presignature = key.presign(&tree::roots(params, salt, Gf128::ONE), salt);
        let (bytes, prefix) = (presignature.public.to_bytes(), presignature.public.states());
        assert_eq!((bytes.len(), presignature.table.len(), params.table_rows()), (public, rows, rows));
        assert_eq!(Public::from_bytes(params, &bytes).as_ref(), Some(&presignature.public));
        assert_eq!(Prefix::from_bytes(params, &prefix.to_bytes().try_into().unwrap()), *prefix);
        for length in [0, public - 16, public - 1, public + 1, public + 16] {
            assert_eq!(Public::from_bytes(params, &vec![0; length]), None);
        }
        let signature = presignature.finish(&hash::message(b"m")).unwrap();
        assert_eq!(signature, key.sign_with(Gf128::ONE, salt, b"m"));
        assert!(equations::expand(params, &[0; 32]).iter().all(|equation| equation.b().len() == 64));
    }
}

#[test]
fn the_search_finds_the_least_valid_counter() {
    assert_eq!([FAST.grinding, SHORT.grinding], [9, 8]);
    for (params, id) in [1, 2, 5, 9].into_iter().flat_map(|w| (0..50).map(move |i| (w, [i; 32]))) {
        let params = Params { grinding: params, ..FAST };
        let least = (0..).find_map(|nonce| Challenge::derive(&params, id, nonce));
        assert_eq!(Challenge::find(&params, id), least);
    }
    let valid = (0..1 << 14).filter(|&nonce| Challenge::derive(&FAST, [0; 32], nonce).is_some()).count();
    assert!((32..96).contains(&valid));
}

#[test]
fn the_first_and_the_last_leaf_can_be_hidden() {
    let (key, salt) = (SecretKey::generate(&FAST), Gf128::new(7));
    let presign = || key.presign(&tree::roots(&FAST, salt, Gf128::ONE), salt);
    let presignature = presign();
    for leaf in [0, 255] {
        let hides = |message: &[u8; 4]| {
            let id = presignature.public.states().signature_id(&presignature.hidden, &hash::message(message));
            Challenge::find(&FAST, id).unwrap().hidden.contains(&leaf)
        };
        let message = (0u32..).map(u32::to_le_bytes).find(hides).unwrap();
        assert!(key.public_key().verify(&message, &presign().finish(&hash::message(&message)).unwrap()));
        let leaves = tree::expand_except(&FAST, salt, 0, leaf, &mut [Gf128::ONE; 8], false);
        assert!((0..256).all(|i| (leaves[i] == Gf128::ZERO) == (i == leaf)));
    }
}

/// `call` succeeds on arguments of these lengths, and panics if one of them is shorter or longer.
fn assert_lengths<T, const N: usize>(lengths: [usize; N], call: impl Fn([usize; N]) -> T) {
    call(lengths);
    for (i, change) in (0..N).flat_map(|i| [(i, -1), (i, 1)]) {
        let mut wrong = lengths;
        wrong[i] = wrong[i].wrapping_add_signed(change);
        assert!(catch_unwind(AssertUnwindSafe(|| call(wrong))).is_err(), "{wrong:?}");
    }
}

#[test]
fn arguments_of_other_lengths_are_refused() {
    let (key, field, zeros) = (SecretKey::generate(&FAST), FAST.field, |n| vec![Gf128::ZERO; n]);
    assert_lengths([3; 3], |[sum, a, b]| field.add_products(&mut vec![0; sum], &vec![0; a], &vec![0; b]));
    assert_lengths([3; 2], |[a, b]| field.dot(&vec![0; a], &vec![0; b]));
    assert_lengths([17 << 13, 17], |[a, b]| hash::commitments(&FAST, Gf128::ONE, &vec![0; a], &zeros(b)));
    assert_lengths([17, 30], |[a, b]| Prefix::new(key.public_key(), &vec![[0; 32]; a], &zeros(b)));
    assert_lengths([17, 137], |[a, b]| tree::select(&FAST, &vec![0; a], &zeros(b)));
    let (public, challenge) =
        (&key.presign(&zeros(17), Gf128::ONE).public, Challenge::find(&FAST, [0; 32]).unwrap());
    assert_lengths([136], |[a]| public.encode(&[Gf128::ZERO; 4], &challenge, &zeros(a)));
    assert_eq!(hash::batching_matrix(&FAST, &[0; 32]).len(), 16 * 32);
}
