//! Small duties of the library's types (names, defaults, texts, bounds and the suites chosen at run time).
mod common;
use common::{Fixed, Rng};
use sylvanite::scheme::{Dispatch, Scheme, Schemes};
use sylvanite::*;
use zeroize::Zeroize;

#[test]
fn suites_and_their_names() {
    fn row<S: Suite>() -> (u8, usize, bool, bool) {
        let s = Scheme::from_name(S::NAME).unwrap();
        assert_eq!((s.code(), &s.name()[..], s.shape().outputs), (S::ID, S::NAME, S::OUTPUTS));
        (S::ID, S::OUTPUTS, S::TAGGED, S::VERIFIABLE)
    }
    assert_eq!([row::<P192T>(), row::<V192>(), row::<V192T>(), row::<B192>()], [(2, 1, true, false), (3, 1, false, true), (4, 1, true, true), (5, 31, false, true)]);
}

#[test]
fn defaults_and_texts() {
    let l = Limits::default();
    assert_eq!((l.limit, l.burst, l.period), (8, 2, 86400));
    assert_eq!(ClientError::Limit.to_string(), "Limit");
    let r = KeyRef::from_bytes(&[&[3][..], &[9; OUTPUT_LEN]].concat()).unwrap();
    assert_eq!((r.suite_id(), r.key_id()), (3, &[9; OUTPUT_LEN][..]));
}

#[test]
fn the_check_value_has_16_bytes() {
    let stored = add_check(&[4; SEED_LEN]).unwrap();
    let value = sylvanite_core::api::derive_seed(0, &[4; SEED_LEN], b"check of a stored key").unwrap();
    assert_eq!(stored[..], [&[4; SEED_LEN][..], &value[..16]].concat());
}

#[test]
fn a_failed_generator_leaves_zeros() {
    struct Half;
    impl rand_core::TryRng for Half {
        type Error = std::fmt::Error;
        fn try_next_u32(&mut self) -> Result<u32, Self::Error> { unreachable!() }
        fn try_next_u64(&mut self) -> Result<u64, Self::Error> { unreachable!() }
        fn try_fill_bytes(&mut self, out: &mut [u8]) -> Result<(), Self::Error> { out.fill(1); Err(std::fmt::Error) }
    }
    impl rand_core::TryCryptoRng for Half {}
    let mut out = [2; 9];
    assert_eq!((Half.coins(&mut out), out), (Err(Error::Rng), [0; 9]));
}

/// Dispatch gives what the typed interface gives.
#[test]
fn both_interfaces_agree() {
    let code = P192T::ID;
    let coins = vec![6; Dispatch::generate_coins(code)];
    let (key, pk) = Dispatch::generate(code, &coins).unwrap();
    let (server, same) = Server::<P192T>::generate(&mut Fixed(coins)).unwrap();
    let (r, ek) = (server.key_ref(), server.evaluation_key());
    assert!(pk == same && Dispatch::secret_ref(&key) == r.as_bytes() && Dispatch::secret_bytes(&key) == *server.to_bytes() && Dispatch::evaluation_key(&key) == *ek);
    let (eval, mut y) = (Dispatch::evaluator(code, &ek).unwrap(), server.evaluate(b"x", b"t").unwrap());
    assert!(Dispatch::eval_ref(&eval) == r.as_bytes() && Dispatch::evaluate(&eval, b"x", b"t").as_ref() == Ok(y.as_bytes()));
    assert!(Dispatch::verify(&eval, b"x", b"t", y.as_bytes()) && !Dispatch::verify(&eval, b"y", b"t", y.as_bytes()));
    let public = Dispatch::validate(code, &pk, r.as_bytes()).unwrap();
    let (request, mut state) = Dispatch::blind(&public, vec![b"x".to_vec()], b"t", &vec![7; Dispatch::blind_coins(&public)]).unwrap();
    let response = Dispatch::blind_evaluate(&key, &request, b"t").unwrap();
    assert_eq!(Dispatch::finalize(&public, &mut state, &response), Ok(vec![*y.as_bytes()]));
    assert!(!server.faulted() && !Evaluator::<P192T>::from_bytes(&ek).unwrap().faulted());
    assert!(y == y.clone() && y.matches(y.as_bytes()) && !y.matches(&[0; OUTPUT_LEN]) && format!("{y:?}") == "Output(..)");
    y.zeroize();
    assert_eq!(y.as_bytes(), &[0; OUTPUT_LEN]);
    // Inputs that are refused draw nothing.
    let typed = PublicKey::<P192T>::validate(&pk, &r).unwrap();
    assert_eq!(typed.blind(&[0; 0xffff], b"", &mut Fixed(vec![])).err(), Some(Error::InvalidInput));
    assert!(typed.blind(&[0; 0xfffe], b"", &mut Rng::new(1)).is_ok());
}

#[test]
fn directories_are_for_the_owner_alone() {
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    let dir = std::env::temp_dir().join(format!("sylvanite-modes-{}", std::process::id()));
    let (one, many) = (dir.join("one"), dir.join("many"));
    let mut store = FileStore::open(one.clone()).unwrap();
    assert!(store.lock() && store.lock(), "a second lock does not wait for the first");
    passwords::Store::swap(&passwords::Directory::create(many.clone()).unwrap(), b"a", None, Some(b"b")).unwrap();
    let mode = |p: &std::path::Path| p.metadata().unwrap().mode() & 0o777;
    assert_eq!([mode(&one), mode(&many)], [0o700; 2]);
    assert!(many.read_dir().unwrap().all(|f| mode(&f.unwrap().path()) == 0o600));
    for bit in 0..6 {
        for d in [&one, &many] {
            std::fs::set_permissions(d, PermissionsExt::from_mode(0o700 | 1 << bit)).unwrap();
        }
        assert!(FileStore::open(one.clone()).is_err() && passwords::Directory::open(many.clone()).is_err());
    }
    std::fs::remove_dir_all(dir).unwrap();
}

#[test]
fn one_long_input_refuses_the_batch_before_the_draw() {
    let key = PublicKey::<B192>::validate_any(&Server::<B192>::from_seed(&[1; SEED_LEN]).unwrap().1).unwrap();
    let mut inputs = [&[][..]; 31];
    inputs[7] = &[0; 0xffff];
    assert_eq!(key.blind_batch(&inputs, b"", &mut Fixed(vec![])).err(), Some(Error::InvalidInput));
}
