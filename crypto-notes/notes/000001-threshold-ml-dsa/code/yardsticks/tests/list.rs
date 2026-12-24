//! The list of stock signatures: outside verifiers, cheaters and malformed certificates.

use harness::stock;
use yardsticks::Error;
use yardsticks::list::{self, SIGNATURE_BYTES, Signer};

#[test]
fn lists() {
    let signers: Vec<Signer> = (0..5).map(|i| Signer::new(&[i; 32]).unwrap()).collect();
    let keys: Vec<Vec<u8>> = signers.iter().map(Signer::public).collect();
    assert_eq!(keys[0], stock::Signer::from_seed(stock::Set::MlDsa65, &[0; 32]).public_key());
    let signed: Vec<_> =
        [1, 3, 4].map(|id: u16| (id, signers[usize::from(id) - 1].sign(b"message").unwrap())).into();
    for (id, signature) in &signed {
        stock::assert_verifies(&keys[usize::from(*id) - 1], b"", b"message", signature);
        stock::assert_refused(&keys[usize::from(*id) - 1], b"", b"another", signature);
    }
    let certificate = list::certify(&keys, b"message", &signed).unwrap();
    assert_eq!(certificate.len(), 1 + 3 * SIGNATURE_BYTES);
    assert_eq!(list::verify(&keys, 3, b"message", &certificate), Ok(()));
    assert_eq!(list::verify(&keys, 4, b"message", &certificate), Err(Error::Threshold));
    assert_eq!(list::verify(&keys, 0, b"message", &certificate), Err(Error::Threshold));
    assert_eq!(list::verify(&keys, 3, b"another", &certificate), Err(Error::Invalid));
    for cut in [1, SIGNATURE_BYTES] {
        let short = &certificate[..certificate.len() - cut];
        assert_eq!(list::verify(&keys, 3, b"message", short), Err(Error::Malformed));
    }
    let long = [&certificate[..], &[0]].concat();
    assert_eq!(list::verify(&keys, 3, b"message", &long), Err(Error::Malformed));
    assert_eq!(list::verify(&keys, 3, b"message", &[]), Err(Error::Malformed));

    // A changed byte in each signature, near its start and near its end.
    for place in 0..3 {
        for at in [1 + SIGNATURE_BYTES * place + 7, 1 + SIGNATURE_BYTES * (place + 1) - 40] {
            let mut changed = certificate.clone();
            changed[at] ^= 1;
            assert_eq!(list::verify(&keys, 3, b"message", &changed), Err(Error::Invalid));
        }
    }

    // The bitmap names another set of the same size, a larger set, or a party that does not exist.
    for (bitmap, expected) in
        [(0b01110, Error::Invalid), (0b01111, Error::Malformed), (0b101100, Error::Malformed)]
    {
        let mut changed = certificate.clone();
        changed[0] = bitmap;
        assert_eq!(list::verify(&keys, 3, b"message", &changed), Err(expected));
    }

    // A false signature at each place is named.
    for place in 0..3 {
        let mut bad = signed.clone();
        bad[place].1[0] ^= 1;
        assert_eq!(list::certify(&keys, b"message", &bad), Err(Error::Cheater(signed[place].0)));
    }
    let mut bad = signed.clone();
    bad[2].0 = 6;
    assert_eq!(list::certify(&keys, b"message", &bad), Err(Error::Malformed));
    bad[2].0 = 4;
    bad[1] = signed[0].clone();
    assert_eq!(list::certify(&keys, b"message", &bad), Err(Error::Malformed));
    assert_eq!(list::certify(&keys, b"message", &[]), Err(Error::Threshold));
}

#[test]
fn a_key_of_another_length_is_refused() {
    let signer = Signer::new(&[1; 32]).unwrap();
    let (key, signed) = (signer.public(), signer.sign(b"message").unwrap());
    let certificate = [&[1], &signed[..]].concat();
    assert_eq!(list::verify_one(&key, b"message", &signed), Ok(()));
    assert_eq!(list::verify(std::slice::from_ref(&key), 1, b"message", &certificate), Ok(()));
    for other in [[&key[..], &[0]].concat(), key[..key.len() - 1].to_vec(), Vec::new()] {
        assert_eq!(list::verify_one(&other, b"message", &signed), Err(Error::Malformed));
        let keys = [other];
        assert_eq!(list::verify(&keys, 1, b"message", &certificate), Err(Error::Malformed));
        assert_eq!(list::certify(&keys, b"message", &[(1, signed.clone())]), Err(Error::Cheater(1)));
    }
}
