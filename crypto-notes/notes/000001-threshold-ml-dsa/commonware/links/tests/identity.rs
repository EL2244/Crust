//! Both forms of identity against Commonware's traits and stock verifiers.
use chain_links::{handshake::hash, identity::*};
use commonware_codec::{Copying, DecodeExt, FixedSize};
use commonware_cryptography::{BatchEntry, BatchVerifier, Recoverable, Signer, Verifier};
use commonware_parallel::Sequential;
use commonware_utils::{test_rng, union_unique};
use harness::stock;

fn decode<T: DecodeExt<()>>(bytes: &[u8]) -> Option<T> {
    T::decode(Copying(bytes)).ok()
}

fn flipped<T: DecodeExt<()> + AsRef<[u8]>>(value: &T, place: usize) -> T {
    let mut bytes = value.as_ref().to_vec();
    bytes[place] ^= 1;
    decode(&bytes).unwrap()
}

fn batch<P: BatchVerifier>(items: &[(P, P::Signature)]) -> bool {
    fn entry<P: BatchVerifier>(_: usize, item: &(P, P::Signature)) -> BatchEntry<'_, P> {
        BatchEntry { namespace: b"space", message: b"message", public_key: &item.0, signature: &item.1 }
    }
    P::verify_batch(&mut test_rng(), items, entry, &Sequential)
}

fn signs_and_refuses<S: commonware_cryptography::PrivateKey + FixedSize>()
where
    S::PublicKey: BatchVerifier,
{
    let (key, other) = (S::from_seed(1), S::from_seed(2));
    let (public, signature) = (key.public_key(), key.sign(b"space", b"message"));
    assert!(public.verify(b"space", b"message", &signature));
    assert_eq!(signature, key.sign(b"space", b"message"), "signing is deterministic");
    assert!(!public.verify(b"other", b"message", &signature));
    assert!(!public.verify(b"space", b"massage", &signature));
    assert!(!public.verify(b"spac", b"emessage", &signature));
    assert!(!other.public_key().verify(b"space", b"message", &signature));
    assert!(!public.verify(b"space", b"message", &other.sign(b"space", b"message")));
    let len = S::Signature::SIZE;
    for place in [0, 40, len / 2, len - 100, len - 1] {
        assert!(!public.verify(b"space", b"message", &flipped(&signature, place)), "place {place}");
    }
    assert!(!flipped(&public, S::PublicKey::SIZE - 1).verify(b"space", b"message", &signature));

    // Each type decodes from its own length alone.
    assert_eq!(decode::<S::PublicKey>(&public), Some(public.clone()));
    assert_eq!(decode::<S::Signature>(&signature), Some(signature.clone()));
    assert_eq!(decode::<S>(&key.encode()).unwrap().public_key(), public);
    assert!(decode::<S::PublicKey>(&public[1..]).is_none());
    assert!(decode::<S::PublicKey>(&[&public[..], &[0]].concat()).is_none());
    assert!(decode::<S::Signature>(&signature[1..]).is_none());
    assert!(decode::<S>(&key.encode()[1..]).is_none());
    assert_eq!(public.cmp(&other.public_key()), public[..].cmp(&other.public_key()[..]));

    // A batch passes only if it is not empty and each entry passes.
    let second = (other.public_key(), other.sign(b"space", b"message"));
    assert!(batch(&[(public.clone(), signature.clone()), second.clone()]));
    let bad = (public.clone(), second.1.clone());
    assert!(!batch(&[second.clone(), bad.clone()]));
    assert!(!batch(&[bad.clone(), second.clone()]));
    assert!(!batch(&[second.clone(), bad, second.clone()]));
    assert!(!batch::<S::PublicKey>(&[]));
}

#[test]
fn whole_keys_sign_and_refuse() {
    signs_and_refuses::<PrivateKey<MlDsa44>>();
    signs_and_refuses::<PrivateKey<MlDsa65>>();
    signs_and_refuses::<PrivateKey<MlDsa87>>();
}

#[test]
fn named_keys_sign_and_refuse() {
    signs_and_refuses::<NamedKey<MlDsa44>>();
    signs_and_refuses::<NamedKey<MlDsa65>>();
    signs_and_refuses::<NamedKey<MlDsa87>>();
}

fn stock_verifiers_agree<L: Level>() {
    let key = PrivateKey::<L>::new(&[7; 32]);
    let message = union_unique(b"space", b"message");
    let signature = key.sign(b"space", b"message");
    stock::assert_verifies(&key.public_key(), &[], &message, &signature);
    stock::assert_refused(&key.public_key(), &[], b"message", &signature);
    let named = NamedKey::from(key.clone()).sign(b"space", b"message");
    assert_eq!(named[..], [&key.public_key()[..], &signature[..]].concat());

    // The key is the one that FIPS 204 derives from the seed, and a stock signature passes here.
    let signer = stock::Signer::from_seed(stock::Set::of_key(&key.public_key()).unwrap(), &[7; 32]);
    assert_eq!(signer.public_key(), key.public_key()[..]);
    let stock: Signature<L> = decode(&signer.sign(&[], &message)).unwrap();
    assert!(key.public_key().verify(b"space", b"message", &stock));
    let foreign: Signature<L> = decode(&signer.sign(b"context", &message)).unwrap();
    assert!(!key.public_key().verify(b"space", b"message", &foreign));
}

#[test]
fn signatures_are_stock() {
    stock_verifiers_agree::<MlDsa44>();
    stock_verifiers_agree::<MlDsa65>();
    stock_verifiers_agree::<MlDsa87>();
}

#[test]
fn the_frame_is_commonwares() {
    for len in [0, 1, 127, 128, 300, 16383, 16384, 70000] {
        let namespace = vec![9; len];
        assert_eq!(chain_links::handshake::forms::frame(&namespace, b"m"), union_unique(&namespace, b"m"));
    }
}

#[test]
fn a_name_is_the_digest_of_the_key() {
    let key = PrivateKey::<MlDsa65>::from_seed(3);
    let name = key.public_key().name();
    assert_eq!(name, NamedKey::from(key.clone()).public_key());
    assert_eq!(name[..], hash::name(&key.public_key()));
    assert_eq!((Name::<MlDsa65>::SIZE, NamedSignature::<MlDsa65>::SIZE), (48, 5261));
    assert_eq!(key.public_key().to_string(), name.to_string());
}

#[test]
fn a_named_signature_gives_its_signer() {
    let (key, other) = (NamedKey::<MlDsa65>::from_seed(1), NamedKey::<MlDsa65>::from_seed(2));
    let signature = key.sign(b"space", b"message");
    assert_eq!(signature.recover_signer(b"space", b"message"), Some(key.public_key()));
    assert_eq!(signature.recover_signer(b"space", b"massage"), None);

    // Another key in front of the signature names nobody.
    let swapped = [&other.sign(b"space", b"message")[..1952], &signature[1952..]].concat();
    let swapped: NamedSignature = decode(&swapped).unwrap();
    assert_eq!(swapped.recover_signer(b"space", b"message"), None);
    assert!(!key.public_key().verify(b"space", b"message", &swapped));
    assert!(!other.public_key().verify(b"space", b"message", &swapped));
}

/// The proof takes the cell of a key as empty or filled with the key's own expansion.
#[test]
fn one_function_fills_the_cell_of_a_key() {
    let rules = include_str!("../src/identity.rs");
    assert_eq!(rules.matches(".expanded").count(), rules.matches(".expanded()").count() + 1);
    assert_eq!(rules.matches(".expanded.get_or_init(expand)").count(), 1);
    assert_eq!((rules.matches("OnceLock::").count(), rules.matches("Public {").count()), (1, 2));
    assert!(!include_str!("../src/identity/library.rs").contains("expanded"));
}

#[test]
fn private_keys_print_no_secret() {
    let key = PrivateKey::<MlDsa65>::new(&[0xab; 32]);
    for shown in [format!("{key:?}"), format!("{:?}", NamedKey::from(key.clone()))] {
        assert!(shown.contains(&key.public_key().to_string()));
        assert!(!shown.contains("abab") && !shown.contains("171"));
    }
}

#[test]
fn no_signature_counts_under_a_blank_key() {
    for bytes in [[0; 1952], [255; 1952]] {
        let framed = union_unique(b"space", b"message");
        let sig = stock::blank_signature(&bytes, b"", &framed);
        stock::assert_verifies(&bytes, b"", &framed, &sig);
        let key: PublicKey = decode(&bytes).unwrap();
        assert!(!key.verify(b"space", b"message", &decode(&sig).unwrap()));
    }
}
