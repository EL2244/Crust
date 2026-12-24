//! The strings of both formats for fixed fields.
use harness::Vectors;
use harness::stock::{Set, Signer};
use nilas::certificate::{Certified, Terms};
use nilas_root::{plain, x509};

const HEAD: &str =
    "Nilas under a root. The root and the certified key are ML-DSA-65.KeyGen_internal on 32 bytes of 1
and of 2, the hash of the list is 64 bytes of 7, and the root signs with rnd = 0.";

#[test]
fn vectors() {
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/nilas-root.txt"), HEAD);
    let (root, leaf) = (Signer::from_seed(Set::MlDsa65, &[1; 32]), Signer::from_seed(Set::MlDsa65, &[2; 32]));
    let anchor = x509::Anchor::new(mldsa::Set::MlDsa65, &root.public_key()).unwrap();
    v.bytes("anchor certificate", &anchor.certificate());
    for (not_before, not_after, note) in
        [(1_800_000_000, 1_800_086_400, ""), (0, 2_524_608_000, "example.org")]
    {
        let terms = Terms { not_before, not_after, note: note.into() };
        v.bytes("terms", &terms.encode());
        let key = Certified { list: [7; 64], signers: vec![], pk: leaf.public_key(), terms };
        let string = plain::string(&key);
        v.bytes("credential", &plain::credential(&string, &root.sign(&plain::CONTEXT, &string)));
        let string = x509::string(&anchor, &key).unwrap();
        v.digest("string for Flurry digest", &x509::flurry_string(&anchor, &key).unwrap());
        v.digest("string for range keys digest", &x509::range_keys_string(&anchor, &key).unwrap());
        v.bytes("certificate", &x509::certificate(&anchor, &string, &root.sign(b"", &string)));
    }
    v.finish();
}
