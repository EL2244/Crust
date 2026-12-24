//! Signatures must equal, byte for byte, those of `tools/faest.py`.

use faest::{Params, Scheme, SecretKey, Variant};
use tf_core::shake::Shake128;

fn unhex(text: &str) -> Vec<u8> {
    let text = text.trim_start_matches('-');
    (0..text.len()).step_by(2).map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap()).collect()
}

/// Set `FAEST_VECTORS` to the path of a file to check other vectors than the stored ones.
#[test]
fn known_answers() {
    let file = std::env::var("FAEST_VECTORS").map(|path| std::fs::read_to_string(path).unwrap());
    let vectors = file.as_deref().unwrap_or(include_str!("vectors.txt"));
    let mut checked = 0;
    for line in vectors.lines().filter(|line| !line.starts_with('#')) {
        let [variant, set, k, x, y, rho, digest, message] = line.split(' ').collect::<Vec<_>>()[..] else {
            panic!("{line}")
        };
        let scheme = Scheme {
            params: *Params::from_name(set).unwrap(),
            variant: Variant::from_name(variant).unwrap(),
        };
        let [k, x, y, rho] = [k, x, y, rho].map(|text| <[u8; 16]>::try_from(unhex(text)).unwrap());
        let key = SecretKey::new(scheme, k, x).unwrap();
        assert_eq!(key.public_key().y, y, "{line}");
        let signature = key.sign_with(&unhex(message), &rho);
        assert_eq!(Shake128::new().absorb(&signature).finish().bytes::<32>()[..], unhex(digest), "{line}");
        assert!(key.public_key().verify(&unhex(message), &signature), "{line}");
        checked += 1;
    }
    assert!(checked > 0);
    println!("{checked} vectors");
}
