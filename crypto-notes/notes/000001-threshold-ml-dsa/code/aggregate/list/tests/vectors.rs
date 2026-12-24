//! The cases on ML-DSA-65 in the vectors of mldsa, or in the file that MLDSA_CASES names.
use aggregate_list::{Signed, check, check_from_bytes, expand};
use mldsa::Set;
use std::collections::HashMap;

fn hex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn verdict(key: &[u8], signed: Option<Signed>) -> bool {
    let Some(signed) = signed else { return false };
    let held = expand(&[key]).is_ok_and(|keys| check(&[&keys[0]], &[signed]).is_ok());
    assert_eq!(held, check_from_bytes(&[key], &[signed]).is_ok());
    held
}

#[test]
fn the_vectors_get_their_verdicts() {
    let file = std::env::var("MLDSA_CASES")
        .unwrap_or(concat!(env!("CARGO_MANIFEST_DIR"), "/../../common/mldsa/vectors/cases.txt").into());
    let (mut names, mut counts) = (HashMap::new(), [0; 3]);
    for line in std::fs::read_to_string(file).unwrap().lines() {
        let f: Vec<&str> = line.split(' ').collect();
        let bytes = |field: &str| match field.strip_prefix('@') {
            Some(name) => Vec::clone(&names[name]),
            None if field == "-" => Vec::new(),
            None => hex(field),
        };
        let want = f[f.len() - 1] == "1";
        match f[..2] {
            ["key", name] => drop(names.insert(name.to_string(), hex(f[2]))),
            ["verify", "65"] => {
                let [key, ctx, message, signature] = [3, 4, 5, 6].map(|i| bytes(f[i]));
                assert_eq!(verdict(&key, Signed::new(&ctx, &message, &signature)), want, "{}", f[2]);
                counts[usize::from(want)] += 1;
            }
            ["verifyint", "65"] => {
                let [key, formatted, signature] = [3, 4, 5].map(|i| bytes(f[i]));
                assert_eq!(verdict(&key, Some(Signed::internal(&formatted, &signature))), want, "{}", f[2]);
                counts[usize::from(want)] += 1;
            }
            // A case on signing from a seed gives a key and a signature that must pass.
            ["sign", "65"] if f[3].starts_with("s:") && f[7] != "!" => {
                let set = Set::MlDsa65;
                let (mut key, mut secret) = (vec![0; set.pk_len()], vec![0; set.sk_len()]);
                assert!(mldsa::keygen(set, &bytes(&f[3][2..]).try_into().unwrap(), &mut key, &mut secret));
                let [ctx, message] = [4, 5].map(|i| bytes(f[i]));
                let rnd = if f[6] == "-" { [0; 32] } else { bytes(f[6]).try_into().unwrap() };
                let mut signature = vec![0; set.sig_len()];
                assert!(mldsa::sign(set, &secret, &ctx, &message, &rnd, &mut signature));
                assert!(verdict(&key, Signed::new(&ctx, &message, &signature)), "{}", f[2]);
                counts[2] += 1;
            }
            _ => {}
        }
    }
    println!("refused, passed, signed: {counts:?}");
    assert!(counts.iter().all(|count| *count > 0));
}
