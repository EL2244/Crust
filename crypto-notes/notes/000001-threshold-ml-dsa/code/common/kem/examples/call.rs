//! Answers one call into ML-KEM-1024, for runs of translated crates in Lean, where ML-KEM has no translation.
//! The arguments are the name of the call and its inputs in hexadecimal.
use harness::{hex, unhex};
use kem::Set::MlKem1024 as SET;

fn main() {
    let words: Vec<String> = std::env::args().skip(1).collect();
    let input = |i: usize| unhex(&words[i]);
    let answer = match words[0].as_str() {
        "key" => Some(hex(&kem::public_key(SET, &input(1).try_into().unwrap()))),
        "valid" => kem::valid_key(SET, &input(1)).then(|| "01".to_string()),
        "encapsulate" => kem::encapsulate(SET, &input(1), &input(2).try_into().unwrap())
            .map(|(ciphertext, secret)| hex(&ciphertext) + &hex(&*secret)),
        "decapsulate" => {
            kem::decapsulate(SET, &input(1).try_into().unwrap(), &input(2)).map(|secret| hex(&*secret))
        }
        _ => panic!("no such call"),
    };
    println!("{}", answer.unwrap_or_default());
}
