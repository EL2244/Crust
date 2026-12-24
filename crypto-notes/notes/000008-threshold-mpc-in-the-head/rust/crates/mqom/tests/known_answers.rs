//! Keys and signatures equal those of the reference code on its known-answer files.

use mqom::{FAST, Params, SHORT, SecretKey};
use tf_core::Gf128;
use tf_core::aes::{RCON, last_round, round};

/// AES-256 of one block.
fn aes256(key: &[u8; 32], block: [u8; 16]) -> [u8; 16] {
    // In a block of four equal columns ShiftRows does nothing, so a last round under key 0 is SubBytes.
    let substitute = |word: [u8; 4]| {
        let block = Gf128::from_bytes([word; 4].as_flattened().try_into().unwrap());
        *last_round(block, Gf128::ZERO).to_bytes().first_chunk::<4>().unwrap()
    };
    let mut words = key.as_chunks::<4>().0.to_vec();
    for i in 8..60 {
        let [a, b, c, d] = words[i - 1];
        let mut word = match i % 8 {
            0 => substitute([b, c, d, a]),
            4 => substitute([a, b, c, d]),
            _ => [a, b, c, d],
        };
        word[0] ^= if i % 8 == 0 { RCON[i / 8 - 1] } else { 0 };
        words.push(std::array::from_fn(|k| word[k] ^ words[i - 8][k]));
    }
    let keys: Vec<_> = words.as_flattened().as_chunks().0.iter().map(|&key| Gf128::from_bytes(key)).collect();
    let state = keys[1..14].iter().fold(Gf128::from_bytes(block) ^ keys[0], |state, &key| round(state, key));
    last_round(state, keys[14]).to_bytes()
}

/// The generator of NIST's known-answer files: CTR_DRBG with AES-256 and no derivation function.
struct Drbg {
    key: [u8; 32],
    counter: u128,
}

impl Drbg {
    fn new(seed: &[u8]) -> Self {
        let mut drbg = Self { key: [0; 32], counter: 0 };
        drbg.update(seed);
        drbg
    }

    fn blocks(&mut self, count: usize) -> Vec<u8> {
        let mut next = |_| {
            self.counter = self.counter.wrapping_add(1);
            aes256(&self.key, self.counter.to_be_bytes())
        };
        (0..count).flat_map(&mut next).collect()
    }

    fn update(&mut self, provided: &[u8]) {
        let state: Vec<_> = self.blocks(3).iter().zip(provided).map(|(a, b)| a ^ b).collect();
        self.key = state[..32].try_into().unwrap();
        self.counter = u128::from_be_bytes(state[32..].try_into().unwrap());
    }

    fn draw<const N: usize>(&mut self) -> [u8; N] {
        let out = self.blocks(N / 16).try_into().unwrap();
        self.update(&[0; 48]);
        out
    }
}

/// Set `MQOM_VECTORS` to a directory to check other files than the stored ones.
fn check(params: &'static Params) {
    let stored = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../vectors");
    let path =
        format!("{}/mqom-{}.rsp", std::env::var("MQOM_VECTORS").as_deref().unwrap_or(stored), params.name());
    let text = std::fs::read_to_string(path).unwrap();
    let unhex = |hex: &str| -> Vec<u8> {
        (0..hex.len() / 2).map(|i| u8::from_str_radix(&hex[2 * i..][..2], 16).unwrap()).collect()
    };
    let field = |name| text.lines().filter_map(move |line| line.strip_prefix(name)).map(unhex);
    let mut count = 0;
    for (((seed, message), secret), signed) in
        field("seed = ").zip(field("msg = ")).zip(field("sk = ")).zip(field("sm = "))
    {
        let mut coins = Drbg::new(&seed);
        let key = SecretKey::new(params, coins.draw(), coins.draw());
        assert_eq!([&key.public_key().to_bytes()[..], key.solution()].concat(), secret);
        let [master, salt] = [coins.draw(), coins.draw()].map(Gf128::from_bytes);
        let mut signature = key.sign_with(master, salt, &message);
        assert_eq!([&message[..], &signature].concat(), signed);
        assert!(key.public_key().verify(&message, &signature));
        assert!(!key.public_key().verify(b"another message", &signature));
        for length in [0, signature.len() - 1, signature.len() + 1, signature.len() + 16] {
            let mut resized = signature.clone();
            resized.resize(length, 0);
            assert!(!key.public_key().verify(&message, &resized));
        }
        for at in (0..signature.len()).step_by(97) {
            signature[at] ^= 1;
            assert!(!key.public_key().verify(&message, &signature), "byte {at} is not checked");
            signature[at] ^= 1;
        }
        count += 1;
    }
    assert!(count > 0);
    println!("{}: {count} known answers", params.name());
}

#[test]
fn fast() {
    check(&FAST);
}

#[test]
fn short() {
    check(&SHORT);
}

#[test]
fn keys_and_signatures_use_new_coins() {
    let [key, other] = [(); 2].map(|()| SecretKey::generate(&FAST));
    assert!(key.solution() != other.solution() && key.public_key().seed != other.public_key().seed);
    let [signature, again] = [(); 2].map(|()| key.sign(b"m"));
    let salt = Gf128::from_bytes(signature[32..48].try_into().unwrap());
    assert!(signature[32..48] != again[32..48] && key.public_key().verify(b"m", &signature));
    assert!([Gf128::ZERO, salt].iter().all(|&master| key.sign_with(master, salt, b"m") != signature));
}
