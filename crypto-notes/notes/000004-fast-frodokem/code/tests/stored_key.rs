//! Why a private key in the draft's encoding must be stored with authentication. An attacker who
//! can change the stored bytes, and sees only whether the key then works, learns every entry of
//! the secret matrix.

use fastfrodo::frodo::Algorithm;
use fastfrodo::frodo::DecapsulationKey;
use fastfrodo::frodo::FRODO_640_AES;
use fastfrodo::frodo::FRODO_976_AES;
use fastfrodo::frodo::FRODO_1344_AES;

/// The set, `n`, the bound on the entries of `S^T`, and the most loads that one entry takes.
const SETS: [(&Algorithm, usize, i16, usize); 3] = [
    (&FRODO_640_AES, 640, 12, 9),
    (&FRODO_976_AES, 976, 10, 5),
    (&FRODO_1344_AES, 1344, 6, 6),
];

/// The stored key. The attacker reaches it through `flip`, `write` and `load` only.
struct Stored {
    alg: &'static Algorithm,
    bytes: Vec<u8>,
}

impl Stored {
    fn at(&self, entry: usize) -> usize {
        self.alg.shared_secret_len() + self.alg.encapsulation_key_len() + 2 * entry
    }

    fn entry(&self, entry: usize) -> i16 {
        let at = self.at(entry);
        i16::from_le_bytes([self.bytes[at], self.bytes[at + 1]])
    }

    fn write(&mut self, entry: usize, value: i16) {
        let at = self.at(entry);
        self.bytes[at..at + 2].copy_from_slice(&value.to_le_bytes());
    }

    fn flip(&mut self, entry: usize, mask: i16) {
        self.write(entry, self.entry(entry) ^ mask);
    }

    fn load(&self) -> Option<DecapsulationKey> {
        DecapsulationKey::from_bytes(self.alg, &self.bytes).ok()
    }
}

/// Flipping bits, as an unauthenticated stream cipher allows. The load accepts a mask `m` on an
/// entry `v` if `v ^ m` is in range. The range has an odd number of values, so xor with `v ^ w`
/// does not map it to itself, and some mask separates any two values `v` and `w`.
fn by_flips(key: &mut Stored, entry: usize, bound: i16) -> (i16, usize) {
    let mut left: Vec<i16> = (-bound..=bound).collect();
    let mut loads = 0;
    while left.len() > 1 {
        let passes = |v: i16, mask: i16| (v ^ mask).abs() <= bound;
        let imbalance = |mask: &i16| {
            let n = left.iter().filter(|v| passes(**v, *mask)).count();
            n.abs_diff(left.len() - n)
        };
        let mask = (-16..16).min_by_key(imbalance).unwrap();
        key.flip(entry, mask);
        let loaded = key.load().is_some();
        key.flip(entry, mask);
        loads += 1;
        left.retain(|v| passes(*v, mask) == loaded);
    }
    (left[0], loads)
}

/// Overwriting with a guess. A wrong guess shifts eight entries of `C - B'S` by a multiple of
/// entries of `B'`, which look uniform, so a valid ciphertext decapsulates to another secret
/// except with probability about 2^-16, 2^-24 or 2^-32. Two ciphertexts square that.
fn by_guesses(key: &mut Stored, entry: usize, bound: i16, sent: &[(Vec<u8>, Vec<u8>)]) -> (i16, usize) {
    let guesses = (0..=2 * bound).map(|i| if i % 2 == 0 { i / 2 } else { -(i + 1) / 2 });
    for (tried, guess) in guesses.enumerate() {
        key.write(entry, guess);
        let loaded = key.load().unwrap();
        if sent.iter().all(|(c, ss)| loaded.decapsulate(c).unwrap().expose() == ss) {
            return (guess, tried + 1);
        }
    }
    panic!("no guess accepted");
}

/// Both attacks on every `step`-th entry of a fresh key of each dimension.
fn recover(step: usize) {
    for (alg, n, bound, most) in SETS {
        let key = DecapsulationKey::generate(alg).unwrap();
        let public = key.encapsulation_key();
        let sent: Vec<_> = (0..2)
            .map(|_| public.encapsulate().unwrap())
            .map(|(c, ss)| (c.as_ref().to_vec(), ss.expose().to_vec()))
            .collect();
        let truth = Stored { alg, bytes: key.expose_bytes().to_vec() };
        let mut stored = Stored { alg, bytes: truth.bytes.clone() };
        let (mut entries, mut flips, mut guesses) = (0, 0, 0);
        for entry in (0..8 * n).step_by(step) {
            let (value, loads) = by_flips(&mut stored, entry, bound);
            assert_eq!(value, truth.entry(entry));
            assert!(loads <= most);
            flips += loads;
            let (value, tried) = by_guesses(&mut stored, entry, bound, &sent);
            assert_eq!(value, truth.entry(entry));
            guesses += tried;
            entries += 1;
        }
        assert_eq!(stored.bytes, truth.bytes);
        let mean = |total: usize| total as f64 / entries as f64;
        println!(
            "{}: {entries} of {} entries, {:.1} loads each by flips, {:.1} by guesses",
            alg.name(),
            8 * n,
            mean(flips),
            mean(guesses),
        );
    }
}

#[test]
fn changed_bytes_reveal_entries() {
    recover(199);
}

#[test]
#[ignore = "the whole matrix"]
fn changed_bytes_reveal_the_matrix() {
    recover(1);
}
