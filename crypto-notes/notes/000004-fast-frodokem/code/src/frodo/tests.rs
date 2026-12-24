use super::buf::Heap;
use super::buf::State;
use super::hash::Engine;
use super::kernel::AesForm;
use super::kernel::Form;
use super::kernel::Layout;
use super::kernel::RowsForm;
use super::kernel::Runs;
use super::kernel::ShakeRows;
use super::kernel::Squeeze;
use super::*;
use crate::testkit::oracle::AesKey;
use crate::testkit::oracle::{Digest, Sha256};
use crate::sha3::keccak_detect;
use crate::sha3::permute;
use crate::testkit::guarded::GuardedRegion;
use crate::testkit::hex;
use crate::testkit::rng::TestRng;
use crate::testkit::stack::PrivateStack;
use core::mem::ManuallyDrop;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::string::String;
use std::vec;

pub(super) const ALGORITHMS: [&Algorithm; 6] = [
    &FRODO_640_AES,
    &FRODO_640_SHAKE,
    &FRODO_976_AES,
    &FRODO_976_SHAKE,
    &FRODO_1344_AES,
    &FRODO_1344_SHAKE,
];
pub(super) const EPHEMERAL: [&ephemeral::Algorithm; 6] = [
    &ephemeral::EFRODO_640_AES,
    &ephemeral::EFRODO_640_SHAKE,
    &ephemeral::EFRODO_976_AES,
    &ephemeral::EFRODO_976_SHAKE,
    &ephemeral::EFRODO_1344_AES,
    &ephemeral::EFRODO_1344_SHAKE,
];
const VECTORS: &str = include_str!("../../tests/vectors/frodo.txt");

/// The twelve sets with their names.
fn sets() -> Vec<(&'static str, ParamSet)> {
    let salted = ALGORITHMS.iter().map(|a| (a.name(), a.param_set()));
    let unsalted = EPHEMERAL.iter().map(|a| (a.name(), a.param_set()));
    salted.chain(unsalted).collect()
}

fn set_of(name: &str) -> ParamSet {
    sets().into_iter().find(|s| s.0 == name).unwrap().1
}

/// One set of each level.
fn levels() -> [ParamSet; 3] {
    [
        FRODO_640_AES.param_set(),
        FRODO_976_AES.param_set(),
        FRODO_1344_AES.param_set(),
    ]
}

/// The key whose seed is `fill` repeated.
pub(super) fn key_of(alg: &'static Algorithm, fill: u8) -> DecapsulationKey {
    let seed = vec![fill; alg.param_set().seed_len()];
    let key = kem::expand(Form::detect(), alg.param_set(), &seed);
    DecapsulationKey { alg, key }
}

/// The bytes of `key` with the last entry of `S^T` out of range.
pub(super) fn out_of_range(key: &DecapsulationKey) -> Vec<u8> {
    let mut bytes = key.expose_bytes().to_vec();
    let last = bytes.len() - key.algorithm().shared_secret_len() - 1;
    bytes[last] ^= 0x10;
    bytes
}

/// The bytes of `key` with the last byte of `pkh` changed.
pub(super) fn wrong_hash(key: &DecapsulationKey) -> Vec<u8> {
    let mut bytes = key.expose_bytes().to_vec();
    *bytes.last_mut().unwrap() ^= 1;
    bytes
}

/// `SHAKE` of the set, from RustCrypto, as an independent reference.
fn shake(set: ParamSet, parts: &[&[u8]], len: usize) -> Vec<u8> {
    let mut out = vec![0; len];
    match set.level {
        Level::N640 => crate::testkit::oracle::shake128(&parts.concat(), &mut out),
        Level::N976 | Level::N1344 => crate::testkit::oracle::shake256(&parts.concat(), &mut out),
    }
    out
}

fn to_words(bytes: &[u8]) -> Vec<u16> {
    let (pairs, _) = bytes.as_chunks::<2>();
    pairs.iter().map(|p| u16::from_le_bytes(*p)).collect()
}

fn to_bytes(words: &[u16]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// NIST's AES-256 CTR_DRBG with no derivation function, as the KAT generators use it.
struct Drbg {
    key: [u8; 32],
    v: [u8; 16],
}

impl Drbg {
    fn new(seed: &[u8]) -> Self {
        let mut drbg = Self {
            key: [0; 32],
            v: [0; 16],
        };
        drbg.update(seed);
        drbg
    }

    fn stream(&mut self, out: &mut [u8]) {
        let key = AesKey::new(&self.key).unwrap();
        for chunk in out.chunks_mut(16) {
            self.v = u128::from_be_bytes(self.v).wrapping_add(1).to_be_bytes();
            let mut block = [0; 16];
            key.encrypt_block(&self.v, &mut block);
            chunk.copy_from_slice(&block[..chunk.len()]);
        }
    }

    fn update(&mut self, data: &[u8]) {
        let mut t = [0; 48];
        self.stream(&mut t);
        t.iter_mut().zip(data).for_each(|(a, b)| *a ^= b);
        self.key.copy_from_slice(&t[..32]);
        self.v.copy_from_slice(&t[32..]);
    }

    fn bytes(&mut self, len: usize) -> Vec<u8> {
        let mut out = vec![0; len];
        self.stream(&mut out);
        self.update(&[]);
        out
    }
}

/// `(pk, sk, ct, ss)` of the KAT generator for one seed of the DRBG.
fn kat(form: Form, set: ParamSet, seed: &[u8]) -> [Vec<u8>; 4] {
    let mut drbg = Drbg::new(seed);
    let sk = kem::expand(form, set, &drbg.bytes(set.seed_len()));
    let pk = kem::import(form, set, sk.public().bytes()).unwrap();
    let coins = drbg.bytes(set.sec_len() + set.salt_len());
    let (u, salt) = coins.split_at(set.sec_len());
    let (mut ct, mut ss) = (vec![0xa5; set.ct_len()], vec![0xa5; set.sec_len()]);
    kem::encaps(form, &pk, u, salt, &mut ct, &mut ss);
    let mut again = vec![0xa5; set.sec_len()];
    kem::decaps(form, &sk, &ct, &mut again);
    assert_eq!(ss, again);
    // The callers compare these bytes with the reference's private key.
    let read = kem::load(form, set, sk.bytes()).unwrap();
    again.fill(0xa5);
    kem::decaps(form, &read, &ct, &mut again);
    assert!(ss == again && read.bytes() == sk.bytes() && read.public().bytes() == pk.bytes());
    [pk.bytes().to_vec(), sk.bytes().to_vec(), ct, ss]
}

/// Checks one case, whose keys and ciphertext are given as 16 bytes of SHAKE256.
fn check_kat(forms: &[Form], name: &str, seed: &[u8], expected: [&[u8]; 4]) {
    for &form in forms {
        let [pk, sk, ct, ss] = kat(form, set_of(name), seed);
        let hash = |x: &[u8]| shake(FRODO_976_AES.param_set(), &[x], 16);
        assert_eq!(hash(&pk), expected[0], "{name} pk");
        assert_eq!(hash(&sk), expected[1], "{name} sk");
        assert_eq!(hash(&ct), expected[2], "{name} ct");
        assert_eq!(ss, expected[3], "{name} ss");
    }
}

/// The blocks of one kind, of which there must be `count`.
fn cases(kind: &str, count: usize) -> Vec<BTreeMap<&'static str, &'static str>> {
    let found: Vec<BTreeMap<_, _>> = VECTORS
        .split("\n\n")
        .skip(1)
        .map(|block| {
            block
                .lines()
                .map(|l| l.split_once(" = ").unwrap())
                .collect()
        })
        .filter(|case: &BTreeMap<_, _>| case["kind"] == kind)
        .collect();
    assert_eq!(found.len(), count, "blocks of kind {kind}");
    found
}

#[test]
fn known_answers() {
    for (i, case) in cases("kat", 36).into_iter().enumerate() {
        // The first case of each set runs on every configuration.
        let forms = if i % 3 == 0 {
            Form::all()
        } else {
            vec![Form::detect()]
        };
        let bytes = |name: &str| hex::decode(case[name]).unwrap();
        let expected = ["pk_shake", "sk_shake", "ct_shake", "ss"].map(bytes);
        check_kat(
            &forms,
            case["alg"],
            &bytes("seed"),
            expected.each_ref().map(Vec::as_slice),
        );
    }
}

#[test]
#[ignore = "reads Botan's frodokem_kat.vec, which FRODO_BOTAN_KAT names"]
fn botan_in_full() {
    let text = std::fs::read_to_string(std::env::var("FRODO_BOTAN_KAT").unwrap()).unwrap();
    let (mut count, mut name) = (0, "");
    for block in text.split("\n\n") {
        let mut case = BTreeMap::new();
        for line in block.lines().filter(|l| !l.starts_with('#')) {
            if let Some(rest) = line.strip_prefix('[') {
                name = rest.trim_end_matches(']');
            } else if let Some((field, value)) = line.split_once(" = ") {
                case.insert(field, hex::decode(value).unwrap());
            }
        }
        if !case.is_empty() {
            let expected = ["PK", "SK", "CT", "SS"].map(|f| case[f].as_slice());
            check_kat(&Form::all(), name, &case["Seed"], expected);
            count += 1;
        }
    }
    assert_eq!(count, 300);
}

/// The SHA-256 of the response file of `count` cases that liboqs's `kat_kem` prints.
fn response_file_hash(form: Form, set: ParamSet, count: usize) -> String {
    let mut seeds = Drbg::new(&(0..48).collect::<Vec<u8>>());
    let mut blocks = Vec::new();
    for i in 0..count {
        let seed = seeds.bytes(48);
        let [pk, sk, ct, ss] = kat(form, set, &seed);
        let [seed, pk, sk, ct, ss] = [seed, pk, sk, ct, ss].map(|x| hex::encode(x).to_uppercase());
        blocks.push(std::format!(
            "count = {i}\nseed = {seed}\npk = {pk}\nsk = {sk}\nct = {ct}\nss = {ss}\n"
        ));
    }
    hex::encode(Sha256::digest(blocks.join("\n").as_bytes()))
}

fn check_response_files(field: &str, count: usize) {
    for case in cases("rsp", 6) {
        let hash = response_file_hash(Form::detect(), set_of(case["alg"]), count);
        assert_eq!(hash, case[field], "{}", case["alg"]);
    }
}

#[test]
fn liboqs_first_case() {
    check_response_files("single", 1);
}

#[test]
#[ignore = "600 cases"]
fn liboqs_in_full() {
    check_response_files("all", 100);
}

#[test]
fn sizes_are_those_of_table_6() {
    let table = [
        (19888, 9616, 9752, 9720, 16),
        (31296, 15632, 15792, 15744, 24),
        (43088, 21520, 21696, 21632, 32),
    ];
    for (i, (alg, eph)) in ALGORITHMS.into_iter().zip(EPHEMERAL).enumerate() {
        let (sk, pk, ct, e_ct, ss) = table[i / 2];
        assert_eq!(alg.decapsulation_key_len(), sk);
        assert_eq!(eph.decapsulation_key_len(), sk);
        assert_eq!(alg.encapsulation_key_len(), pk);
        assert_eq!(eph.encapsulation_key_len(), pk);
        assert_eq!((alg.ciphertext_len(), eph.ciphertext_len()), (ct, e_ct));
        assert_eq!((alg.shared_secret_len(), eph.shared_secret_len()), (ss, ss));
        assert_eq!(alg.seed_form_len(), [80, 112, 144][i / 2]);
        let (n, prg) = ([640, 976, 1344][i / 2], ["AES", "SHAKE"][i % 2]);
        assert_eq!(alg.name(), std::format!("FrodoKEM-{n}-{prg}"));
        assert_eq!(eph.name(), std::format!("eFrodoKEM-{n}-{prg}"));
    }
}

#[test]
fn round_trip() {
    for alg in ALGORITHMS {
        let dk = DecapsulationKey::generate(alg).unwrap();
        assert_eq!(dk.algorithm(), alg);
        let ek = EncapsulationKey::from_bytes(alg, dk.encapsulation_key().bytes()).unwrap();
        assert_eq!(ek.algorithm(), alg);
        let (ct, a) = ek.encapsulate().unwrap();
        assert_eq!(ct.as_ref().len(), alg.ciphertext_len());
        assert_eq!(a.expose().len(), alg.shared_secret_len());
        assert_eq!(a.expose(), dk.decapsulate(ct.as_ref()).unwrap().expose());

        let seed = dk.expose_seed().unwrap();
        assert_eq!(dk.expose_bytes().len(), alg.decapsulation_key_len());
        assert_eq!(seed.len(), alg.seed_form_len());
        let read = DecapsulationKey::from_bytes(alg, dk.expose_bytes()).unwrap();
        let computed = DecapsulationKey::from_seed(alg, seed).unwrap();
        assert_eq!((read.expose_seed(), computed.expose_seed()), (None, Some(seed)));
        for again in [read, computed] {
            assert_eq!(again.algorithm(), alg);
            assert_eq!(again.expose_bytes(), dk.expose_bytes());
            assert_eq!(again.encapsulation_key().bytes(), ek.bytes());
            for ek in [ek.clone(), dk.encapsulation_key(), again.encapsulation_key()] {
                let (ct2, b) = ek.encapsulate_with(<[u8]>::to_vec).unwrap();
                assert_eq!(b.len(), alg.shared_secret_len());
                assert!(ct2.as_ref() != ct.as_ref() && b != a.expose());
                let received = again.decapsulate_with(ct2.clone().as_ref(), <[u8]>::to_vec);
                assert_eq!(b, received.unwrap());
            }
        }
    }
}

#[test]
fn ephemeral_round_trip() {
    for alg in EPHEMERAL {
        let pair = || {
            let dk = ephemeral::DecapsulationKey::generate(alg).unwrap();
            let bytes = dk.encapsulation_key_bytes();
            let ek = ephemeral::EncapsulationKey::from_bytes(alg, bytes).unwrap();
            assert_eq!(bytes.len(), alg.encapsulation_key_len());
            assert!(dk.algorithm() == alg && ek.algorithm() == alg);
            (dk, ek)
        };
        let (dk, ek) = pair();
        let (ct, a) = ek.encapsulate().unwrap();
        assert_eq!(ct.as_ref().len(), alg.ciphertext_len());
        assert_eq!(a.expose().len(), alg.shared_secret_len());
        let b = dk.decapsulate_with(ct.as_ref(), <[u8]>::to_vec).unwrap();
        assert_eq!(a.expose(), b);
        let (dk, ek) = pair();
        let (ct, a) = ek.encapsulate_with(<[u8]>::to_vec).unwrap();
        let read = ephemeral::DecapsulationKey::from_bytes(alg, dk.expose_bytes()).unwrap();
        assert_eq!(dk.expose_bytes().len(), alg.decapsulation_key_len());
        assert!(read.algorithm() == alg && read.expose_bytes() == dk.expose_bytes());
        assert_eq!(read.encapsulation_key_bytes(), dk.encapsulation_key_bytes());
        assert_eq!(a, dk.decapsulate(ct.as_ref()).unwrap().expose());
        assert_eq!(a, read.decapsulate(ct.as_ref()).unwrap().expose());
    }
}

#[test]
fn wrong_lengths_are_refused() {
    let near = |len: usize| [0, 1, len - 1, len + 1, 2 * len];
    for alg in ALGORITHMS {
        for len in near(alg.encapsulation_key_len()) {
            assert!(EncapsulationKey::from_bytes(alg, &vec![0; len]).is_err());
        }
        let dk = key_of(alg, 7);
        let seed = dk.expose_seed().unwrap().repeat(2);
        let seed_alone = alg.param_set().seed_len();
        for len in near(alg.seed_form_len()).into_iter().chain([seed_alone]) {
            assert!(DecapsulationKey::from_seed(alg, &seed[..len]).is_err());
        }
        let bytes = dk.expose_bytes().repeat(2);
        for len in near(alg.decapsulation_key_len()) {
            assert!(DecapsulationKey::from_bytes(alg, &bytes[..len]).is_err());
        }
        assert!(DecapsulationKey::from_bytes(alg, dk.expose_seed().unwrap()).is_err());
        assert!(DecapsulationKey::from_seed(alg, dk.expose_bytes()).is_err());
        let unsalted = alg.ciphertext_len() - alg.param_set().salt_len();
        for len in near(alg.ciphertext_len()).into_iter().chain([unsalted]) {
            assert!(dk.decapsulate(&vec![0; len]).is_err());
            assert!(
                dk.decapsulate_with(&vec![0; len], |_| unreachable!())
                    .is_err()
            );
        }
    }
    for alg in EPHEMERAL {
        for len in near(alg.encapsulation_key_len()) {
            assert!(ephemeral::EncapsulationKey::from_bytes(alg, &vec![0; len]).is_err());
        }
        let dk = || ephemeral::DecapsulationKey::generate(alg).unwrap();
        let bytes = dk().expose_bytes().repeat(2);
        for len in near(alg.decapsulation_key_len()) {
            assert!(ephemeral::DecapsulationKey::from_bytes(alg, &bytes[..len]).is_err());
        }
        assert!(
            dk().decapsulate(&vec![0; alg.ciphertext_len() - 1])
                .is_err()
        );
        let long = vec![0; alg.ciphertext_len() + 1];
        assert!(dk().decapsulate_with(&long, |_| unreachable!()).is_err());
    }
}

/// The seed form is `s || seedSE || z || pkh`, and the hash ties it to its public key.
#[test]
fn damaged_seeds_are_refused() {
    for alg in ALGORITHMS {
        let (sec, seed_len) = (alg.shared_secret_len(), alg.param_set().seed_len());
        let dk = key_of(alg, 9);
        let (stored, ek) = (dk.expose_seed().unwrap(), dk.encapsulation_key());
        let pkh = shake(alg.param_set(), &[ek.bytes()], sec);
        assert_eq!(stored, [vec![9; seed_len], pkh].concat());
        // The seeds of 1344 are as long as the seed form of 976, so only the hash refuses them.
        for other in ALGORITHMS.into_iter().filter(|other| *other != alg) {
            assert!(DecapsulationKey::from_seed(other, stored).is_err());
            assert!(DecapsulationKey::from_seed(other, &stored[..seed_len]).is_err());
        }
        let edges = [
            sec - 1,
            sec,
            3 * sec - 1,
            3 * sec,
            seed_len - 1,
            seed_len,
            stored.len() - 1,
        ];
        for (bit, at) in edges.into_iter().enumerate() {
            let mut changed = stored.to_vec();
            changed[at] ^= 1 << bit;
            match DecapsulationKey::from_seed(alg, &changed) {
                // The public key does not depend on `s`.
                Ok(key) => assert!(at < sec && key.expose_seed() == Some(&changed)),
                Err(_) => assert!(at >= sec),
            }
        }
    }
}

/// `d`, and where `S^T` begins in `sk`.
fn support(set: ParamSet) -> (i16, usize) {
    let d = match set.level {
        Level::N640 => 12,
        Level::N976 => 10,
        Level::N1344 => 6,
    };
    (d, set.sec_len() + set.pk_len())
}

/// Sets the `pkh` of `sk` to the hash of its `pk`.
fn rehash(set: ParamSet, sk: &mut [u8]) {
    let sec = set.sec_len();
    let pkh = shake(set, &[&sk[sec..][..set.pk_len()]], sec);
    sk[set.sk_len() - sec..].copy_from_slice(&pkh);
}

#[test]
fn every_word_out_of_range_is_found() {
    for set in levels() {
        let (d, _) = support(set);
        let mut st = to_bytes(&vec![d as u16; 8 * set.n()]);
        // Every value in each place of a group of four words, between words at either bound.
        for w in 0..=u16::MAX {
            let inside = (w as i16).unsigned_abs() <= d as u16;
            for place in 0..4 {
                let mut group = [[d, -d][usize::from(w % 2)] as u16; 4];
                group[place] = w;
                st[..8].copy_from_slice(&to_bytes(&group));
                assert_eq!(codec::excess(set, &st) == 0, inside, "{w:#x} at {place}");
            }
        }
        // The nearest values outside, in every place.
        st.fill(0);
        for at in 0..8 * set.n() {
            let outside = [d + 1, -d - 1][at / 4 % 2];
            st[2 * at..][..2].copy_from_slice(&outside.to_le_bytes());
            assert_ne!(codec::excess(set, &st), 0, "word {at}");
            st[2 * at..][..2].fill(0);
        }
        // Two of them in the same place of a group do not cancel, and neither do all.
        st[0] = d as u8 + 1;
        st[8] = d as u8 + 1;
        assert_ne!(codec::excess(set, &st), 0);
        st.fill(0x40);
        assert_ne!(codec::excess(set, &st), 0);
    }
}

#[test]
fn keys_out_of_range_are_refused() {
    for (alg, eph) in ALGORITHMS.into_iter().zip(EPHEMERAL) {
        let set = alg.param_set();
        let ((d, from), key) = (support(set), key_of(alg, 3));
        for at in [0, 1, 4 * set.n() + 3, 8 * set.n() - 1] {
            for w in [0, d, -d, d + 1, -d - 1, 13, -13, 127, 256, i16::MAX, i16::MIN, 0x7fff - d] {
                let mut changed = key.expose_bytes().to_vec();
                changed[from + 2 * at..][..2].copy_from_slice(&w.to_le_bytes());
                let inside = -d <= w && w <= d;
                assert_eq!(DecapsulationKey::from_bytes(alg, &changed).is_ok(), inside);
                let once = ephemeral::DecapsulationKey::from_bytes(eph, &changed);
                assert_eq!(once.is_ok(), inside);
            }
        }
        // The check reads `S^T` and nothing beside it.
        let mut others = vec![0x55; set.sk_len()];
        others[from..][..set.wide_len()].fill(0);
        rehash(set, &mut others);
        assert!(DecapsulationKey::from_bytes(alg, &others).is_ok());
    }
}

/// The hash refuses a changed `seedA`, `b` or `pkh`. What it does not cover loads.
#[test]
fn changed_keys_are_refused_or_load() {
    for (alg, eph) in ALGORITHMS.into_iter().zip(EPHEMERAL) {
        let set = alg.param_set();
        let (sec, (_, from), key) = (set.sec_len(), support(set), key_of(alg, 4));
        let sk = key.expose_bytes();
        let flipped = |at: usize| {
            let mut bytes = sk.to_vec();
            bytes[at] ^= 1;
            bytes
        };
        for at in [sec, sec + 15, sec + 16, from - 1, sk.len() - sec, sk.len() - 1] {
            assert!(DecapsulationKey::from_bytes(alg, &flipped(at)).is_err());
            assert!(ephemeral::DecapsulationKey::from_bytes(eph, &flipped(at)).is_err());
        }
        assert!(DecapsulationKey::from_bytes(alg, &vec![0; sk.len()]).is_err());

        let encapsulate = |key: &DecapsulationKey| {
            let fill = |out: &mut [u8; DRAW_LEN]| {
                out.fill(6);
                Ok(())
            };
            let (ct, ss) = encapsulate_from(set, key.key.public(), fill).unwrap();
            (ct.as_ref().to_vec(), ss.expose().to_vec())
        };
        let secret = |key: &DecapsulationKey, c: &[u8]| key.decapsulate_with(c, <[u8]>::to_vec);
        let ((ct, ss), invalid) = (encapsulate(&key), vec![0; set.ct_len()]);
        // A changed `s` shows in rejections alone, and under a changed entry of `S^T` this
        // ciphertext is rejected.
        let zero = (0..).find(|i| sk[from + 2 * i..][..2] == [0, 0]).unwrap();
        for at in [0, sec - 1, from + 2 * zero] {
            let changed = flipped(at);
            let read = DecapsulationKey::from_bytes(alg, &changed).unwrap();
            assert_eq!(read.expose_bytes(), changed);
            let rejection = |c: &[u8]| shake(set, &[c, &changed[..sec]], sec);
            let expected = if at < sec { ss.clone() } else { rejection(&ct) };
            assert_eq!(secret(&read, &ct), Ok(expected), "byte {at}");
            assert_eq!(secret(&read, &invalid), Ok(rejection(&invalid)));
        }
        // The lowest bit of an entry of `B`, with the hash to match, adds to the noise alone.
        let mut changed = flipped(from - 1);
        rehash(set, &mut changed);
        let read = DecapsulationKey::from_bytes(alg, &changed).unwrap();
        assert_eq!(read.encapsulation_key().bytes(), &changed[sec..from]);
        let (ct, ss) = encapsulate(&read);
        assert_eq!(secret(&read, &ct), Ok(ss));
        // The length tells the levels apart, and nothing tells the sets of one level apart.
        for (other, once) in ALGORITHMS.into_iter().zip(EPHEMERAL) {
            let same = other.level == alg.level;
            assert_eq!(DecapsulationKey::from_bytes(other, sk).is_ok(), same);
            assert_eq!(ephemeral::DecapsulationKey::from_bytes(once, sk).is_ok(), same);
        }
    }
}

#[test]
fn the_start_of_a_draw_is_used_and_a_failure_is_passed_on() {
    let bytes: [u8; DRAW_LEN] = core::array::from_fn(|i| i as u8);
    let fill = |out: &mut [u8; DRAW_LEN]| {
        *out = bytes;
        Ok(())
    };
    for (_, set) in sets().into_iter().step_by(5) {
        let (form, sec) = (Form::detect(), set.sec_len());
        let sk = generate_from(set, fill).unwrap();
        let expected = kem::expand(form, set, &bytes[..set.seed_len()]);
        assert_eq!(sk.bytes(), expected.bytes());
        let (ct, ss) = encapsulate_from(set, sk.public(), fill).unwrap();
        let (mut ct2, mut ss2) = (vec![0; set.ct_len()], vec![0; sec]);
        let (u, salt) = (&bytes[..sec], &bytes[sec..sec + set.salt_len()]);
        kem::encaps(form, sk.public(), u, salt, &mut ct2, &mut ss2);
        assert!(ct.as_ref() == ct2 && ss.expose() == ss2);
        assert!(generate_from(set, |_| Err(OpaqueError)).is_err());
        assert!(encapsulate_from(set, sk.public(), |_| Err(OpaqueError)).is_err());
    }
}

/// Every string of the right length is a key. Under a key whose `B` is zero, `C` is `E"` plus the
/// encoded message, so the ciphertext alone gives the message back.
#[test]
fn degenerate_keys_are_keys() {
    for alg in ALGORITHMS {
        let set = alg.param_set();
        let ones = vec![0xff; set.pk_len()];
        let ek = EncapsulationKey::from_bytes(alg, &ones).unwrap();
        assert!(ek.encapsulate().is_ok());
        let pk = kem::import(Form::detect(), set, &vec![0; set.pk_len()]).unwrap();
        let u = shake(set, &[b"u"], set.sec_len());
        let (mut ct, mut ss) = (vec![0; set.ct_len()], vec![0; set.sec_len()]);
        kem::encaps(
            Form::detect(),
            &pk,
            &u,
            &vec![0; set.salt_len()],
            &mut ct,
            &mut ss,
        );
        let c = naive_unpack(set, &ct[set.packed_len()..][..set.c2_len()]);
        assert_eq!(naive_decode(set, &c), u);
    }
}

#[test]
fn changed_ciphertexts_give_the_rejection_secret() {
    for (name, set) in sets() {
        let (form, sec) = (Form::detect(), set.sec_len());
        let seed = shake(set, &[b"seed"], set.seed_len());
        let sk = kem::expand(form, set, &seed);
        let (u, salt) = (
            shake(set, &[b"u"], sec),
            shake(set, &[b"salt"], set.salt_len()),
        );
        let (mut ct, mut ss) = (vec![0; set.ct_len()], vec![0; sec]);
        kem::encaps(form, sk.public(), &u, &salt, &mut ct, &mut ss);
        let mut forms = Form::all().into_iter().cycle();
        let mut rejected = |c: &[u8]| {
            let mut got = vec![0; sec];
            kem::decaps(forms.next().unwrap(), &sk, c, &mut got);
            assert_eq!(got, shake(set, &[c, &seed[..sec]], sec), "{name}");
        };
        // The lowest bit of an entry changes no bit of the message, so only the comparison of
        // that matrix sees it. The highest bit of an entry changes the message.
        let d = set.log_q() as usize;
        let (wide, all) = (8 * set.n(), 8 * set.n() + 64);
        let lowest = [0, wide / 2 + 3, wide - 1, wide, all - 1].map(|entry| entry * d + d - 1);
        let highest = [1, wide - 1, wide, all - 1].map(|entry| entry * d);
        let in_salt = [all * d, 8 * set.ct_len() - 1];
        let in_salt = in_salt.into_iter().filter(|_| !set.ephemeral);
        for bit in lowest.into_iter().chain(highest).chain(in_salt) {
            let mut c = ct.clone();
            c[bit / 8] ^= 0x80 >> (bit % 8);
            rejected(&c);
        }
        rejected(&vec![0; set.ct_len()]);
        rejected(&vec![0xff; set.ct_len()]);
    }
}

/// Bits 0 and 7 of the bytes at the ends of each part of the first known ciphertext of each set.
#[test]
fn changed_ciphertexts_are_rejected_as_botan_does() {
    // The first case of every set has this seed.
    let seed = hex::decode(cases("kat", 36)[0]["seed"]).unwrap();
    let mut forms = Form::all().into_iter().cycle();
    for case in cases("rejected", 12) {
        let (set, form) = (set_of(case["alg"]), Form::detect());
        let (c1, c2) = (set.packed_len(), set.packed_len() + set.c2_len());
        let mut at = vec![0, 1, c1 - 2, c1 - 1, c1, c1 + 1, c2 - 2, c2 - 1];
        if !set.ephemeral {
            at.extend([c2, set.ct_len() - 1]);
        }
        let [_, _, ct, _] = kat(form, set, &seed);
        let sk = kem::expand(form, set, &Drbg::new(&seed).bytes(set.seed_len()));
        let read = kem::load(form, set, sk.bytes()).unwrap();
        let mut all = Vec::new();
        for (i, bit) in at.into_iter().flat_map(|i| [(i, 1), (i, 0x80)]) {
            let (mut changed, mut ss) = (ct.clone(), vec![0; set.sec_len()]);
            changed[i] ^= bit;
            kem::decaps(forms.next().unwrap(), &sk, &changed, &mut ss);
            all.extend(ss);
        }
        let hash = hex::encode(shake(FRODO_976_AES.param_set(), &[&all], 16));
        assert_eq!(hash, case["ss_shake"], "{}", case["alg"]);
        for whole in cases("changed", 36)
            .iter()
            .filter(|c| c["alg"] == case["alg"])
        {
            let (mut changed, mut ss) = (ct.clone(), vec![0; set.sec_len()]);
            changed[whole["at"].parse::<usize>().unwrap()] ^= hex::decode(whole["xor"]).unwrap()[0];
            for key in [&sk, &read] {
                kem::decaps(form, key, &changed, &mut ss);
                assert_eq!(hex::encode(&ss), whole["ss"], "{}", case["alg"]);
            }
        }
    }
}

#[test]
fn debug_shows_no_secret() {
    let dk = key_of(&FRODO_640_AES, 1);
    let ek = dk.encapsulation_key();
    let (ct, ss) = ek.encapsulate().unwrap();
    assert_eq!(
        std::format!("{dk:?} {ek:?} {ct:?} {ss:?}"),
        "DecapsulationKey(FrodoKEM-640-AES, <secret>) EncapsulationKey(FrodoKEM-640-AES) \
         Ciphertext(9752 bytes) SharedSecret(<secret>)"
    );
    let alg = &ephemeral::EFRODO_640_AES;
    let dk = ephemeral::DecapsulationKey::generate(alg).unwrap();
    let ek = ephemeral::EncapsulationKey::from_bytes(alg, dk.encapsulation_key_bytes()).unwrap();
    assert_eq!(
        std::format!("{dk:?} {ek:?}"),
        "DecapsulationKey(eFrodoKEM-640-AES, <secret>) EncapsulationKey(eFrodoKEM-640-AES)"
    );
}

fn naive_pack(set: ParamSet, words: &[u16]) -> Vec<u8> {
    let d = set.log_q() as usize;
    let mut out = vec![0; words.len() * d / 8];
    for t in 0..words.len() * d {
        let bit = (words[t / d] >> (d - 1 - t % d)) & 1;
        out[t / 8] |= (bit as u8) << (7 - t % 8);
    }
    out
}

fn naive_unpack(set: ParamSet, o: &[u8]) -> Vec<u16> {
    let d = set.log_q() as usize;
    let mut out = vec![0; o.len() * 8 / d];
    for t in 0..o.len() * 8 {
        let bit = (o[t / 8] >> (7 - t % 8)) & 1;
        out[t / d] |= u16::from(bit) << (d - 1 - t % d);
    }
    out
}

fn q_of(set: ParamSet) -> u64 {
    1 << set.log_q()
}

fn naive_encode(set: ParamSet, u: &[u8]) -> Vec<u64> {
    let b = set.b();
    let bit = |t: usize| u64::from(u[t / 8] >> (t % 8)) & 1;
    let val = |e: usize| (0..b).map(|k| bit(e * b + k) << k).sum::<u64>();
    (0..64).map(|e| (val(e) * q_of(set)) >> b).collect()
}

fn naive_decode(set: ParamSet, c: &[u16]) -> Vec<u8> {
    let (b, q) = (set.b(), q_of(set));
    let mut out = vec![0; 8 * b];
    for (e, &entry) in c.iter().enumerate() {
        let rounded = (2 * ((u64::from(entry) % q) << b) + q) / (2 * q) % (1 << b);
        for k in 0..b {
            let t = e * b + k;
            out[t / 8] |= (((rounded >> k) & 1) as u8) << (t % 8);
        }
    }
    out
}

/// Arrays of `len` words: constant at the edges of the ranges, counting, and random.
fn word_patterns(rng: &mut TestRng, len: usize) -> Vec<Vec<u16>> {
    let mut all: Vec<Vec<u16>> = [0, 1, 0x7fff, 0x8000, 0x8001, 0xffff, 0x00ff, 0xff00]
        .map(|w| vec![w; len])
        .into();
    all.push((0..len).map(|i| (i as u16).wrapping_mul(0x0101)).collect());
    all.push((0..len).map(|i| 1 << (i % 16)).collect());
    all.push(to_words(&rng.bytes(2 * len)));
    all
}

#[test]
fn packing_agrees_with_the_draft() {
    let mut rng = TestRng::new(1);
    for set in levels() {
        let q = q_of(set);
        for (len, packed) in [(64, set.c2_len()), (8 * set.n(), set.packed_len())] {
            for words in word_patterns(&mut rng, len) {
                let mut out = vec![0xa5; packed];
                codec::pack(set, &mut out, &to_bytes(&words));
                assert_eq!(out, naive_pack(set, &words));
                // The same bytes read as a packed array.
                let o = &to_bytes(&words)[..packed];
                let expected = naive_unpack(set, o);
                let mut back = vec![0xa5; 2 * len];
                codec::unpack(set, &mut back, o);
                let same = |x: u16, y: u16| u64::from(x) % q == u64::from(y);
                assert!(
                    to_words(&back)
                        .iter()
                        .zip(&expected)
                        .all(|(&x, &y)| same(x, y))
                );
                if len > 64 {
                    back.fill(0xa5);
                    codec::unpack_transposed(set, &mut back, o);
                    let (bt, n) = (to_words(&back), set.n());
                    assert!((0..len).all(|e| same(bt[e % 8 * n + e / 8], expected[e])));
                }
            }
        }
    }
}

#[test]
fn each_bit_is_packed_in_its_place() {
    for set in levels() {
        for bit in 0..16 * 64 {
            let mut words = vec![0u16; 64];
            words[bit / 16] = 1 << (bit % 16);
            let mut out = vec![0xa5; set.c2_len()];
            codec::pack(set, &mut out, &to_bytes(&words));
            assert_eq!(out, naive_pack(set, &words));
            let mut back = vec![0xa5; 128];
            codec::unpack(set, &mut back, &out);
            assert_eq!(to_words(&back), naive_unpack(set, &out));
        }
    }
}

#[test]
fn encoding_agrees_with_the_draft() {
    let mut rng = TestRng::new(2);
    for set in levels() {
        let (q, sec) = (q_of(set), set.sec_len());
        let mut messages = vec![vec![0; sec], vec![0xff; sec], rng.bytes(sec)];
        for bit in 0..8 * sec {
            messages.push(vec![0; sec]);
            messages.last_mut().unwrap()[bit / 8] = 1 << (bit % 8);
        }
        let patterns = word_patterns(&mut rng, 64);
        for (round, u) in messages.iter().enumerate() {
            let vt = &patterns[round % patterns.len()];
            let e2 = &patterns[round / patterns.len() % patterns.len()];
            let mut c = vec![0xa5; 128];
            codec::add_message(set, &mut c, &to_bytes(vt), &to_bytes(e2), u);
            let (c, encoded) = (to_words(&c), naive_encode(set, u));
            for e in 0..64 {
                let sum = u64::from(vt[e % 8 * 8 + e / 8]) + u64::from(e2[e]) + encoded[e];
                assert_eq!(u64::from(c[e]) % q, sum % q);
            }
        }
    }
}

#[test]
fn decoding_agrees_with_the_draft_on_every_value() {
    let mut rng = TestRng::new(3);
    for set in levels() {
        let patterns = word_patterns(&mut rng, 64);
        for round in 0..1024 {
            // Over the rounds, the differences take every value of a word once.
            let difference: Vec<u16> = (0..64).map(|e| (e * 1024 + round) as u16).collect();
            let mut difference = difference;
            difference.rotate_left(round % 64);
            let m = &patterns[round % patterns.len()];
            let c: Vec<u16> = (0..64).map(|e| difference[e].wrapping_add(m[e])).collect();
            let mut u = vec![0xa5; set.sec_len()];
            codec::decode_difference(set, &mut u, &to_bytes(&c), &to_bytes(m));
            assert_eq!(u, naive_decode(set, &difference));
        }
    }
}

#[test]
fn additions_wrap_in_each_word() {
    let mut rng = TestRng::new(12);
    for n in [8, 640, 976] {
        let patterns = word_patterns(&mut rng, 8 * n);
        for (x, y) in patterns
            .iter()
            .flat_map(|x| patterns.iter().map(move |y| (x, y)))
        {
            let mut got = to_bytes(x);
            codec::add_words(&mut got, &to_bytes(y));
            assert!(
                to_words(&got)
                    == (0..8 * n)
                        .map(|e| x[e].wrapping_add(y[e]))
                        .collect::<Vec<_>>()
            );
            let mut got = to_bytes(x);
            codec::add_tiles(&mut got, &to_bytes(y), n);
            let sum = |e: usize| x[e].wrapping_add(y[in_tiles(e / n, e % n)]);
            assert!(to_words(&got) == (0..8 * n).map(sum).collect::<Vec<_>>());
        }
    }
}

#[test]
fn the_comparison_sees_each_bit_below_q() {
    let mut rng = TestRng::new(4);
    for set in levels() {
        for len in [128, 352] {
            let x = rng.bytes(len);
            assert_eq!(codec::difference(set, &x, &x), 0);
            for bit in 0..8 * len {
                let mut y = x.clone();
                y[bit / 8] ^= 1 << (bit % 8);
                let counts = bit % 16 < set.log_q() as usize;
                assert_eq!(codec::difference(set, &x, &y) != 0, counts);
                // A second change of the same bit, eight or thirty-two bytes on, cancels nothing.
                for step in [8, 32] {
                    let mut z = y.clone();
                    z[(bit / 8 + step) % len] ^= 1 << (bit % 8);
                    assert_eq!(codec::difference(set, &x, &z) != 0, counts);
                }
            }
        }
    }
}

#[test]
fn selection_follows_the_difference() {
    let (same, other) = ([0x5a; 32], [0xc3; 32]);
    let bits = (0..64).map(|i| 1u64 << i);
    for diff in [0, u64::MAX, u64::MAX >> 1].into_iter().chain(bits) {
        for len in [16, 24, 32] {
            let mut out = vec![0xff; len];
            codec::select(diff, &mut out, &same[..len], &other[..len]);
            assert_eq!(out, if diff == 0 { same } else { other }[..len]);
        }
    }
}

#[test]
fn hashing_in_steps_is_shake() {
    let mut rng = TestRng::new(5);
    for (form, set) in Form::all()
        .into_iter()
        .flat_map(|f| levels().map(|s| (f, s)))
    {
        let (engine, rate) = (Engine::new(form), set.rate());
        for len in [
            0,
            1,
            7,
            8,
            rate - 33,
            rate,
            rate + 1,
            2 * rate,
            5 * rate + 40,
        ] {
            let data = rng.bytes(len);
            for tail_len in [0, 16, 32, rate - 1 - len % rate] {
                let (done, mut state) = (len / rate / 2 * rate, State::zeroed());
                hash::absorb(engine, &mut state.a, rate, &data[..done]);
                let (tail, mut out) = (rng.bytes(tail_len), [0xa5; 32]);
                hash::resume(engine, set, &mut state.a, done, &data, &tail, &mut out);
                assert_eq!(out[..], shake(set, &[&data, &tail], 32));
            }
        }
        for (x, y, z) in [
            (0, 0, 0),
            (16, 0, 0),
            (16, 16, 32),
            (32, 32, 64),
            (1, 1, rate - 3),
        ] {
            let [x, y, z] = [x, y, z].map(|len| rng.bytes(len));
            for out_len in [16, 96, 136] {
                let mut out = vec![0xa5; out_len];
                hash::short(engine.perm, set, &x, &y, &z, &mut out);
                assert_eq!(out, shake(set, &[&x, &y, &z], out_len));
            }
        }
        for seed_len in [16, 24, 64] {
            let (seed, data) = (rng.bytes(seed_len), rng.bytes(4 * rate));
            let (mut a, mut b) = (State::zeroed(), State::zeroed());
            hash::start_stream(set, &mut b.a, 0x96, &seed);
            let mut out = vec![0xa5; 9 * rate];
            let (front, back) = out.split_at_mut(3 * rate);
            let (middle, back) = back.split_at_mut(4 * rate);
            hash::squeeze(engine, &mut b.a, rate, front);
            hash::absorb_and_squeeze(engine, rate, &mut a.a, &data, &mut b.a, middle);
            hash::squeeze(engine, &mut b.a, rate, back);
            assert_eq!(out, shake(set, &[&[0x96], &seed], 9 * rate));
            let mut digest = [0xa5; 32];
            hash::resume(engine, set, &mut a.a, data.len(), &data, &[], &mut digest);
            assert_eq!(digest[..], shake(set, &[&data], 32));
        }
    }
}

#[test]
fn the_key_schedule_is_that_of_fips_197() {
    let mut rng = TestRng::new(6);
    // The first round looks up the last four bytes of the key, so these keys read the whole table.
    let keys = (0..64).map(|i| core::array::from_fn(|j| (4 * i + j % 4) as u8));
    for key in keys.chain([rng.array(), rng.array()]) {
        let (mut got, mut expected) = ([0xa5; 176], [0; 176]);
        schedule::expand_public_key(&key, &mut got);
        crate::aes::portable::expand(&key, &mut expected);
        assert_eq!(got, expected);
    }
}

#[test]
#[cfg(target_arch = "x86_64")]
fn each_round_of_the_key_schedule_is_fenced() {
    use crate::testkit::step::{Op, trace};
    let ((), ops) = trace(|| schedule::expand_public_key(&[7; 16], &mut [0; 176]));
    assert_eq!(ops.iter().filter(|&&op| op == Op::Lfence).count(), 10);
}

/// Where a test puts an argument.
#[derive(Clone, Copy)]
enum Place {
    /// Ending at a page of no access.
    BeforeGuard,
    /// Starting after a page of no access.
    AfterGuard,
    /// At an odd address, between bytes that must not change.
    Odd,
}

const PLACES: [Place; 3] = [Place::BeforeGuard, Place::AfterGuard, Place::Odd];

/// An argument of a routine.
struct Arg {
    region: GuardedRegion,
    place: Place,
    len: usize,
}

impl Arg {
    fn new(place: Place, bytes: &[u8]) -> Self {
        let mut arg = Self {
            region: GuardedRegion::with_capacity(bytes.len() + 256),
            place,
            len: bytes.len(),
        };
        arg.region.after_guard(bytes.len() + 256).fill(0x5c);
        arg.bytes().copy_from_slice(bytes);
        arg
    }

    fn bytes(&mut self) -> &mut [u8] {
        match self.place {
            Place::BeforeGuard => self.region.before_guard(self.len),
            Place::AfterGuard => self.region.after_guard(self.len),
            Place::Odd => &mut self.region.after_guard(self.len + 129)[129..],
        }
    }

    fn array<const N: usize>(&mut self) -> &[u8; N] {
        (&*self.bytes()).try_into().unwrap()
    }

    /// The bytes as 64-bit lanes. Panics unless they are aligned.
    fn lanes(&mut self) -> &mut [u64] {
        // SAFETY: every pattern of bytes is a valid `u64`.
        let (before, lanes, after) = unsafe { self.bytes().align_to_mut() };
        assert!(before.is_empty() && after.is_empty());
        lanes
    }

    /// Keccak states, which must be aligned, so they never take the odd place.
    fn of_lanes(place: Place, lanes: &[u64]) -> Self {
        let place = if let Place::Odd = place {
            Place::BeforeGuard
        } else {
            place
        };
        Self::new(
            place,
            &lanes
                .iter()
                .flat_map(|l| l.to_le_bytes())
                .collect::<Vec<u8>>(),
        )
    }

    /// The contents. At the odd place, it first checks that the bytes around them are unchanged.
    fn finish(mut self) -> Vec<u8> {
        if let Place::Odd = self.place {
            let all = self.region.after_guard(self.len + 256);
            let outside = all[..129].iter().chain(&all[129 + self.len..]);
            assert!(outside.into_iter().all(|&b| b == 0x5c));
        }
        self.bytes().to_vec()
    }
}

fn naive_sample(table: &[u16], r: u16) -> u16 {
    let e = table.iter().filter(|&&t| r >> 1 > t).count() as i16;
    (if r & 1 == 0 { e } else { -e }).cast_unsigned()
}

/// Table 5 of the draft, without the last entry of each column, which sampling never reads.
const TABLE_5: [&[u16]; 3] = [
    &[
        4643, 13363, 20579, 25843, 29227, 31145, 32103, 32525, 32689, 32745, 32762, 32766,
    ],
    &[
        5638, 15915, 23689, 28571, 31116, 32217, 32613, 32731, 32760, 32766,
    ],
    &[9142, 23462, 30338, 32361, 32725, 32765],
];

#[test]
fn the_sampler_agrees_with_the_draft_on_every_word() {
    let every: Vec<u16> = (0..=u16::MAX).collect();
    let mut rng = TestRng::new(7);
    let mut tables: Vec<([u8; 24], Vec<u16>)> = levels()
        .into_iter()
        .zip(TABLE_5)
        .map(|(set, column)| (set.table(), column.to_vec()))
        .collect();
    // The contract covers any table of 15-bit words.
    let random: Vec<u16> = (0..12).map(|_| rng.below(0x8000) as u16).collect();
    for words in [vec![0; 12], vec![0x7fff; 12], random] {
        tables.push((to_bytes(&words).try_into().unwrap(), words));
    }
    for (table, column) in tables {
        let expected: Vec<u16> = every.iter().map(|&r| naive_sample(&column, r)).collect();
        let mut x = to_bytes(&every);
        x.chunks_mut(1 << 16)
            .for_each(|part| kernel::sample(part, &table));
        assert!(to_words(&x) == expected);
        for (place, len) in PLACES.into_iter().zip([128, 256, 384]) {
            for len in [len, len + 384, 32 * 976 + len] {
                let input = rng.bytes(len);
                let (mut x, mut t) = (Arg::new(place, &input), Arg::new(place, &table));
                kernel::sample(x.bytes(), t.array());
                let sampled = to_words(&input)
                    .into_iter()
                    .map(|r| expected[usize::from(r)]);
                assert!(to_words(&x.finish()).into_iter().eq(sampled));
            }
        }
    }
}

/// Table 4 of the draft: how many of the 65,536 words give each value.
#[test]
fn the_samples_follow_table_4() {
    let table_4: [&[usize]; 3] = [
        &[
            9288, 8720, 7216, 5264, 3384, 1918, 958, 422, 164, 56, 17, 4, 1,
        ],
        &[11278, 10277, 7774, 4882, 2545, 1101, 396, 118, 29, 6, 1],
        &[18286, 14320, 6876, 2023, 364, 40, 2],
    ];
    for (set, column) in levels().into_iter().zip(table_4) {
        let mut x = to_bytes(&(0..=u16::MAX).collect::<Vec<_>>());
        x.chunks_mut(1 << 16)
            .for_each(|part| kernel::sample(part, &set.table()));
        let samples = to_words(&x);
        let count = |v: i16| samples.iter().filter(|&&s| s.cast_signed() == v).count();
        for (v, &expected) in column.iter().enumerate() {
            assert_eq!((count(v as i16), count(-(v as i16))), (expected, expected));
        }
    }
}

/// Arrays of `len` values from -12 to 12: random, constant, alternating, and a 1 in each eighth.
fn small_patterns(rng: &mut TestRng, len: usize) -> Vec<Vec<u16>> {
    let random = |rng: &mut TestRng| (rng.below(25) as u16).wrapping_sub(12);
    let minus = 12u16.wrapping_neg();
    vec![
        (0..len).map(|_| random(rng)).collect(),
        vec![12; len],
        vec![minus; len],
        (0..len).map(|i| [12, minus][i % 2]).collect(),
        (0..len)
            .map(|i| u16::from(i % (len / 8 + 1) == 0))
            .collect(),
        vec![0; len],
    ]
}

const DIMENSIONS: [usize; 3] = [640, 976, 1344];

/// Where entry `[k,j]` of a matrix of 8 rows is held in tiles of 8 columns.
fn in_tiles(k: usize, j: usize) -> usize {
    64 * (j / 8) + 8 * k + j % 8
}

/// What `pick` finds in the configurations that this processor runs, each value once.
fn forms<T: PartialEq>(pick: impl Fn(Form) -> Option<T>) -> Vec<T> {
    let mut found = Vec::new();
    for value in Form::all().into_iter().filter_map(pick) {
        if !found.contains(&value) {
            found.push(value);
        }
    }
    found
}

fn layouts() -> Vec<Runs<Layout>> {
    forms(|form| match form {
        Form::Arm { layout, .. } => Some(layout),
        Form::X86 { .. } => None,
    })
}

/// `blocks` blocks of output, with a permutation before each.
fn naive_squeeze(state: &mut [u64], rate: usize, blocks: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for _ in 0..blocks {
        permute(keccak_detect(), state.try_into().unwrap());
        out.extend(state[..rate / 8].iter().flat_map(|l| l.to_le_bytes()));
    }
    out
}

/// `x(0) y(0) + ... + x(n - 1) y(n - 1)` modulo `2^16`.
fn naive_dot(n: usize, x: impl Fn(usize) -> u16, y: impl Fn(usize) -> u16) -> u16 {
    (0..n).fold(0, |sum, i| sum.wrapping_add(x(i).wrapping_mul(y(i))))
}

/// The matrix `A` that `encrypt` expands.
fn naive_aes_matrix(n: usize, encrypt: impl Fn(&mut [u8; 16])) -> Vec<u16> {
    let mut bytes = Vec::new();
    for i in 0..n as u16 {
        for j in (0..n as u16).step_by(8) {
            let mut block = [0; 16];
            block[..2].copy_from_slice(&i.to_le_bytes());
            block[2..4].copy_from_slice(&j.to_le_bytes());
            encrypt(&mut block);
            bytes.extend(block);
        }
    }
    to_words(&bytes)
}

fn naive_shake_matrix(n: usize, seed: &[u8]) -> Vec<u16> {
    let row = |i: u16| shake(FRODO_640_AES.param_set(), &[&i.to_le_bytes(), seed], 2 * n);
    to_words(&(0..n as u16).flat_map(row).collect::<Vec<u8>>())
}

/// `(b + A S, b + S A)`, with `s` read as `S^T` for the first and as `S` for the second.
fn naive_products(n: usize, a: &[u16], s: &[u16], b: &[u16]) -> (Vec<u16>, Vec<u16>) {
    let (mut left, mut right) = (b.to_vec(), b.to_vec());
    for k in 0..8 {
        let (s, out) = (&s[k * n..][..n], &mut right[k * n..][..n]);
        for i in 0..n {
            let (row, mut sum, f) = (&a[i * n..][..n], left[8 * i + k], s[i]);
            let mut j = 0;
            while j < n {
                sum = sum.wrapping_add(row[j].wrapping_mul(s[j]));
                out[j] = out[j].wrapping_add(f.wrapping_mul(row[j]));
                j += 1;
            }
            left[8 * i + k] = sum;
        }
    }
    (left, right)
}

/// FIPS 197's cipher with a table for the S-box, for speed.
fn naive_cipher(sbox: &[u8; 256], rk: &[u8; 176], s: &mut [u8; 16]) {
    let double = |b: u8| (b << 1) ^ ((b >> 7) * 0x1b);
    for (round, key) in rk.chunks(16).enumerate() {
        let x = *s;
        for i in (0..16).filter(|_| round > 0) {
            s[i] = sbox[usize::from(x[(i + 4 * (i % 4)) % 16])];
        }
        let x = *s;
        for i in (0..16).filter(|_| round > 0 && round < 10) {
            let at = |k: usize| x[i - i % 4 + (i + k) % 4];
            s[i] = double(at(0) ^ at(1)) ^ at(1) ^ at(2) ^ at(3);
        }
        s.iter_mut().zip(key).for_each(|(b, k)| *b ^= k);
    }
}

/// Round keys and their matrix. The contracts cover round keys that no key expands to, so
/// dimensions up to 640 take random ones.
fn aes_case(rng: &mut TestRng, n: usize) -> ([u8; 176], Vec<u16>) {
    if n <= 640 {
        let sbox = core::array::from_fn(|b| crate::aes::portable::sub_byte(b as u8));
        let rk = rng.array();
        return (
            rk,
            naive_aes_matrix(n, |block| naive_cipher(&sbox, &rk, block)),
        );
    }
    let (seed, mut rk) = (rng.array::<16>(), [0; 176]);
    crate::aes::portable::expand(&seed, &mut rk);
    let key = AesKey::new(&seed).unwrap();
    (
        rk,
        naive_aes_matrix(n, |block| key.encrypt_block_in_place(block)),
    )
}

#[test]
fn whole_aes_products_agree_with_plain_loops() {
    let all = forms(|form| match form {
        Form::X86 { aes, .. } => Some(aes),
        Form::Arm { .. } => None,
    });
    let mut rng = TestRng::new(8);
    for (n, most) in DIMENSIONS
        .into_iter()
        .zip([46, 116, 159])
        .filter(|_| !all.is_empty())
    {
        let (rk, a) = aes_case(&mut rng, n);
        // These contracts put no bound on the words of `S`.
        let operands = [
            to_words(&rng.bytes(16 * n)),
            vec![0x8000; 8 * n],
            vec![0xfff4; 8 * n],
        ];
        for (round, s) in operands.iter().enumerate() {
            let expected = naive_products(n, &a, s, &vec![0; 8 * n]);
            for (i, &form) in all.iter().enumerate() {
                let place = PLACES[(round + i) % 3];
                let blocks = [most, 0, 1 + i][round];
                let sides = [(false, &expected.0), (true, &expected.1)];
                for ((left, expected), rate) in sides.into_iter().flat_map(|s| [(s, 136), (s, 168)]) {
                    let before = rng.bytes(30976 + 16 * n);
                    let (lanes, _) = before[..200].as_chunks::<8>();
                    let mut state: Vec<u64> =
                        lanes.iter().map(|l| u64::from_le_bytes(*l)).collect();
                    let mut out = Arg::new(place, &rng.bytes(16 * n));
                    let (mut small, mut key) =
                        (Arg::new(place, &to_bytes(s)), Arg::new(place, &rk));
                    let mut stream = Arg::new(place, &rng.bytes(blocks * rate));
                    let mut scratch = Arg::new(place, &before);
                    let routine = if left { kernel::aes_sa } else { kernel::aes_as };
                    let (o, x, k) = (out.bytes(), small.bytes(), key.array());
                    routine(
                        form,
                        o,
                        x,
                        k,
                        stream.bytes(),
                        scratch.bytes(),
                        n,
                        blocks,
                        rate,
                    );
                    assert!(
                        to_words(&out.finish()) == *expected,
                        "{form:?} {n} {round} {left}"
                    );
                    let squeezed = naive_squeeze(&mut state, rate, blocks);
                    assert!(stream.finish() == squeezed, "{form:?} {n} {round} {left}");
                    scratch.finish();
                }
            }
        }
    }
}

#[test]
fn the_double_sponge_agrees_with_single_steps() {
    let found = forms(|form| match form {
        Form::X86 { sponge2, .. } => sponge2,
        Form::Arm { .. } => None,
    });
    let [runs] = found[..] else {
        return;
    };
    let mut rng = TestRng::new(13);
    let rates = [0, 136, 168];
    for (rate_in, rate_out) in rates.into_iter().flat_map(|a| rates.map(|b| (a, b))) {
        for (place, blocks) in PLACES.into_iter().zip([1, 2, 7]).chain([(PLACES[0], 1024)]) {
            let (mut expected, data) = (rng.limbs(50), rng.bytes(blocks * rate_in));
            let mut states = Arg::of_lanes(place, &expected);
            let mut input = Arg::new(place, &data);
            let mut out = Arg::new(place, &rng.bytes(blocks * rate_out));
            let pair = states.lanes().try_into().unwrap();
            let (input, output) = (input.bytes(), out.bytes());
            kernel::sponge2(runs, pair, input, output, blocks, rate_in, rate_out);
            let (a, b) = expected.split_at_mut(25);
            for block in data.chunks(rate_in.max(1)) {
                let (words, _) = block.as_chunks::<8>();
                a.iter_mut()
                    .zip(words)
                    .for_each(|(l, w)| *l ^= u64::from_le_bytes(*w));
                naive_squeeze(a, 0, 1);
            }
            assert!(out.finish() == naive_squeeze(b, rate_out, blocks));
            assert!(states.lanes()[25..] == *b && (rate_in == 0 || states.lanes()[..25] == *a));
        }
    }
}

#[test]
fn rows_of_shake_agree_with_the_sponge() {
    let mut rng = TestRng::new(9);
    let shakes = forms(|form| match form {
        Form::X86 { shake, .. } => Some(shake),
        Form::Arm { .. } => None,
    });
    let squeezes = forms(|form| match form {
        Form::Arm { squeeze, .. } => Some(squeeze),
        Form::X86 { .. } => None,
    });
    for (round, blocks) in [1, 2, 8, 12, 16, 16].into_iter().enumerate() {
        let (place, len) = (PLACES[round % 3], 168 * blocks);
        for (&form, stride) in shakes
            .iter()
            .flat_map(|f| [(f, len + 8), (f, len + 9), (f, 4096)])
        {
            let count = if form.get() == ShakeRows::Zmm { 8 } else { 4 };
            let (seed, first) = (rng.array::<16>(), [0, 250, 0x1_0000 - count][round % 3]);
            let (mut out, mut key) = (
                Arg::new(place, &rng.bytes(count * stride)),
                Arg::new(place, &seed),
            );
            kernel::shake_rows(form, out.bytes(), key.array(), first, blocks, stride);
            for (r, row) in out.finish().chunks(stride).enumerate() {
                let index = ((first + r) as u16).to_le_bytes();
                assert!(row[..len] == shake(FRODO_640_AES.param_set(), &[&index, &seed], len));
            }
        }
        for (&form, stride) in squeezes
            .iter()
            .flat_map(|f| [(f, len), (f, len + 1), (f, 4096)])
        {
            let count = match form.get() {
                Squeeze::Two => 2,
                Squeeze::Three => 3,
                Squeeze::Four => 4,
            };
            let mut lanes = rng.limbs(25 * count);
            let mut states = Arg::of_lanes(place, &lanes);
            let mut out = Arg::new(place, &rng.bytes(count * stride));
            kernel::squeeze_rows(form, out.bytes(), stride, states.lanes(), blocks);
            for (row, state) in out.finish().chunks(stride).zip(lanes.chunks_mut(25)) {
                assert!(row[..len] == naive_squeeze(state, 168, blocks), "{form:?}");
            }
        }
    }
}

/// `count` rows of `n` words, `stride` bytes apart. Row `r` is row `3 r mod 8` of `words`.
fn stored_rows(words: &[u16], n: usize, stride: usize, count: usize) -> Vec<u8> {
    let mut rows = vec![0xa5; count * stride];
    for (r, row) in rows.chunks_mut(stride).enumerate() {
        let start = r * 3 % 8 * n;
        row[..2 * n].copy_from_slice(&to_bytes(&words[start..start + n]));
    }
    rows
}

/// The table that `kernel::prepare` makes of `s` and `rk`, at `place`.
fn table_of(place: Place, layout: Runs<Layout>, s: &[u16], rk: &[u8; 176], by_column: bool) -> Arg {
    let n = s.len() / 8;
    let mut table = Arg::new(place, &vec![0xa5; 32 * n + 256]);
    let (mut small, mut key) = (Arg::new(place, &to_bytes(s)), Arg::new(place, rk));
    kernel::prepare(
        layout,
        table.bytes(),
        small.bytes(),
        key.array(),
        n,
        by_column,
    );
    table
}

#[test]
fn products_with_stored_rows_agree_with_plain_loops() {
    let all = forms(|form| match form {
        Form::X86 { rows, .. } => Some(rows),
        Form::Arm { .. } => None,
    });
    let mut rng = TestRng::new(10);
    for n in DIMENSIONS {
        let (xs, mut ys) = (
            word_patterns(&mut rng, 8 * n),
            small_patterns(&mut rng, 8 * n),
        );
        let small = ys.len();
        // The x86-64 contracts put no bound on the words of `S`.
        ys.extend([vec![0x8000; 8 * n], to_words(&rng.bytes(16 * n))]);
        for (round, x) in xs.iter().rev().enumerate() {
            let (place, stride) = (
                PLACES[round % 3],
                [2 * n, 2 * n + 1, 4096, 2 * n + 64][round % 4],
            );
            let a = |r: usize, j: usize| x[r * 3 % 8 * n + j];
            let product = |s: &[u16], count: usize| -> Vec<u16> {
                let entry = |e: usize| naive_dot(n, |j| a(e / 8, j), |j| s[e % 8 * n + j]);
                (0..8 * count).map(entry).collect()
            };
            let before = to_words(&rng.bytes(16 * n));
            let added = |s: &[u16], first: usize, count: usize, tiled: bool| -> Vec<u16> {
                let mut out = before.clone();
                for (k, j) in (0..8 * n).map(|e| (e / n, e % n)) {
                    let at = if tiled { in_tiles(k, j) } else { k * n + j };
                    let sum = naive_dot(count, |r| s[k * n + first + r], |r| a(r, j));
                    out[at] = out[at].wrapping_add(sum);
                }
                out
            };
            for &form in &all {
                let s = &ys[round % ys.len()];
                let mut y = Arg::new(place, &to_bytes(s));
                for count in [4, 8] {
                    let mut rows = Arg::new(place, &stored_rows(x, n, stride, count));
                    let mut out = Arg::new(place, &vec![0xa5; 16 * count]);
                    kernel::rows_as(form, out.bytes(), y.bytes(), rows.bytes(), n, stride, count);
                    assert_eq!(
                        to_words(&out.finish()),
                        product(s, count),
                        "{form:?} {n} {round}"
                    );
                }
                let count = if form.get() == RowsForm::Avx2 { 4 } else { 8 };
                let first = [n - count, 0, 1, 64][round % 4];
                let mut rows = Arg::new(place, &stored_rows(x, n, stride, count));
                let mut out = Arg::new(place, &to_bytes(&before));
                kernel::rows_sa(form, out.bytes(), y.bytes(), first, rows.bytes(), n, stride);
                let expected = added(s, first, count, false);
                assert!(to_words(&out.finish()) == expected, "{form:?} {n} {round}");
            }
            for layout in layouts() {
                let s = &ys[round % small];
                let mut table = table_of(place, layout, s, &[0; 176], false);
                let mut rows = Arg::new(place, &stored_rows(x, n, stride, 4));
                let mut out = Arg::new(place, &[0xa5; 64]);
                kernel::table_rows_as(layout, out.bytes(), rows.bytes(), stride, table.bytes(), n);
                assert_eq!(
                    to_words(&out.finish()),
                    product(s, 4),
                    "{layout:?} {n} {round}"
                );

                let count = 4 + round % 6 * 4;
                let first = [n - count, 0, 4, 64][round % 4];
                let mut rows = Arg::new(place, &stored_rows(x, n, stride, count));
                let mut out = Arg::new(place, &to_bytes(&before));
                let (o, t) = (out.bytes(), table.bytes());
                kernel::table_rows_sa(layout, o, rows.bytes(), stride, t, first, n, count);
                let expected = added(s, first, count, true);
                assert!(
                    to_words(&out.finish()) == expected,
                    "{layout:?} {n} {round}"
                );
                table.finish();
            }
        }
    }
}

#[test]
fn aes_tiles_agree_with_plain_loops() {
    let mut rng = TestRng::new(14);
    for n in DIMENSIONS.into_iter().filter(|_| !layouts().is_empty()) {
        let (rk, a) = aes_case(&mut rng, n);
        for (round, s) in small_patterns(&mut rng, 8 * n).iter().enumerate() {
            for layout in layouts() {
                let place = PLACES[round % 3];
                let mut key = Arg::new(place, &rk);
                let mut check = |lanes: usize, run: &mut dyn FnMut(&mut [u64])| {
                    let mut expected = rng.limbs(lanes);
                    let mut states = Arg::of_lanes(place, &expected);
                    run(states.lanes());
                    expected
                        .chunks_mut(25)
                        .for_each(|s| drop(naive_squeeze(s, 0, 1)));
                    assert!(states.lanes() == expected, "{layout:?} {n} {round}");
                };
                // One table serves a run of calls.
                let mut table = table_of(place, layout, s, &rk, false);
                for (first, lanes) in [(n - 8, 50), (0, 25), (256, 0)] {
                    let mut out = Arg::new(place, &[0xa5; 128]);
                    check(lanes, &mut |states| {
                        let (o, t) = (out.bytes(), table.bytes());
                        kernel::sa_tile(layout, o, t, key.array(), n, first, states);
                    });
                    let entry =
                        |e: usize| naive_dot(n, |i| s[e / 8 * n + i], |i| a[i * n + first + e % 8]);
                    let expected: Vec<u16> = (0..64).map(entry).collect();
                    assert_eq!(to_words(&out.finish()), expected, "{layout:?} {n} {round}");
                }
                table.finish();
                let mut table = table_of(place, layout, s, &rk, true);
                let count = if layout.get() == Layout::Mla { 8 } else { 4 };
                for (first, lanes) in [(n - count, 25 * count / 4), (0, 25), (253, 0)] {
                    let mut out = Arg::new(place, &vec![0xa5; 16 * count]);
                    check(lanes, &mut |states| {
                        let (o, t) = (out.bytes(), table.bytes());
                        kernel::as_tile(layout, o, t, key.array(), n, first, states);
                    });
                    let entry = |e: usize| {
                        naive_dot(n, |j| a[(first + e / 8) * n + j], |j| s[e % 8 * n + j])
                    };
                    let expected: Vec<u16> = (0..8 * count).map(entry).collect();
                    assert_eq!(to_words(&out.finish()), expected, "{layout:?} {n} {round}");
                }
            }
        }
    }
}

/// `product::mul_sa` on buffers that start with random bytes, with Keccak input and output of
/// lengths that no operation asks for.
#[test]
fn the_driver_takes_any_streams() {
    let mut rng = TestRng::new(16);
    for set in [FRODO_640_AES.param_set(), FRODO_640_SHAKE.param_set()] {
        let (n, rate, seed) = (set.n(), set.rate(), rng.bytes(16));
        let s = small_patterns(&mut rng, 8 * n).swap_remove(0);
        let e = to_words(&rng.bytes(16 * n));
        let expected = naive_products(n, &naive_matrix(set, &seed), &s, &e).1;
        let generator = product::Generator::new(set, &seed);
        for (form, (outs, ins)) in Form::all()
            .into_iter()
            .zip([(90, 85), (3, 0), (0, 3)].into_iter().cycle())
        {
            for (outs, ins) in [(outs, ins), (ins, outs)] {
                let (engine, input) = (Engine::new(form), rng.bytes(ins * rate));
                let (mut a, mut b) = (State::zeroed(), State::zeroed());
                hash::start_stream(set, &mut b.a, 1, &seed);
                let begun = rng.bytes(rate);
                hash::absorb(engine, &mut a.a, rate, &begun);
                let (mut out, mut stream) = (rng.bytes(16 * n), rng.bytes(outs * rate));
                let mut scratch = rng.bytes(product::scratch_len(form, set));
                let (small, t) = (to_bytes(&s), &mut scratch);
                product::mul_sa(
                    engine,
                    set,
                    &generator,
                    &mut out,
                    &small,
                    t,
                    &mut b.a,
                    &mut stream,
                    &mut a.a,
                    &input,
                );
                let (mut sum, mut digest) = (to_bytes(&e), [0; 16]);
                product::add_sa(form, set, &mut sum, &out);
                hash::resume(engine, set, &mut a.a, input.len(), &input, &[], &mut digest);
                assert!(to_words(&sum) == expected, "{form:?}");
                assert!(
                    stream == shake(set, &[&[1], &seed], stream.len()),
                    "{form:?}"
                );
                assert!(digest[..] == shake(set, &[&begun, &input], 16), "{form:?}");
            }
        }
    }
}

/// The last step of key generation and encapsulation, from any point of the noise.
#[test]
fn the_tail_agrees_with_plain_steps() {
    let mut rng = TestRng::new(17);
    for (set, table) in levels().into_iter().zip(TABLE_5) {
        let (wide, rate, cdf) = (set.wide_len(), set.rate(), set.table());
        let most = wide / rate;
        let mut forms = Form::all().into_iter().cycle();
        for blocks in [0, 1, 2, 3, 4, 5, 9, most / 2, most - 1, most] {
            for (offset, extra) in [(0, 128), (16, 0), (7, 3 * rate + 5), (16, wide % rate)] {
                let engine = Engine::new(forms.next().unwrap());
                let done = wide + extra - (blocks * rate).min((wide + extra) / rate * rate);
                let (mut rest, product) = (rng.bytes(wide + extra), rng.bytes(wide));
                let raw = [&rest[..done], &shake(set, &[&[1]], rest.len() - done)].concat();
                let sum: Vec<u16> = (to_words(&raw[..wide]).into_iter().zip(to_words(&product)))
                    .map(|(r, p)| naive_sample(table, r).wrapping_add(p))
                    .collect();
                let mut message = rng.bytes(offset + set.packed_len());
                let mut expected = message.clone();
                codec::pack(set, &mut expected[offset..], &to_bytes(&sum));

                let (mut a, mut b) = (State::zeroed(), State::zeroed());
                hash::start_stream(set, &mut b.a, 1, &[]);
                let (m, r) = (&mut message, &mut rest);
                let read = tail::finish(
                    engine, set, m, offset, &product, &cdf, &mut b.a, r, done, &mut a.a,
                );
                assert!(message == expected && to_words(&rest[..wide]) == sum);
                assert!(rest[wide..] == raw[wide..]);
                let mut digest = [0; 16];
                hash::resume(engine, set, &mut a.a, read, &message, &[], &mut digest);
                assert_eq!(digest[..], shake(set, &[&message], 16), "{blocks} {offset}");
            }
        }
    }
}

/// The contract of each top-level `pub(crate) fn` of `text` that does not name its result, without
/// white space and without the `@` that reads a `Runs` value.
fn contracts(text: &str) -> BTreeMap<&str, String> {
    let each = text
        .split(
            "
#[cfg_attr(verus_keep_ghost, verus_spec(
",
        )
        .skip(1);
    each.filter_map(|part| {
        let (contract, rest) = part
            .split_once(
                "
))]
",
            )
            .unwrap();
        let line = rest
            .lines()
            .find(|line| !line.starts_with(['#', ' ', ')']))
            .unwrap();
        let name = line
            .strip_prefix("pub(crate) fn ")?
            .split('(')
            .next()
            .unwrap();
        let contract = contract
            .replace("form@", "form")
            .replace("layout@", "layout");
        Some((name, contract.split_whitespace().collect()))
    })
    .collect()
}

#[test]
fn each_twin_has_the_contract_of_its_routine() {
    let routines = contracts(include_str!("kernel.rs"));
    assert_eq!(routines.len(), 13);
    assert_eq!(routines, contracts(include_str!("portable.rs")));
}

/// The dimension is outside the contracts, and small enough for the portable AES.
#[test]
fn the_portable_twins_agree_with_plain_loops() {
    let mut rng = TestRng::new(11);
    let n = 16;
    let (rk, a) = aes_case(&mut rng, n);
    let s = small_patterns(&mut rng, 8 * n).swap_remove(0);
    let (left, right) = naive_products(n, &a, &s, &vec![0; 8 * n]);
    let (small, rows) = (to_bytes(&s), to_bytes(&a));
    let lanes = rng.limbs(100);
    let squeezed =
        |r: usize, rate: usize| naive_squeeze(&mut lanes[25 * r..][..25].to_vec(), rate, 2);

    let (table, input) = (FRODO_640_AES.param_set().table(), rng.bytes(128));
    let mut x = input.clone();
    portable::sample(&mut x, &table);
    let sampled = to_words(&input)
        .into_iter()
        .map(|r| naive_sample(TABLE_5[0], r));
    assert!(to_words(&x).into_iter().eq(sampled));

    for (twin, expected) in [
        (portable::aes_as as Whole, &left),
        (portable::aes_sa, &right),
    ] {
        let mut scratch: Vec<u8> = lanes.iter().flat_map(|l| l.to_le_bytes()).collect();
        scratch.resize(30976 + 16 * n, 0);
        let (mut out, mut stream) = (vec![0xa5; 16 * n], vec![0; 272]);
        twin(
            AesForm::Aesni,
            &mut out,
            &small,
            &rk,
            &mut stream,
            &mut scratch,
            n,
            2,
            136,
        );
        assert!(to_words(&out) == *expected && stream == squeezed(0, 136));
    }
    let (mut pair, mut out): ([u64; 50], _) = (lanes[..50].try_into().unwrap(), vec![0; 336]);
    portable::sponge2(&mut pair, &[0; 272], &mut out, 2, 136, 168);
    assert!(out == squeezed(1, 168) && to_words(&squeezed(0, 136))[132] == pair[16] as u16);
    let (seed, mut out) = (rng.array::<16>(), vec![0; 8 * 176]);
    portable::shake_rows(ShakeRows::Zmm, &mut out, &seed, 0, 1, 176);
    assert_eq!(
        to_words(&out[176 * 7..][..32]),
        naive_shake_matrix(n, &seed)[7 * n..8 * n]
    );
    let mut out = vec![0; 4 * 336];
    portable::squeeze_rows(Squeeze::Four, &mut out, 336, &lanes, 2);
    assert_eq!(out[3 * 336..], squeezed(3, 168));

    let (mut as_out, mut sa_out) = (vec![0xa5; 128], vec![0; 16 * n]);
    portable::rows_as(
        RowsForm::Vnni,
        &mut as_out,
        &small,
        &rows[..16 * n],
        n,
        2 * n,
        8,
    );
    for (first, part) in [0, 8].into_iter().zip(rows.chunks(16 * n)) {
        portable::rows_sa(RowsForm::Vnni, &mut sa_out, &small, first, part, n, 2 * n);
    }
    assert!(to_words(&as_out) == left[..64] && to_words(&sa_out) == right);

    for layout in [Layout::Mla, Layout::Dot] {
        let mut table = vec![0; 32 * n + 256];
        portable::prepare(layout, &mut table, &small, &rk, n, false);
        let (mut tile, mut tiles) = (vec![0xa5; 128], vec![0; 16 * n]);
        portable::sa_tile(layout, &mut tile, &mut table, &rk, n, 8, &mut []);
        portable::table_rows_sa(layout, &mut tiles, &rows, 2 * n, &table, 0, n, n);
        assert_eq!(tile, tiles[128..]);
        let tiles = to_words(&tiles);
        assert!((0..8 * n).all(|e| tiles[in_tiles(e / n, e % n)] == right[e]));
        portable::table_rows_as(layout, &mut tile[..64], &rows[..8 * n], 2 * n, &table, n);
        assert_eq!(to_words(&tile[..64]), left[..32]);
        portable::prepare(layout, &mut table, &small, &rk, n, true);
        let len = if layout == Layout::Mla { 128 } else { 64 };
        portable::as_tile(layout, &mut tile[..len], &table, &rk, n, 8, &mut []);
        assert_eq!(to_words(&tile[..len]), left[64..64 + len / 2]);
    }
}

/// What the test above leaves out: every word of the sampler, the states that come back, the
/// narrower variants, and indices above 255.
#[test]
fn the_portable_twins_agree_in_their_other_cases() {
    let mut rng = TestRng::new(16);
    let every: Vec<u16> = (0..=u16::MAX).collect();
    let mut x = to_bytes(&every);
    portable::sample(&mut x, &FRODO_640_AES.param_set().table());
    assert!(to_words(&x).into_iter().eq(every.iter().map(|&r| naive_sample(TABLE_5[0], r))));

    let lanes = rng.limbs(100);
    let mut permuted = lanes.clone();
    let squeezed: Vec<_> = permuted.chunks_mut(25).map(|s| naive_squeeze(s, 168, 1)).collect();
    let (input, mut pair): (_, [u64; 50]) = (rng.bytes(136), lanes[..50].try_into().unwrap());
    let mut absorbed = lanes[..25].to_vec();
    let words = input.as_chunks::<8>().0.iter().map(|w| u64::from_le_bytes(*w));
    absorbed.iter_mut().zip(words).for_each(|(lane, word)| *lane ^= word);
    naive_squeeze(&mut absorbed, 136, 1);
    portable::sponge2(&mut pair, &input, &mut [0; 168], 1, 136, 168);
    assert!(pair[..25] == absorbed && pair[25..] == permuted[25..50]);

    for (form, count) in [(Squeeze::Two, 2), (Squeeze::Three, 3)] {
        let mut out = vec![0; 168 * (count + 1)];
        portable::squeeze_rows(form, &mut out, 168, &lanes, 1);
        assert!(out[..168 * count] == squeezed[..count].concat() && out[168 * count..] == [0; 168]);
    }
    let (seed, mut out) = (rng.array::<16>(), vec![0; 5 * 168]);
    portable::shake_rows(ShakeRows::Avx2, &mut out, &seed, 254, 1, 168);
    let row = |i: u16| shake(FRODO_640_AES.param_set(), &[&i.to_le_bytes(), &seed], 168);
    assert!(out[..672] == (254..258).flat_map(row).collect::<Vec<u8>>() && out[672..] == [0; 168]);

    let n = 264;
    let (rk, a) = aes_case(&mut rng, n);
    let s = small_patterns(&mut rng, 8 * n).swap_remove(0);
    let (left, right) = naive_products(n, &a, &s, &vec![0; 8 * n]);
    let (mut table, mut tile) = (vec![0; 32 * n + 256], [0; 128]);
    portable::prepare(Layout::Mla, &mut table, &to_bytes(&s), &rk, n, false);
    let mut states = lanes[..50].to_vec();
    portable::sa_tile(Layout::Mla, &mut tile, &mut table, &rk, n, 256, &mut states);
    assert!((0..64).all(|e| to_words(&tile)[e] == right[e / 8 * n + 256 + e % 8]));
    assert_eq!(states, permuted[..50]);
    let mut states = lanes[..25].to_vec();
    portable::as_tile(Layout::Mla, &mut tile, &table, &rk, n, 252, &mut states);
    assert!(to_words(&tile) == left[8 * 252..8 * 260] && states == permuted[..25]);
    let mut out = vec![0; 16 * n];
    let rows = to_bytes(&a[..4 * n]);
    portable::rows_sa(RowsForm::Avx2, &mut out, &to_bytes(&s), 0, &rows, n, 2 * n);
    let entry = |e: usize| naive_dot(4, |r| s[e / n * n + r], |r| a[r * n + e % n]);
    assert!(to_words(&out).into_iter().eq((0..8 * n).map(entry)));
}

type Whole = fn(AesForm, &mut [u8], &[u8], &[u8; 176], &mut [u8], &mut [u8], usize, usize, usize);

/// The two tables agree on the bytes that the contract names, and give a routine the same result.
#[test]
fn tables_are_those_of_the_twin() {
    let mut rng = TestRng::new(15);
    let n = 640;
    for (layout, by_column) in layouts().into_iter().flat_map(|l| [(l, false), (l, true)]) {
        let (rk, s) = (rng.array(), small_patterns(&mut rng, 8 * n).swap_remove(0));
        let mut ours = table_of(Place::BeforeGuard, layout, &s, &rk, by_column).finish();
        let mut twin = rng.bytes(32 * n + 256);
        portable::prepare(layout.get(), &mut twin, &to_bytes(&s), &rk, n, by_column);
        let named = |at: usize| match layout.get() {
            Layout::Mla => at < 32 * n,
            Layout::Dot => (at < 32 * n && at % 128 < 96) || at >= 32 * n + 240,
        };
        assert!(
            (0..twin.len())
                .filter(|&at| named(at))
                .all(|at| ours[at] == twin[at])
        );
        let len = if by_column && layout.get() == Layout::Dot {
            64
        } else {
            128
        };
        let [first, second] = [&mut ours, &mut twin].map(|table| {
            let mut out = vec![0; len];
            if by_column {
                kernel::as_tile(layout, &mut out, table, &rk, n, 8, &mut []);
            } else {
                kernel::sa_tile(layout, &mut out, table, &rk, n, 8, &mut []);
            }
            out
        });
        assert_eq!(first, second);
    }
}

/// `count` samples from `SHAKE(domain || seed)`.
fn naive_noise(set: ParamSet, domain: u8, seed: &[u8], count: usize) -> Vec<u16> {
    let table = TABLE_5[set.b() - 2];
    let words = to_words(&shake(set, &[&[domain], seed], 2 * count));
    words.into_iter().map(|r| naive_sample(table, r)).collect()
}

fn naive_matrix(set: ParamSet, seed_a: &[u8]) -> Vec<u16> {
    match set.prg {
        Prg::Aes => {
            let key = AesKey::new(seed_a).unwrap();
            naive_aes_matrix(set.n(), |block| key.encrypt_block_in_place(block))
        }
        Prg::Shake => naive_shake_matrix(set.n(), seed_a),
    }
}

/// Sections 7.1.1 and 7.2 of the draft, as plain loops, give the first known answer of a set, and
/// the error `S' E + E" - E' S` is inside the margin that decoding allows.
#[test]
fn a_known_answer_from_plain_loops_has_a_small_error() {
    for case in cases("kat", 36).into_iter().step_by(15) {
        let set = set_of(case["alg"]);
        let (n, sec, q) = (set.n(), set.sec_len(), q_of(set));
        let mut drbg = Drbg::new(&hex::decode(case["seed"]).unwrap());
        let (seed, coins) = (drbg.bytes(set.seed_len()), drbg.bytes(sec + set.salt_len()));
        let (seed_se, z) = seed[sec..].split_at(set.se_len());
        let (u, salt) = coins.split_at(sec);

        let seed_a = shake(set, &[z], 16);
        let a = naive_matrix(set, &seed_a);
        let noise = naive_noise(set, 0x5f, seed_se, 16 * n);
        let (st, e) = noise.split_at(8 * n);
        let b = naive_products(n, &a, st, e).0;
        let pk = [seed_a, naive_pack(set, &b)].concat();
        let g = shake(
            set,
            &[&shake(set, &[&pk], sec), u, salt],
            set.se_len() + sec,
        );
        let (seed_se, k) = g.split_at(set.se_len());
        let noise = naive_noise(set, 0x96, seed_se, 16 * n + 64);
        let (s1, e1, e2) = (&noise[..8 * n], &noise[8 * n..16 * n], &noise[16 * n..]);
        let b1 = naive_products(n, &a, s1, e1).1;

        let signed = |w: u16| i64::from(w.cast_signed());
        let encoded = naive_encode(set, u);
        let mut c = Vec::new();
        for (i, j) in (0..64).map(|entry| (entry / 8, entry % 8)) {
            let sum = |f: &dyn Fn(usize) -> i64| (0..n).map(f).sum::<i64>();
            let v =
                sum(&|t| signed(s1[i * n + t]) * i64::from(b[8 * t + j])) + signed(e2[8 * i + j]);
            c.push((v + encoded[8 * i + j].cast_signed()) as u16);
            let error = sum(&|t| signed(s1[i * n + t]) * signed(e[8 * t + j]))
                + signed(e2[8 * i + j])
                - sum(&|t| signed(e1[i * n + t]) * signed(st[j * n + t]));
            assert!((-q.cast_signed()..q.cast_signed()).contains(&(error << (set.b() + 1))));
        }
        let ct = [naive_pack(set, &b1), naive_pack(set, &c), salt.to_vec()].concat();
        let hash = |x: &[u8]| hex::encode(shake(FRODO_976_AES.param_set(), &[x], 16));
        assert_eq!(
            (hash(&pk), hash(&ct)),
            (case["pk_shake"].into(), case["ct_shake"].into())
        );
        assert_eq!(hex::encode(shake(set, &[&ct, k], sec)), case["ss"]);
    }
}

/// One operation, to run on a stack of its own.
struct Call<'a>(&'a mut dyn FnMut());

extern "C" fn enter(call: *mut Call<'_>) {
    // SAFETY: `on_private_stack` passes a live value that nothing else touches meanwhile.
    unsafe { ((*call).0)() }
}

/// Runs `f` on `stack`, whose untouched bytes are 0xa5 afterwards.
#[inline(never)]
fn on_private_stack(stack: &mut PrivateStack, f: &mut dyn FnMut()) {
    stack.fill(0xa5);
    let mut call = Call(f);
    // SAFETY: the callers' stacks are of 256 KiB, many times the frames of any operation here.
    unsafe { stack.run(enter, &raw mut call) };
}

/// Whether `word` looks like zero or an address near `block`, as it is or in the form that glibc
/// keeps in its free lists, which is an exclusive or with another address shifted down by 12.
pub(super) fn is_heap_address(word: u64, block: &[u8]) -> bool {
    let near = block.as_ptr().addr() as u64;
    // Unoptimized code may store a parameter set, four small bytes, over the upper half.
    let half = cfg!(debug_assertions) && word >> 32 & 0xfcfc_fcfc == 0 && (word ^ near) >> 26 & 63 == 0;
    // A byte or two stored later may lie over the top of the word, which an address leaves zero.
    let word = word << 16 >> 16;
    half || word == 0 || word >> 36 == near >> 36 || word >> 24 == near >> 36
}

/// Fills glibc's lists of small free blocks, so that the counts it keeps of them stop changing.
pub(super) fn settle_allocator() {
    for len in (16..=1040).step_by(16) {
        drop(core::hint::black_box([(); 16].map(|()| vec![0u8; len])));
    }
}

const STACK_LEN: usize = 1 << 18;

/// The frames of `kem`'s functions stay inside the depth that the entry points clear, with a
/// quarter to spare in a build without debug assertions.
#[test]
fn the_scrub_covers_the_frames() {
    let documented = if cfg!(debug_assertions) { 128 << 10 } else { 12 << 10 };
    assert_eq!(SECRET_OP_SCRUB_DEPTH, documented);
    let mut stack = PrivateStack::new(STACK_LEN);
    for alg in ALGORITHMS {
        let set = alg.param_set();
        let dk = key_of(alg, 5);
        let (mut ct, mut ss) = (vec![0; set.ct_len()], vec![0; set.sec_len()]);
        let mut reach = |name: &str, f: &mut dyn FnMut()| {
            on_private_stack(&mut stack, f);
            let left = stack.bytes();
            let depth = left.len() - left.iter().position(|&b| b != 0xa5).unwrap();
            std::println!("{} {name} reaches {depth} bytes", alg.name());
            let quarters = if cfg!(debug_assertions) { 4 } else { 3 };
            assert!(depth <= SECRET_OP_SCRUB_DEPTH / 4 * quarters);
        };
        let (stored, u, salt) = (
            dk.expose_seed().unwrap(),
            vec![1; ss.len()],
            vec![2; set.salt_len()],
        );
        let damaged = vec![3; stored.len()];
        for form in Form::all() {
            reach("load", &mut || {
                drop(kem::load(form, set, dk.expose_bytes()).unwrap())
            });
            for bytes in [out_of_range(&dk), wrong_hash(&dk)] {
                reach("refused load", &mut || {
                    assert!(kem::load(form, set, &bytes).is_none())
                });
            }
            reach("expand", &mut || {
                drop(kem::expand(form, set, &stored[..set.seed_len()]))
            });
            reach("seeds", &mut || {
                drop(kem::load_seed_form(form, set, stored).unwrap())
            });
            reach("refused seeds", &mut || {
                assert!(kem::load_seed_form(form, set, &damaged).is_none())
            });
            reach("encaps", &mut || {
                kem::encaps(form, dk.key.public(), &u, &salt, &mut ct, &mut ss);
            });
            reach("decaps", &mut || kem::decaps(form, &dk.key, &ct, &mut ss));
        }
    }
}

/// A stub KDF that leaves the secret in its frame.
#[inline(always)]
fn spill(k: &[u8]) {
    // Deep enough that the frames of an unwinder do not reach the copy.
    let mut frame = [0; 8192];
    frame[..k.len()].copy_from_slice(k);
    core::hint::black_box(&frame);
}

/// Every product with a secret runs in the mode where multiplication takes the same time on any
/// operands, and the operation puts the caller's mode back.
#[test]
fn products_run_under_the_guard() {
    use crate::kernels::frodo::watch;
    // A new thread's flags are its parent's, so the test clears them.
    // SAFETY: loads the default value of the register.
    #[cfg(target_arch = "x86_64")]
    unsafe {
        core::arch::asm!("vldmxcsr [{}]", in(reg) &0x1f80u32, options(nostack));
    }
    let mode = watch::mode();
    for (form, (name, set)) in Form::all()
        .into_iter()
        .flat_map(|f| sets().into_iter().map(move |s| (f, s)))
    {
        let check = |what: &str| {
            let (all, unsteady) = watch::take();
            assert!(all > 0 && unsteady == 0, "{name} {what} {form:?}");
            assert_eq!(watch::mode(), mode, "{name} {what} {form:?}");
        };
        let (sec, salt) = (set.sec_len(), vec![2; set.salt_len()]);
        let (mut ct, mut ss) = (vec![0; set.ct_len()], vec![0; sec]);
        watch::take();
        let sk = kem::expand(form, set, &vec![1; set.seed_len()]);
        check("expand");
        assert!(kem::load_seed_form(form, set, sk.seed_form().unwrap()).is_some());
        check("load_seed_form");
        kem::encaps(form, sk.public(), &vec![3; sec], &salt, &mut ct, &mut ss);
        check("encaps");
        kem::decaps(form, &sk, &ct, &mut ss);
        check("decaps");
    }
}

/// A condition on secrets is computed with `DIT` set: `watch` counts it where it is declassified.
#[cfg(target_arch = "aarch64")]
#[test]
fn comparisons_run_under_the_guard() {
    use crate::kernels::frodo::watch;
    let key = key_of(ALGORITHMS[0], 1);
    let check = |conditions: usize, f: &dyn Fn()| {
        let mode = watch::mode();
        watch::take();
        f();
        assert_eq!((watch::take(), watch::mode()), ((conditions, 0), mode));
    };
    let calls = || {
        check(2, &|| drop(DecapsulationKey::from_bytes(ALGORITHMS[0], key.expose_bytes())));
        check(1, &|| crate::rng::fill(&mut [0; 12]).unwrap());
        check(2, &|| draw(&mut [0; DRAW_LEN]).unwrap());
    };
    calls();
    // A caller's mode is kept.
    let _outer = crate::cpu::DitGuard::new();
    calls();
}

#[test]
fn the_stack_is_cleared_when_the_kdf_unwinds() {
    let mut stack = PrivateStack::new(STACK_LEN);
    let (alg, eph) = (ALGORITHMS[0], EPHEMERAL[0]);
    let dk = key_of(alg, 8);
    let ek = dk.encapsulation_key();
    let ct = ek.encapsulate().unwrap().0;
    let seen = RefCell::new(Vec::with_capacity(32));
    let kdf = |k: &[u8]| -> Vec<u8> {
        seen.borrow_mut().extend_from_slice(k);
        spill(k);
        std::panic::resume_unwind(Box::new(()))
    };
    let mut check = |name: &str, f: &dyn Fn()| {
        seen.borrow_mut().clear();
        on_private_stack(&mut stack, &mut || {
            std::panic::catch_unwind(core::panic::AssertUnwindSafe(f)).unwrap_err();
        });
        let secret = seen.borrow();
        let left = stack.bytes().windows(8).any(|w| w == &secret[..8]);
        assert!(secret.len() == 16 && left == (name == "control"), "{name}");
    };
    check("control", &|| drop(kdf(&ct.as_ref()[..16])));
    check("encapsulate_with", &|| drop(ek.encapsulate_with(kdf)));
    check("decapsulate_with", &|| {
        drop(dk.decapsulate_with(ct.as_ref(), kdf))
    });
    check("ephemeral, encapsulate_with", &|| {
        let ek = ephemeral::EncapsulationKey::from_bytes(eph, ek.bytes()).unwrap();
        drop(ek.encapsulate_with(kdf));
    });
    check("ephemeral, decapsulate_with", &|| {
        let dk = ephemeral::DecapsulationKey::generate(eph).unwrap();
        drop(dk.decapsulate_with(&ct.as_ref()[..eph.ciphertext_len()], kdf));
    });
}

/// `kem`'s functions wipe their own buffers: no entry point clears the stack here.
#[test]
#[cfg_attr(
    debug_assertions,
    ignore = "unoptimized code leaves copies in temporaries"
)]
fn stack_buffers_are_wiped() {
    let mut stack = PrivateStack::new(STACK_LEN);
    for set in [FRODO_640_AES.param_set(), FRODO_976_SHAKE.param_set()] {
        let (sec, seed) = (set.sec_len(), shake(set, &[b"seed"], set.seed_len()));
        let (u, salt) = (shake(set, &[b"u"], sec), vec![0; set.salt_len()]);
        let sk = kem::expand(Form::detect(), set, &seed);
        let pkh = shake(set, &[sk.public().bytes()], sec);
        let g = shake(set, &[&pkh, &u, &salt], set.se_len() + sec);
        let (mut ct, mut ss) = (vec![0; set.ct_len()], vec![0; sec]);
        kem::encaps(Form::detect(), sk.public(), &u, &salt, &mut ct, &mut ss);
        // A Keccak state begins with the block that it gave last.
        let noise = [
            shake(set, &[&[0x5f], &seed[sec..3 * sec]], set.keygen_noise_len()),
            shake(set, &[&[0x96], &g[..2 * sec]], set.noise_len()),
        ];
        let shared = ss.clone();
        let secrets: BTreeSet<&[u8]> = [&seed, &seed[sec..], &u, &g, &g[2 * sec..], &shared]
            .into_iter()
            .chain(noise.iter().flat_map(|stream| stream.chunks(set.rate())))
            .map(|secret| &secret[..16])
            .collect();
        let mut clean = |name: &str, f: &mut dyn FnMut()| {
            on_private_stack(&mut stack, f);
            let used = &stack.bytes()[STACK_LEN - SECRET_OP_SCRUB_DEPTH..];
            let found = used.windows(16).position(|w| secrets.contains(w));
            assert_eq!(found, None, "{name}");
        };
        // Later calls of an operation write over the frame of `hash::short`, so it runs alone.
        let mut derived = g.clone();
        clean("short", &mut || {
            hash::short(keccak_detect(), set, &pkh, &u, &salt, &mut derived)
        });
        for form in Form::all() {
            clean("expand", &mut || drop(kem::expand(form, set, &seed)));
            clean("encaps", &mut || {
                kem::encaps(form, sk.public(), &u, &salt, &mut ct, &mut ss)
            });
            clean("decaps", &mut || kem::decaps(form, &sk, &ct, &mut ss));
        }
    }
}

/// Needs a process of its own: the allocator's frames hold sizes of free blocks, which other
/// threads change.
pub(super) fn the_dead_stack_does_not_depend_on_secrets() {
    let mut stack = PrivateStack::new(STACK_LEN);
    let mut before = vec![0; STACK_LEN];
    for (alg, eph) in ALGORITHMS.into_iter().zip(EPHEMERAL) {
        let dk = DecapsulationKey::generate(alg).unwrap();
        let ek = dk.encapsulation_key();
        let fresh = || ek.encapsulate().unwrap().0.as_ref().to_vec();
        // The last two runs are compared: a valid ciphertext, then an invalid one.
        let mut inputs = [fresh(), fresh(), fresh()];
        inputs[2][0] ^= 1;
        let input = RefCell::new(fresh());
        let mut differing = |name: &str, f: &mut dyn FnMut()| {
            // The first call settles the allocator and the one-time initializations.
            settle_allocator();
            for next in &inputs {
                before.copy_from_slice(stack.bytes());
                input.borrow_mut().copy_from_slice(next);
                on_private_stack(&mut stack, f);
            }
            // The first frames save registers of this test, and the allocator's frames save
            // addresses of the blocks it frees.
            let input = input.borrow();
            let address = |word: &[u8; 8]| is_heap_address(u64::from_le_bytes(*word), &input);
            let (old, new) = (before.as_chunks::<8>().0, stack.bytes().as_chunks::<8>().0);
            let depths: BTreeSet<usize> = (0..old.len() - 8)
                .filter(|&i| old[i] != new[i] && !(address(&old[i]) && address(&new[i])))
                .map(|i| 8 * (old.len() - i))
                .collect();
            // Calls after the clearing use the stack again, so only the deepest part is checked.
            let cleared = &stack.bytes()[STACK_LEN - SECRET_OP_SCRUB_DEPTH..][..512];
            assert!(
                name == "control" || cleared.iter().all(|&b| b == 0),
                "{name}"
            );
            depths
        };
        let mut same = |name: &str, f: &mut dyn FnMut()| {
            // What the allocator leaves after the clearing changes now and then with its state.
            // What depends on a secret differs at the same depth each time.
            let mut depths = differing(name, f);
            for _ in 0..4 {
                if !depths.is_empty() {
                    depths = &depths & &differing(name, f);
                }
            }
            assert_eq!(
                depths.is_empty(),
                name != "control",
                "{} {name}: words differ at depths {depths:?}",
                alg.name()
            );
        };
        same("from_seed, refused", &mut || {
            let bytes = &input.borrow()[..alg.seed_form_len()];
            DecapsulationKey::from_seed(alg, bytes).unwrap_err();
        });
        let keys = [1, 2, 3].map(|i| key_of(alg, i));
        let mut next = keys.iter().map(|k| k.expose_seed().unwrap()).cycle();
        same("from_seed", &mut || {
            drop(DecapsulationKey::from_seed(alg, next.next().unwrap()).unwrap());
        });
        let mut next = keys.iter().map(DecapsulationKey::expose_bytes).cycle();
        same("from_bytes", &mut || {
            drop(DecapsulationKey::from_bytes(alg, next.next().unwrap()).unwrap());
        });
        same("ephemeral, from_bytes", &mut || {
            drop(ephemeral::DecapsulationKey::from_bytes(eph, next.next().unwrap()).unwrap());
        });
        for damage in [out_of_range, wrong_hash] {
            let refused: Vec<Vec<u8>> = keys.iter().map(damage).collect();
            let mut next = refused.iter().cycle();
            same("from_bytes, refused", &mut || {
                DecapsulationKey::from_bytes(alg, next.next().unwrap()).unwrap_err();
            });
            same("ephemeral, from_bytes, refused", &mut || {
                ephemeral::DecapsulationKey::from_bytes(eph, next.next().unwrap()).unwrap_err();
            });
        }
        same("control", &mut || {
            core::hint::black_box(*input.borrow().first_chunk::<256>().unwrap());
        });
        same("generate", &mut || drop(DecapsulationKey::generate(alg)));
        same("encapsulate_with", &mut || drop(ek.encapsulate_with(spill)));
        same("decapsulate_with", &mut || {
            dk.decapsulate_with(&input.borrow(), spill).unwrap();
        });
        same("ephemeral, generate and decapsulate_with", &mut || {
            let ct = &input.borrow()[..eph.ciphertext_len()];
            let dk = ephemeral::DecapsulationKey::generate(eph).unwrap();
            dk.decapsulate_with(ct, spill).unwrap();
        });
        same("ephemeral, encapsulate_with", &mut || {
            let ek = ephemeral::EncapsulationKey::from_bytes(eph, ek.bytes()).unwrap();
            drop(ek.encapsulate_with(spill));
        });
        same("encapsulate", &mut || {
            let r = ek.encapsulate();
            core::hint::black_box(&r);
        });
        same("decapsulate", &mut || {
            let r = dk.decapsulate(&input.borrow());
            core::hint::black_box(&r);
        });
    }
}

#[test]
fn states_and_secrets_are_wiped() {
    fn wiped<const N: usize>() -> bool {
        let mut lanes = ManuallyDrop::new(buf::Lanes { a: [7; N] });
        // SAFETY: dropped once, and its lanes are plain integers that stay readable.
        unsafe { ManuallyDrop::drop(&mut lanes) };
        lanes.a == [0; N]
    }
    assert!(wiped::<25>() && wiped::<50>() && wiped::<200>());

    let mut ss = SharedSecret(Heap::new(32));
    ss.0.bytes_mut().fill(7);
    ss.zeroize();
    assert_eq!(ss.expose(), [0; 32]);
}

#[test]
fn the_workspace_is_aligned() {
    for len in [63, 64, 1000] {
        let mut heap = Heap::new(len + 64);
        for skip in 0..64 {
            let part = buf::aligned(&mut heap.bytes_mut()[skip..][..len]);
            assert_eq!((part.len(), part.as_ptr().addr() % 64), (len - 63, 0));
        }
    }
}
