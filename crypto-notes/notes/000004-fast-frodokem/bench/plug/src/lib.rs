//! The operations of the six FrodoKEM sets, through the public interface, for solo, kb and after.
//! Key generation and encapsulation include the system's random source.
#![allow(static_mut_refs)]

use fastfrodo as f;
use std::ffi::{CString, c_char};
use std::hint::black_box;

struct Case {
    alg: &'static f::Algorithm,
    dk: f::DecapsulationKey,
    ek: f::EncapsulationKey,
    ek_bytes: Vec<u8>,
    dk_bytes: Vec<u8>,
    dk_seed: Vec<u8>,
    ct: Vec<u8>,
    bad: Vec<u8>,
}

const OPS: [&str; 9] = [
    "keygen",
    "encaps",
    "decaps",
    "import",
    "import+encaps",
    "decaps-bad",
    "load",
    "load+decaps",
    "seed+decaps",
];
static SETS: [&f::Algorithm; 6] = [
    &f::FRODO_640_AES,
    &f::FRODO_640_SHAKE,
    &f::FRODO_976_AES,
    &f::FRODO_976_SHAKE,
    &f::FRODO_1344_AES,
    &f::FRODO_1344_SHAKE,
];
static mut CASES: Vec<Case> = Vec::new();
static mut NAMES: Vec<CString> = Vec::new();

#[unsafe(no_mangle)]
pub extern "C" fn kb_n() -> i32 {
    (SETS.len() * OPS.len()) as i32
}

#[unsafe(no_mangle)]
pub extern "C" fn kb_name(i: i32) -> *const c_char {
    unsafe { NAMES[i as usize].as_ptr() }
}

/// The first library run in a folder leaves a key, a ciphertext and its secret there. Every later
/// one has to load the key and find the secret, so that all variants compute the same function.
fn agrees_with_first_build(alg: &'static f::Algorithm, dk: &[u8], ct: &[u8], secret: &[u8]) {
    let path = format!("{}.case", alg.name());
    let Ok(case) = std::fs::read(&path) else {
        return std::fs::write(&path, [dk, ct, secret].concat()).unwrap();
    };
    let (dk, rest) = case.split_at(dk.len());
    let (ct, secret) = rest.split_at(ct.len());
    let dk = f::DecapsulationKey::from_bytes(alg, dk).unwrap();
    assert_eq!(dk.decapsulate(ct).unwrap().expose(), secret);
}

#[unsafe(no_mangle)]
pub extern "C" fn kb_setup() {
    for alg in SETS {
        let dk = f::DecapsulationKey::generate(alg).unwrap();
        let ek = dk.encapsulation_key();
        let (ct, secret) = ek.encapsulate().unwrap();
        let ct = ct.as_ref().to_vec();
        assert_eq!(dk.decapsulate(&ct).unwrap().expose(), secret.expose());
        let mut bad = ct.clone();
        bad[100] ^= 1;
        let (ek_bytes, dk_bytes) = (ek.bytes().to_vec(), dk.expose_bytes().to_vec());
        let dk_seed = dk.expose_seed().unwrap().to_vec();
        agrees_with_first_build(alg, &dk_bytes, &ct, secret.expose());
        unsafe {
            NAMES.extend(OPS.map(|op| CString::new(format!("{} {op}", alg.name())).unwrap()));
            CASES.push(Case { alg, dk, ek, ek_bytes, dk_bytes, dk_seed, ct, bad });
        }
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn kb_op(i: i32) {
    let i = i as usize;
    let c = unsafe { &CASES[i / OPS.len()] };
    let import = || f::EncapsulationKey::from_bytes(c.alg, &c.ek_bytes).unwrap();
    let load = || f::DecapsulationKey::from_bytes(c.alg, &c.dk_bytes).unwrap();
    match i % OPS.len() {
        0 => drop(black_box(f::DecapsulationKey::generate(c.alg).unwrap())),
        1 => drop(black_box(c.ek.encapsulate().unwrap())),
        2 => drop(black_box(c.dk.decapsulate(&c.ct).unwrap())),
        3 => drop(black_box(import())),
        4 => drop(black_box(import().encapsulate().unwrap())),
        5 => drop(black_box(c.dk.decapsulate(&c.bad).unwrap())),
        6 => drop(black_box(load())),
        7 => drop(black_box(load().decapsulate(&c.ct).unwrap())),
        _ => {
            let dk = f::DecapsulationKey::from_seed(c.alg, &c.dk_seed).unwrap();
            drop(black_box(dk.decapsulate(&c.ct).unwrap()));
        }
    }
}
