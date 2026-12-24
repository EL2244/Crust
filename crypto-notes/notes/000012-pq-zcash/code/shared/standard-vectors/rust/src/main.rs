//! Adapters for the programs written in Rust. The argument names the program.
#![allow(dead_code)]
use kem::mlkem::{check_key, MlKem, Own, OwnDk};
use std::io::BufRead;

#[path = "../../../../systems/prime-device-spec/device/src/kem.rs"]
mod prime;
#[path = "../../../signature-rows/mldsa/src/native.rs"]
mod rows;
#[path = "../../../../systems/recursive-design-exchanged-parts/slh-recursion/src/fips205.rs"]
mod recursion;
// What this file takes from its crate.
extern crate self as ledger;
extern crate self as prover;
pub type W = [u64; 4];
pub fn bytes(w: &[W]) -> Vec<u8> {
    w.as_flattened().iter().flat_map(|x| x.to_le_bytes()).collect()
}
pub fn word(b: &[u8]) -> W {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}
pub mod hash {
    pub fn shake256(m: &[u8], n: usize) -> Vec<u8> {
        crate::rows::h(m, n)
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn sealed_cells(op: &str, f: &[Vec<u8>]) -> String {
    match op {
        "kem-keygen" => hex(&Own::keygen(f[0][..].try_into().unwrap()).1),
        "kem-check-ek" => (check_key(&f[0]) as u8).to_string(),
        "kem-encaps" if !check_key(&f[0]) => "reject".into(),
        "kem-encaps" => {
            let (k, c) = Own::encaps(&f[0], f[1][..].try_into().unwrap());
            format!("{} {}", hex(&c), hex(&k))
        }
        "kem-decaps" => hex(&Own::decaps(&OwnDk::from_bytes(&f[0]), f[1][..].try_into().unwrap())),
        _ => hex(&Own::decaps(&Own::keygen(f[0][..].try_into().unwrap()).0, f[1][..].try_into().unwrap())),
    }
}

fn prime_device(op: &str, set: &str, f: &[Vec<u8>]) -> String {
    let kem = prime::Kem::ALL.into_iter().find(|k| k.name().ends_with(set)).unwrap();
    match op {
        "kem-check-ek" => (kem.key_check(&f[0]) as u8).to_string(),
        _ => kem.keys(f[0][..].try_into().unwrap()).decapsulate(&f[1]).map_or("implicit".into(), |k| hex(&k)),
    }
}

/// Key generation, and Verify put together from the pieces that make the witness of the circuit.
fn signature_rows(op: &str, set: &str, form: &str, f: &[Vec<u8>]) -> String {
    let s = if set == "65" { rows::S65 } else { rows::S87 };
    if op == "dsa-keygen" {
        let (pk, sk) = rows::keygen(&s, f[0][..].try_into().unwrap(), None);
        return format!("{} {}", hex(&pk), hex(&sk));
    }
    let Some(g) = rows::sig_decode(&s, &f[4]) else { return "0".into() };
    let key = rows::key(&s, &f[0]);
    let mu = if form == "mu" { f[2].clone() } else { rows::mu(&key.tr, &f[3], &f[2]) };
    let c = rows::ball(s.tau, &rows::h(&g.ct, 272)).unwrap().0;
    let w = rows::wapprox(&key, &g.z, &c).concat();
    let w1: Vec<i64> = w.iter().zip(g.h.concat()).map(|(r, h)| rows::use_hint(h, *r)).collect();
    let short = g.z.concat().iter().all(|z| z.abs() <= s.zmax());
    ((short && rows::h(&[mu, rows::pack(&w1, 4)].concat(), s.ct) == g.ct) as u8).to_string()
}

fn main() {
    let program = std::env::args().nth(1).unwrap();
    for line in std::io::stdin().lock().lines() {
        let line = line.unwrap();
        let w: Vec<&str> = line.split(' ').collect();
        let unhex =
            |s: &&str| (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap_or(0)).collect();
        let f: Vec<Vec<u8>> = w[2..].iter().map(unhex).collect();
        let answer = match &program[..] {
            "sealed-cells" => sealed_cells(w[0], &f),
            "prime-device" => prime_device(w[0], w[1], &f),
            "signature-rows" => signature_rows(w[0], w[1], w.get(3).unwrap_or(&""), &f),
            _ => hex(&bytes(&[recursion::Key::from_seeds(&f[0][..16], &f[0][16..32], &f[0][32..]).vk])),
        };
        println!("{answer}");
    }
}
