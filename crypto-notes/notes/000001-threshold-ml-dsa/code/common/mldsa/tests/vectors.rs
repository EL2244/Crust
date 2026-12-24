//! The cases of vectors/cases.txt, or of the file that MLDSA_CASES names. vectors/README.md gives the format.
mod common;
use common::{hex, keys};
use mldsa::{PublicKey, Set, SigningKey, Xof, hash};
use std::collections::HashMap;

struct Names(HashMap<String, Vec<u8>>);

impl Names {
    fn bytes(&self, field: &str) -> Vec<u8> {
        match field.strip_prefix('@') {
            Some(name) => self.0[name].clone(),
            None if field == "-" => Vec::new(),
            None => hex(field),
        }
    }
    fn secret(&self, set: Set, field: &str) -> Vec<u8> {
        match field.strip_prefix("s:") {
            Some(seed) => keys(set, &self.bytes(seed).try_into().unwrap()).1,
            None => self.bytes(field),
        }
    }
    fn rnd(&self, field: &str) -> [u8; 32] {
        if field == "-" { [0; 32] } else { self.bytes(field).try_into().unwrap() }
    }
    /// Whether an output, or None for the error value, is the expected one.
    fn meets(&self, got: Option<&[u8]>, want: &str) -> bool {
        match (got, want.strip_prefix('#')) {
            (None, _) => want == "!",
            (Some(_), _) if want == "!" => false,
            (Some(_), _) if want == "*" => true,
            (Some(g), Some(digest)) => Xof::sha3_256().with(g).digest32()[..] == hex(digest),
            (Some(g), None) => g == self.bytes(want),
        }
    }
}

fn oid(n: &str) -> [u8; 11] {
    [6, 9, 0x60, 0x86, 0x48, 1, 0x65, 3, 4, 2, hex(n)[0]]
}

fn output(x: Xof, n: usize) -> Vec<u8> {
    let mut out = vec![0; n];
    x.finish().squeeze(&mut out);
    out
}

fn passes(names: &Names, kind: &str, size: &str, f: &[&str]) -> bool {
    let b = |i: usize| names.bytes(f[i]);
    match kind {
        "sha3" => {
            let x = match size {
                "28" => Xof::sha3_224(),
                "32" => Xof::sha3_256(),
                "48" => Xof::sha3_384(),
                _ => Xof::sha3_512(),
            };
            return names.meets(Some(&output(x.with(&b(0)), size.parse().unwrap())), f[1]);
        }
        "shake" => {
            let x = if size == "128" { Xof::shake128() } else { Xof::shake256() };
            return names.meets(Some(&output(x.with(&b(0)), f[1].parse().unwrap())), f[2]);
        }
        "cshake" => {
            return names
                .meets(Some(&output(Xof::cshake256(&[], &b(0)).with(&b(1)), f[2].parse().unwrap())), f[3]);
        }
        _ => {}
    }
    let set = match size {
        "44" => Set::MlDsa44,
        "65" => Set::MlDsa65,
        _ => Set::MlDsa87,
    };
    let mut sig = vec![0; set.sig_len()];
    let signer = || SigningKey::expand(set, &names.secret(set, f[0])).unwrap();
    let verdict = |v: bool| v == (f[f.len() - 1] == "1");
    let made = match kind {
        "keygen" => {
            let (pk, sk) = keys(set, &b(0).try_into().unwrap());
            return names.meets(Some(&pk), f[1]) && names.meets(Some(&sk), f[2]);
        }
        "verify" => {
            let expanded = PublicKey::expand(set, &b(0)).is_some_and(|k| k.verify(&b(1), &b(2), &b(3)));
            return verdict(expanded) && verdict(mldsa::verify(set, &b(0), &b(1), &b(2), &b(3)));
        }
        "hashverify" => return verdict(mldsa::verify_hashed(set, &b(0), &b(1), &oid(f[2]), &b(3), &b(4))),
        "verifyint" => return verdict(mldsa::verify_internal(set, &b(0), &b(1), &b(2))),
        "verifymu" => {
            let mu: Option<[u8; 64]> = b(1).try_into().ok();
            let key = PublicKey::expand(set, &b(0));
            return verdict(key.zip(mu).is_some_and(|(k, mu)| k.verify_mu(&mu, &b(2))));
        }
        "sign" => mldsa::sign(set, &names.secret(set, f[0]), &b(1), &b(2), &names.rnd(f[3]), &mut sig),
        "hashsign" => signer().sign_hashed(&b(1), &oid(f[2]), &b(3), &names.rnd(f[4]), &mut sig),
        "signint" => {
            let key = signer();
            key.sign_mu(&hash::mu_internal(&key.tr(), &b(1)), &names.rnd(f[2]), &mut sig)
        }
        "signmu" => signer().sign_mu(&b(1).try_into().unwrap(), &names.rnd(f[2]), &mut sig),
        _ => panic!("unknown kind {kind}"),
    };
    names.meets(made.then_some(&sig[..]), f[f.len() - 1])
}

/// The names of the cases that fail, and the count of cases.
fn run(text: &str) -> (Vec<String>, usize) {
    let (mut names, mut failed, mut count) = (Names(HashMap::new()), Vec::new(), 0);
    for line in text.lines().filter(|l| !l.starts_with('#')) {
        let f: Vec<&str> = line.split(' ').collect();
        if f[0] == "key" {
            names.0.insert(f[1].to_string(), hex(f[2]));
        } else {
            count += 1;
            if !passes(&names, f[0], f[1], &f[3..]) {
                failed.push(f[2].to_string());
            }
        }
    }
    (failed, count)
}

fn cases() -> String {
    let path =
        std::env::var("MLDSA_CASES").unwrap_or(format!("{}/vectors/cases.txt", env!("CARGO_MANIFEST_DIR")));
    std::fs::read_to_string(path).unwrap()
}

/// Large frames at optimization level 0 need more stack than a test thread has.
fn roomy<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new().stack_size(16 << 20).spawn(f).unwrap().join().unwrap()
}

#[test]
fn all_vectors_pass() {
    let (failed, count) = roomy(|| run(&cases()));
    println!("{count} cases");
    assert!(count > 100 && failed.is_empty(), "failed: {failed:?}");
}

/// The control: a change of the last character of a case's expected value makes that case fail.
#[test]
fn changed_vectors_fail() {
    let changed: Vec<String> = cases()
        .lines()
        .filter(|l| {
            !l.ends_with('*') && !l.ends_with(" -") && !l.rsplit(' ').next().unwrap().starts_with('@')
        })
        .map(|l| match l.as_bytes()[l.len() - 1] {
            _ if l.starts_with("key ") || l.starts_with('#') => l.to_string(),
            b'!' => format!("{}*", &l[..l.len() - 1]),
            b'0' => format!("{}1", &l[..l.len() - 1]),
            _ => format!("{}0", &l[..l.len() - 1]),
        })
        .collect();
    let (failed, count) = roomy(move || run(&changed.join("\n")));
    assert_eq!(failed.len(), count);
}
