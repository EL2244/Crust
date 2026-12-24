//! The transparent pool's signature is an ideal one: a log of what each key has signed.
use crate::tx::cat;
use values::b2;
use base::Dg;
use std::collections::HashSet;
use std::sync::{Mutex, OnceLock};

fn log() -> &'static Mutex<HashSet<[Dg; 3]>> {
    static L: OnceLock<Mutex<HashSet<[Dg; 3]>>> = OnceLock::new();
    L.get_or_init(Default::default)
}
pub fn script(key: &Dg) -> Dg { b2("SCXScript", &cat(&[*key])) }
pub fn sign(key: &Dg, m: &Dg) -> Dg {
    let s = b2("SCXSig", &cat(&[*key, *m]));
    log().lock().unwrap().insert([script(key), *m, s]);
    s
}
pub fn verify(script: &Dg, m: &Dg, s: &Dg) -> bool { log().lock().unwrap().contains(&[*script, *m, *s]) }
