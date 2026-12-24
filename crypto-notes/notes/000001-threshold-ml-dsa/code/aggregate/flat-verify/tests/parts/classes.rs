//! One list for each pinned class, for the long runs of prover and verifier.
use crate::kit::*;
use flat_verify::pins::{self, Pin};

/// The most signers that a class takes.
fn most(p: &Pin) -> usize {
    (1 << p.n) - p.slots(0)
}
/// Each class with its form, its system byte, and counts of signers and keys that fill it.
pub fn classes() -> Vec<(Form, u8, usize, usize)> {
    let mut all = Vec::new();
    #[cfg(not(feature = "gf192"))]
    for p in pins::PINS {
        assert_eq!(pins::pin(p.kind(), most(&p)).unwrap().byte, p.byte);
        all.push((Form::Held(p.kind()), p.byte, most(&p), 1 << p.n))
    }
    #[cfg(not(feature = "gf128"))]
    for pins::RegisteredPin { base: p, .. } in pins::REGISTERED {
        assert_eq!(pins::registered(1 << p.n, most(&p)).unwrap().base.byte, p.byte);
        all.push((Form::Registered, p.byte, most(&p), 1 << p.n))
    }
    all
}
/// The file of a class in the folder that FLAT_OBJECTS names.
pub fn file(byte: u8) -> String {
    format!("{}/{CATEGORY}-{byte}.dat", std::env::var("FLAT_OBJECTS").expect("FLAT_OBJECTS names a folder"))
}
