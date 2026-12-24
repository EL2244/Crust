//! An insecure stand-in with short keys and ciphertexts, for tests that run many histories.
use crate::{hash::*, *};
use delivery::Dk;

pub struct Toy;
type T = delivery::Toy;

impl Kem for Toy {
    const NAME: &'static str = "toy";
    const BYTE: u8 = T::ID;
    const EK: usize = T::EK;
    const CT: usize = T::CT;
    type Key = (Dg, Dg);
    fn id() -> &'static [u8; 32] { &[T::ID; 32] }
    fn key(dt: &Dg) -> (Dg, Dg) { (*dt, f(dt, "kem", &[Self::id()])) }
    fn tag(k: &(Dg, Dg), d: &Div) -> Dg { f(&k.0, "sg", &[opt("sg.id", Self::id()), d]) }
    fn addr(k: &(Dg, Dg), d: &Div) -> Vec<u8> { T::addr(&k.1, d, &Self::tag(k, d)) }
    fn accepts(ek: &[u8]) -> bool { ek.len() == Self::EK }
    fn enc(d: &Div, sg: &Dg, ek: &[u8], mu: &Seed, ad: &Dg) -> Vec<u8> { T::enc(d, sg, ek, mu, ad) }
    fn lab(n: &Seed, dx: &[u8; 16], ad: &Dg) -> Div { xor(dx, &T::mask(n, ad)) }
    fn note_key(n: &Seed, ad: &Dg, d: &Div, pk: &Dg) -> Dg { delivery::note_key(n, ad, d, pk) }
    fn dec(k: &(Dg, Dg), ct: &[u8], ad: &Dg) -> Decrypted {
        let (ok, d, n) = T::dec(&k.1, &|d| Self::tag(k, d), ct, ad);
        Decrypted::masked(ok, &d, &n)
    }
    fn fill(r: &Dg) -> Vec<u8> { T::fill(r) }
}
