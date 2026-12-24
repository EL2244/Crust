//! L34, the Gaussian set of the diversified KEM, from the cell prototype's delivery crate.
use crate::{hash::*, *};
use delivery::{l34, Dk};

pub struct L34;
pub struct Key { dt: Dg, sk: l34::Sk }

impl Kem for L34 {
    const NAME: &'static str = "L34";
    const BYTE: u8 = l34::ID;
    const EK: usize = l34::EK;
    const CT: usize = l34::LC + 16;
    type Key = Key;
    fn id() -> &'static [u8; 32] { l34::L34::hid().try_into().unwrap() }
    fn key(dt: &Dg) -> Key { Key { dt: *dt, sk: l34::L34::key(&f(dt, "kem", &[Self::id()])) } }
    fn tag(k: &Key, d: &Div) -> Dg { f(&k.dt, "sg", &[opt("sg.id", Self::id()), d]) }
    fn addr(k: &Key, d: &Div) -> Vec<u8> { l34::L34::addr(&k.sk, d, &Self::tag(k, d)) }
    fn accepts(ek: &[u8]) -> bool { ready::<Self>(); ek.len() == Self::EK }
    fn seed(x: Seed) -> Seed { l34::L34::seed(x) }
    fn canonical(mu: &Seed) -> bool { l34::L34::canon(mu) }
    fn enc(d: &Div, sg: &Dg, ek: &[u8], mu: &Seed, ad: &Dg) -> Vec<u8> {
        assert!(Self::canonical(mu));
        l34::L34::enc(d, sg, ek, mu, ad)
    }
    fn lab(n: &Seed, dx: &[u8; 16], ad: &Dg) -> Div { xor(dx, &l34::L34::mask(n, ad)) }
    fn note_key(n: &Seed, ad: &Dg, d: &Div, pk: &Dg) -> Dg { delivery::note_key(n, ad, d, pk) }
    fn dec(k: &Key, ct: &[u8], ad: &Dg) -> Decrypted {
        let (ok, d, n) = l34::L34::dec(&k.sk, &|d| Self::tag(k, d), ct, ad);
        Decrypted::masked(ok, &d, &n)
    }
    fn fill(r: &Dg) -> Vec<u8> { l34::L34::fill(r) }
    fn self_test() -> bool { l34::self_test().is_ok() }
}
