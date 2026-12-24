//! D87, the eight-sample set of the diversified KEM, from the C code in `delivery/lwe-diversified-addresses`.
use crate::{hash::*, *};
use std::sync::OnceLock;

pub struct D87;
#[repr(C, align(64))]
struct Secret([u8; 64 + 2 * 8192]);
pub struct Key { dt: Dg, secret: Box<Secret> }

extern "C" {
    fn sc_d87_init(id: *mut u8);
    fn sc_d87_key(k: *mut Secret, dt: *const u8);
    fn sc_d87_addr(ek: *mut u8, k: *const Secret, name: *const u8);
    fn sc_d87_enc(c: *mut u8, name: *const u8, ek: *const u8, mu: *const u8, ad: *const u8) -> i32;
    fn sc_d87_mask(out: *mut u8, x: *const u8, mu: *const u8, ad: *const u8);
    fn sc_d87_trial(name: *mut u8, mu: *mut u8, k: *const Secret, c: *const u8, ad: *const u8) -> i32;
}

impl Kem for D87 {
    const NAME: &'static str = "D87";
    const BYTE: u8 = 0x37;
    const EK: usize = 2464;
    const CT: usize = 2384;
    type Key = Key;

    /// The first call also fills the C code's tables.
    fn id() -> &'static [u8; 32] {
        static ID: OnceLock<[u8; 32]> = OnceLock::new();
        ID.get_or_init(|| { let mut id = [0; 32]; unsafe { sc_d87_init(id.as_mut_ptr()) }; id })
    }
    fn key(dt: &Dg) -> Key {
        ready::<Self>();
        Self::id();
        let mut secret = Box::new(Secret([0; 64 + 2 * 8192]));
        unsafe { sc_d87_key(&mut *secret, by(dt).as_ptr()) };
        Key { dt: *dt, secret }
    }
    fn tag(k: &Key, d: &Div) -> Dg { f(&k.dt, "sg", &[Self::id(), d]) }
    fn addr(k: &Key, d: &Div) -> Vec<u8> {
        ready::<Self>();
        let (mut ek, name) = (vec![0; Self::EK], cat::<48>(&[d, &by(&Self::tag(k, d))]));
        unsafe { sc_d87_addr(ek.as_mut_ptr(), &*k.secret, name.as_ptr()) };
        ek
    }
    fn accepts(ek: &[u8]) -> bool { ready::<Self>(); ek.len() == Self::EK }
    fn seed(mut x: Seed) -> Seed { x[30] &= 127; x[31] = 0; x }
    fn enc(d: &Div, sg: &Dg, ek: &[u8], mu: &Seed, ad: &Dg) -> Vec<u8> {
        assert!(Self::accepts(ek));
        Self::id();
        let (mut c, name) = (vec![0; Self::CT], cat::<48>(&[d, &by(sg)]));
        assert_eq!(unsafe { sc_d87_enc(c.as_mut_ptr(), name.as_ptr(), ek.as_ptr(), mu.as_ptr(), by(ad).as_ptr()) }, 1);
        c
    }
    fn lab(mu: &Seed, dx: &[u8; 16], ad: &Dg) -> Div {
        Self::id();
        let mut d = [0; 16];
        unsafe { sc_d87_mask(d.as_mut_ptr(), dx.as_ptr(), mu.as_ptr(), by(ad).as_ptr()) };
        d
    }
    fn note_key(mu: &Seed, ad: &Dg, d: &Div, pk: &Dg) -> Dg { delivery::note_key(mu, ad, d, pk) }
    fn dec(k: &Key, c: &[u8], ad: &Dg) -> Decrypted {
        assert_eq!(c.len(), Self::CT);
        let (mut name, mut mu) = ([0; 48], [0; 32]);
        let ok = unsafe { sc_d87_trial(name.as_mut_ptr(), mu.as_mut_ptr(), &*k.secret, c.as_ptr(), by(ad).as_ptr()) };
        Decrypted::masked(ok == 1 || !base::on("dk.reenc"), name[..16].try_into().unwrap(), &mu)
    }
    fn fill(r: &Dg) -> Vec<u8> {
        ready::<Self>();
        let mut c = vec![0; Self::CT];
        fo(r, "fill.bytes", &[], &mut c);
        c
    }
    fn self_test() -> bool { selftest::known_answer::<Self>() }
}
