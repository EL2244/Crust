//! Keys and signing on the device (A.1 and A.11 of the standard-parts design).
use crate::{out, Ring, CTX};
use base::{bytes, Dg};
use rows::native::{self, S87};
use rows::stock;
use values::{digest, ks};

pub const ATTEMPTS: u8 = 8;

pub struct Keys {
    pub vk: Vec<u8>,
    sk: Vec<u8>,
    pub kd: Dg,
    pub uw: Dg,
    ck: Dg,
}
impl Keys {
    pub fn new(ring: Ring, seed: &Dg, path: &[u8], tv: &Dg) -> Keys {
        let derive = |tag| ks(&bytes(seed), tag, &[path, &bytes(tv)], 32);
        let xi = derive("xi").try_into().unwrap();
        let (vk, sk) = match ring {
            Ring::Shared => native::keygen(&S87, &xi, Some(&rows::RHO0)),
            _ => stock::keygen(&S87, &xi),
        };
        Keys { kd: ring.key_digest(&vk), vk, sk, uw: digest(&derive("uw")), ck: digest(&derive("ck")) }
    }
    /// rnd = Ks(ck; rnd, kd, image, msg, draw, attempt)
    pub fn rnd(&self, image: &Dg, msg: &Dg, draw: &Dg, attempt: u8) -> [u8; 32] {
        let [kd, image, msg, draw] = [&self.kd, image, msg, draw].map(|x| bytes(x));
        ks(&bytes(&self.ck), "rnd", &[&kd, &image, &msg, &draw, &[attempt]], 32).try_into().unwrap()
    }
    /// A signature under another context, for tests.
    pub fn sign_in(&self, ctx: &[u8], msg: &Dg) -> Vec<u8> {
        stock::sign(&S87, &self.sk, &[0; 32], ctx, &bytes(msg))
    }
    /// Hedged signing in pure mode. It signs again while the signature lies in Out.
    pub fn sign(&self, image: &Dg, msg: &Dg, draw: &Dg) -> Option<Vec<u8>> {
        let attempt = |j| stock::sign(&S87, &self.sk, &self.rnd(image, msg, draw, j), CTX, &bytes(msg));
        (0..ATTEMPTS).map(attempt).find(|s| !out(s))
    }
}
