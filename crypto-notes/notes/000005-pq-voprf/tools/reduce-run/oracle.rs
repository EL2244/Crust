//! Stands in for the sponge: every hash call goes to HOOK.
use crate::params::HW;
use crate::keccak::X4;
use crate::xof::Digest;
use std::sync::OnceLock;
use std::vec::Vec;

pub static HOOK: OnceLock<fn(&[u8]) -> [u64; 17]> = OnceLock::new();

fn ask(m: &[u8]) -> [u64; 17] {
    HOOK.get().unwrap()(m)
}

fn words(w: impl Iterator<Item = u64>) -> [u64; 17] {
    ask(&w.flat_map(u64::to_le_bytes).collect::<Vec<u8>>())
}

pub struct Shake256 {
    m: Vec<u8>,
}

pub struct Shake256Reader {
    s: [u64; 17],
    n: usize,
}

impl Shake256 {
    pub fn new() -> Self {
        Shake256 { m: Vec::new() }
    }
    pub fn absorb(&mut self, data: &[u8]) {
        self.m.extend_from_slice(data);
    }
    pub fn absorb_word(&mut self, w: u64) {
        self.m.extend_from_slice(&w.to_le_bytes());
    }
    pub fn finish(self) -> Shake256Reader {
        Shake256Reader { s: ask(&self.m), n: 0 }
    }
    pub fn block(self) -> [u64; 17] {
        ask(&self.m)
    }
}

impl Shake256Reader {
    pub fn squeeze(&mut self, out: &mut [u8]) {
        for o in out {
            *o = (self.s[self.n / 8] >> (8 * (self.n % 8))) as u8;
            self.n += 1;
        }
    }
}

pub fn hash_block(tag: u64, a: &[u64], b: &[u64]) -> [u64; 17] {
    words([tag].into_iter().chain(a.iter().copied()).chain(b.iter().copied()))
}

pub fn hash4(tag: X4, m: &[X4]) -> [Digest; 4] {
    core::array::from_fn(|l| words([tag[l]].into_iter().chain(m.iter().map(|x| x[l])))[0..HW].try_into().unwrap())
}

pub fn block4(tag: u64, seed: &Digest, sid: X4, ctr: X4) -> [X4; 25] {
    let b: [[u64; 17]; 4] = core::array::from_fn(|l| hash_block(tag, seed, &[sid[l], ctr[l]]));
    core::array::from_fn(|i| core::array::from_fn(|l| if i < 17 { b[l][i] } else { 0 }))
}
