//! The ledger of the recursive design: its hashes, keys, bundles and consensus rules, and the witnesses of its circuits.
//! Names and byte formats follow the Lean model in `lean/shared/recursive-ledger`.

pub mod bundle;
pub mod cache;
pub mod chain;
pub mod fixture;
pub mod join;
pub mod keys;
pub mod net;
pub mod prim;
pub mod scenario;
pub mod signer;
pub mod stamp;
pub mod wire;
pub mod witness;

/// A word: 32 bytes as four little-endian limbs.
pub type W = [u64; 4];
pub const Z: W = [0; 4];
pub type Path = Vec<(bool, W)>;

pub fn num(a: u64) -> W {
    [a, 0, 0, 0]
}
pub fn num2(a: u64, b: u64) -> W {
    [a, b, 0, 0]
}
/// Words compare as integers.
pub fn cmp(a: &W, b: &W) -> std::cmp::Ordering {
    a.iter().rev().cmp(b.iter().rev())
}
pub fn bytes(w: &[W]) -> Vec<u8> {
    w.as_flattened().iter().flat_map(|x| x.to_le_bytes()).collect()
}
/// The word of up to 32 bytes, padded with zeros.
pub fn word(b: &[u8]) -> W {
    let mut x = [0u8; 32];
    x[..b.len()].copy_from_slice(b);
    std::array::from_fn(|i| u64::from_le_bytes(x[8 * i..8 * i + 8].try_into().unwrap()))
}

/// Random words: keyed BLAKE3 in counter mode.
pub struct Rng(W, u64);
impl Rng {
    pub fn seeded(seed: u64) -> Rng {
        Rng([seed, 0x676e72, 0, 0], 0)
    }
    pub fn keyed(key: W) -> Rng {
        Rng(key, 0)
    }
    pub fn word(&mut self) -> W {
        self.1 += 1;
        prim::compress(&self.0, &num(self.1), &Z, 0, 8, 27)
    }
    pub fn below(&mut self, n: u64) -> u64 {
        self.word()[0] % n
    }
}
