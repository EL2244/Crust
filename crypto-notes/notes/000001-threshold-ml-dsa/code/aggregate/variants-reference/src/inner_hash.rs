//! The inner hash (tools 2).
use shared::boolean::{RHO, round_constants};
use std::sync::LazyLock;

/// Seven words: a digest, a key or a salt.
pub type Seven = [u64; 7];

/// Keccak-p[1600, 12].
fn p12(mut a: [u64; 25]) -> [u64; 25] {
    static CONSTANTS: LazyLock<[u64; 24]> = LazyLock::new(round_constants);
    for constant in &CONSTANTS[12..] {
        let c: [u64; 5] = core::array::from_fn(|x| a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20]);
        let mut b = [0; 25];
        for l in 0..25 {
            let (x, y) = (l % 5, l / 5);
            let mixed = a[l] ^ c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            b[y + 5 * ((2 * x + 3 * y) % 5)] = mixed.rotate_left(RHO[l] as u32);
        }
        a = core::array::from_fn(|l| b[l] ^ (!b[l - l % 5 + (l + 1) % 5] & b[l - l % 5 + (l + 2) % 5]));
        a[0] ^= constant;
    }
    a
}

/// The calls on words, from the initial state with this length.
fn run(salt: &Seven, words: &[u64], dom: u64, tag: u64, len: usize) -> Seven {
    let mut s = [0; 25];
    s[17..23].copy_from_slice(&salt[..6]);
    (s[23], s[24]) = (tag + (dom << 16) + ((len as u64) << 40), salt[6]);
    for i in 0..words.len().div_ceil(16).max(1) {
        let part = &words[16 * i..words.len().min(16 * i + 16)];
        s[..17].fill(0);
        s[..part.len()].copy_from_slice(part);
        s = p12(s);
    }
    core::array::from_fn(|i| s[i])
}

/// Hash(words, dom, tag).
pub fn hash(salt: &Seven, words: &[u64], dom: u64, tag: u64) -> Seven {
    run(salt, words, dom, tag, words.len())
}

/// HashCounted(words, dom, tag).
pub fn hash_counted(salt: &Seven, words: &[u64], dom: u64, tag: u64) -> Seven {
    run(salt, &[&[words.len() as u64], words].concat(), dom, tag, 0)
}

/// The first seven words, with the low five bits of word 5 cleared.
pub fn cleared(words: &[u64]) -> Seven {
    core::array::from_fn(|i| if i == 5 { words[i] & !31 } else { words[i] })
}
