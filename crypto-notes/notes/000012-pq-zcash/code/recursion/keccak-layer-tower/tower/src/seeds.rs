//! The sponge of a seeded hidden layer (Section G), in the variant that grinds the last round with rho.
use crate::{
    bits::*,
    keccak::{self, State, RATE},
    sha::Digest,
    stream::Stream,
    transcript::{GROUND, SAMPLE},
};
use std::sync::atomic::Ordering::Relaxed;

pub const NONCE: usize = 7;
/// the state after the role block and the statement
pub fn start(layer: u8, id: &Digest, statement: &[u8], equations: &[u8], rounds: usize) -> State {
    let mut m = vec![0; RATE];
    (m[0], m[RATE - 1]) = (layer, 0x80);
    for part in [id, statement, equations] {
        m.extend((part.len() as u64).to_le_bytes());
    }
    for part in [id, statement, equations] {
        m.extend(part);
    }
    m.resize(m.len().next_multiple_of(RATE), 0);
    let mut s = [0; 25];
    for b in m.chunks(RATE) {
        keccak::absorb(&mut s, b);
        keccak::permute(&mut s, rounds);
    }
    s
}
/// a round's blocks: the message, zeros, the nonce if there is one, and the byte 0x9F
pub fn blocks(m: &[u8], nonce: Option<u64>) -> Vec<u8> {
    let mut b = m.to_vec();
    let n = nonce.map_or(0, |_| NONCE);
    b.resize((m.len() + n + 1).next_multiple_of(RATE) - n - 1, 0);
    if let Some(x) = nonce {
        b.extend(&x.to_le_bytes()[..NONCE]);
    }
    b.push(0x9f);
    b
}
/// Absorbs a round, with the first nonce that gives g zero bits. Returns the nonce and the first 512 bits of the output.
pub fn absorb(s: &mut State, m: &[u8], g: Option<u32>, rounds: usize) -> (u64, Vec<u8>) {
    let b = blocks(m, g.map(|_| 0));
    for (i, c) in b.chunks(RATE).enumerate() {
        if i > 0 {
            keccak::permute(s, rounds);
        }
        keccak::absorb(s, c);
    }
    let mut nu = 0;
    if let Some(g) = g {
        nu = keccak::search(s, 20, g, rounds);
        GROUND.fetch_add(nu + 1, Relaxed);
        s[20] ^= nu;
    }
    keccak::permute(s, rounds);
    (nu, s[..8].iter().flat_map(|x| x.to_le_bytes()).collect())
}
/// bits g..g + sigma of an output
pub fn seed(out: &[u8], g: u32, sigma: usize) -> Vec<u8> {
    BitReader { bytes: out, at: g as usize }.get_bits(sigma).unwrap()
}
/// the challenge of round i; alpha is a digest of the statement
pub fn expand(layer: u8, i: usize, alpha: &Digest, seed: &[u8], raw: bool) -> Stream {
    let mut c = Stream::new(&[&[SAMPLE, layer, i as u8][..], alpha, seed].concat());
    if raw {
        c.raw = Some(seed.to_vec());
    }
    c
}
