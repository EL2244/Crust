//! Keys and Sign.
use crate::format::Format;
use crate::hash::*;
use crate::keccak::*;
use crate::program::*;

/// names the account under a seed
#[derive(Clone, Copy)]
pub struct Account {
    pub shared: bool,
    pub alg: u64,
    pub label: Word,
}

/// the child sigma of a master seed
pub fn child(chain: &Chain, master: &Word) -> Word {
    words(&crate::sha256::sha256(&bytes(&[[307, 0, 0, 0], [chain.net, 0, 0, 0], *master].concat()))).try_into().unwrap()
}

fn kmac(chain: &Chain, sigma: &Word, first: u64, id: &Account, more: &[Word]) -> [Word; 2] {
    let m = [&[first][..], &chain.id, &[id.shared as u64, id.alg], &id.label, &more.concat()].concat();
    let w = words(&kmac256(&bytes(sigma), b"pq eo", &bytes(&m), 64));
    [w[..4].try_into().unwrap(), w[4..].try_into().unwrap()]
}

pub fn secret(chain: &Chain, sigma: &Word, id: &Account) -> [Word; 2] {
    kmac(chain, sigma, 0, id, &[])
}

pub fn public(chain: &Chain, sigma: &Word, id: &Account) -> Word {
    chain.hash(TAG_KEY, &secret(chain, sigma, id))
}

pub fn blind(chain: &Chain, alpha: &Word, y: &Word) -> Word {
    chain.hash(TAG_BLIND, &[*alpha, *y])
}

/// What Sign reads beside the key: blinder, request word, message, digest of the signing code, noise.
#[derive(Clone, Copy)]
pub struct Input {
    pub alpha: Word,
    pub omega: Word,
    pub f: Word,
    pub code: Word,
    pub noise: Word,
}

/// the 512-bit key of the masks
pub fn mask_key(fmt: &Format, sigma: &Word, id: &Account, u: &Word, x: &Input) -> [Word; 2] {
    kmac(&fmt.chain, sigma, 1, id, &[fmt.id, x.code, x.noise, *u, x.alpha, x.omega, x.f])
}

/// The blinded key and a key proof, or None if the prover refuses.
pub fn sign(fmt: &Format, sigma: &Word, id: &Account, x: &Input) -> Option<(Word, Vec<u8>)> {
    let a = secret(&fmt.chain, sigma, id);
    let u = blind(&fmt.chain, &x.alpha, &fmt.chain.hash(TAG_KEY, &a));
    Some((u, crate::prove::prove(fmt, &a, &x.alpha, &x.f, &mask_key(fmt, sigma, id, &u, x), &x.omega)?))
}
