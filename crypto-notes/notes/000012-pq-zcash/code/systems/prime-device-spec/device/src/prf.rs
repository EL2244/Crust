//! The hash and PRF of devices and wallets: BLAKE3 over a 64-byte block that holds the tag, as for the ledger's `H`.
//! A PRF is the hash with a secret word as its first input. Byte strings carry their lengths.
use prime_ledger::word::{from_bytes, to_bytes, Word};

#[derive(Clone)]
pub struct Hasher(blake3::Hasher);

/// A hasher for the use `tag`. The ledger's tags have a nonzero number in bytes 8 to 15, and these have zero.
pub fn hash(tag: &str) -> Hasher {
    let mut block = [0; 64];
    block[..8].copy_from_slice(b"pq-prime");
    block[16..16 + tag.len()].copy_from_slice(tag.as_bytes());
    let mut h = blake3::Hasher::new();
    h.update(&block);
    Hasher(h)
}

pub fn prf(tag: &str, key: &Word) -> Hasher {
    hash(tag).word(key)
}

/// `H_be` of V6, open for the listed ids.
pub fn blind(k: &Word) -> Hasher {
    let mut h = blake3::Hasher::new();
    h.update(&prime_rows::base::bytes(&prime_rows::gadgets::tagb("be")));
    Hasher(h).word(k)
}

impl Hasher {
    pub fn word(mut self, w: &Word) -> Hasher {
        self.push(w);
        self
    }

    pub fn push(&mut self, w: &Word) {
        self.0.update(&to_bytes(w));
    }

    pub fn int(mut self, n: u64) -> Hasher {
        self.0.update(&n.to_le_bytes());
        self
    }

    pub fn bytes(mut self, b: &[u8]) -> Hasher {
        self.0.update(&(b.len() as u64).to_le_bytes()).update(b);
        self
    }

    pub fn finish(&self) -> Word {
        from_bytes(self.0.finalize().as_bytes())
    }

    pub fn array<const N: usize>(&self) -> [u8; N] {
        let mut out = [0; N];
        self.0.finalize_xof().fill(&mut out);
        out
    }

    /// Adds the output, stretched to the length needed, to `data`.
    pub fn mask(&self, data: &[u8]) -> Vec<u8> {
        let mut out = vec![0; data.len()];
        self.0.finalize_xof().fill(&mut out);
        for (o, d) in out.iter_mut().zip(data) {
            *o ^= d;
        }
        out
    }
}
