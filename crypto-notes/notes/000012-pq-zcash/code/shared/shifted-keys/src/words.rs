//! The ledger's hash on 32-byte words (hashT in lean/shared/recursive-ledger/LedgerRules/ByteHash.lean).
pub type Word = [u8; 32];
pub const ZERO: Word = [0; 32];
/// A network and a chain identifier, which every tag block names.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Chain {
    pub net: u64,
    pub id: Word,
}
pub mod tag {
    pub const OWN: u64 = 1;
    pub const RK: u64 = 13;
    pub const CELL: u64 = 16;
    pub const MSG: u64 = 20;
    pub const TXID: u64 = 21;
    pub const ITEM: u64 = 26;
    pub const RANGE: u64 = 30;
    pub const POLICY: u64 = 192;
    pub const MEMBER: u64 = 193;
    pub const KEYLEAF: u64 = 194;
    pub const LK: u64 = 196;
    pub const SIGNED: u64 = 197;
    pub const KD: u64 = 198;
    pub const DEBT: u64 = 1051;
    pub const OWE: u64 = 1052;
    pub const COV: u64 = 1053;
    pub const TX: u64 = 1057;
}
impl Chain {
    pub fn block(&self, t: u64) -> [u8; 64] {
        let mut b = [0; 64];
        b[..8].copy_from_slice(b"pq-hash\0");
        b[16..24].copy_from_slice(&t.to_le_bytes());
        b[24..32].copy_from_slice(&self.net.to_le_bytes());
        b[32..].copy_from_slice(&self.id);
        b
    }
    /// H_t of byte strings whose lengths are multiples of 32.
    pub fn h(&self, t: u64, parts: &[&[u8]]) -> Word {
        let mut x = blake3::Hasher::new();
        x.update(&self.block(t));
        for p in parts {
            assert!(p.len() % 32 == 0);
            x.update(p);
        }
        *x.finalize().as_bytes()
    }
}
/// A word of four 64-bit numbers.
pub fn nums(a: [u64; 4]) -> Word {
    let mut w = ZERO;
    for i in 0..4 {
        w[8 * i..8 * i + 8].copy_from_slice(&a[i].to_le_bytes())
    }
    w
}
