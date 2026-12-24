//! The hash B2 (W4, W4a): BLAKE2b with 32-byte outputs. The tag of a use goes into the personalization, and each
//! input is preceded by a byte for its kind. The kind fixes the length, except for byte strings, which carry theirs.
//! A list is hashed on its own, starting with its count, so a reader needs one pass and constant memory.
use crate::word::{from_bytes, to_bytes, Word};

const WORD: u8 = 1;
const UNSIGNED: u8 = 2;
const SIGNED: u8 = 3;
const BYTES: u8 = 4;
const COUNT: u8 = 5;

#[derive(Clone)]
pub struct B2 {
    state: blake2b_simd::State,
    /// Bytes of an open byte string that are still to come.
    open: u64,
}

impl B2 {
    /// A hasher for the use `tag`, of at most 7 bytes.
    pub fn new(tag: &str) -> B2 {
        let mut personal = *b"pq-prime.\0\0\0\0\0\0\0";
        personal[9..9 + tag.len()].copy_from_slice(tag.as_bytes());
        let state = blake2b_simd::Params::new().hash_length(32).personal(&personal).to_state();
        B2 { state, open: 0 }
    }

    /// A hasher for a list of `count` entries.
    pub fn list(tag: &str, count: usize) -> B2 {
        let mut h = B2::new(tag);
        h.item(COUNT, &(count as u64).to_le_bytes());
        h
    }

    fn item(&mut self, kind: u8, data: &[u8]) -> &mut B2 {
        assert_eq!(self.open, 0, "a byte string is still open");
        self.state.update(&[kind]).update(data);
        self
    }

    pub fn word(&mut self, w: &Word) -> &mut B2 {
        self.item(WORD, &to_bytes(w))
    }

    pub fn int(&mut self, n: u64) -> &mut B2 {
        self.item(UNSIGNED, &n.to_le_bytes())
    }

    pub fn signed(&mut self, n: i64) -> &mut B2 {
        self.item(SIGNED, &n.to_le_bytes())
    }

    /// Opens a byte string of `len` bytes, which then arrives through [`B2::piece`].
    pub fn begin_bytes(&mut self, len: usize) -> &mut B2 {
        self.item(BYTES, &(len as u64).to_le_bytes());
        self.open = len as u64;
        self
    }

    pub fn piece(&mut self, data: &[u8]) -> &mut B2 {
        self.open = self.open.checked_sub(data.len() as u64).expect("more bytes than announced");
        self.state.update(data);
        self
    }

    pub fn bytes(&mut self, data: &[u8]) -> &mut B2 {
        self.begin_bytes(data.len()).piece(data)
    }

    pub fn finish(&self) -> Word {
        assert_eq!(self.open, 0, "fewer bytes than announced");
        from_bytes(self.state.finalize().as_bytes().try_into().unwrap())
    }
}

/// The digest of a list of words.
pub fn words(tag: &str, l: &[Word]) -> Word {
    let mut h = B2::list(tag, l.len());
    for w in l {
        h.word(w);
    }
    h.finish()
}

/// The root of a Merkle tree over `leaves`, bound to their number. An odd node moves up unchanged.
pub fn merkle(tag: &str, leaves: &[Word]) -> Word {
    let mut level = leaves.to_vec();
    while level.len() > 1 {
        let node = |p: &[Word]| if p.len() == 2 { B2::new("node").word(&p[0]).word(&p[1]).finish() } else { p[0] };
        level = level.chunks(2).map(node).collect();
    }
    let mut h = B2::list(tag, leaves.len());
    for top in &level {
        h.word(top);
    }
    h.finish()
}
