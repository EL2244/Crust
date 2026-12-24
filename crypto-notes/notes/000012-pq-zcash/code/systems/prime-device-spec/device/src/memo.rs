//! The format of the memo standard (rules 3 to 6), shared by device, host and reader.
use crate::account::{change_index, Account, Address, KeySet};
use crate::prf::{hash, prf, Hasher};
use prime_ledger::word::{from_bytes, to_bytes, Word, ELAST, ZERO};

pub const EPOCH: u64 = 4096;
pub const HEAD: usize = 33;
/// The bytes of an entry beside its ciphertext and text.
pub const ENTRY: usize = 89;
pub const MIN_TEXT: usize = 16;
pub const MAX_TEXT: usize = 512;
pub const MAX_ENTRIES: usize = 1468;
/// The distance from the tip to the expiry.
pub const LIFE: u64 = 40;

/// What a memo version fixes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Version {
    pub number: u8,
    pub keys: KeySet,
    pub hold: u64,
    pub folded: bool,
}

/// Rule 6: the number `c` of entries.
pub fn count(actions: usize, spends_coin: bool) -> usize {
    actions.saturating_sub(if spends_coin { 4 } else { 5 }).max(1)
}

impl Version {
    pub fn entry_len(&self, text: usize) -> usize {
        self.keys.kem.ciphertext_len() + ENTRY + text
    }

    pub fn memo_len(&self, entries: usize, text: usize) -> usize {
        HEAD + entries * self.entry_len(text)
    }

    /// The text length that a memo's length implies, if any.
    pub fn text_len(&self, memo_len: usize, entries: usize) -> Option<usize> {
        let rest = memo_len.checked_sub(HEAD)?;
        (rest % entries == 0).then_some(rest / entries)?.checked_sub(self.entry_len(0))
    }

    /// M2: the last epoch that an expiry fixes.
    pub fn emax(&self, expiry: u32) -> u64 {
        let anchor = (expiry as u64).saturating_sub(LIFE + self.hold);
        (anchor / EPOCH + !self.folded as u64).min(ELAST - 1)
    }
}

/// Rule 3: the randomness of one plan, from the outgoing key and the nonce `z`.
#[derive(Clone)]
pub struct Coins {
    ok: Word,
    pub z: [u8; 16],
}

/// An entry for a payee, and the randomness of the payee's note.
pub struct Entry {
    pub bytes: Vec<u8>,
    pub rcm: Word,
}

fn seven(v: u64) -> [u8; 7] {
    v.to_le_bytes()[..7].try_into().unwrap()
}

fn number(bytes: &[u8]) -> u64 {
    bytes.iter().rev().fold(0, |n, b| n << 8 | *b as u64)
}

pub fn payee_rcm(r: &Word, v: u64, text: &[u8]) -> Word {
    prf("rcm", r).int(v).bytes(text).finish()
}

impl Coins {
    pub fn new(account: &Account, z: [u8; 16]) -> Coins {
        Coins { ok: account.outgoing(), z }
    }

    fn role(&self, role: &str) -> Hasher {
        prf("plan", &self.ok).bytes(&self.z).bytes(role.as_bytes())
    }

    /// The `i`-th value for a role: `theta`, `k` or `zero`.
    pub fn value(&self, role: &str, i: usize) -> Word {
        self.role(role).int(i as u64).finish()
    }

    pub fn fee_k(&self) -> Word {
        self.role("fee k").finish()
    }

    pub fn fee_rcm(&self) -> Word {
        self.role("fee rcm").finish()
    }

    pub fn change_rcm(&self) -> Word {
        self.role("change rcm").finish()
    }

    /// The index of the record's key.
    pub fn index(&self) -> Word {
        change_index(&self.role("x").finish())
    }

    pub fn mark(&self) -> [u8; 3] {
        self.role("mark").array()
    }

    /// The version, the nonce, the mark and the record.
    pub fn head(&self, version: u8, y: u64, feemax: u64) -> Vec<u8> {
        let record = self.role("record").mask(&[&seven(y)[..], &seven(feemax)[..6]].concat());
        [&[version], &self.z[..], &self.mark(), &record].concat()
    }

    /// The numbers `y` and `feemax` in a memo's head.
    pub fn record(&self, head: &[u8]) -> (u64, u64) {
        let record = self.role("record").mask(&head[20..HEAD]);
        (number(&record[..7]), number(&record[7..]))
    }

    fn r(&self, ct: &[u8]) -> Word {
        self.role("r").bytes(ct).finish()
    }

    /// Rule 5: the entry of the `a`-th payee.
    pub fn entry(&self, keys: KeySet, a: u32, address: &Address, v: u64, text: &[u8]) -> Entry {
        let mu = self.role("mu").int(a as u64).bytes(&address.body).array();
        let (k, ct) = keys.kem.encapsulate(address.ek(), &mu);
        self.seal(&k, ct, address, v, text)
    }

    /// The entry under a shared key and its ciphertext.
    pub fn seal(&self, k: &[u8; 32], ct: Vec<u8>, address: &Address, v: u64, text: &[u8]) -> Entry {
        let (ke, r, pk) = (entry_key(k, &ct, &self.z), self.r(&ct), address.key());
        let mut bytes = ct;
        bytes.extend(selector(&ke));
        bytes.extend(prf("j", &ke).mask(&address.j()));
        bytes.extend(prf("r", &ke).word(&pk).mask(&to_bytes(&r)));
        bytes.extend(prf("box", &r).mask(&[&seven(v)[..], &to_bytes(&pk), text].concat()));
        Entry { bytes, rcm: payee_rcm(&r, v, text) }
    }

    /// The `i`-th filler, with a ciphertext for a throwaway key.
    pub fn filler(&self, keys: KeySet, i: usize, text_len: usize) -> Vec<u8> {
        let key = keys.kem.keys(&self.role("filler key").int(i as u64).array());
        let (_, ct) = keys.kem.encapsulate(&key.ek, &self.role("filler mu").int(i as u64).array());
        [ct, self.role("filler").int(i as u64).mask(&vec![0; ENTRY + text_len])].concat()
    }

    /// The payer's reading of an entry's box.
    pub fn reopen(&self, keys: KeySet, entry: &[u8]) -> Opened {
        let (ct, rest) = entry.split_at(keys.kem.ciphertext_len());
        open_box(&self.r(ct), &rest[50..])
    }
}

pub fn entry_key(k: &[u8; 32], ct: &[u8], z: &[u8; 16]) -> Word {
    prf("ke", &from_bytes(k)).bytes(ct).bytes(z).finish()
}

pub fn selector(ke: &Word) -> [u8; 2] {
    prf("selector", ke).array()
}

/// The content of a box, and the randomness of the note that it describes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opened {
    pub v: u64,
    pub pk: Word,
    pub text: Vec<u8>,
    pub rcm: Word,
}

fn open_box(r: &Word, masked: &[u8]) -> Opened {
    let plain = prf("box", r).mask(masked);
    let (v, text) = (number(&plain[..7]), plain[39..].to_vec());
    Opened { v, pk: from_bytes(plain[7..39].try_into().unwrap()), rcm: payee_rcm(r, v, &text), text }
}

/// The payee's reading of the part of an entry after its ciphertext: first `j`, then the box under a given `pk`.
pub fn unmask_j(ke: &Word, rest: &[u8]) -> [u8; 16] {
    prf("j", ke).mask(&rest[2..18]).try_into().unwrap()
}

pub fn unmask_box(ke: &Word, pk: &Word, rest: &[u8]) -> Opened {
    let r = prf("r", ke).word(pk).mask(&rest[18..50]);
    open_box(&from_bytes(r[..].try_into().unwrap()), &rest[50..])
}

/// M3: the leaf of a payee's entry.
pub fn leaf(pk: &Word, v: u64, rcm: &Word, fp: &Word, text: &[u8]) -> Word {
    hash("entry leaf").word(pk).int(v).word(rcm).word(fp).bytes(text).finish()
}

fn node(left: &Word, right: &Word) -> Word {
    hash("entry node").word(left).word(right).finish()
}

/// The depth of the tree over `c` entries.
pub fn depth(c: usize) -> usize {
    c.next_power_of_two().trailing_zeros() as usize
}

/// The root of the tree of entries, from leaves that arrive one at a time. It holds one word for each level.
#[derive(Default)]
pub struct Root {
    waiting: Vec<Word>,
    count: usize,
}

impl Root {
    pub fn push(&mut self, leaf: Word) {
        let mut x = leaf;
        for _ in 0..self.count.trailing_ones() {
            x = node(&self.waiting.pop().unwrap(), &x);
        }
        self.waiting.push(x);
        self.count += 1;
    }

    /// Fills the tree with zero leaves.
    pub fn finish(mut self) -> Word {
        while !self.count.is_power_of_two() {
            self.push(ZERO);
        }
        self.waiting[0]
    }
}

/// The host's side: all levels of the tree, from which paths are read.
pub struct Tree(Vec<Vec<Word>>);

impl Tree {
    pub fn new(leaves: &[Word]) -> Tree {
        let mut levels = vec![leaves.to_vec()];
        levels[0].resize(leaves.len().next_power_of_two(), ZERO);
        for h in 0..depth(leaves.len()) {
            levels.push(levels[h].chunks(2).map(|p| node(&p[0], &p[1])).collect());
        }
        Tree(levels)
    }

    pub fn path(&self, position: usize) -> Vec<Word> {
        (0..self.0.len() - 1).map(|h| self.0[h][position >> h ^ 1]).collect()
    }
}

/// One step up a path.
pub fn climb(x: &Word, sibling: &Word, right: bool) -> Word {
    if right {
        node(sibling, x)
    } else {
        node(x, sibling)
    }
}
