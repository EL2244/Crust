//! Announcements, the table of a view and the field of a vote.
use crate::{ext, hash};
use mldsa::wipe::StackWipe;
use zeroize::Zeroize;

/// The length of an encapsulation key, and of a ciphertext.
pub const KEM_BYTES: usize = 1568;
/// The length of an expanded decapsulation key.
pub const DK_BYTES: usize = 3168;

/// The ML-DSA context under which a party signs the 64 bytes of a batch, as a message.
pub const BATCH_CONTEXT: &[u8] = b"own-key-timelock/batch";
/// The bytes of stack that the calls on secrets clear when they end. digest_of leaves this to its caller.
pub(crate) const STACK: usize = 128 * 1024;

/// When the votes of Simplex consensus show the release of a view. A party is keyed if it announced a valid key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rule {
    /// Each vote of the view carries it. All keyed parties have slots, and the threshold is slots - f. The view
    /// opens after slots - 2f honest votes, which can be one.
    InView,
    /// A finalize vote of the view, and a notarize or nullify vote of the next, carry it. The 2f + 1 lowest keyed
    /// parties have slots, and the threshold is f + 1. One early honest release opens the view, so no party may
    /// vote on a view before a certificate of the view before.
    Late,
}

/// The kinds of vote.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Vote {
    /// For a block.
    Notarize,
    /// For skipping the view.
    Nullify,
    /// For a notarized block.
    Finalize,
}

/// The view whose release a vote of this view carries. None means zeros. Views count from 1.
pub fn carried(rule: Rule, vote: Vote, view: u64) -> Option<u64> {
    if rule == Rule::InView || vote == Vote::Finalize {
        Some(view)
    } else if view > 1 {
        Some(view - 1)
    } else {
        None
    }
}

/// What all hashes and signatures of an epoch name.
#[derive(Clone, Copy, Debug)]
pub struct Epoch {
    /// The chain.
    pub chain: [u8; 32],
    /// The number of the epoch.
    pub number: u64,
    /// A digest of the committee's vote keys, which must resist collisions.
    pub committee: [u8; 64],
    /// The number of parties, N.
    pub n: usize,
    /// The rule of release.
    pub rule: Rule,
}

/// A party's key and digest for one view.
#[derive(Clone, Copy, Debug)]
pub struct Entry {
    /// The encapsulation key.
    pub key: [u8; KEM_BYTES],
    /// The digest of the release.
    pub digest: [u8; 32],
}

fn increasing(views: &[u64]) -> bool {
    let count = views.len();
    let mut rises = count > 0;
    for i in 1..count {
        if views[i - 1] >= views[i] {
            rises = false;
        }
    }
    rises
}

impl Epoch {
    pub(crate) fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.chain);
        out.extend_from_slice(&self.number.to_le_bytes());
        out.extend_from_slice(&self.committee);
        out.extend_from_slice(&(self.n as u64).to_le_bytes());
        out.push(if self.rule == Rule::Late { 1 } else { 0 });
        out
    }

    /// cx, the context of a view.
    pub fn context(&self, view: u64) -> [u8; 64] {
        hash::context(&self.encode(), view)
    }

    /// What party j signs under BATCH_CONTEXT to announce items for exactly these views: digests if salt is None,
    /// and else keys. None unless the views increase and each has one item.
    pub fn batch(&self, j: usize, views: &[u64], salt: Option<[u8; 32]>, items: &[u8]) -> Option<[u8; 64]> {
        let size = if salt.is_some() { KEM_BYTES } else { 32 };
        let count = items.len() / size;
        if !increasing(views) || count != views.len() || count * size != items.len() {
            return None;
        }
        let mut out = self.encode();
        out.extend_from_slice(&(j as u64).to_le_bytes());
        match salt {
            None => out.push(0),
            Some(salt) => {
                out.push(1);
                out.extend_from_slice(&salt);
            }
        }
        out.extend_from_slice(&(views.len() as u64).to_le_bytes());
        for i in 0..views.len() {
            out.extend_from_slice(&views[i].to_le_bytes());
        }
        out.extend_from_slice(items);
        Some(hash::batch(&out))
    }
}

/// The release of party j, numbered from 0, from its root of 32 secret uniform bytes. It stays secret until the vote.
pub fn release(root: &[u8; 32], cx: &[u8; 64], j: usize) -> [u8; 32] {
    let _wipe = StackWipe::<STACK>;
    hash::release(root, cx, j as u64)
}

/// The digest of a release, announced before the salt is known.
pub fn digest_of(cx: &[u8; 64], j: usize, r: &[u8; 32]) -> [u8; 32] {
    ct::open(hash::announce(cx, j as u64, r))
}

/// The key of a release, announced once the salt is known.
pub fn key_of(cx: &[u8; 64], salt: &[u8; 32], j: usize, r: &[u8; 32]) -> [u8; KEM_BYTES] {
    let _wipe = StackWipe::<STACK>;
    make_key(cx, salt, j, r)
}

#[inline(never)]
fn make_key(cx: &[u8; 64], salt: &[u8; 32], j: usize, r: &[u8; 32]) -> [u8; KEM_BYTES] {
    let mut seed = hash::seed(cx, salt, j as u64, r);
    let ek = ext::public_key(&seed);
    seed.zeroize();
    ct::open(ek)
}

/// Whether two strings are equal. It reads all bytes, and only the answer becomes public.
pub fn same(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut differ = 0;
    for i in 0..a.len() {
        differ |= a[i] ^ b[i];
    }
    ct::open(differ == 0)
}

/// The table of a view: an entry for each party that has a slot, and the threshold t, with f < t <= slots. Each key
/// in it passed the check of FIPS 203 and is not blank.
pub struct Table {
    pub(crate) cx: [u8; 64],
    pub(crate) salt: [u8; 32],
    pub(crate) entry: Vec<Option<Entry>>,
    pub(crate) slots: usize,
    pub(crate) t: usize,
    pub(crate) d: [u8; 64],
}

fn valid(e: Option<Entry>) -> bool {
    match e {
        Some(e) => ext::valid_key(&e.key),
        None => false,
    }
}

/// The first announced entries whose keys are valid, at most cap of them, and their number.
fn keyed(announced: &[Option<Entry>], cap: usize) -> (Vec<Option<Entry>>, usize) {
    let mut entry = Vec::with_capacity(announced.len());
    let mut slots = 0;
    for j in 0..announced.len() {
        let keep = slots < cap && valid(announced[j]);
        entry.push(if keep { announced[j] } else { None });
        slots += keep as usize;
    }
    (entry, slots)
}

fn push_entry(out: &mut Vec<u8>, e: Option<Entry>) {
    match e {
        None => out.push(0),
        Some(e) => {
            out.push(1);
            out.extend_from_slice(&e.key);
            out.extend_from_slice(&e.digest);
        }
    }
}

/// D, the digest of context, salt, threshold and entries.
fn table_digest(cx: &[u8; 64], salt: &[u8; 32], entry: &[Option<Entry>], t: usize) -> [u8; 64] {
    let mut out = Vec::new();
    out.extend_from_slice(cx);
    out.extend_from_slice(salt);
    out.push(t as u8);
    for j in 0..entry.len() {
        push_entry(&mut out, entry[j]);
    }
    hash::table(&out)
}

impl Table {
    /// The table from the final announcements of all N parties, one place for each. None means that the list has
    /// another length, that N is outside 4 to 128, or that fewer than 2f + 1 parties are keyed. In the last case
    /// nothing is sealed to the view, and the fields that would carry its releases are zero.
    pub fn for_rule(epoch: &Epoch, view: u64, salt: &[u8; 32], announced: &[Option<Entry>]) -> Option<Table> {
        let n = announced.len();
        if n != epoch.n || n < 4 || n > 128 {
            return None;
        }
        let f = (n - 1) / 3;
        let late = epoch.rule == Rule::Late;
        let (entry, slots) = keyed(announced, if late { 2 * f + 1 } else { n });
        if slots < 2 * f + 1 {
            return None;
        }
        let t = if late { f + 1 } else { slots - f };
        let cx = epoch.context(view);
        let d = table_digest(&cx, salt, &entry, t);
        Some(Table { cx, salt: *salt, entry, slots, t, d })
    }

    /// D, which binds context, salt, threshold and entries.
    pub fn digest(&self) -> [u8; 64] {
        self.d
    }

    /// The number of slots.
    pub fn slots(&self) -> usize {
        self.slots
    }

    /// The threshold. A sender under the rule InView refuses a table whose threshold it finds too low.
    pub fn threshold(&self) -> usize {
        self.t
    }

    /// The field of party j's vote, 32 bytes: its release if it has a slot, and else zeros. None means that r fails
    /// the check, and then the party sends nothing.
    pub fn field(&self, j: usize, r: &[u8; 32]) -> Option<[u8; 32]> {
        let _wipe = StackWipe::<STACK>;
        if j >= self.entry.len() {
            None
        } else if self.entry[j].is_none() {
            Some([0; 32])
        } else if self.check_field(j, r) {
            Some(ct::open(*r))
        } else {
            None
        }
    }

    /// The decapsulation key of r, if r meets party j's digest and gives its key.
    pub(crate) fn passes(&self, j: usize, r: &[u8; 32]) -> Option<[u8; DK_BYTES]> {
        let e = self.entry[j]?;
        if !same(&hash::announce(&self.cx, j as u64, r), &e.digest) {
            return None;
        }
        let (ek, dk) = ext::keygen(&hash::seed(&self.cx, &self.salt, j as u64, r));
        if same(&ek, &e.key) { Some(dk) } else { None }
    }

    /// The check of a vote's field. A vote whose field fails is invalid.
    #[inline(never)]
    pub fn check_field(&self, j: usize, field: &[u8; 32]) -> bool {
        if j >= self.entry.len() {
            false
        } else if self.entry[j].is_some() {
            self.passes(j, field).is_some()
        } else {
            same(field, &[0; 32])
        }
    }
}
