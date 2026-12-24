//! The announcements of an epoch in three stages, and the tables that follow from them. These types are the public
//! way to the scheme: they form the epoch's name, count signed batches alone, and tie each table to its view and rule.
use crate::table::{
    BATCH_CONTEXT, Entry, Epoch, KEM_BYTES, Rule, STACK, Table, Vote, carried, digest_of, key_of, release,
    same,
};
use crate::{Reading, Verdict, hash};
use mldsa::wipe::StackWipe;
use mldsa::{Set, Xof};
use zeroize::Zeroize;

/// The committee, the plan and the digests that count.
struct Plan {
    epoch: Epoch,
    set: Set,
    keys: Vec<Vec<u8>>,
    views: Vec<u64>,
    cutoffs: Cutoffs,
    seeded: bool,
    digests: Vec<Vec<u8>>,
}

/// The planned heights. Digests count above plan and up to digests, and keys above salt and up to keys.
#[derive(Clone, Copy, Debug)]
pub struct Cutoffs {
    /// The height at which the whole plan is final.
    pub plan: u64,
    /// The last height for digests.
    pub digests: u64,
    /// The height at which the salt is final, or the epoch has no tables.
    pub salt: u64,
    /// The last height for keys.
    pub keys: u64,
}

/// The place of a post on the final chain.
#[derive(Clone, Copy, Debug)]
pub struct Place {
    /// The height of its block.
    pub height: u64,
    /// Its number in the block.
    pub index: u64,
}

fn before(a: Place, b: Place) -> bool {
    a.height < b.height || (a.height == b.height && a.index < b.index)
}

/// A place after all posts, for each party.
fn unseen(n: usize) -> Vec<Place> {
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(Place { height: u64::MAX, index: u64::MAX });
    }
    out
}

/// What a party posts: the items, and the 64 bytes that it signs under BATCH_CONTEXT.
pub struct Batch {
    /// One digest or key for each planned view.
    pub items: Vec<u8>,
    /// The message to sign.
    pub message: [u8; 64],
}

/// The digest of the heights, the name of the seed and the vote keys, each after its length.
fn committee(set: Set, cutoffs: Cutoffs, source: &[u8], keys: &[Vec<u8>]) -> [u8; 64] {
    let mut x = Xof::labelled(b"own-key-timelock/committee");
    x.absorb_string(&(set.pk_len() as u64).to_le_bytes());
    x.absorb_string(&cutoffs.plan.to_le_bytes());
    x.absorb_string(&cutoffs.digests.to_le_bytes());
    x.absorb_string(&cutoffs.salt.to_le_bytes());
    x.absorb_string(&cutoffs.keys.to_le_bytes());
    x.absorb_string(source);
    for j in 0..keys.len() {
        x.absorb_string(&keys[j]);
    }
    x.digest64()
}

/// The salt from a seed.
fn salt_of(epoch: &Epoch, seed: &[u8]) -> [u8; 32] {
    let mut x = Xof::labelled(b"own-key-timelock/salt");
    x.absorb_string(&epoch.encode());
    x.absorb_string(seed);
    x.digest32()
}

/// Whether the bytes are all zero, as an erasure leaves them.
fn erased(secret: &[u8]) -> bool {
    let mut seen = 0;
    for i in 0..secret.len() {
        seen |= secret[i];
    }
    ct::open(seen == 0)
}

/// Whether this is no name, or has the length of the name of a seed: source, epoch and view.
fn names_a_seed_or_none(source: &[u8]) -> bool {
    source.is_empty() || source.len() == 48
}

#[inline(never)]
fn put_root(lasting: &[u8; 32], vote_key: &[u8], fresh: &[u8; 32], root: &mut [u8; 32]) {
    let mut x = Xof::labelled(b"own-key-timelock/root");
    x.absorb_string(lasting);
    x.absorb_string(vote_key);
    x.absorb_string(fresh);
    *root = x.digest32();
}

/// Writes a root for a party whose random source may be weak: the hash of a lasting secret, the public vote key that
/// the root serves and fresh bytes, which it erases. The lasting secret has 32 uniform bytes and serves this call and
/// hedged alone. If a secret is all zero, which the hash would hide, it writes zeros, which Digests::batch refuses, and
/// gives false.
#[must_use]
pub fn hashed_root(lasting: &[u8; 32], vote_key: &[u8], fresh: &mut [u8; 32], root: &mut [u8; 32]) -> bool {
    let _wipe = StackWipe::<STACK>;
    let sound = !erased(lasting) && !erased(fresh);
    if sound {
        put_root(lasting, vote_key, fresh, root);
    } else {
        *root = [0; 32];
    }
    fresh.zeroize();
    sound
}

#[inline(never)]
fn put_hedge(name: &[u8], lasting: &[u8; 32], fresh: &[u8; 64], out: &mut [u8; 64]) {
    let mut x = Xof::labelled(b"own-key-timelock/hedge");
    x.absorb_string(name);
    x.absorb_string(lasting);
    x.absorb_string(fresh);
    *out = x.digest64();
}

/// Writes the bytes for Planned::seal of a sender whose random source may be weak: the hash of its name, a lasting
/// secret as for hashed_root and fresh bytes, which it erases. If a secret is all zero, it writes zeros, which seal
/// refuses, and gives false.
#[must_use]
pub fn hedged(name: &[u8], lasting: &[u8; 32], fresh: &mut [u8; 64], out: &mut [u8; 64]) -> bool {
    let _wipe = StackWipe::<STACK>;
    let whole = !erased(lasting) && !erased(fresh);
    if whole {
        put_hedge(name, lasting, fresh, out);
    } else {
        *out = [0; 64];
    }
    fresh.zeroize();
    whole
}

fn nothing(n: usize) -> Vec<Vec<u8>> {
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        out.push(Vec::new());
    }
    out
}

/// The item at place at of a batch.
fn item<const N: usize>(items: &[u8], at: usize) -> [u8; N] {
    let mut out = [0; N];
    out.copy_from_slice(&items[N * at..N * at + N]);
    out
}

impl Plan {
    /// Whether party j signed these items for this epoch, plan and salt.
    fn signed(&self, j: usize, salt: Option<[u8; 32]>, items: &[u8], sig: &[u8]) -> bool {
        if !mldsa::listed::filled(self.set, &self.keys[j]) {
            return false;
        }
        match self.epoch.batch(j, &self.views, salt, items) {
            Some(message) => mldsa::verify(self.set, &self.keys[j], BATCH_CONTEXT, &message, sig),
            None => false,
        }
    }

    /// The digests of a root, which stay secret until a batch holds them.
    #[inline(never)]
    fn digests_of(&self, j: usize, root: &[u8; 32]) -> Vec<u8> {
        let mut out = Vec::with_capacity(32 * self.views.len());
        for at in 0..self.views.len() {
            let cx = self.epoch.context(self.views[at]);
            let mut r = release(root, &cx, j);
            out.extend_from_slice(&hash::announce(&cx, j as u64, &r));
            r.zeroize();
        }
        out
    }

    /// Whether the root gives the digests that count for party j. Those of another root never leave, so they are wiped.
    fn gives_digests(&self, j: usize, root: &[u8; 32]) -> bool {
        let mut own = self.digests_of(j, root);
        let fits = same(&own, &self.digests[j]);
        own.zeroize();
        fits
    }

    #[inline(never)]
    fn keys_of(&self, j: usize, salt: &[u8; 32], root: &[u8; 32]) -> Vec<u8> {
        let mut out = Vec::with_capacity(KEM_BYTES * self.views.len());
        for at in 0..self.views.len() {
            let cx = self.epoch.context(self.views[at]);
            let mut r = release(root, &cx, j);
            out.extend_from_slice(&key_of(&cx, salt, j, &r));
            r.zeroize();
        }
        out
    }
}

/// The first stage, up to the cutoff for digests.
pub struct Digests {
    plan: Plan,
    seen: Vec<Place>,
}

impl Digests {
    /// The board of an epoch, from the vote keys under which the caller checks certificates, in their order. The source
    /// names the seed of the salt in 48 bytes, and is empty under the zero salt. None unless it has one of these lengths
    /// and there are 4 to 128 keys, 1 to 65,536 views that increase from 1 on, and heights that rise (digests and salt
    /// may be equal under the zero salt). A key that does not fit the set, or is blank, never counts.
    pub fn new(
        chain: &[u8; 32],
        number: u64,
        rule: Rule,
        set: Set,
        keys: &[Vec<u8>],
        views: &[u64],
        cutoffs: Cutoffs,
        source: &[u8],
    ) -> Option<Digests> {
        let n = keys.len();
        if n < 4 || n > 128 || views.len() > 1 << 16 {
            return None;
        }
        if cutoffs.plan >= cutoffs.digests || cutoffs.digests > cutoffs.salt || cutoffs.salt >= cutoffs.keys {
            return None;
        }
        if !source.is_empty() && cutoffs.digests == cutoffs.salt {
            return None;
        }
        if !names_a_seed_or_none(source) {
            return None;
        }
        let epoch =
            Epoch { chain: *chain, number, committee: committee(set, cutoffs, source, keys), n, rule };
        epoch.batch(0, views, None, &vec![0; 32 * views.len()])?;
        if views[0] == 0 {
            return None;
        }
        let (seeded, digests) = (!source.is_empty(), nothing(n));
        let plan = Plan { epoch, set, keys: keys.to_vec(), views: views.to_vec(), cutoffs, seeded, digests };
        Some(Digests { plan, seen: unseen(n) })
    }

    /// Party j's batch of digests, from its root of 32 secret uniform bytes. None for a root of zeros.
    pub fn batch(&self, j: usize, root: &[u8; 32]) -> Option<Batch> {
        let _wipe = StackWipe::<STACK>;
        if j >= self.plan.epoch.n || erased(root) {
            return None;
        }
        let items = self.plan.digests_of(j, root);
        ct::open_slice(&items);
        let message = self.plan.epoch.batch(j, &self.plan.views, None, &items)?;
        Some(Batch { items, message })
    }

    /// Takes a batch from this place of the final chain, in any order. True if it is valid, lies above the height of
    /// the plan and at or below the cutoff, and is party j's first such batch so far.
    pub fn take(&mut self, j: usize, at: Place, items: &[u8], sig: &[u8]) -> bool {
        let cutoffs = self.plan.cutoffs;
        if j >= self.plan.epoch.n || at.height <= cutoffs.plan || at.height > cutoffs.digests {
            return false;
        }
        let counts = before(at, self.seen[j]) && self.plan.signed(j, None, items, sig);
        if counts {
            self.plan.digests[j] = items.to_vec();
            self.seen[j] = at;
        }
        counts
    }

    /// The end of this stage, at the height of the salt, with the seed if the plan names one. If it is missing there,
    /// shorter than 24 bytes or all zero, no key counts and the epoch has no tables.
    pub fn close(self, seed: &[u8]) -> Keys {
        let n = self.plan.epoch.n;
        let salt = if !self.plan.seeded {
            Some([0; 32])
        } else if seed.len() >= 24 && !erased(seed) {
            Some(salt_of(&self.plan.epoch, seed))
        } else {
            None
        };
        Keys { plan: self.plan, salt, keys: nothing(n), seen: unseen(n) }
    }
}

/// Why a party posts no keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoKeys {
    /// No digests count for this place, or the epoch has no salt. This reads public data alone and tests no root.
    NotDue,
    /// The root does not give the digests that count. This is a refused load.
    Root,
}

/// The second stage, up to the cutoff for keys.
pub struct Keys {
    plan: Plan,
    salt: Option<[u8; 32]>,
    keys: Vec<Vec<u8>>,
    seen: Vec<Place>,
}

impl Keys {
    /// Party j's batch of keys, if there is a salt and the root gives the digests that count for j.
    pub fn batch(&self, j: usize, root: &[u8; 32]) -> Result<Batch, NoKeys> {
        let _wipe = StackWipe::<STACK>;
        if j >= self.plan.epoch.n || self.plan.digests[j].is_empty() {
            return Err(NoKeys::NotDue);
        }
        let salt = self.salt.ok_or(NoKeys::NotDue)?;
        if !self.plan.gives_digests(j, root) {
            return Err(NoKeys::Root);
        }
        let items = self.plan.keys_of(j, &salt, root);
        match self.plan.epoch.batch(j, &self.plan.views, Some(salt), &items) {
            Some(message) => Ok(Batch { items, message }),
            None => Err(NoKeys::NotDue),
        }
    }

    /// Takes a batch from this place of the final chain, in any order. True if it is valid, lies above the height of
    /// the salt and at or below the cutoff, and is party j's first such batch so far.
    pub fn take(&mut self, j: usize, at: Place, items: &[u8], sig: &[u8]) -> bool {
        let cutoffs = self.plan.cutoffs;
        if j >= self.plan.epoch.n || at.height <= cutoffs.salt || at.height > cutoffs.keys {
            return false;
        }
        let counts =
            self.salt.is_some() && before(at, self.seen[j]) && self.plan.signed(j, self.salt, items, sig);
        if counts {
            self.keys[j] = items.to_vec();
            self.seen[j] = at;
        }
        counts
    }

    fn entry(&self, j: usize, at: usize) -> Option<Entry> {
        let (digests, keys) = (&self.plan.digests[j], &self.keys[j]);
        if digests.is_empty() || keys.is_empty() {
            None
        } else {
            Some(Entry { key: item(keys, at), digest: item(digests, at) })
        }
    }

    fn table(&self, at: usize) -> Option<Planned> {
        let mut announced = Vec::with_capacity(self.plan.epoch.n);
        for j in 0..self.plan.epoch.n {
            announced.push(self.entry(j, at));
        }
        let table = Table::for_rule(&self.plan.epoch, self.plan.views[at], &self.salt?, &announced)?;
        Some(Planned { table, rule: self.plan.epoch.rule })
    }

    /// The cutoff for keys, at which all tables are made.
    pub fn close(self) -> Board {
        let mut tables = Vec::with_capacity(self.plan.views.len());
        for at in 0..self.plan.views.len() {
            tables.push(self.table(at));
        }
        let epoch = self.plan.epoch;
        Board { number: epoch.number, rule: epoch.rule, n: epoch.n, views: self.plan.views, tables }
    }
}

/// The tables of an epoch. Each call but carried names the epoch of its view, and refuses another.
pub struct Board {
    number: u64,
    rule: Rule,
    n: usize,
    views: Vec<u64>,
    tables: Vec<Option<Planned>>,
}

impl Board {
    fn planned(&self, view: u64) -> Option<&Planned> {
        let mut at = 0;
        while at < self.views.len() && self.views[at] != view {
            at += 1;
        }
        if at == self.views.len() {
            return None;
        }
        match &self.tables[at] {
            Some(planned) => Some(planned),
            None => None,
        }
    }

    /// The table of a view. None if the view is not planned, or fewer than 2f + 1 parties are keyed.
    pub fn table(&self, epoch: u64, view: u64) -> Option<&Planned> {
        if epoch == self.number { self.planned(view) } else { None }
    }

    /// The verdict on bytes to a view: that of its table, and a refusal if it has none. None means another epoch.
    pub fn open(
        &self,
        epoch: u64,
        view: u64,
        label: &[u8],
        given: &[Option<[u8; 32]>],
        bytes: &[u8],
        reading: Reading,
    ) -> Option<Verdict> {
        match self.table(epoch, view) {
            Some(planned) => Some(planned.open(label, given, bytes, reading)),
            None if self.number == epoch => Some(Verdict::Refuse),
            None => None,
        }
    }

    /// The view whose release a vote of this kind and view carries.
    pub fn carried(&self, vote: Vote, view: u64) -> Option<u64> {
        carried(self.rule, vote, view)
    }

    fn ridden(&self, vote: Vote, view: u64) -> Option<&Planned> {
        match carried(self.rule, vote, view) {
            Some(u) => self.planned(u),
            None => None,
        }
    }

    /// The field of party j's vote of this kind and view: its release, or zeros where none is due. None means another
    /// epoch or a root that fails the check, and then the party sends nothing. Where check passes on zeros the root
    /// plays no part, so a party need not load it.
    pub fn field(&self, j: usize, root: &[u8; 32], vote: Vote, epoch: u64, view: u64) -> Option<[u8; 32]> {
        let _wipe = StackWipe::<STACK>;
        if epoch != self.number {
            return None;
        }
        match self.ridden(vote, view) {
            Some(planned) => planned.shown(j, root),
            None => {
                if j < self.n {
                    Some([0; 32])
                } else {
                    None
                }
            }
        }
    }

    /// The check of the field in party j's vote of this kind and view. A vote whose field fails is invalid.
    pub fn check(&self, j: usize, vote: Vote, epoch: u64, view: u64, field: &[u8; 32]) -> bool {
        if self.number != epoch {
            return false;
        }
        match self.ridden(vote, view) {
            Some(planned) => planned.table.check_field(j, field),
            None => j < self.n && same(field, &[0; 32]),
        }
    }

    /// Whether the field meets party j's digest. Only such a field may be kept with the result of check.
    pub fn meets(&self, j: usize, vote: Vote, epoch: u64, view: u64, field: &[u8; 32]) -> bool {
        match self.ridden(vote, view) {
            Some(planned) => epoch == self.number && planned.meets(j, field),
            None => false,
        }
    }
}

fn seal_to(table: &Table, label: &[u8], message: &[u8; 32], fresh: &[u8; 64]) -> Vec<u8> {
    crate::seal(table, label, message, fresh)
}

fn open_from(
    table: &Table,
    label: &[u8],
    given: &[Option<[u8; 32]>],
    bytes: &[u8],
    reading: Reading,
) -> Verdict {
    crate::open(table, label, given, bytes, reading)
}

/// The table of one planned view.
pub struct Planned {
    table: Table,
    rule: Rule,
}

impl Planned {
    /// D, which binds context, salt, threshold and entries.
    pub fn digest(&self) -> [u8; 64] {
        self.table.digest()
    }

    /// The number of slots.
    pub fn slots(&self) -> usize {
        self.table.slots()
    }

    /// The threshold t. Under InView the view opens after t - f honest votes. Under Late t is f + 1.
    pub fn threshold(&self) -> usize {
        self.table.threshold()
    }

    #[inline(never)]
    fn shown(&self, j: usize, root: &[u8; 32]) -> Option<[u8; 32]> {
        let mut r = release(root, &self.table.cx, j);
        let field = self.table.field(j, &r);
        r.zeroize();
        field
    }

    fn meets(&self, j: usize, field: &[u8; 32]) -> bool {
        if j >= self.table.entry.len() {
            return false;
        }
        match self.table.entry[j] {
            Some(e) => same(&digest_of(&self.table.cx, j, field), &e.digest),
            None => false,
        }
    }

    /// Seals a message to this view. The label names sender and purpose. The 64 bytes are secret, uniform, used for
    /// one message and then erased. None if they are zeros, or if the rule is InView and the threshold lies below the
    /// least that the sender accepts. This number follows the N of the epoch: f + 1 or less refuses no table, and a
    /// number above N - 2f lets f parties that post no keys stop the sender.
    pub fn seal(&self, label: &[u8], message: &[u8; 32], fresh: &[u8; 64], least: usize) -> Option<Vec<u8>> {
        if self.rule == Rule::InView && self.threshold() < least {
            return None;
        }
        if erased(fresh) { None } else { Some(seal_to(&self.table, label, message, fresh)) }
    }

    /// Opens a sealed message with the fields at hand, `given[j]` for party j. None is given before its vote has left.
    pub fn open(&self, label: &[u8], given: &[Option<[u8; 32]>], bytes: &[u8], reading: Reading) -> Verdict {
        open_from(&self.table, label, given, bytes, reading)
    }
}
