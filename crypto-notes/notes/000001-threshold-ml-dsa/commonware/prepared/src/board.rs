//! The chain as the log of a session. The board after a block is a function of the chain.
//!
//! A session goes in rounds, and each member posts once in a round. Blocks hold signed digests of
//! posts and signed receipts for them, so no vote waits for data. Deadlines are heights.

use crate::posts;
use bytes::Bytes;
use std::sync::Arc;
use varve::{
    Identity, Plan, Setup, Step,
    field::packed_len,
    open::columns,
    setup::{COIN, TAIL, WIDTH},
    wire::{CAPSULE, DIGEST, Digest, SIGNATURE, VERIFYING},
};
use varve_keys::{Step as KeyStep, ring::VECTOR, secret};

/// The context string of entries, which a member's lasting session key signs.
pub const CONTEXT: &[u8] = b"simplex-prepared/entry";
/// Room for one signature or key of a session, with its length.
const LARGE: usize = 4700;
/// Room for the blinding values of one sharing.
const BLIND: usize = 64;

/// The most skipped views whose seeds a block repeats.
pub const SKIPPED: u64 = 16;

/// The bytes of a table's cover.
pub(crate) const COVER: usize = 4 * DIGEST + 32 + COIN / 2 * 3;
/// The most entries in a block.
pub const ENTRIES: usize = 1024;

/// A set of parties, with party j at bit j - 1.
pub type Parties = u128;

/// The set that holds party j alone.
pub const fn only(j: u16) -> Parties {
    1 << (j - 1)
}

/// The parties of a set, rising.
pub fn each(set: Parties) -> impl Iterator<Item = u16> {
    (1..=128).filter(move |j| set & only(*j) != 0)
}

/// The bytes of one slice of a list of values.
fn spread(f: usize, values: usize) -> usize {
    packed_len(columns(f, values))
}

/// The most bytes of one part of a post of this step.
pub fn max_part(setup: &Setup, step: u8) -> usize {
    let (plan, f) = (&setup.plan, setup.f);
    if step == Step::Deal as u8 {
        CAPSULE + packed_len(plan.pairs_len() + COIN + BLIND)
    } else if step == Step::Spread as u8 {
        spread(f, WIDTH * setup.n * plan.rows() + f * plan.pad_at(plan.rows() + 1))
    } else if step == KeyStep::Deal as u8 {
        let drawn = (plan.count * (secret::SQUARES + secret::DIGITS)).div_ceil(setup.t - f);
        CAPSULE + 2 * packed_len(drawn + BLIND)
    } else if step == KeyStep::Spread as u8 {
        spread(f, plan.count * secret::SQUARES)
    } else if step == KeyStep::SpreadKeys as u8 {
        spread(f, plan.count * (VECTOR + TAIL))
    } else {
        0
    }
}

/// The most bytes of the body of a head.
fn max_body(setup: &Setup, step: u8) -> usize {
    let (plan, f) = (&setup.plan, setup.f);
    if step == Step::Join as u8 {
        CAPSULE + 2 * LARGE
    } else if step == Step::Answer as u8 {
        f * (DIGEST + max_part(setup, Step::Deal as u8))
    } else if step == Step::File as u8 {
        f * (CAPSULE + packed_len(plan.pairs_len()))
    } else if step == Step::Spread as u8 {
        packed_len(WIDTH * plan.rows() * f)
    } else if step == Step::Gather as u8 {
        max_part(setup, Step::Spread as u8)
    } else if step == KeyStep::Gather as u8 {
        DIGEST + max_part(setup, KeyStep::Spread as u8)
    } else if step == KeyStep::Digits as u8 {
        packed_len(plan.count * secret::DIGITS)
    } else if step == KeyStep::GatherKeys as u8 {
        max_part(setup, KeyStep::SpreadKeys as u8)
    } else {
        // Keys, statements, random sums and the coin.
        CAPSULE + packed_len(3 * setup.n * BLIND)
    }
}

/// The most bytes of the signed head of a post of this step.
pub fn max_head(setup: &Setup, step: u8) -> usize {
    8 + DIGEST * setup.n + max_body(setup, step) + LARGE
}

/// The most bytes of a table of `size` bytes with its join list.
pub fn max_stored(setup: &Setup, size: u32) -> usize {
    size as usize + 4 + setup.n * (1 + CAPSULE + 2 * VERIFYING)
}

/// Whether each reader must get its part of such a post. Other parts are decoded through errors.
fn bound(step: u8) -> bool {
    step == Step::Deal as u8 || step == KeyStep::Deal as u8 || step == KeyStep::Spread as u8
}

/// A post, named by the digest of its signed head.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Post {
    /// The step.
    pub step: u8,
    /// The bytes of the head.
    pub size: u32,
    /// The digest of the head.
    pub digest: Digest,
}

/// A post with what the chain says on its data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    /// The post.
    pub post: Post,
    /// The readers that hold the head.
    pub heads: Parties,
    /// The readers to whom the sender owes a part.
    pub owed: Parties,
    /// The bytes and the digest of the bundle of these parts.
    pub show: Option<(u32, Digest)>,
    /// The readers that hold the bundle.
    pub bundles: Parties,
}

/// The posts that count in a round, by party.
pub type Counted = Arc<Vec<Option<Place>>>;

/// What a block may carry for a session.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Entry {
    /// A member's post in a round.
    Post { round: u16, sender: u16, post: Post, signature: Bytes },
    /// A member holds the heads of these senders, and its parts from those.
    Heads { round: u16, reader: u16, heads: Parties, parts: Parties, signature: Bytes },
    /// A member names the bundle of the parts that it owes.
    Show { round: u16, sender: u16, size: u32, digest: Digest, signature: Bytes },
    /// A member holds the bundles of these senders.
    Bundles { round: u16, reader: u16, bundles: Parties, signature: Bytes },
    /// The root of the table, or then of the keys, with the signatures of a quorum. A table comes
    /// with its cover, which gives its size.
    Root { root: Digest, cover: Bytes, proof: Bytes },
}

/// The kind, the round and the signer of an entry.
fn named(out: &mut Vec<u8>, kind: u8, round: u16, j: u16) {
    out.push(kind);
    out.extend_from_slice(&round.to_be_bytes());
    out.extend_from_slice(&j.to_be_bytes());
}

/// The bytes of a string of this length with the length before it, at seven bits a byte.
fn counted(len: usize) -> usize {
    let (mut bytes, mut rest) = (1, len >> 7);
    while rest > 0 {
        bytes += 1;
        rest >>= 7;
    }
    bytes + len
}

impl Entry {
    /// The round, the stage and the signer. A root has none.
    pub fn place(&self) -> Option<(u16, Stage, u16)> {
        match self {
            Entry::Post { round, sender, .. } => Some((*round, Stage::Posts, *sender)),
            Entry::Heads { round, reader, .. } => Some((*round, Stage::Heads, *reader)),
            Entry::Show { round, sender, .. } => Some((*round, Stage::Shows, *sender)),
            Entry::Bundles { round, reader, .. } => Some((*round, Stage::Bundles, *reader)),
            Entry::Root { .. } => None,
        }
    }

    /// All fields but the signature and the cover.
    pub(crate) fn fields(&self, out: &mut Vec<u8>) {
        match self {
            Entry::Post { round, sender, post, .. } => {
                named(out, 0, *round, *sender);
                out.push(post.step);
                out.extend_from_slice(&post.size.to_be_bytes());
                out.extend_from_slice(&post.digest);
            }
            Entry::Heads { round, reader, heads, parts, .. } => {
                named(out, 1, *round, *reader);
                out.extend_from_slice(&heads.to_le_bytes());
                out.extend_from_slice(&parts.to_le_bytes());
            }
            Entry::Show { round, sender, size, digest, .. } => {
                named(out, 2, *round, *sender);
                out.extend_from_slice(&size.to_be_bytes());
                out.extend_from_slice(digest);
            }
            Entry::Bundles { round, reader, bundles, .. } => {
                named(out, 3, *round, *reader);
                out.extend_from_slice(&bundles.to_le_bytes());
            }
            Entry::Root { root, .. } => {
                out.push(4);
                out.extend_from_slice(root);
            }
        }
    }

    /// The bytes of the encoding.
    pub fn size(&self) -> usize {
        let fields = match self {
            Entry::Post { .. } => 10 + DIGEST,
            Entry::Heads { .. } => 37,
            Entry::Show { .. } => 9 + DIGEST,
            Entry::Bundles { .. } => 21,
            Entry::Root { cover, .. } => 1 + DIGEST + counted(cover.len()),
        };
        fields + counted(self.signature().len())
    }

    pub(crate) fn signature(&self) -> &Bytes {
        match self {
            Entry::Post { signature, .. }
            | Entry::Heads { signature, .. }
            | Entry::Show { signature, .. }
            | Entry::Bundles { signature, .. }
            | Entry::Root { proof: signature, .. } => signature,
        }
    }

    /// The signer and what it signs.
    pub fn signed(&self, setup: &Setup) -> Option<(u16, Vec<u8>)> {
        let (_, _, j) = self.place()?;
        let mut message = setup.sid.to_vec();
        self.fields(&mut message);
        Some((j, message))
    }

    /// The entry under the signature of its signer.
    pub fn sign(self, setup: &Setup, identity: &Identity, coins: &[u8; 32]) -> Option<Entry> {
        let (_, message) = self.signed(setup)?;
        let signature = Bytes::from(identity.sign(CONTEXT, &message, coins)?);
        match self {
            Entry::Post { round, sender, post, .. } => Some(Entry::Post { round, sender, post, signature }),
            Entry::Heads { round, reader, heads, parts, .. } => {
                Some(Entry::Heads { round, reader, heads, parts, signature })
            }
            Entry::Show { round, sender, size, digest, .. } => {
                Some(Entry::Show { round, sender, size, digest, signature })
            }
            Entry::Bundles { round, reader, bundles, .. } => {
                Some(Entry::Bundles { round, reader, bundles, signature })
            }
            Entry::Root { .. } => None,
        }
    }

    /// Whether the signature passes. A root is tested where it is applied.
    pub fn authentic(&self, setup: &Setup) -> bool {
        match self.signed(setup) {
            Some((j, message)) => setup.keys.signed(j, CONTEXT, &message, self.signature()),
            None => true,
        }
    }
}

/// The roots that the chain has named for one epoch.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Roots {
    /// The table.
    pub table: Option<Digest>,
    /// Its bytes.
    pub size: u32,
    /// The keys of the timelock.
    pub keys: Option<Digest>,
}

/// The head of a block's payload.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Record {
    /// The view in which the block was first proposed.
    pub view: u64,
    /// The view of its parent.
    pub parent: u64,
    /// The seeds of the views that [`Record::views`] names, where these have seeds.
    pub seeds: Vec<[u8; 32]>,
    /// On the last block of an epoch, the roots for the next one.
    pub next: Roots,
    /// The entries.
    pub entries: Vec<Entry>,
}

impl Record {
    /// The parent's view, and the views that were skipped since, up to a bound.
    pub fn views(&self) -> Vec<u64> {
        let mut views = vec![self.parent];
        let (next, oldest) = (self.parent + 1, self.view.saturating_sub(SKIPPED));
        for view in (if next > oldest { next } else { oldest })..self.view {
            views.push(view);
        }
        views
    }

    /// Those of these views that have a row in the table.
    pub fn seeded(&self, plan: &Plan) -> Vec<u64> {
        let (views, mut seeded) = (self.views(), Vec::new());
        for i in 0..views.len() {
            if plan.row(views[i]).is_some() {
                seeded.push(views[i]);
            }
        }
        seeded
    }

    /// Whether the record shows the views and seeds that are due.
    pub fn shows(&self, due: &Record) -> bool {
        self.view == due.view && self.parent == due.parent && self.seeds == due.seeds
    }
}

/// The stage of a round.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Stage {
    /// Posts come in.
    Posts,
    /// Readers say which heads and parts they hold.
    Heads,
    /// Senders name the bundles of the parts that they owe.
    Shows,
    /// Readers say which bundles they hold.
    Bundles,
}

/// A test of a post on the board.
#[derive(Clone, Copy)]
enum Test {
    Any,
    Bound,
    Parted,
    HeadLacks,
    Stands,
    Owes,
    Unshown,
    Shown,
    BundleLacks,
    Counts,
}

/// What ends a block: the stage goes on, another begins, or the round closes.
enum Next {
    Wait,
    Enter(Stage),
    Close,
}

/// The place of the sender with this bit after a receipt for heads, which lacks the parts of some senders.
fn read(
    at: Option<Place>,
    sender: Parties,
    reader: Parties,
    heads: Parties,
    lacks: Parties,
) -> Option<Place> {
    let mut at = at?;
    if heads & sender != 0 {
        at.heads |= reader;
    }
    if lacks & sender != 0 {
        at.owed |= reader;
    }
    Some(at)
}

/// The same after a receipt for bundles.
fn read_late(at: Option<Place>, sender: Parties, reader: Parties, bundles: Parties) -> Option<Place> {
    let mut at = at?;
    if bundles & sender != 0 {
        at.bundles |= reader;
    }
    Some(at)
}

/// The posts of the parties in the set.
fn among(posts: &[Option<Place>], set: Parties) -> Vec<Option<Place>> {
    let mut out = Vec::with_capacity(posts.len());
    for i in 0..posts.len() {
        out.push(if set & only(i as u16 + 1) != 0 { posts[i] } else { None });
    }
    out
}

/// A session, as far as the chain has come.
#[derive(Clone)]
pub struct Session {
    /// The committee and the plan.
    pub setup: Arc<Setup>,
    /// The round, from 1.
    pub round: u16,
    /// Its stage.
    pub stage: Stage,
    /// The height at which the stage began.
    pub since: u64,
    /// The parties whose joins counted, or all parties in the first round.
    pub participants: Parties,
    /// The step of each party's last post.
    pub(crate) steps: Vec<u8>,
    /// The posts of this round. Those that do not stand leave when the stage of heads ends.
    pub posts: Vec<Option<Place>>,
    /// The readers whose receipts this stage holds.
    pub readers: Parties,
    /// The round that opened when the table was named.
    pub named: u16,
    /// The roots named so far.
    pub roots: Roots,
    /// The posts that count, if this block closed the round before.
    pub closed: Option<Counted>,
}

impl Session {
    /// The session that opens at this height.
    pub fn open(setup: Arc<Setup>, height: u64) -> Self {
        let n = setup.n;
        Session {
            setup,
            round: 1,
            stage: Stage::Posts,
            since: height,
            participants: Parties::MAX >> (128 - n),
            steps: vec![0; n],
            posts: vec![None; n],
            readers: 0,
            named: 0,
            roots: Roots::default(),
            closed: None,
        }
    }

    /// Whether nothing is left to make.
    pub fn done(&self) -> bool {
        self.roots.keys.is_some() || (self.roots.table.is_some() && self.setup.plan.count == 0)
    }

    /// Whether j is a participant.
    pub fn listed(&self, j: u16) -> bool {
        j >= 1 && usize::from(j) <= self.setup.n && self.participants & only(j) != 0
    }

    /// The post of party j in this round.
    pub fn post(&self, j: u16) -> Option<&Place> {
        if j == 0 || usize::from(j) > self.posts.len() {
            None
        } else {
            self.posts[usize::from(j) - 1].as_ref()
        }
    }

    fn passes(&self, test: Test, at: &Place) -> bool {
        match test {
            Test::Any => true,
            Test::Bound => bound(at.post.step),
            Test::Parted => max_part(&self.setup, at.post.step) > 0,
            Test::HeadLacks => !self.held(at.heads),
            Test::Stands => self.held(at.heads) && at.owed.count_ones() as usize <= self.setup.f,
            Test::Owes => at.owed != 0,
            Test::Unshown => at.owed != 0 && at.show.is_none(),
            Test::Shown => at.show.is_some(),
            Test::BundleLacks => at.show.is_some() && !self.held(at.bundles),
            Test::Counts => at.owed == 0 || self.held(at.bundles),
        }
    }

    /// The senders whose posts pass the test.
    fn those(&self, test: Test) -> Parties {
        let mut set = 0;
        for i in 0..self.posts.len() {
            if let Some(at) = &self.posts[i]
                && self.passes(test, at)
            {
                set |= only(i as u16 + 1);
            }
        }
        set
    }

    /// The senders whose posts count only with all their parts. There are none unless an honest
    /// party is among them.
    pub fn bound(&self) -> Parties {
        let bound = self.those(Test::Bound);
        if bound.count_ones() as usize > self.setup.f { bound } else { 0 }
    }

    fn held(&self, readers: Parties) -> bool {
        readers.count_ones() as usize >= self.setup.t
    }

    /// Steps rise, so a party posts each long kind once, and a session skips at most the steps of
    /// answers and files. A new batch of keys starts again.
    fn follows(&self, round: u16, sender: u16, step: u8) -> bool {
        let last = self.steps[usize::from(sender) - 1];
        let (join, wide) = (KeyStep::Join as u8, u16::from(step));
        if self.roots.table.is_some() {
            step == join || (step > last && step > join && step < KeyStep::Show as u8)
        } else if round <= Step::State as u16 {
            wide == round
        } else {
            step > last && step < Step::Show as u8 && wide >= round && wide - 2 <= round
        }
    }

    /// Whether the sender owes parts, has not shown their bundle, and names a size within their bound.
    fn owes(&self, sender: u16, size: u32) -> bool {
        match self.post(sender) {
            Some(at) => {
                let most = at.owed.count_ones() as usize * (4 + max_part(&self.setup, at.post.step));
                at.owed != 0 && at.show.is_none() && size as usize <= most
            }
            None => false,
        }
    }

    /// Whether the place that the entry would fill is open. No signature is read.
    pub fn admits(&self, entry: &Entry) -> bool {
        if let Some((round, stage, j)) = entry.place()
            && (round != self.round || stage != self.stage || !self.listed(j))
        {
            return false;
        }
        if self.done() {
            return false;
        }
        match entry {
            Entry::Post { round, sender, post, .. } => {
                self.post(*sender).is_none()
                    && self.follows(*round, *sender, post.step)
                    && post.size as usize <= max_head(&self.setup, post.step)
            }
            Entry::Heads { reader, heads, parts, .. } => {
                self.readers & only(*reader) == 0
                    && *heads & !self.those(Test::Any) == 0
                    && *parts & !(*heads & self.bound()) == 0
            }
            Entry::Show { sender, size, .. } => self.owes(*sender, *size),
            Entry::Bundles { reader, bundles, .. } => {
                self.readers & only(*reader) == 0 && *bundles & !self.those(Test::Shown) == 0
            }
            Entry::Root { root, .. } => self.roots.table != Some(*root),
        }
    }

    /// Whether party j may make this post in a round to come.
    fn fits(&self, round: u16, j: u16, post: &Post) -> bool {
        let joins =
            post.step == KeyStep::Join as u8 && self.setup.plan.count > 0 && round > Step::Coin as u16;
        let posted = self.stage != Stage::Posts || self.post(j).is_some();
        (joins || (posted && self.follows(round, j, post.step)))
            && post.size as usize <= max_head(&self.setup, post.step)
    }

    /// Whether the entry belongs to a later stage or to the next round.
    fn ahead(&self, entry: &Entry) -> bool {
        let Some((round, stage, j)) = entry.place() else { return false };
        let later = round > self.round || (round == self.round && stage as u8 > self.stage as u8);
        if !later || round - self.round > 1 || !self.listed(j) || self.done() {
            return false;
        }
        match entry {
            Entry::Post { post, .. } => self.fits(round, j, post),
            _ => true,
        }
    }

    /// Whether the entry may count now, in a later stage or in the next round. A root opens that
    /// round with the joins for keys.
    pub fn awaits(&self, entry: &Entry) -> bool {
        self.ahead(entry) || self.admits(entry)
    }

    /// Takes the root of the table, or then of the keys, if a quorum has signed it.
    fn name(&mut self, root: &Digest, cover: &[u8], proof: &[u8]) -> bool {
        if let Some(table) = self.roots.table {
            if !cover.is_empty() || !varve_keys::certified(&self.setup, &table, root, proof) {
                return false;
            }
            self.roots.keys = Some(*root);
            return true;
        }
        let Some(size) = posts::table_size(&self.setup, root, cover) else { return false };
        if !varve::certified(&self.setup, root, proof) {
            return false;
        }
        (self.roots.table, self.roots.size) = (Some(*root), size as u32);
        self.named = self.round.saturating_add(1);
        true
    }

    fn heads(&mut self, reader: u16, heads: Parties, parts: Parties) {
        let lacks = self.bound() & !parts;
        self.readers |= only(reader);
        for i in 0..self.posts.len() {
            self.posts[i] = read(self.posts[i], only(i as u16 + 1), only(reader), heads, lacks);
        }
    }

    fn show(&mut self, sender: u16, size: u32, digest: &Digest) {
        if let Some(at) = self.posts[usize::from(sender) - 1] {
            self.posts[usize::from(sender) - 1] = Some(Place { show: Some((size, *digest)), ..at });
        }
    }

    fn bundles(&mut self, reader: u16, bundles: Parties) {
        self.readers |= only(reader);
        for i in 0..self.posts.len() {
            self.posts[i] = read_late(self.posts[i], only(i as u16 + 1), only(reader), bundles);
        }
    }

    /// Takes the entry if it counts at this height.
    pub fn apply(&mut self, height: u64, entry: &Entry) -> bool {
        if !self.admits(entry) || !entry.authentic(&self.setup) {
            return false;
        }
        match entry {
            Entry::Post { sender, post, .. } => {
                let place = Place { post: *post, heads: 0, owed: 0, show: None, bundles: 0 };
                self.posts[usize::from(*sender) - 1] = Some(place);
                self.steps[usize::from(*sender) - 1] = post.step;
            }
            Entry::Heads { reader, heads, parts, .. } => self.heads(*reader, *heads, *parts),
            Entry::Show { sender, size, digest, .. } => self.show(*sender, *size, digest),
            Entry::Bundles { reader, bundles, .. } => self.bundles(*reader, *bundles),
            Entry::Root { root, cover, proof } => {
                if !self.name(root, cover, proof) {
                    return false;
                }
                self.next(height);
            }
        }
        true
    }

    /// Takes the roots of the pool, or its other entries, as far as the room goes. It gives the bytes used.
    fn take(
        &mut self,
        height: u64,
        pool: &[Entry],
        roots: bool,
        room: usize,
        taken: &mut Vec<Entry>,
        mut used: usize,
    ) -> usize {
        for i in 0..pool.len() {
            if pool[i].place().is_none() == roots {
                let size = pool[i].size();
                if taken.len() < ENTRIES && (used == 0 || used + size <= room) && self.apply(height, &pool[i])
                {
                    used += size;
                    taken.push(pool[i].clone());
                }
            }
        }
        used
    }

    /// The entries that a leader takes from its pool, in about `room` bytes: a root first.
    pub fn fill(mut self, height: u64, pool: &[Entry], room: usize) -> Vec<Entry> {
        let mut taken = Vec::new();
        let used = self.take(height, pool, true, room, &mut taken, 0);
        self.take(height, pool, false, room, &mut taken, used);
        taken
    }

    fn next(&mut self, height: u64) {
        self.round = self.round.saturating_add(1);
        (self.stage, self.since, self.readers) = (Stage::Posts, height, 0);
        self.posts.fill(None);
    }

    /// Whether the stage ends, where `late` says that its deadline has come.
    fn ends(&self, late: bool) -> bool {
        let senders = self.those(Test::Any);
        let all = senders & !self.readers == 0;
        match self.stage {
            Stage::Posts => self.held(senders) && (late || senders == self.participants),
            Stage::Heads => {
                // Receipts wait for the readers' parts, so a round with parts from an honest party hears them all.
                let plain = self.those(Test::Parted).count_ones() as usize <= self.setup.f;
                late || all || (plain && self.those(Test::HeadLacks) == 0)
            }
            Stage::Shows => late || self.those(Test::Unshown) == 0,
            Stage::Bundles => late || all || self.those(Test::BundleLacks) == 0,
        }
    }

    /// What follows the block. The posts that do not stand leave when the stage of heads ends.
    fn settle(&mut self, late: bool) -> Next {
        if !self.ends(late) {
            return Next::Wait;
        }
        match self.stage {
            Stage::Posts => Next::Enter(Stage::Heads),
            Stage::Heads => {
                self.posts = among(&self.posts, self.those(Test::Stands));
                if self.those(Test::Owes) != 0 { Next::Enter(Stage::Shows) } else { Next::Close }
            }
            Stage::Shows => {
                if self.those(Test::Shown) != 0 {
                    Next::Enter(Stage::Bundles)
                } else {
                    Next::Close
                }
            }
            Stage::Bundles => Next::Close,
        }
    }

    /// Ends the stage at the end of a block, if its time has come.
    pub fn advance(&mut self, window: u64, height: u64) {
        match self.settle(height >= self.since + window) {
            Next::Wait => {}
            Next::Enter(stage) => (self.stage, self.since, self.readers) = (stage, height, 0),
            Next::Close => {
                let count = self.those(Test::Counts);
                self.closed = Some(Arc::new(among(&self.posts, count)));
                if self.round == 1 {
                    self.participants = count;
                }
                self.next(height);
            }
        }
    }

    /// The session after a block with these entries, if all of them count.
    fn block(&self, window: u64, height: u64, entries: &[Entry]) -> Option<Session> {
        let (mut next, mut valid) = (self.clone(), true);
        next.closed = None;
        for i in 0..entries.len() {
            valid = valid && next.apply(height, &entries[i]);
        }
        if !valid {
            return None;
        }
        next.advance(window, height);
        Some(next)
    }
}

/// The board after a block.
#[derive(Clone, Default)]
pub struct Board {
    /// The roots for the epoch of the next height.
    pub running: Roots,
    /// The session that prepares the epoch after it.
    pub session: Option<Session>,
}

impl Board {
    /// What the last block of an epoch must name.
    pub fn next(&self) -> Roots {
        match &self.session {
            Some(session) => session.roots,
            None => Roots::default(),
        }
    }

    /// The board after a block with this record, if the record is valid. `last` tells whether the
    /// block ends its epoch, and `opens` holds the set-up if it opens a session.
    pub fn step(
        &self,
        window: u64,
        height: u64,
        last: bool,
        opens: Option<Arc<Setup>>,
        record: &Record,
    ) -> Option<Board> {
        if last {
            let valid = record.entries.is_empty() && record.next == self.next();
            return valid.then_some(Board { running: record.next, session: None });
        }
        let mut session = match &self.session {
            Some(session) => Some(session.block(window, height, &record.entries)?),
            None if record.entries.is_empty() => None,
            None => return None,
        };
        if let Some(setup) = opens {
            session = Some(Session::open(setup, height));
        }
        (record.next == Roots::default()).then_some(Board { running: self.running, session })
    }
}

/// The most bytes of an entry among n parties.
pub fn max_entry(n: usize) -> usize {
    16 + DIGEST + COVER + chain_core::committee::quorum(n) * (1 + SIGNATURE)
}
