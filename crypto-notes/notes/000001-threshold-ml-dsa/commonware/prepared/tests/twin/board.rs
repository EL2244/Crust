//! The chain as the log of a session. The board after a block is a function of the chain.
//!
//! A session goes in rounds, and each member posts once in a round. Blocks hold signed digests of
//! posts and signed receipts for them, so no vote waits for data. Deadlines are heights.

use crate::posts;
use bytes::{BufMut, Bytes};
use commonware_codec::{Buf, EncodeSize, Error, Read, ReadExt, Write};
use std::sync::Arc;
use varve::{
    Identity, Setup, Step,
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
const COVER: usize = 4 * DIGEST + 32 + COIN / 2 * 3;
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

/// The most bytes of one part of a post of this step.
pub fn max_part(setup: &Setup, step: u8) -> usize {
    let (plan, f) = (&setup.plan, setup.f);
    let spread = |values: usize| packed_len(columns(f, values));
    let drawn = (plan.count * (secret::SQUARES + secret::DIGITS)).div_ceil(setup.t - f);
    match step {
        s if s == Step::Deal as u8 => CAPSULE + packed_len(plan.pairs_len() + COIN + BLIND),
        s if s == Step::Spread as u8 => {
            spread(WIDTH * setup.n * plan.rows() + f * plan.pad_at(plan.rows() + 1))
        }
        s if s == KeyStep::Deal as u8 => CAPSULE + 2 * packed_len(drawn + BLIND),
        s if s == KeyStep::Spread as u8 => spread(plan.count * secret::SQUARES),
        s if s == KeyStep::SpreadKeys as u8 => spread(plan.count * (VECTOR + TAIL)),
        _ => 0,
    }
}

/// The most bytes of the signed head of a post of this step.
pub fn max_head(setup: &Setup, step: u8) -> usize {
    let (plan, n, f) = (&setup.plan, setup.n, setup.f);
    let body = match step {
        s if s == Step::Join as u8 => CAPSULE + 2 * LARGE,
        s if s == Step::Answer as u8 => f * (DIGEST + max_part(setup, Step::Deal as u8)),
        s if s == Step::File as u8 => f * (CAPSULE + packed_len(plan.pairs_len())),
        s if s == Step::Spread as u8 => packed_len(WIDTH * plan.rows() * f),
        s if s == Step::Gather as u8 => max_part(setup, Step::Spread as u8),
        s if s == KeyStep::Gather as u8 => DIGEST + max_part(setup, KeyStep::Spread as u8),
        s if s == KeyStep::Digits as u8 => packed_len(plan.count * secret::DIGITS),
        s if s == KeyStep::GatherKeys as u8 => max_part(setup, KeyStep::SpreadKeys as u8),
        // Keys, statements, random sums and the coin.
        _ => CAPSULE + packed_len(3 * n * BLIND),
    };
    8 + DIGEST * n + body + LARGE
}

/// The most bytes of a table of `size` bytes with its join list.
pub fn max_stored(setup: &Setup, size: u32) -> usize {
    size as usize + 4 + setup.n * (1 + CAPSULE + 2 * VERIFYING)
}

/// Whether each reader must get its part of such a post. Other parts are decoded through errors.
fn bound(step: u8) -> bool {
    [Step::Deal as u8, KeyStep::Deal as u8, KeyStep::Spread as u8].contains(&step)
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

    /// All fields but the signature.
    fn fields(&self, buf: &mut impl BufMut) {
        match self {
            Entry::Post { round, sender, post, .. } => (0u8, *round, *sender, *post).write(buf),
            Entry::Heads { round, reader, heads, parts, .. } => {
                (1u8, *round, *reader, heads.to_le_bytes(), parts.to_le_bytes()).write(buf)
            }
            Entry::Show { round, sender, size, digest, .. } => {
                (2u8, *round, *sender, *size, *digest).write(buf)
            }
            Entry::Bundles { round, reader, bundles, .. } => {
                (3u8, *round, *reader, bundles.to_le_bytes()).write(buf)
            }
            Entry::Root { root, cover, .. } => {
                (4u8, *root).write(buf);
                cover.write(buf);
            }
        }
    }

    fn signature(&self) -> &Bytes {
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
        let mut message = setup.sid.to_vec();
        self.fields(&mut message);
        Some((self.place()?.2, message))
    }

    /// The entry under the signature of its signer.
    pub fn sign(mut self, setup: &Setup, identity: &Identity, coins: &[u8; 32]) -> Option<Entry> {
        let made = identity.sign(CONTEXT, &self.signed(setup)?.1, coins)?;
        if let Entry::Post { signature, .. }
        | Entry::Heads { signature, .. }
        | Entry::Show { signature, .. }
        | Entry::Bundles { signature, .. } = &mut self
        {
            *signature = made.into();
        }
        Some(self)
    }

    /// Whether the signature passes. A root is tested where it is applied.
    pub fn authentic(&self, setup: &Setup) -> bool {
        self.signed(setup)
            .is_none_or(|(j, message)| setup.keys.signed(j, CONTEXT, &message, self.signature()))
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
    pub fn views(&self) -> impl Iterator<Item = u64> + use<> {
        let skipped = (self.parent + 1).max(self.view.saturating_sub(SKIPPED))..self.view;
        std::iter::once(self.parent).chain(skipped)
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
    steps: Vec<u8>,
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
        self.posts.get(usize::from(j).checked_sub(1)?)?.as_ref()
    }

    fn those(&self, test: impl Fn(&Place) -> bool) -> Parties {
        (1..)
            .zip(&self.posts)
            .filter(|(_, at)| at.as_ref().is_some_and(&test))
            .fold(0, |set, (j, _)| set | only(j))
    }

    /// The senders whose posts count only with all their parts. There are none unless an honest
    /// party is among them.
    pub fn bound(&self) -> Parties {
        let bound = self.those(|at| bound(at.post.step));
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
        match self.roots.table {
            None if round <= Step::State as u16 => wide == round,
            None => step > last && step < Step::Show as u8 && wide >= round && wide - 2 <= round,
            Some(_) => step == join || (step > last.max(join) && step < KeyStep::Show as u8),
        }
    }

    /// Whether the place that the entry would fill is open. No signature is read.
    pub fn admits(&self, entry: &Entry) -> bool {
        if let Some((round, stage, j)) = entry.place()
            && (round != self.round || stage != self.stage || !self.listed(j))
        {
            return false;
        }
        !self.done()
            && match entry {
                Entry::Post { round, sender, post, .. } => {
                    self.post(*sender).is_none()
                        && self.follows(*round, *sender, post.step)
                        && post.size as usize <= max_head(&self.setup, post.step)
                }
                Entry::Heads { reader, heads, parts, .. } => {
                    self.readers & only(*reader) == 0
                        && heads & !self.those(|_| true) == 0
                        && parts & !(heads & self.bound()) == 0
                }
                Entry::Show { sender, size, .. } => self.post(*sender).is_some_and(|at| {
                    let most = at.owed.count_ones() as usize * (4 + max_part(&self.setup, at.post.step));
                    at.owed != 0 && at.show.is_none() && *size as usize <= most
                }),
                Entry::Bundles { reader, bundles, .. } => {
                    self.readers & only(*reader) == 0 && bundles & !self.those(|at| at.show.is_some()) == 0
                }
                Entry::Root { root, .. } => self.roots.table != Some(*root),
            }
    }

    /// Whether the entry may count now, in a later stage or in the next round. A root opens that
    /// round with the joins for keys.
    pub fn awaits(&self, entry: &Entry) -> bool {
        let Some((round, stage, j)) = entry.place() else { return self.admits(entry) };
        let ahead = (round, stage) > (self.round, self.stage) && round - self.round <= 1;
        let fits = || match entry {
            Entry::Post { post, .. } => {
                ((post.step == KeyStep::Join as u8 && self.setup.plan.count > 0 && round > Step::Coin as u16)
                    || ((self.stage > Stage::Posts || self.post(j).is_some())
                        && self.follows(round, j, post.step)))
                    && post.size as usize <= max_head(&self.setup, post.step)
            }
            _ => true,
        };
        (ahead && self.listed(j) && !self.done() && fits()) || self.admits(entry)
    }

    /// Takes the entry if it counts at this height.
    pub fn apply(&mut self, height: u64, entry: &Entry) -> bool {
        if !self.admits(entry) || !entry.authentic(&self.setup) {
            return false;
        }
        let bound = self.bound();
        let places = (1..).zip(&mut self.posts).filter_map(|(j, at)| Some((only(j), at.as_mut()?)));
        match entry {
            Entry::Post { sender, post, .. } => {
                let place = Place { post: *post, heads: 0, owed: 0, show: None, bundles: 0 };
                self.posts[usize::from(*sender) - 1] = Some(place);
                self.steps[usize::from(*sender) - 1] = post.step;
            }
            Entry::Heads { reader, heads, parts, .. } => {
                self.readers |= only(*reader);
                for (sender, at) in places {
                    at.heads |= if heads & sender != 0 { only(*reader) } else { 0 };
                    at.owed |= if bound & !parts & sender != 0 { only(*reader) } else { 0 };
                }
            }
            Entry::Show { sender, size, digest, .. } => {
                if let Some(at) = &mut self.posts[usize::from(*sender) - 1] {
                    at.show = Some((*size, *digest));
                }
            }
            Entry::Bundles { reader, bundles, .. } => {
                self.readers |= only(*reader);
                places
                    .filter(|(sender, _)| bundles & sender != 0)
                    .for_each(|(_, at)| at.bundles |= only(*reader));
            }
            Entry::Root { root, cover, proof } => {
                match self.roots.table {
                    None => match posts::table_size(&self.setup, root, cover) {
                        Some(size) if varve::certified(&self.setup, root, proof) => {
                            (self.roots.table, self.roots.size) = (Some(*root), size as u32);
                            self.named = self.round.saturating_add(1);
                        }
                        _ => return false,
                    },
                    Some(table)
                        if cover.is_empty() && varve_keys::certified(&self.setup, &table, root, proof) =>
                    {
                        self.roots.keys = Some(*root);
                    }
                    Some(_) => return false,
                }
                self.next(height);
            }
        }
        true
    }

    /// The entries that a leader takes from its pool, in about `room` bytes: a root first.
    pub fn fill(mut self, height: u64, pool: &[Entry], room: usize) -> Vec<Entry> {
        let (roots, rest): (Vec<_>, Vec<_>) = pool.iter().partition(|entry| entry.place().is_none());
        let (mut taken, mut used) = (Vec::new(), 0);
        for entry in roots.into_iter().chain(rest) {
            let size = entry.encode_size();
            if taken.len() < ENTRIES && (used == 0 || used + size <= room) && self.apply(height, entry) {
                used += size;
                taken.push(entry.clone());
            }
        }
        taken
    }

    fn next(&mut self, height: u64) {
        self.round = self.round.saturating_add(1);
        (self.stage, self.since, self.readers) = (Stage::Posts, height, 0);
        self.posts.fill(None);
    }

    /// Ends the stage at the end of a block, if its time has come.
    pub fn advance(&mut self, window: u64, height: u64) {
        let late = height >= self.since + window;
        let senders = self.those(|_| true);
        let all = senders & !self.readers == 0;
        // Receipts wait for the readers' parts, so a round with parts from an honest party hears them all.
        let plain =
            self.those(|at| max_part(&self.setup, at.post.step) > 0).count_ones() as usize <= self.setup.f;
        let next = match self.stage {
            Stage::Posts if self.held(senders) && (late || senders == self.participants) => {
                Some(Stage::Heads)
            }
            Stage::Heads if late || all || (plain && self.those(|at| !self.held(at.heads)) == 0) => {
                let stand =
                    self.those(|at| self.held(at.heads) && at.owed.count_ones() as usize <= self.setup.f);
                each(senders & !stand).for_each(|j| self.posts[usize::from(j) - 1] = None);
                (self.those(|at| at.owed != 0) != 0).then_some(Stage::Shows)
            }
            Stage::Shows if late || self.those(|at| at.owed != 0 && at.show.is_none()) == 0 => {
                (self.those(|at| at.show.is_some()) != 0).then_some(Stage::Bundles)
            }
            Stage::Bundles
                if late || all || self.those(|at| at.show.is_some() && !self.held(at.bundles)) == 0 =>
            {
                None
            }
            _ => return,
        };
        if let Some(stage) = next {
            (self.stage, self.since, self.readers) = (stage, height, 0);
            return;
        }
        let count = self.those(|at| at.owed == 0 || self.held(at.bundles));
        let counted = (1..).zip(&self.posts).map(|(j, at)| at.filter(|_| count & only(j) != 0));
        self.closed = Some(Arc::new(counted.collect()));
        if self.round == 1 {
            self.participants = count;
        }
        self.next(height);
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
        self.session.as_ref().map(|session| session.roots).unwrap_or_default()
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
        let mut next = self.clone();
        if let Some(session) = &mut next.session {
            session.closed = None;
        }
        for entry in &record.entries {
            if !next.session.as_mut()?.apply(height, entry) {
                return None;
            }
        }
        if let Some(session) = &mut next.session {
            session.advance(window, height);
        }
        if let Some(setup) = opens {
            next.session = Some(Session::open(setup, height));
        }
        (record.next == Roots::default()).then_some(next)
    }
}

impl Write for Post {
    fn write(&self, buf: &mut impl BufMut) {
        (self.step, self.size, self.digest).write(buf);
    }
}

impl EncodeSize for Post {
    fn encode_size(&self) -> usize {
        5 + DIGEST
    }
}

impl Read for Post {
    type Cfg = ();

    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        Ok(Post { step: u8::read(buf)?, size: u32::read(buf)?, digest: Digest::read(buf)? })
    }
}

impl Write for Place {
    fn write(&self, buf: &mut impl BufMut) {
        (self.post, self.heads, self.owed, self.show, self.bundles).write(buf);
    }
}

impl EncodeSize for Place {
    fn encode_size(&self) -> usize {
        48 + self.post.encode_size() + self.show.encode_size()
    }
}

impl Read for Place {
    type Cfg = ();

    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        let (post, heads, owed) = (Post::read(buf)?, Parties::read(buf)?, Parties::read(buf)?);
        Ok(Place { post, heads, owed, show: Option::read_cfg(buf, &((), ()))?, bundles: Parties::read(buf)? })
    }
}

impl Write for Entry {
    fn write(&self, buf: &mut impl BufMut) {
        self.fields(buf);
        self.signature().write(buf);
    }
}

impl EncodeSize for Entry {
    fn encode_size(&self) -> usize {
        let fields = match self {
            Entry::Post { post, .. } => 5 + post.encode_size(),
            Entry::Heads { .. } => 37,
            Entry::Show { .. } => 9 + DIGEST,
            Entry::Bundles { .. } => 21,
            Entry::Root { cover, .. } => 1 + DIGEST + cover.encode_size(),
        };
        fields + self.signature().encode_size()
    }
}

/// The most bytes of an entry among n parties.
pub fn max_entry(n: usize) -> usize {
    16 + DIGEST + COVER + chain_core::committee::quorum(n) * (1 + SIGNATURE)
}

impl Read for Entry {
    type Cfg = ();

    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        let signature = |buf: &mut _| Bytes::read_cfg(buf, &(SIGNATURE..=SIGNATURE).into());
        Ok(match u8::read(buf)? {
            0 => Entry::Post {
                round: u16::read(buf)?,
                sender: u16::read(buf)?,
                post: Post::read(buf)?,
                signature: signature(buf)?,
            },
            1 => Entry::Heads {
                round: u16::read(buf)?,
                reader: u16::read(buf)?,
                heads: Parties::from_le_bytes(ReadExt::read(buf)?),
                parts: Parties::from_le_bytes(ReadExt::read(buf)?),
                signature: signature(buf)?,
            },
            2 => Entry::Show {
                round: u16::read(buf)?,
                sender: u16::read(buf)?,
                size: u32::read(buf)?,
                digest: Digest::read(buf)?,
                signature: signature(buf)?,
            },
            3 => Entry::Bundles {
                round: u16::read(buf)?,
                reader: u16::read(buf)?,
                bundles: Parties::from_le_bytes(ReadExt::read(buf)?),
                signature: signature(buf)?,
            },
            4 => Entry::Root {
                root: Digest::read(buf)?,
                cover: Bytes::read_cfg(buf, &(..=COVER).into())?,
                proof: Bytes::read_cfg(buf, &(..=max_entry(128)).into())?,
            },
            tag => return Err(Error::InvalidEnum(tag)),
        })
    }
}

impl Write for Roots {
    fn write(&self, buf: &mut impl BufMut) {
        (self.table, self.size, self.keys).write(buf);
    }
}

impl EncodeSize for Roots {
    fn encode_size(&self) -> usize {
        (self.table, self.size, self.keys).encode_size()
    }
}

impl Read for Roots {
    type Cfg = ();

    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        Ok(Roots { table: Option::read(buf)?, size: u32::read(buf)?, keys: Option::read(buf)? })
    }
}

impl Write for Record {
    fn write(&self, buf: &mut impl BufMut) {
        (self.view, self.parent).write(buf);
        self.seeds.write(buf);
        self.next.write(buf);
        self.entries.write(buf);
    }
}

impl EncodeSize for Record {
    fn encode_size(&self) -> usize {
        16 + self.seeds.encode_size() + self.next.encode_size() + self.entries.encode_size()
    }
}

impl Read for Record {
    type Cfg = ();

    fn read_cfg(buf: &mut impl Buf, _: &()) -> Result<Self, Error> {
        let (view, parent) = (u64::read(buf)?, u64::read(buf)?);
        if parent == u64::MAX {
            return Err(Error::Invalid("Record", "view"));
        }
        let seeds = Vec::read_cfg(buf, &((..=SKIPPED as usize + 1).into(), ()))?;
        let next = Roots::read(buf)?;
        Ok(Record { view, parent, seeds, next, entries: Vec::read_cfg(buf, &((..=ENTRIES).into(), ()))? })
    }
}

impl Write for Session {
    fn write(&self, buf: &mut impl BufMut) {
        (self.round, self.named, self.stage as u8, self.since, self.participants, self.readers).write(buf);
        self.roots.write(buf);
        for j in 0..self.setup.n {
            (self.steps[j], self.posts[j]).write(buf);
        }
    }
}

impl EncodeSize for Session {
    fn encode_size(&self) -> usize {
        45 + self.roots.encode_size() + self.posts.iter().map(|post| 1 + post.encode_size()).sum::<usize>()
    }
}

impl Read for Session {
    type Cfg = Arc<Setup>;

    fn read_cfg(buf: &mut impl Buf, setup: &Arc<Setup>) -> Result<Self, Error> {
        let mut session = Session::open(setup.clone(), 0);
        (session.round, session.named) = (u16::read(buf)?, u16::read(buf)?);
        session.stage = match u8::read(buf)? {
            0 => Stage::Posts,
            1 => Stage::Heads,
            2 => Stage::Shows,
            3 => Stage::Bundles,
            tag => return Err(Error::InvalidEnum(tag)),
        };
        (session.since, session.participants, session.readers) =
            (u64::read(buf)?, Parties::read(buf)?, Parties::read(buf)?);
        session.roots = Roots::read(buf)?;
        for j in 0..setup.n {
            (session.steps[j], session.posts[j]) = (u8::read(buf)?, Option::read(buf)?);
        }
        Ok(session)
    }
}
