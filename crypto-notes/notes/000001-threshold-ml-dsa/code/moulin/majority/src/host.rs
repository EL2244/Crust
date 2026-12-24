//! The sealed sessions as a host runs them, with the duties that types can carry. A share comes from a session or from
//! bytes under the host's store key, the keys of a committee serve one description, a batch knows its sharing, and a
//! key file needs the mark of confirm. The store key is a lasting secret that serves these records alone and lies apart
//! from what it guards.
use moulin_core::hash::{Digest, encode, prf, spans};
use moulin_core::secret::Secret;

use crate::channel::{Entry, same};
use crate::committee::{Committee, Share, Shared, Task};
use crate::coordinator::{Failure, Messages, Online, Turn, complaints};
use crate::ext::kem_key;
use crate::group::Group;
use crate::sealed::{self, Source, Stop};
use crate::select::Findings;
use crate::sign::{Batch, Signing};
use crate::{Abort, Step, key_file, require};

const TAG: &str = "m/1/store tag";
const STREAM: &str = "m/1/store stream";
const KEM_SEED: &str = "m/1/host kem";
const HEDGE: &str = "m/1/host hedge";

/// The lasting secret of a host under which it hides and tags what it stores. A move leaves no copy of it behind.
pub struct StoreKey(Box<Secret<[u8; 64]>>);

impl StoreKey {
    /// The key of 64 uniform bytes. Zeros are refused.
    pub fn new(bytes: &[u8; 64]) -> Option<Self> {
        ct::wiped!(131_072, { (!same(bytes, &[0; 64])).then(|| Self(Secret::new(*bytes).into())) })
    }

    /// The tag of a record. Its first part is 0 for a caller and 1 for this module.
    fn tag(&self, own: u8, kind: &[u8], bytes: &[u8]) -> Digest {
        prf(&self.0[..], TAG, &[&[own], kind, bytes]).bytes()
    }

    /// The bytes under the stream that a tag names. The check on secrets follows the bytes and not the stream.
    fn turned(&self, tag: &[u8], bytes: &[u8]) -> Entry {
        let mut out = Secret::new(vec![0; bytes.len()]);
        prf(&self.0[..], STREAM, &[tag]).fill(&mut out);
        ct::open_slice(&out);
        out.iter_mut().zip(bytes).for_each(|(x, y)| *x ^= y);
        out
    }

    /// A record is hidden and ends in its tag, so a writer of the disk who sees whether loads pass learns no byte of it.
    fn sealed(&self, own: u8, kind: &[u8], bytes: &[u8]) -> Entry {
        let tag = self.tag(own, kind, bytes);
        let mut out = self.turned(&tag, bytes);
        out.extend_from_slice(&tag);
        out
    }

    fn opened(&self, own: u8, kind: &[u8], stored: &[u8]) -> Option<Entry> {
        let (hidden, given) = stored.split_at(stored.len().checked_sub(64)?);
        let bytes = self.turned(given, hidden);
        same(&self.tag(own, kind, &bytes), given).then_some(bytes)
    }

    /// A record of the caller's, hidden and tagged. The kind keeps records of different forms apart.
    pub fn tagged(&self, kind: &[u8], bytes: &[u8]) -> Entry {
        ct::wiped!(131_072, { self.sealed(0, kind, bytes) })
    }

    /// The bytes of such a record, if its tag holds.
    pub fn untagged(&self, kind: &[u8], stored: &[u8]) -> Option<Entry> {
        ct::wiped!(131_072, { self.opened(0, kind, stored) })
    }
}

/// The setting of a committee's clock, in one unit of time: where periods start, their length, and how long a run lives.
#[derive(Clone, Copy)]
pub struct Clock {
    /// The time at which period 0 starts.
    pub origin: u64,
    /// The length of a period.
    pub period: u64,
    /// The lifetime of a run, or of a batch with its phases.
    pub lifetime: u64,
}

impl Clock {
    /// The source of a run and the time at which the run expires, from the one reading of the clock after its task has
    /// come. It refuses a reading before the origin, a length of 0 and a deadline that does not fit.
    pub fn source(&self, now: u64, seed: &[u8; 64], hedge: &[u8; 64]) -> Option<(Source, u64)> {
        ct::wiped!(131_072, {
            let period = now.checked_sub(self.origin)?.checked_div(self.period)?;
            let deadline = now.checked_add(self.lifetime).filter(|&deadline| deadline > now)?;
            Some((Source::new(seed, hedge, period), deadline))
        })
    }
}

/// The order number: the first 8 bytes of a committee's context, low byte first.
pub fn order(committee: &Committee) -> u64 {
    let context = &committee.bytes()[committee.bytes().len() - committee.form().context..];
    u64::from_le_bytes(core::array::from_fn(|i| context[i]))
}

/// The keys of a host for one committee, as read from their record: the seed of its ML-KEM key, its hedge, and the
/// order number. From the first approval on the record binds them to one description, and to one use of it: key
/// generation, resharings of one key, or batches alone. A call that changes the record takes the bytes that the disk
/// holds. The caller makes read, call and write one step, and keeps no copy of a record that it has replaced.
pub struct Keys {
    seeds: Box<Secret<[[u8; 64]; 2]>>,
    order: u64,
    /// Nothing, or the hash of the description. After it stands the hash tr of the key that moves there, or a zero
    /// byte if these keys replace lost ones.
    bound: Vec<u8>,
}

impl Keys {
    fn record(key: &StoreKey, [kem_seed, hedge]: [&[u8]; 2], order: u64, bound: &[u8]) -> Entry {
        key.sealed(1, b"keys", &encode(&[kem_seed, hedge, &order.to_le_bytes(), bound]))
    }

    /// The record of new keys, from 64 fresh bytes, which the caller then erases, and the order number. Zeros are
    /// refused.
    pub fn draw(key: &StoreKey, fresh: &[u8; 64], order: u64) -> Option<Entry> {
        ct::wiped!(131_072, {
            (!same(fresh, &[0; 64])).then_some(())?;
            let kem_seed: [u8; 64] = prf(fresh, KEM_SEED, &[&order.to_le_bytes()]).bytes();
            let hedge: [u8; 64] = prf(fresh, HEDGE, &[&order.to_le_bytes()]).bytes();
            Some(Self::record(key, [&kem_seed, &hedge], order, &[]))
        })
    }

    /// For tests: the record of given seeds.
    #[cfg(feature = "lab")]
    pub fn given(key: &StoreKey, kem_seed: &[u8; 64], hedge: &[u8; 64], order: u64) -> Entry {
        ct::wiped!(131_072, { Self::record(key, [kem_seed, hedge], order, &[]) })
    }

    /// The keys of stored bytes, if this store key wrote them.
    pub fn read(key: &StoreKey, stored: &[u8]) -> Option<Self> {
        ct::wiped!(131_072, {
            let bytes = key.opened(1, b"keys", stored)?;
            let parts = spans(&bytes, 4)?;
            let seed = |n: usize| parts[n].of(&bytes).try_into().ok();
            let order = u64::from_le_bytes(parts[2].of(&bytes).try_into().ok()?);
            let seeds = Box::new(Secret::new([seed(0)?, seed(1)?]));
            Some(Self { seeds, order, bound: parts[3].of(&bytes).to_vec() })
        })
    }

    /// At an approval to make a key, or to take the key with the hash tr: the record that binds the stored keys to this
    /// committee, which has their order number and lists their public key at the index that the operator names. Keys
    /// that are bound otherwise refuse.
    pub fn bind(
        (key, stored): (&StoreKey, &[u8]),
        to: &Committee,
        index: u8,
        tr: Option<&Digest>,
    ) -> Result<Entry, Abort> {
        ct::wiped!(131_072, {
            let keys = Self::read(key, stored).ok_or(Abort::Task)?;
            require(keys.stand_at(to, index), Abort::Task)?;
            keys.bound_to(key, to, tr.map_or(&[], |tr| &tr[..]))
        })
    }

    /// After a loss of the keys: the record that binds new ones to the committee, which does not list them. They serve
    /// its batches alone.
    pub fn replace((key, stored): (&StoreKey, &[u8]), on: &Committee) -> Result<Entry, Abort> {
        ct::wiped!(131_072, {
            let keys = Self::read(key, stored).ok_or(Abort::Task)?;
            let own = keys.public();
            require((1..=on.n() as u8).all(|i| on.key(i) != &own[..]), Abort::Task)?;
            keys.bound_to(key, on, &[0])
        })
    }

    fn bound_to(&self, key: &StoreKey, to: &Committee, use_: &[u8]) -> Result<Entry, Abort> {
        let bound = [&to.hash()[..], use_].concat();
        require(order(to) == self.order && (self.bound.is_empty() || self.bound == bound), Abort::Task)?;
        Ok(Self::record(key, [self.kem_seed(), self.hedge()], self.order, &bound))
    }

    /// The same record under a new store key.
    pub fn moved((key, stored): (&StoreKey, &[u8]), to: &StoreKey) -> Option<Entry> {
        ct::wiped!(131_072, {
            let keys = Self::read(key, stored)?;
            Some(Self::record(to, [keys.kem_seed(), keys.hedge()], keys.order, &keys.bound))
        })
    }

    /// The encapsulation key.
    pub fn public(&self) -> Vec<u8> {
        ct::wiped!(131_072, { kem_key(self.kem_seed()) })
    }

    /// The seed of the ML-KEM key, for the crates above.
    pub fn kem_seed(&self) -> &[u8; 64] {
        &self.seeds[0]
    }

    /// The hedge, for a Source.
    pub fn hedge(&self) -> &[u8; 64] {
        &self.seeds[1]
    }

    fn stand_at(&self, on: &Committee, index: u8) -> bool {
        (1..=on.n() as u8).contains(&index) && on.key(index) == &self.public()[..]
    }

    /// The seed, for a run whose source reads the hedge of these keys.
    fn seed_for(&self, source: &Source) -> Result<&[u8; 64], Abort> {
        require(same(&source.hedge, self.hedge()), Abort::Task)?;
        Ok(self.kem_seed())
    }

    /// Whether the keys are bound to this committee for key generation (no tr), or for resharings of this key.
    fn serve(&self, to: &Committee, tr: &[u8]) -> bool {
        self.bound == [&to.hash()[..], tr].concat()
    }
}

/// The string M' of FIPS 204 for a context of at most 255 bytes.
fn framed(context: &[u8], message: &[u8]) -> Result<Vec<u8>, Abort> {
    require(context.len() < 256, Abort::Task)?;
    Ok([&[0, context.len() as u8], context, message].concat())
}

/// A share with the name of the sharing before it.
pub struct Kept {
    share: Share,
    old: Vec<u8>,
}

impl Kept {
    /// The bytes to store.
    pub fn write(&self, key: &StoreKey) -> Secret<Vec<u8>> {
        ct::wiped!(131_072, { key.sealed(1, b"share", &encode(&[&self.share.write(), &self.old])) })
    }

    /// The share of stored bytes, if this store key wrote them.
    pub fn read(key: &StoreKey, stored: &[u8]) -> Option<Self> {
        ct::wiped!(131_072, {
            let bytes = key.opened(1, b"share", stored)?;
            let parts = spans(&bytes, 2)?;
            Some(Self { share: Share::read(parts[0].of(&bytes))?, old: parts[1].of(&bytes).to_vec() })
        })
    }

    /// The sharing.
    pub fn public(&self) -> &Shared {
        &self.share.public
    }

    /// The share, for the crates above this one.
    pub fn share(&self) -> &Share {
        &self.share
    }

    /// The share for a batch, if the host's own ML-KEM key stands at the share's index or at none. A host that has lost
    /// this key gives no seed.
    pub fn for_batch(&self, kem_seed: Option<&[u8; 64]>) -> Result<&Share, Abort> {
        ct::wiped!(131_072, {
            let (committee, own) = (&self.public().committee, kem_seed.map(kem_key).unwrap_or_default());
            let elsewhere = |i: u8| i != self.share.index && committee.key(i) == &own[..];
            require(!(1..=committee.n() as u8).any(elsewhere), Abort::Task)?;
            Ok(&self.share)
        })
    }

    /// The same on the host's keys for this committee and a source on their hedge.
    pub fn batch_on(&self, keys: &Keys, source: &Source) -> Result<&Share, Abort> {
        require(keys.bound.starts_with(&self.public().committee.hash()), Abort::Task)?;
        self.for_batch(Some(keys.seed_for(source)?))
    }

    /// Whether these are the keys on which the share came.
    fn came_on(&self, keys: &Keys) -> bool {
        let (on, tr) = (&self.public().committee, self.public().key.tr());
        keys.serve(on, if self.old.is_empty() { &[] } else { &tr }) && keys.stand_at(on, self.share.index)
    }

    fn marked(&self, key: &StoreKey, mark: &Digest) -> bool {
        same(mark, &key.tag(1, b"mark", &self.public().name))
    }

    /// For the crates above this one, which sign a key file on batches of their own: the old name, under the mark.
    pub fn marked_old(&self, key: &StoreKey, mark: &Digest) -> Option<&[u8]> {
        ct::wiped!(131_072, { self.marked(key, mark).then_some(&self.old[..]) })
    }

    fn is(&self, name: &Digest, index: u8) -> bool {
        self.public().name == *name && self.share.index == index
    }

    /// A change of the store key. It gives the new mark on the old record with its mark and the new record as read back.
    pub fn marked_again(old: (&StoreKey, &[u8]), mark: &Digest, new: (&StoreKey, &[u8])) -> Option<Digest> {
        ct::wiped!(131_072, {
            let (was, is) = (Self::read(old.0, old.1)?, Self::read(new.0, new.1)?);
            let name = &was.public().name;
            (was.marked(old.0, mark) && same(&was.write(new.0), &is.write(new.0)))
                .then(|| new.0.tag(1, b"mark", name))
        })
    }

    /// Whether a key file retires this share.
    pub fn retires(&self, file: &[u8]) -> bool {
        retires(file, self.public().key.bytes(), order(&self.public().committee))
    }
}

/// Whether a key file retires what serves this key at this order, a share that no longer reads too: it is valid, for
/// this key, and names a committee of higher order.
pub fn retires(file: &[u8], key: &[u8], own: u64) -> bool {
    key_file::read(file).is_some_and(|(on, _)| on.key.bytes() == key && order(&on.committee) > own)
}

enum Run {
    Make(Box<sealed::KeyGen>),
    Move(Box<sealed::Reshare>),
}

/// An approval to make a key.
#[derive(PartialEq)]
pub struct ToMake {
    /// The hash of the committee.
    pub to: Digest,
}

/// An approval to hand a key on, as an old party.
#[derive(PartialEq)]
pub struct ToGive {
    /// The name of the own sharing.
    pub name: Digest,
    /// The hash of the new committee.
    pub to: Digest,
}

/// An approval to join, as a new party. It never starts an old party.
#[derive(PartialEq)]
pub struct ToTake {
    /// The name of the old sharing, the hash of its committee and the hash tr of its key.
    pub from: [Digest; 3],
    /// The hash of the new committee.
    pub to: Digest,
}

/// What a round of key generation or resharing gives.
pub enum Keyed {
    /// A message, which a reply follows.
    Send(Vec<u8>),
    /// The last message of an old party.
    Leave(Vec<u8>),
    /// The new share has come. Its bytes follow from Keying::record, and the last message from Keying::stored.
    Store,
}

/// The new share until it is stored, the reply that gave it, the last message, and the mark once it is stored.
struct Made(Option<Box<Kept>>, Vec<u8>, Entry, Option<Mark>);

/// A mark that waits for the last reply. It is wiped when the run ends.
type Mark = Box<Secret<Digest>>;

fn waiting(mark: Digest) -> Mark {
    Box::new(Secret::new(mark))
}

/// Key generation or resharing. An error in a round ends it.
pub struct Keying {
    run: Option<Run>,
    old: Vec<u8>,
    made: Option<Box<Made>>,
}

impl Keying {
    /// Starts key generation on keys that are bound to it, with a source on their hedge. Beside the keys the caller
    /// gives what its disk holds in the place of a share for this committee, whole or damaged, which must be nothing.
    /// A start spends the approval.
    pub fn make(
        approved: &mut Option<ToMake>,
        committee: &Committee,
        (keys, standing): (&Keys, Option<&[u8]>),
        task: &[u8],
        source: Source,
    ) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            require(Some(ToMake { to: committee.hash() }) == *approved, Abort::Task)?;
            require(keys.serve(committee, &[]) && standing.is_none(), Abort::Task)?;
            let (run, first) = sealed::KeyGen::start(committee, keys.seed_for(&source)?, task, &source)?;
            *approved = None;
            Ok((Self { run: Some(Run::Make(Box::new(run))), old: Vec::new(), made: None }, first))
        })
    }

    /// Starts resharing at an old party, toward a committee of higher order, on the keys on which its share came and a
    /// source on their hedge. A start spends the approval.
    pub fn give(
        (kept, approved): (&Kept, &mut Option<ToGive>),
        to: &Committee,
        keys: &Keys,
        task: &[u8],
        source: Source,
    ) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            require(
                Some(ToGive { name: kept.public().name, to: to.hash() }) == *approved
                    && order(to) > order(&kept.public().committee),
                Abort::Task,
            )?;
            require(kept.came_on(keys), Abort::Task)?;
            let (run, first) =
                sealed::Reshare::give(&kept.share, to, keys.seed_for(&source)?, task, &source)?;
            *approved = None;
            Ok((Self { run: Some(Run::Move(Box::new(run))), old: Vec::new(), made: None }, first))
        })
    }

    /// Starts resharing at a new party, on the key file of a sharing of lower order, and on keys that are bound to
    /// this committee and key. Share and source are tested as in make. A start spends the approval.
    pub fn take(
        (file, approved): (&[u8], &mut Option<ToTake>),
        to: &Committee,
        (keys, standing): (&Keys, Option<&[u8]>),
        task: &[u8],
        source: Source,
    ) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            let from = key_file::read(file).ok_or(Abort::Task)?.0;
            let named = ToTake { from: [from.name, from.committee.hash(), from.key.tr()], to: to.hash() };
            require(Some(named) == *approved && order(to) > order(&from.committee), Abort::Task)?;
            require(keys.serve(to, &from.key.tr()) && standing.is_none(), Abort::Task)?;
            let (run, first) = sealed::Reshare::take(&from, to, keys.seed_for(&source)?, task, &source)?;
            *approved = None;
            Ok((Self { run: Some(Run::Move(Box::new(run))), old: from.name.to_vec(), made: None }, first))
        })
    }

    /// Takes a reply. Once the share has come, it refuses and changes nothing.
    pub fn round(&mut self, incoming: &[u8]) -> Result<Keyed, Abort> {
        ct::wiped!(131_072, {
            require(self.made.is_none(), Abort::OutOfTurn)?;
            let mut run = self.run.take().ok_or(Abort::OutOfTurn)?;
            let step = match &mut run {
                Run::Make(run) => match run.round(incoming)? {
                    Step::Send(message) => Step::Send(message),
                    Step::Done(share, message) => Step::Done(Some(share), message),
                },
                Run::Move(run) => run.round(incoming)?,
            };
            Ok(match step {
                Step::Done(None, message) => Keyed::Leave(message),
                Step::Done(Some(share), message) => {
                    let kept = Box::new(Kept { share, old: self.old.clone() });
                    let last = Secret::new(message);
                    let made = Made(Some(kept), incoming.to_vec(), last, None);
                    (self.run, self.made) = (Some(run), Some(Box::new(made)));
                    Keyed::Store
                }
                Step::Send(message) => {
                    self.run = Some(run);
                    Keyed::Send(message)
                }
            })
        })
    }

    /// The bytes of the new share, if the record of the run's keys is still on disk and no share has come to stand.
    /// The caller makes both reads, this call and the write one step.
    pub fn record(&self, key: &StoreKey, (keys, standing): (&[u8], Option<&[u8]>)) -> Result<Entry, Abort> {
        ct::wiped!(131_072, {
            let Some(Made(Some(kept), ..)) = self.made.as_deref() else { return Err(Abort::OutOfTurn) };
            let stays = Keys::read(key, keys).is_some_and(|keys| kept.came_on(&keys));
            require(stays && standing.is_none(), Abort::Task)?;
            Ok(kept.write(key))
        })
    }

    /// The last message, on the bytes of the new share as read back from disk. A refusal changes nothing.
    pub fn stored(&mut self, key: &StoreKey, stored: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(131_072, {
            let Some(Made(held, _, message, mark)) = self.made.as_deref_mut() else {
                return Err(Abort::OutOfTurn);
            };
            let (name, index) =
                held.as_ref().map(|x| (x.public().name, x.share.index)).ok_or(Abort::OutOfTurn)?;
            require(Kept::read(key, stored).is_some_and(|kept| kept.is(&name, index)), Abort::Task)?;
            (*held, *mark) = (None, Some(waiting(key.tag(1, b"mark", &name))));
            Ok(core::mem::take(message).to_vec())
        })
    }

    /// The mark of the new sharing, if all parties say that they stored their shares. The caller stores it. A copy of
    /// the reply before, or a call before stored has passed, changes nothing. Any other refusal is final.
    pub fn confirm(&mut self, incoming: &[u8]) -> Result<Digest, Abort> {
        ct::wiped!(131_072, {
            let Some(Made(_, before, _, Some(mark))) = self.made.as_deref() else {
                return Err(Abort::OutOfTurn);
            };
            require(before != incoming, Abort::OutOfTurn)?;
            let mark: Digest = core::array::from_fn(|i| mark[i]);
            self.made = None;
            match self.run.take().ok_or(Abort::OutOfTurn)? {
                Run::Make(run) => run.confirm(incoming)?,
                Run::Move(run) => run.confirm(incoming)?,
            }
            Ok(mark)
        })
    }
}

/// A party's side of a batch. An error or the last step drops the session with its keys.
pub struct Prepare(Option<Box<sealed::Prepare>>, Digest);

impl Prepare {
    /// Starts a batch on the coordinator's task, on the host's keys for this committee and a source on their hedge.
    pub fn start(kept: &Kept, keys: &Keys, task: &[u8], source: Source) -> Result<(Self, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            let (inner, first) = sealed::Prepare::start(kept.batch_on(keys, &source)?, task, &source)?;
            Ok((Self(Some(Box::new(inner)), kept.public().name), first))
        })
    }

    /// Takes a reply and gives the next message. A holder ends with its batch, in a box, so that a helper's empty
    /// place takes along no old bytes.
    pub fn round(&mut self, incoming: &[u8]) -> Result<Step<Option<Box<Ready>>>, Abort> {
        ct::wiped!(131_072, {
            let mut run = self.0.take().ok_or(Abort::OutOfTurn)?;
            Ok(match run.round(incoming)? {
                Step::Send(message) => {
                    self.0 = Some(run);
                    Step::Send(message)
                }
                Step::Done(batch, message) => {
                    let ready = |batch: Batch| {
                        let seat = (batch.ch.session, batch.ch.me);
                        Box::new(Ready { batch: Some(Box::new(batch)), name: self.1, seat })
                    };
                    Step::Done(batch.map(ready), message)
                }
            })
        })
    }

    /// The answer to handed tags.
    pub fn handed(self, tags: &[u8]) -> Abort {
        self.0.map_or(Abort::OutOfTurn, |run| run.handed(tags))
    }

    /// The disclosure, if the batch gives one.
    pub fn disclose(self) -> Option<Vec<u8>> {
        self.0?.disclose()
    }
}

impl Signing {
    /// The identifier of the batch and the place for which the phase began.
    pub fn seat(&self) -> (Digest, usize) {
        (self.ch.session, self.ch.me)
    }
}

/// A party's ready batch. A failed test in a phase drops it.
pub struct Ready {
    batch: Option<Box<Batch>>,
    name: Digest,
    /// The identifier of the batch and the own place, which outlast the batch.
    seat: (Digest, usize),
}

impl Ready {
    /// The name of the sharing.
    pub fn sharing(&self) -> &Digest {
        &self.name
    }

    /// Starts a phase on a message under this context. The name is that of the approval, and never that of the batch.
    pub fn sign(
        &mut self,
        approved: &Digest,
        request: &[u8],
        context: &[u8],
        message: &[u8],
    ) -> Result<(Signing, Vec<u8>), Abort> {
        require(*approved == self.name, Abort::Task)?;
        self.batch.as_mut().ok_or(Abort::OutOfTurn)?.sign(request, &framed(context, message)?)
    }

    /// Starts a phase on the key file of the own share, under its mark.
    pub fn sign_key_file(
        &mut self,
        kept: &Kept,
        key: &StoreKey,
        mark: &Digest,
        request: &[u8],
    ) -> Result<(Signing, Vec<u8>), Abort> {
        ct::wiped!(131_072, {
            require(kept.public().name == self.name && kept.marked(key, mark), Abort::Task)?;
            key_file::sign(self.batch.as_mut().ok_or(Abort::OutOfTurn)?, &kept.share, &kept.old, request)
        })
    }

    /// Takes a reply in a phase on this batch, and gives the next message. A phase is erased once it has ended or
    /// failed, and so is each phase of this batch that comes after the drop. A phase of another batch stays as it is.
    pub fn round(&mut self, phase: &mut Signing, incoming: &[u8]) -> Result<Step<()>, Abort> {
        require(phase.seat() == self.seat, Abort::Task)?;
        let step = self.batch.as_ref().map_or(Err(Abort::OutOfTurn), |batch| phase.round(batch, incoming));
        if !matches!(step, Ok(_) | Err(Abort::OutOfTurn)) {
            self.batch = None;
        }
        if self.batch.is_none() || matches!(step, Ok(Step::Done(..))) {
            phase.erase();
        }
        step
    }
}

/// The coordinator's side of a batch.
pub struct Preparing(sealed::Preparing, Shared, Group);

impl Preparing {
    /// Starts a batch of a attempts with k slots and w signers, and gives its task. The strings are fresh and secret,
    /// and the caller erases its copy.
    pub fn start(
        on: &Shared,
        set: &[u8],
        [a, k, w]: [usize; 3],
        strings: &[[u8; 64]; 2],
    ) -> Option<(Self, Vec<u8>)> {
        ct::wiped!(131_072, {
            let task = Task::batch(on, set, a, k, w)?;
            let [x, y] = strings;
            (!same(x, &[0; 64]) && !same(y, &[0; 64]) && !same(x, y)).then_some(())?;
            let group = task.group.clone();
            let (inner, bytes) = sealed::Preparing::start(on, task, *strings, true);
            Some((Self(inner, on.clone(), group), bytes))
        })
    }

    /// Takes the messages of a round. The answers to the last reply go to Led::complaints.
    pub fn round(&mut self, messages: &Messages) -> Result<Turn<Led>, Stop> {
        Ok(match self.0.round(messages)? {
            Turn::Reply(reply) => Turn::Reply(reply),
            Turn::Done(batch, reply) => Turn::Done(
                Led {
                    batch: Some(Box::new(batch)),
                    on: self.1.clone(),
                    all: self.2.clone(),
                    due: true,
                    live: false,
                },
                reply,
            ),
        })
    }

    /// The indices of the parties whose messages the next round takes, by place. Helpers leave at the commit point.
    pub fn parties(&self) -> &[u8] {
        &self.0.group().old
    }

    /// The findings from the answers to handed tags.
    pub fn handed(&self, hand: &[Vec<u8>], answers: &Messages) -> Findings {
        sealed::handed(self.0.group(), &self.2.old, hand, answers)
    }

    /// The findings from the disclosures.
    pub fn identify(self, disclosures: &Messages) -> Findings {
        self.0.identify(disclosures)
    }
}

/// The coordinator's ready batch, with the sharing and the parties of its task. A failure or a complaint drops it.
pub struct Led {
    batch: Option<Box<Batch>>,
    on: Shared,
    all: Group,
    /// Whether the answers to a last reply wait to be judged.
    due: bool,
    /// Whether a phase runs.
    live: bool,
}

impl Led {
    /// The numbers of the attempts that are left.
    pub fn left(&self) -> Vec<u8> {
        self.batch.as_deref().map_or(Vec::new(), Batch::left)
    }

    /// Spends these attempts on a message, and gives the request for the holders. One phase runs at a time.
    pub fn ask(
        &mut self,
        numbers: &[u8],
        context: &[u8],
        message: &[u8],
    ) -> Result<(Online, Vec<u8>), Abort> {
        let batch = self.batch.as_mut().filter(|_| !self.due && !self.live).ok_or(Abort::OutOfTurn)?;
        let asked = Online::start(batch, &self.all.old, numbers, &framed(context, message)?)?;
        self.live = true;
        Ok(asked)
    }

    /// The same for the key file of the sharing, which came from the sharing named old.
    pub fn ask_key_file(&mut self, numbers: &[u8], old: &[u8]) -> Result<(Online, Vec<u8>), Abort> {
        let batch = self.batch.as_mut().filter(|_| !self.due && !self.live).ok_or(Abort::OutOfTurn)?;
        let asked = key_file::ask(batch, &self.all.old, numbers, &key_file::report(&self.on, old))?;
        self.live = true;
        Ok(asked)
    }

    /// Takes the messages of a round in a phase on this batch. The answers to a last reply go to complaints.
    pub fn round(&mut self, phase: &mut Online, messages: &Messages) -> Result<Turn<Vec<Vec<u8>>>, Failure> {
        let turn = phase.round(self.batch.as_ref().ok_or(Failure::Abort(Abort::OutOfTurn))?, messages);
        if !matches!(turn, Ok(_) | Err(Failure::Abort(Abort::OutOfTurn))) {
            self.batch = None;
        }
        self.live &= !matches!(turn, Ok(Turn::Done(..)));
        self.due |= matches!(&turn, Ok(Turn::Done(_, reply)) if !reply.private.is_empty());
        turn
    }

    /// The complaints among the holders' answers to the last reply of the batch or of a phase, if there are any. No
    /// request goes out before this call, and a batch that has ended judges nothing.
    pub fn complaints(&mut self, answers: &Messages) -> Option<Findings> {
        self.batch.as_ref()?;
        let found = complaints(&self.all.committed(), &self.all.old, answers);
        self.due = false;
        (!found.disputes.is_empty()).then_some(())?;
        self.batch = None;
        Some(found)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_refusal_that_ends_the_run_wipes_the_mark() {
        let made = Made(None, vec![1], Entry::default(), Some(waiting([7; 64])));
        assert_eq!(size_of_val(&made.3), size_of::<usize>());
        let mut party = Keying { run: None, old: Vec::new(), made: Some(Box::new(made)) };
        assert!(party.confirm(&[1]).is_err() && party.made.is_some());
        assert!(party.confirm(&[2]).is_err() && party.made.is_none());
    }
}
