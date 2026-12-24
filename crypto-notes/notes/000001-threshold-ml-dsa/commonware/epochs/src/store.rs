//! What a node keeps on disk besides blocks: its vote keys, and the state of membership.

use crate::block::read_members;
use crate::rules::{Change, Members, Params, Recorded, State, Term};
use crate::slots::{self, RECORD, Record, SLOT};
pub(crate) use crate::slots::{Slot, public};
use crate::wire::read_header;
use bytes::{BufMut, Bytes};
use chain_core::header::{HEADER, Header};
use chain_core::{DIGEST, Digest, bytes::get_u64, hash};
use chain_scheme::{Backend, Signature, VoteKey};
use commonware_codec::{Buf, EncodeSize, Error, RangeCfg, Read, ReadExt, Write};
use commonware_cryptography::PublicKey;
use commonware_runtime::{Blob, ReadOptions, Storage, WriteOptions};
use commonware_storage::{
    Context,
    metadata::{Config, Metadata},
};
use commonware_utils::sequence::U64;
use mldsa::keccak::Xof;
use std::sync::Arc;
use zeroize::{Zeroize, Zeroizing};

/// A secret of 32 bytes.
pub type Seed = Zeroizing<[u8; 32]>;

/// The seed of a vote key, and another secret for a service beside consensus. Each stays at one
/// place until it is wiped.
#[derive(Default)]
pub(crate) struct Coins {
    pub vote: Box<Seed>,
    pub service: Box<Seed>,
}

impl Coins {
    fn new(vote: &[u8], service: &[u8]) -> Self {
        let mut coins = Coins::default();
        coins.vote.copy_from_slice(vote);
        coins.service.copy_from_slice(service);
        coins
    }
}

/// Puts the key that genesis or a change lists into an empty key store, before the node's first
/// start, with the secret of a service beside consensus. It is false, and changes nothing, if the store holds
/// a record. A program of its own should do this, so that no copy of the seed stays in the node's memory or
/// settings.
pub async fn install(
    context: impl Context,
    key_partition: String,
    vote: &[u8; 32],
    service: &[u8; 32],
) -> bool {
    let mut keys = Keys::load(context, &key_partition).await;
    let empty = keys.is_new();
    if empty {
        keys.offer(&Coins::new(vote, service)).await;
    }
    empty
}

const ONLY: U64 = U64::new(0);

/// The digests of the identity and of genesis that the keys serve.
pub(crate) type Owner = [u8; 2 * DIGEST];

const NOBODY: Owner = [0; 2 * DIGEST];

/// What a write notes of the owner, as the place from which it copies.
#[derive(Clone, Copy)]
enum Binds {
    Both = 0,
    Chain = DIGEST as isize,
    Nothing = 2 * DIGEST as isize,
}

/// The owner with this identity on the chain with this genesis.
pub(crate) fn owner(identity: &[u8], genesis: &Digest) -> Owner {
    let mut owner = NOBODY;
    owner[..DIGEST].copy_from_slice(&hash::identity(identity));
    owner[DIGEST..].copy_from_slice(genesis);
    owner
}

/// Fresh bytes from the first start on a key store. The partitions that the node opens for the chain carry them in
/// their names, so a new key store meets nothing that an earlier holder of the machine has left there.
pub(crate) type Life = [u8; 16];

/// A file holds the number of the write, the life or zeros, the owner or zeros, the record, and a digest of these.
const OWNER: usize = 8 + 16;
const HEAD: usize = OWNER + 2 * DIGEST;
const BODY: usize = HEAD + RECORD;
const FILE: usize = BODY + DIGEST;

/// Bytes of stack that a digest of a file overwrites when it ends.
const DEPTH: usize = 16384;

fn digest(body: &[u8], out: &mut [u8]) {
    Xof::labelled(b"simplex-terms/keys").with(body).finish().squeeze(out);
}

fn seal(number: u64, life: &Life, owner: &Owner, record: &Record) -> Zeroizing<Vec<u8>> {
    ct::wiped!(DEPTH, {
        let mut file = Zeroizing::new(vec![0; FILE]);
        file[..8].copy_from_slice(&number.to_be_bytes());
        file[8..OWNER].copy_from_slice(life);
        file[OWNER..HEAD].copy_from_slice(owner);
        file[HEAD..BODY].copy_from_slice(record);
        let (body, end) = file.split_at_mut(BODY);
        digest(body, end);
        file
    })
}

/// Whether these bytes end with their digest. The verdict is public.
fn whole(file: &[u8; FILE]) -> bool {
    ct::wiped!(DEPTH, {
        let mut due = [0; DIGEST];
        digest(&file[..BODY], &mut due);
        ct::open(due.iter().zip(&file[BODY..]).fold(0, |differs, (a, b)| differs | (a ^ b)) == 0)
    })
}

/// The content of a file, if it is whole.
async fn read(file: &impl Blob, length: u64) -> Option<Box<Zeroizing<[u8; FILE]>>> {
    if length != FILE as u64 {
        return None;
    }
    let read = file.read_at(0, FILE, ReadOptions::default()).await.expect("the key store is read");
    let (mut read, mut bytes) = (read.coalesce(), Box::new(Zeroizing::new([0; FILE])));
    bytes.copy_from_slice(read.as_ref());
    read.as_mut().zeroize();
    whole(&bytes).then_some(bytes)
}

/// The seeds of vote keys. The store keeps two files of a fixed size, so each write lands on the bytes that it
/// replaces, and each write goes to both. The record and the buffers of reads and writes are wiped when they go.
/// Two numbered files, of which the newest whole one counts, are the idea of Commonware's metadata store.
pub(crate) struct Keys<E: Storage> {
    /// The files with their lengths. The second one holds the newest record, so it is written last.
    files: Option<[(E::Blob, u64); 2]>,
    /// The number of the newest write, or 0.
    number: u64,
    life: Life,
    /// The owner that the files name, and the one that runs the store.
    noted: Owner,
    user: Owner,
    held: Box<Zeroizing<Record>>,
}

impl<E: Storage> Keys<E> {
    /// Reads the store, and changes no byte of it. One file may be torn by a crash.
    async fn load(context: E, partition: &str) -> Self {
        let open = async |name: &[u8]| context.open(partition, name).await.expect("the key store opens");
        let mut files = [open(b"left").await, open(b"right").await];
        let (left, right) = (read(&files[0].0, files[0].1).await, read(&files[1].0, files[1].1).await);
        let number =
            |file: &Option<Box<Zeroizing<[u8; FILE]>>>| file.as_ref().map(|file| get_u64(&file[..], 0));
        let newest = if number(&left) > number(&right) {
            files.swap(0, 1);
            left
        } else {
            right
        };
        assert!(
            newest.is_some() || files.iter().any(|file| file.1 == 0),
            "no file of the key store is whole"
        );
        let held = Box::new(Zeroizing::new([0; RECORD]));
        let mut keys =
            Keys { files: Some(files), number: 0, life: [0; 16], noted: NOBODY, user: NOBODY, held };
        if let Some(file) = newest {
            keys.number = get_u64(&file[..], 0);
            keys.life.copy_from_slice(&file[8..OWNER]);
            keys.noted.copy_from_slice(&file[OWNER..HEAD]);
            keys.held.copy_from_slice(&file[HEAD..BODY]);
        }
        keys
    }

    /// Opens the store for `user`, and takes `fresh` as its life if it has none. It gives none, and changes nothing,
    /// if the store names another identity or genesis. A crash between the two writes of an erasure leaves one old
    /// copy, so the record is written again.
    pub async fn open(context: E, partition: &str, user: Owner, fresh: Life) -> Option<Self> {
        let mut keys = Keys { user, ..Self::load(context, partition).await };
        let mut parts = keys.noted.chunks(DIGEST).zip(user.chunks(DIGEST));
        if parts.any(|(noted, given)| noted != [0; DIGEST] && noted != given) {
            return None;
        }
        if keys.life == [0; 16] {
            keys.life = fresh;
        }
        keys.write(keys.record(), Binds::Nothing).await;
        Some(keys)
    }

    /// The prefix of the partitions of the chain that go with these keys.
    pub fn chain(&self, prefix: &str) -> String {
        format!("{prefix}-{:032x}", u128::from_be_bytes(self.life))
    }

    /// Whether no write has ended.
    fn is_new(&self) -> bool {
        self.number == 0
    }

    fn held(&self) -> &Record {
        assert!(self.files.is_some(), "no write was cut short");
        &self.held
    }

    /// A copy of the record, for a change.
    fn record(&self) -> Box<Zeroizing<Record>> {
        let mut record = Box::new(Zeroizing::new([0; RECORD]));
        record.copy_from_slice(self.held());
        record
    }

    /// Writes the record, which may now belong to the chain on which the node runs, or also to its name.
    async fn write(&mut self, record: Box<Zeroizing<Record>>, binds: Binds) {
        let mut files = self.files.take().expect("no write was cut short");
        self.noted[binds as usize..].copy_from_slice(&self.user[binds as usize..]);
        self.number += 1;
        let bytes = Bytes::from_owner(seal(self.number, &self.life, &self.noted, &record));
        self.held = record;
        for (file, length) in &mut files {
            // Bytes beyond the end are overwritten before they are cut.
            if let Some(surplus) = length.checked_sub(FILE as u64 + 1) {
                let zeros = vec![0; surplus as usize + 1];
                file.write_at(FILE as u64, zeros, WriteOptions::SYNC)
                    .await
                    .expect("the key store is written");
                file.resize(FILE as u64).await.expect("the key store is written");
                file.sync().await.expect("the key store syncs");
            }
            file.write_at(0, bytes.clone(), WriteOptions::SYNC).await.expect("the key store is written");
            *length = FILE as u64;
        }
        self.files = Some(files);
    }

    /// The secrets of a new key, from the record with the secrets that it holds, fresh bytes, the owner and the digest
    /// of the newest final block. Bytes that repeat bring back no earlier key unless these repeat too, and known
    /// bytes show no key while a seed of the record is unread.
    pub fn coins(&self, mut fresh: Coins, tip: &Digest) -> Coins {
        ct::wiped!(DEPTH, {
            let hash = Xof::labelled(b"simplex-terms/seed").with(&fresh.vote[..]).with(&fresh.service[..]);
            let mut out = hash.with(self.held()).with(&self.user).with(tip).finish();
            out.squeeze(&mut fresh.vote[..]);
            out.squeeze(&mut fresh.service[..]);
            fresh
        })
    }

    /// The secrets in `slot`.
    pub fn get(&self, slot: Slot) -> Option<Coins> {
        let (record, at) = (self.held(), slots::place(slot));
        slots::holds(record, slot).then(|| Coins::new(&record[at + 1..at + 33], &record[at + 33..at + SLOT]))
    }

    /// The secret of the service beside this key, in any slot.
    pub fn service<B: Backend>(&self, key: &VoteKey) -> Option<Box<Seed>> {
        let coins = self.get(slots::find::<B>(self.held(), Some(key))?)?;
        Some(coins.service)
    }

    /// The next key, if it was drawn in the term with this domain.
    pub fn next(&self, domain: &Digest) -> Option<Coins> {
        self.get(Slot::Next).filter(|_| slots::drawn(self.held(), domain))
    }

    /// Stores a key to offer, in place of an earlier offer.
    pub async fn offer(&mut self, coins: &Coins) {
        let mut record = self.record();
        slots::offer(&mut record, &coins.vote, &coins.service);
        self.write(record, Binds::Both).await;
    }

    /// Stores the next key, drawn in the term with this domain.
    pub async fn draw(&mut self, coins: &Coins, domain: &Digest) {
        let mut record = self.record();
        slots::draw(&mut record, &coins.vote, &coins.service, domain);
        self.write(record, Binds::Both).await;
    }

    /// Brings the keys to the term that `origin` opens, whose committee lists `listed` for this
    /// validator: that key runs, and the earlier running key and a next key of an earlier term are
    /// erased. An offer that is not yet taken stays. A second, equal call changes nothing, and neither does
    /// a call for a term before the one that the keys have reached, as when a node replays the
    /// chain: it gives false, and the node must not sign in such a term. `enters` tells whether the
    /// node goes on to vote in this term, and no call at the same height clears the note that it may have voted.
    /// A running key binds the store to the node's name and chain, and a turn above genesis to the chain.
    pub async fn settle<B: Backend>(
        &mut self,
        listed: Option<&VoteKey>,
        origin: &Header,
        enters: bool,
    ) -> bool {
        let mut record = self.record();
        let settled = slots::settle::<B>(&mut record, listed, origin, enters);
        if settled {
            let binds = match (slots::holds(&record, Slot::Running), origin.height) {
                (true, _) => Binds::Both,
                (false, 0) => Binds::Nothing,
                (false, _) => Binds::Chain,
            };
            self.write(record, binds).await;
        }
        settled
    }

    /// Comes before a call of `settle` that skips turns. A skipped turn may have listed an offered key that has
    /// signed a ready mark, so this key is erased unless the term that `origin` opens lists it for this validator.
    pub async fn skip<B: Backend>(&mut self, listed: Option<&VoteKey>, origin: &Header) {
        let mut record = self.record();
        if slots::skip::<B>(&mut record, listed, origin.height) {
            self.write(record, Binds::Nothing).await;
        }
    }

    /// Whether the offer stays: the recorded change or the committee lists it for this validator, or it signed a mark.
    pub fn keeps_offer<B: Backend>(&self, listed: Option<&VoteKey>, seated: Option<&VoteKey>) -> bool {
        slots::keeps_offer::<B>(self.held(), listed, seated)
    }

    /// Whether a change lists no key for this validator, or the one that it offers.
    pub fn offers<B: Backend>(&self, listed: Option<&VoteKey>) -> bool {
        slots::offers::<B>(self.held(), listed)
    }

    /// Notes that the offered key signs a ready mark.
    pub async fn mark(&mut self) {
        let mut record = self.record();
        slots::mark(&mut record);
        self.write(record, Binds::Both).await;
    }

    /// The counter.
    pub fn count(&self) -> u64 {
        slots::count(self.held())
    }

    /// The newest epoch in which the node was seen to hold a record of its votes.
    pub fn voted(&self) -> Option<u64> {
        slots::voted(self.held())
    }

    /// Sets the counter, and notes an epoch with a record of votes.
    pub async fn set_count(&mut self, value: u64, voted: Option<u64>) {
        let mut record = self.record();
        slots::set_count(&mut record, value, voted);
        self.write(record, Binds::Nothing).await;
    }

    /// Erases a running key that may have voted. A node whose record of its votes is gone or old
    /// calls this, since it could vote twice. The noted epoch goes too, since no held key has voted.
    pub async fn forget_votes(&mut self) {
        let mut record = self.record();
        slots::forget_votes(&mut record);
        self.write(record, Binds::Nothing).await;
    }
}

/// A counter beside the node's blocks and votes. The key store holds a second one, and the node
/// raises them in this order while it votes. Both of its files hold the newest value, so the loss of a file brings
/// back no older one.
pub(crate) struct Counter<E: Context>(Option<Metadata<E, U64, u64>>);

impl<E: Context> Counter<E> {
    pub(crate) async fn open(context: E, partition: String) -> Self {
        let config = Config { partition, codec_config: () };
        let store = Metadata::init(context, config).await.expect("the counter opens");
        Counter(Some(store.sync().await.expect("the counter syncs")))
    }

    pub(crate) fn get(&self) -> u64 {
        self.0.as_ref().expect("no write was cut short").get(&ONLY).copied().unwrap_or(0)
    }

    pub(crate) async fn set(&mut self, value: u64) {
        let store = self.0.take().expect("no write was cut short");
        let store = store.put_sync(ONLY, value).await.expect("the counter syncs");
        self.0 = Some(store.sync().await.expect("the counter syncs"));
    }
}

/// The term before the one in office, kept while it is needed.
#[derive(Clone)]
pub(crate) struct Previous<P: PublicKey> {
    /// Its domain.
    pub domain: Digest,
    /// Its members.
    pub members: Members<P>,
    /// This validator's attestation of the turn that ended it.
    pub attestation: Option<Signature>,
    /// The finalization of that turn, for a node that starts from it, else nothing.
    pub floor: Bytes,
    /// The payload of that turn, for such a node.
    pub payload: Bytes,
}

/// The state after the newest final block that changed it or ended an epoch.
#[derive(Clone)]
pub(crate) struct Snapshot<P: PublicKey> {
    /// The digest of genesis.
    pub genesis: Digest,
    /// The header of that block.
    pub header: Header,
    /// The state.
    pub state: State<P>,
    /// The term before.
    pub previous: Option<Previous<P>>,
    /// The height of the newest turn or change, which numbers the set of peers.
    pub peers_at: u64,
    /// The node must not go on with this store.
    pub dead: bool,
    /// The node has stopped inside a term, and still has to settle its keys on the turn that ends it.
    pub retires: bool,
}

impl<P: PublicKey> Write for Snapshot<P> {
    fn write(&self, buf: &mut impl BufMut) {
        self.genesis.write(buf);
        buf.put_slice(&self.header.encode());
        buf.put_slice(&self.state.term.origin.encode());
        self.state.term.members.write(buf);
        self.state.term.extras.write(buf);
        self.state.posts.write(buf);
        self.state.extras.write(buf);
        self.state.change.is_some().write(buf);
        if let Some(recorded) = &self.state.change {
            recorded.change.write(buf);
            recorded.ready.write(buf);
            recorded.extras.write(buf);
        }
        self.previous.is_some().write(buf);
        if let Some(previous) = &self.previous {
            previous.domain.write(buf);
            previous.members.write(buf);
            previous.attestation.write(buf);
            previous.floor.write(buf);
            previous.payload.write(buf);
        }
        self.peers_at.write(buf);
        self.dead.write(buf);
        self.retires.write(buf);
    }
}

impl<P: PublicKey> EncodeSize for Snapshot<P> {
    fn encode_size(&self) -> usize {
        let change =
            |r: &Recorded<P>| r.change.encode_size() + r.ready.encode_size() + r.extras.encode_size();
        let previous = |p: &Previous<P>| {
            let start = p.floor.encode_size() + p.payload.encode_size();
            DIGEST + p.members.encode_size() + p.attestation.encode_size() + start
        };
        DIGEST
            + 2 * HEADER
            + 12
            + self.state.term.members.encode_size()
            + self.state.term.extras.encode_size()
            + self.state.posts.encode_size()
            + self.state.extras.encode_size()
            + self.state.change.as_ref().map_or(0, change)
            + self.previous.as_ref().map_or(0, previous)
    }
}

impl<P: PublicKey> Read for Snapshot<P> {
    type Cfg = Params;

    fn read_cfg(buf: &mut impl Buf, params: &Params) -> Result<Self, Error> {
        let genesis = Digest::read(buf)?;
        let header = read_header(buf)?;
        let origin = read_header(buf)?;
        let term = Term::opened(params, &origin, read_members(buf, params)?)
            .ok_or(Error::Invalid("Snapshot", "committee"))?;
        let any = ((..).into(), (..).into());
        let term = term.with(&Vec::<Bytes>::read_cfg(buf, &any)?);
        let posts = Vec::read_cfg(buf, &(RangeCfg::exact(term.members.len()), ()))?;
        let mut state =
            State { term: Arc::new(term), posts, extras: Vec::read_cfg(buf, &any)?, change: None };
        if bool::read(buf)? {
            let change = Change::read_cfg(buf, params)?;
            let ready = Vec::read_cfg(buf, &(RangeCfg::exact(change.names.len()), ()))?;
            let extras = Vec::read_cfg(buf, &any)?;
            state.change =
                Some(Recorded { digest: change.digest(), change: Arc::new(change), ready, extras });
        }
        let mut previous = None;
        if bool::read(buf)? {
            previous = Some(Previous {
                domain: Digest::read(buf)?,
                members: read_members(buf, params)?,
                attestation: Option::read(buf)?,
                floor: Bytes::read_cfg(buf, &(..).into())?,
                payload: Bytes::read_cfg(buf, &(..).into())?,
            });
        }
        let (peers_at, dead, retires) = (u64::read(buf)?, bool::read(buf)?, bool::read(buf)?);
        Ok(Snapshot { genesis, header, state, previous, peers_at, dead, retires })
    }
}

/// The store of the snapshot. Both of its files hold the newest one, so the loss of a file brings back no older one.
pub(crate) struct Snapshots<E: Context, P: PublicKey> {
    store: Option<Metadata<E, U64, Snapshot<P>>>,
}

impl<E: Context, P: PublicKey> Snapshots<E, P> {
    /// Opens the store.
    pub async fn open(context: E, partition: String, params: Params) -> Self {
        let config = Config { partition, codec_config: params };
        let store = Metadata::init(context, config).await.expect("the state store opens");
        Snapshots { store: Some(store.sync().await.expect("the state store syncs")) }
    }

    /// The snapshot, if one was written.
    pub fn get(&self) -> Option<Snapshot<P>> {
        self.store.as_ref().expect("no write was cut short").get(&ONLY).cloned()
    }

    /// Writes the snapshot.
    pub async fn put(&mut self, snapshot: Snapshot<P>) {
        let store = self.store.take().expect("no write was cut short");
        let store = store.put_sync(ONLY, snapshot).await.expect("the state store syncs");
        self.store = Some(store.sync().await.expect("the state store syncs"));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rules::committee;
    use chain_scheme::RustCrypto;
    use commonware_cryptography::{Signer as _, ed25519::PrivateKey};
    use commonware_runtime::{Runner as _, Supervisor as _, deterministic};

    fn turn(height: u64) -> Header {
        Header { height, parent: [0; 48], domain: [0; 48], next: [1; 48], body: [0; 48] }
    }

    async fn open<E: Storage>(context: E) -> Keys<E> {
        Keys::open(context, "keys", [1; 96], [4; 16]).await.unwrap()
    }

    fn files(context: &deterministic::Context, partition: &str) -> [Vec<u8>; 2] {
        [&b"left"[..], b"right"].map(|name| context.logical_blob(partition, name).unwrap())
    }

    /// Removes the file with the higher number.
    async fn lose_newer(context: &deterministic::Context, partition: &str) {
        let [left, right] = files(context, partition).map(|file| file.get(..8).map(Vec::from));
        context.remove(partition, Some(if left > right { b"left" } else { b"right" })).await.unwrap();
    }

    fn held<E: Storage>(keys: &Keys<E>) -> [Option<u8>; 3] {
        [Slot::Running, Slot::Next, Slot::Offered].map(|slot| keys.get(slot).map(|coins| coins.vote[0]))
    }

    #[test]
    fn keys_move_forward_only() {
        deterministic::Runner::seeded(0).start(|context| async move {
            let key = |byte| public::<RustCrypto>(&[byte; 32]);
            assert!(install(context.child("first"), "keys".into(), &[1; 32], &[11; 32]).await);
            assert!(!install(context.child("again"), "keys".into(), &[9; 32], &[19; 32]).await);
            let mut keys = open(context.child("keys")).await;
            assert!(keys.settle::<RustCrypto>(Some(&key(1)), &turn(17), true).await);
            let coins = |byte| Coins::new(&[byte; 32], &[10 + byte; 32]);
            keys.draw(&coins(2), &turn(17).digest()).await;
            keys.offer(&coins(3)).await;
            for (height, enters) in [(5, false), (11, true)] {
                assert!(!keys.settle::<RustCrypto>(None, &turn(height), enters).await);
                assert_eq!(held(&keys), [Some(1), Some(2), Some(3)]);
            }
            assert!(keys.settle::<RustCrypto>(Some(&key(1)), &turn(17), true).await);
            assert_eq!(held(&keys), [Some(1), Some(2), Some(3)]);
            assert!(keys.settle::<RustCrypto>(Some(&key(2)), &turn(23), true).await);
            assert_eq!(held(&keys), [Some(2), None, Some(3)]);
            assert!(keys.settle::<RustCrypto>(Some(&key(2)), &turn(29), true).await);
            assert_eq!(held(&keys), [Some(2), None, Some(3)]);
            assert!(keys.settle::<RustCrypto>(Some(&key(3)), &turn(35), true).await);
            assert_eq!(held(&keys), [Some(3), None, None]);
            assert_eq!(**keys.service::<RustCrypto>(&key(3)).unwrap(), [13; 32]);
            assert!(keys.service::<RustCrypto>(&key(2)).is_none());
            assert!(keys.settle::<RustCrypto>(None, &turn(41), true).await);
            assert_eq!(held(&keys), [None, None, None]);
        });
    }

    #[test]
    fn bytes_that_repeat_bring_back_no_key() {
        deterministic::Runner::seeded(0).start(|context| async move {
            let mut seen = vec![vec![9; 32]];
            for (partition, first, user, tip, vote, service) in [
                ("a", 1, 1, 1, 9, 9),
                ("b", 2, 1, 1, 9, 9),
                ("c", 1, 2, 1, 9, 9),
                ("d", 1, 1, 2, 9, 9),
                ("e", 1, 1, 1, 8, 9),
                ("f", 1, 1, 1, 9, 8),
            ] {
                install(context.child(partition), partition.into(), &[first; 32], &[0; 32]).await;
                let place = context.child(partition).child("node");
                let mut keys = Keys::open(place, partition, [user; 96], [4; 16]).await.unwrap();
                for _ in 0..2 {
                    let coins = keys.coins(Coins::new(&[vote; 32], &[service; 32]), &[tip; 48]);
                    keys.draw(&coins, &[0; 48]).await;
                    seen.extend([coins.vote.to_vec(), coins.service.to_vec()]);
                }
            }
            let count = seen.len();
            seen.sort();
            seen.dedup();
            assert_eq!(seen.len(), count);
        });
    }

    #[test]
    fn a_skip_erases_an_offer_that_signed_its_mark() {
        for (marked, height, listed, kept) in [
            (true, 23, false, false),
            (false, 23, false, true),
            (true, 17, false, true),
            (true, 23, true, true),
        ] {
            deterministic::Runner::seeded(0).start(|context| async move {
                let mut keys = open(context.child("keys")).await;
                keys.settle::<RustCrypto>(None, &turn(17), true).await;
                keys.offer(&Coins::new(&[3; 32], &[13; 32])).await;
                if marked {
                    keys.mark().await;
                }
                let key = public::<RustCrypto>(&[3; 32]);
                keys.skip::<RustCrypto>(listed.then_some(&key), &turn(height)).await;
                assert_eq!(held(&keys)[2].is_some(), kept);
            });
        }
    }

    #[test]
    fn seeds_stay_in_place_when_they_are_moved() {
        let coins = Coins::new(&[1; 32], &[2; 32]);
        let before = (coins.vote.as_ptr(), coins.service.as_ptr());
        let moved = Box::new(coins);
        assert_eq!((moved.vote.as_ptr(), moved.service.as_ptr()), before);
    }

    /// Whether eight bytes of the secret stay below the caller of f.
    #[cfg(target_os = "linux")]
    fn stays(secret: &[u8; 32], f: &mut dyn FnMut()) -> bool {
        use std::{fs::File, hint::black_box, os::unix::fs::FileExt};
        #[inline(never)]
        fn below(f: &mut dyn FnMut()) {
            let room = [0u8; 4096];
            black_box(&room);
            black_box(f)();
            black_box(&room);
        }
        #[inline(never)]
        fn clear() {
            black_box(&mut [0u8; 128 << 10]);
        }
        let (memory, mut stack) = (File::open("/proc/self/mem").unwrap(), vec![0; 64 << 10]);
        clear();
        below(f);
        memory.read_exact_at(&mut stack, &raw const memory as u64 - (64 << 10)).unwrap();
        stack.windows(8).any(|bytes| secret.chunks(8).any(|part| part == bytes))
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn the_secret_of_a_service_leaves_no_copy_on_the_stack() {
        static SECRET: [u8; 32] = *b"these 32 bytes stand for a seed.";
        deterministic::Runner::seeded(0).start(|context| async move {
            install(context.child("first"), "keys".into(), &[1; 32], &SECRET).await;
            let keys = open(context.child("keys")).await;
            let (key, mut kept) = (public::<RustCrypto>(&[1; 32]), Vec::with_capacity(1));
            assert!(!stays(&SECRET, &mut || kept.push(keys.service::<RustCrypto>(&key))));
            assert!(kept[0].is_some());
            // The control: a copy in a dead frame is seen.
            assert!(stays(&SECRET, &mut || _ = std::hint::black_box(&{ SECRET })));
        });
    }

    #[test]
    fn the_noted_epoch_goes_with_the_votes() {
        deterministic::Runner::seeded(0).start(|context| async move {
            install(context.child("first"), "keys".into(), &[1; 32], &[11; 32]).await;
            let mut keys = open(context.child("keys")).await;
            for enters in [false, true] {
                keys.settle::<RustCrypto>(Some(&public::<RustCrypto>(&[1; 32])), &turn(17), enters).await;
                keys.set_count(1, Some(9)).await;
                keys.forget_votes().await;
                assert_eq!((keys.voted(), held(&keys)[0]), (None, (!enters).then_some(1)));
            }
        });
    }

    #[test]
    fn the_loss_of_a_file_brings_back_no_older_snapshot() {
        deterministic::Runner::seeded(0).start(|context| async move {
            let (length, refresh, quiet, extra, form) = (2, 0, 1, 0, 0);
            let (distinct, labelled, max_members, max_items, max_payload) = (false, false, 4, 1, 0);
            let params = Params {
                length,
                refresh,
                quiet,
                extra,
                distinct,
                labelled,
                addressed: false,
                form,
                max_members,
                max_items,
                max_payload,
            };
            let member =
                |i: u8| (PrivateKey::from_seed(i.into()).public_key(), public::<RustCrypto>(&[i; 32]));
            let members = Members::from_iter_dedup((0..4).map(member));
            let header = Header { next: committee(&params, &members).unwrap().digest(), ..turn(0) };
            let state = State::fresh(Term::opened(&params, &header, members).unwrap());
            let (genesis, dead, retires) = ([3; 48], false, false);
            let first = Snapshot { genesis, header, state, previous: None, peers_at: 1, dead, retires };
            let mut store = Snapshots::open(context.child("first"), "state".into(), params).await;
            store.put(first.clone()).await;
            store.put(Snapshot { dead: true, ..first }).await;
            for life in ["second", "third"] {
                drop(store);
                lose_newer(&context, "state").await;
                store = Snapshots::open(context.child(life), "state".into(), params).await;
                assert!(store.get().is_some_and(|snapshot| snapshot.dead), "{life}");
            }
        });
    }

    #[test]
    fn the_loss_of_a_file_brings_back_no_older_count() {
        deterministic::Runner::seeded(0).start(|context| async move {
            let mut counter = Counter::open(context.child("first"), "counter".into()).await;
            counter.set(1).await;
            counter.set(2).await;
            for life in ["second", "third"] {
                drop(counter);
                lose_newer(&context, "counter").await;
                counter = Counter::open(context.child(life), "counter".into()).await;
                assert_eq!(counter.get(), 2, "{life}");
            }
        });
    }

    async fn put(context: &impl Storage, name: &[u8], at: u64, bytes: &[u8]) {
        let file = context.open("keys", name).await.unwrap().0;
        file.write_at(at, bytes.to_vec(), WriteOptions::SYNC).await.unwrap();
    }

    #[test]
    fn an_erasure_that_was_cut_short_is_finished_at_the_next_start() {
        for name in [&b"left"[..], b"right"] {
            deterministic::Runner::seeded(0).start(|context| async move {
                let shows = |file: &&Vec<u8>| file.windows(32).any(|window| window == [7; 32]);
                let copies = || files(&context, "keys").iter().filter(shows).count();
                install(context.child("first"), "keys".into(), &[7; 32], &[17; 32]).await;
                assert_eq!(copies(), 2);
                put(&context, name, 0, &seal(2, &[0; 16], &NOBODY, &[0; RECORD])).await;
                assert_eq!(copies(), 1);
                assert!(!install(context.child("again"), "keys".into(), &[9; 32], &[19; 32]).await);
                assert_eq!(copies(), 1);
                open(context.child("next")).await;
                assert_eq!(copies(), 0);
            });
        }
    }

    /// One file is changed in its number, life, owner, record or digest, cut, or made longer.
    #[test]
    fn a_damaged_file_gives_way_to_the_other() {
        let places =
            [7, 8, OWNER, HEAD, HEAD + 2 * SLOT + 1, BODY - 1, BODY, FILE - 1, FILE, FILE + 9, usize::MAX];
        for (name, at) in [&b"left"[..], b"right"].into_iter().flat_map(|name| places.map(|at| (name, at))) {
            deterministic::Runner::seeded(0).start(|context| async move {
                install(context.child("first"), "keys".into(), &[7; 32], &[17; 32]).await;
                let record: Record = files(&context, "keys")[0][HEAD..BODY].try_into().unwrap();
                if at == usize::MAX {
                    let file = context.open("keys", name).await.unwrap().0;
                    file.resize(FILE as u64 - 1).await.unwrap();
                    file.sync().await.unwrap();
                } else {
                    put(&context, name, at as u64, &[200]).await;
                }
                assert_eq!(held(&open(context.child("next")).await), [None, None, Some(7)], "{at}");
                let due = seal(2, &[4; 16], &NOBODY, &record).to_vec();
                assert!(files(&context, "keys") == [due.clone(), due], "{at}");
            });
        }
    }

    #[test]
    fn the_digest_covers_each_byte() {
        let mut file: [u8; FILE] = seal(1, &[4; 16], &[1; 96], &[5; RECORD])[..].try_into().unwrap();
        assert!(whole(&file));
        for at in 0..FILE {
            file[at] ^= 1;
            assert!(!whole(&file), "{at}");
            file[at] ^= 1;
        }
    }

    #[test]
    #[should_panic(expected = "no file of the key store is whole")]
    fn two_damaged_files_stop_the_node() {
        deterministic::Runner::seeded(0).start(|context| async move {
            install(context.child("first"), "keys".into(), &[7; 32], &[17; 32]).await;
            put(&context, b"left", 200, &[200]).await;
            put(&context, b"right", 200, &[200]).await;
            open(context.child("next")).await;
        });
    }

    #[test]
    fn a_first_write_that_was_torn_leaves_an_empty_store() {
        deterministic::Runner::seeded(0).start(|context| async move {
            put(&context, b"left", 0, &[7; 200]).await;
            assert!(install(context.child("first"), "keys".into(), &[8; 32], &[18; 32]).await);
            assert_eq!(held(&open(context.child("next")).await), [None, None, Some(8)]);
        });
    }

    /// The disk fails at the first write of a start. The only whole file must not be the one that it tears.
    #[test]
    fn the_newest_file_is_written_last() {
        for name in [&b"left"[..], b"right"] {
            deterministic::Runner::seeded(0).start(|context| async move {
                install(context.child("first"), "keys".into(), &[7; 32], &[17; 32]).await;
                put(&context, name, 200, &[200]).await;
                let keys = Keys::load(context.child("next"), "keys").await;
                let (first, _) = &keys.files.as_ref().unwrap()[0];
                first.write_at(0, vec![0; 9], WriteOptions::SYNC).await.unwrap();
                drop(keys);
                assert_eq!(held(&open(context.child("last")).await), [None, None, Some(7)]);
            });
        }
    }

    #[test]
    fn keys_take_their_owner_once_they_serve_a_chain() {
        for step in 0..9 {
            deterministic::Runner::seeded(0).start(|context| async move {
                install(context.child("first"), "keys".into(), &[1; 32], &[11; 32]).await;
                let (mut keys, key) = (open(context.child("keys")).await, public::<RustCrypto>(&[1; 32]));
                let coins = Coins::new(&[2; 32], &[12; 32]);
                match step {
                    0 => {}
                    1 => _ = keys.settle::<RustCrypto>(None, &turn(0), true).await,
                    2 => keys.set_count(3, None).await,
                    3 => keys.forget_votes().await,
                    4 => _ = keys.settle::<RustCrypto>(Some(&key), &turn(0), false).await,
                    5 => _ = keys.settle::<RustCrypto>(None, &turn(5), false).await,
                    6 => keys.draw(&coins, &[0; 48]).await,
                    7 => keys.offer(&coins).await,
                    _ => keys.mark().await,
                }
                keys.forget_votes().await;
                drop(keys);
                for differs in [0, 47, 48, 95] {
                    let (before, mut other) = (files(&context, "keys"), [1; 96]);
                    other[differs] = 2;
                    let opens = Keys::open(context.child("other"), "keys", other, [5; 16]).await.is_some();
                    let free = step < 4 || (step == 5 && differs < 48);
                    assert_eq!((opens, files(&context, "keys") != before), (free, free), "{step}");
                }
                let own = Keys::open(context.child("own"), "keys", [1; 96], [6; 16]).await.unwrap();
                assert_eq!(own.chain("a"), format!("a-{}", "04".repeat(16)));
            });
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn the_digest_of_a_file_leaves_no_state_on_the_stack() {
        let (file, mut kept) = (seal(1, &[4; 16], &NOBODY, &[5; RECORD]), Vec::with_capacity(1));
        let (end, file) = (file[BODY..BODY + 32].try_into().unwrap(), file[..].try_into().unwrap());
        assert!(!stays(end, &mut || kept.push(seal(1, &[4; 16], &NOBODY, &[5; RECORD]))));
        assert!(!stays(end, &mut || assert!(whole(file))));
    }
}
