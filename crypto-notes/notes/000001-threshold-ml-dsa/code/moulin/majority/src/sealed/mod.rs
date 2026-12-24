//! The sealed layer. It wraps key generation, resharing and batches, adds no round, and bears repeated seeds and copied
//! processes while one party of the session, in a batch a signer, is sound. From round 3 on a message opens only when
//! all parties have tagged one transcript hash, which also covers the private parts of replies.
//!
//! A sealed message holds a view tag for each other party, and then 48 zero bytes and the inner message under a stream.
//! If no reply follows it, a hash of each expected tag stands between the two.
//! A sealed reply holds the inner reply, the sum of the view tags for its reader, and the hashes of all private parts.
//! Each wrapper also runs an unsealed session, and then passes bytes through.
use moulin_core::hash::{Digest, encode, g, g_under, prf};
use moulin_core::secret::Secret;

use crate::channel::{Channel, Entry, same};
use crate::committee::{KEY, Task};
use crate::group::{Group, Kind, span, without};
use crate::suite::{PRIVATE, SEALED_COINS, SEALED_DRAW, SEALED_NONCE, SEALED_SECRET, TAG_HASH, VIEW_TAG};
use crate::wire::parts;
use crate::{Abort, require};

mod chain;
mod party;

pub use chain::{Chain, Keying, Opened, Preparing, Stop, follow_keygen, handed};
pub use party::{KeyGen, Layer, Prepare, Reshare};

/// The bytes of a tag.
pub const MARK: usize = 48;
/// The bytes of the hash of a private part, and of an expected tag.
pub const HASH: usize = 64;
/// The zero bytes that show whether a message has opened.
pub const ZEROS: usize = 48;
/// The last part of a sealed task.
const NAME: &[u8] = b"sealed";

/// A tag, or a sum of tags.
pub type Mark = [u8; MARK];

/// The sealed form of a task.
pub fn sealed_task(mut task: Task) -> Task {
    task.parts.push(NAME.to_vec());
    task.sealed = true;
    task
}

/// The bytes of the task inside the bytes of a sealed task.
pub fn inner_task(bytes: &[u8]) -> Result<&[u8], Abort> {
    let last = encode(&[NAME]);
    require(bytes.len() >= last.len() && bytes[bytes.len() - last.len()..] == last[..], Abort::Task)?;
    Ok(&bytes[..bytes.len() - last.len()])
}

/// What the one draw of a session reads.
pub struct Source {
    seed: Entry,
    pub(crate) hedge: Entry,
    period: u64,
}

impl Source {
    /// A seed that should be fresh, the party's lasting hedge, and the period of the clock by which sessions expire.
    pub fn new(seed: &[u8; 64], hedge: &[u8; 64], period: u64) -> Self {
        Self { seed: Secret::new(seed.to_vec()), hedge: Secret::new(hedge.to_vec()), period }
    }

    /// A nonce and then a secret, for this kind of session, an old or a new party, and its encapsulation key.
    pub fn draw(&self, kind: Kind, joins: bool, key: &[u8]) -> Entry {
        let (purpose, period) = ([kind as u8, joins as u8], self.period.to_le_bytes());
        let mut stream = prf(&self.hedge[..], SEALED_DRAW, &[&purpose, &period, &self.seed[..]]);
        let (drawn, mut out) = (Secret::new(stream.bytes::<KEY>()), Secret::new(vec![0; 2 * KEY]));
        prf(&drawn[..], SEALED_NONCE, &[key, &period]).fill(&mut out[..KEY]);
        prf(&drawn[..], SEALED_SECRET, &[key, &period]).fill(&mut out[KEY..]);
        out
    }
}

/// The places that are still in the session in this round. The old parties of a resharing leave after round 6.
pub fn taggers(group: &Group, round: usize) -> Vec<usize> {
    if group.kind == Kind::Reshare && round >= 7 { group.news() } else { span(0, group.size()) }
}

/// The tag from place i to place j under a label, where the channel's party is one of them.
fn tag(ch: &Channel, label: &str, on: &Digest, i: usize, j: usize) -> Secret<Mark> {
    let other = if i == ch.me { j } else { i };
    let key = &ch.pair_keys[KEY * other..KEY * (other + 1)];
    Secret::new(prf(key, label, &[&ch.group.number(i), &ch.group.number(j), on]).bytes())
}

/// The view tag that the channel's party expects from place i.
fn expected(ch: &Channel, i: usize) -> Secret<Mark> {
    tag(ch, VIEW_TAG, &ch.view, i, ch.me)
}

/// The coins of an encapsulation, from the secret of the draw, the task, both numbers and the receiver's key.
pub(crate) fn coins(secret: &[u8], task: &[u8], from: [u8; 2], to: [u8; 2], key: &[u8]) -> Secret<[u8; 32]> {
    Secret::new(prf(secret, SEALED_COINS, &[task, &from, &to, key]).bytes())
}

/// Adds bytes bit by bit.
fn add(sum: &mut [u8], more: &[u8]) {
    for k in 0..sum.len() {
        sum[k] ^= more[k];
    }
}

/// Adds the stream of a sender under a sum of tags.
fn stream(label: &str, sum: &[u8], on: &Digest, number: [u8; 2], bytes: &mut [u8]) {
    let (mut source, mut block, mut at) = (g_under(sum, label, &[on, &number]), Secret::new([0; 1_088]), 0);
    while at < bytes.len() {
        let end = bytes.len().min(at + 1_088);
        source.fill(&mut block[..end - at]);
        add(&mut bytes[at..end], &block[..end - at]);
        at = end;
    }
}

/// The hash of a tag that the party with number to expects. The context keeps a table of false tags from serving twice.
pub fn tag_hash(on: &Digest, from: [u8; 2], to: [u8; 2], tag: &[u8]) -> [u8; HASH] {
    g(TAG_HASH, &[on, &from, &to, tag]).bytes()
}

/// A message under the labels of its tags and its stream, and the sum of the tags that it expects.
fn close(
    ch: &Channel,
    marks: &str,
    covers: &str,
    on: &Digest,
    among: &[usize],
    last: bool,
    message: &[u8],
) -> (Vec<u8>, Entry) {
    let (others, mut sum) = (without(among, ch.me), Secret::new(vec![0; MARK]));
    let mut out = Vec::with_capacity((MARK + HASH) * others.len() + ZEROS + message.len());
    for k in 0..others.len() {
        out.extend_from_slice(&tag(ch, marks, on, ch.me, others[k])[..]);
    }
    for k in 0..others.len() {
        let due = tag(ch, marks, on, others[k], ch.me);
        add(&mut sum, &due[..]);
        if last {
            out.extend_from_slice(&tag_hash(
                on,
                ch.group.number(others[k]),
                ch.group.number(ch.me),
                &due[..],
            ));
        }
    }
    let start = out.len();
    out.extend_from_slice(&[0; ZEROS]);
    out.extend_from_slice(message);
    stream(covers, &sum, on, ch.group.number(ch.me), &mut out[start..]);
    (out, sum)
}

/// The hash of a private part, with the sum of tags that ends it.
fn private_hash(private: &[u8]) -> [u8; HASH] {
    g(PRIVATE, &[private]).bytes()
}

/// Tests the outer part of a reply, where due is the expected sum of tags or empty. It gives the length of the inner
/// reply, and leaves the list of hashes with the channel.
fn unwrap(ch: &mut Channel, due: &[u8], incoming: &[u8]) -> Result<usize, Abort> {
    let list = HASH * ch.group.size();
    require(incoming.len() >= list + due.len(), Abort::Malformed)?;
    let (end, inner) = (incoming.len() - list, incoming.len() - list - due.len());
    let own = &incoming[end + HASH * ch.me..end + HASH * (ch.me + 1)];
    require(private_hash(&incoming[parts(&incoming[..inner])[1]..end])[..] == *own, Abort::OwnEntryChanged)?;
    require(same(&incoming[inner..end], due), Abort::FalseTag)?;
    ch.tail = incoming[end..].to_vec();
    Ok(inner)
}
