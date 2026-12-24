//! What the roots share: records of sharings, their proofs, and the framing of requests.
#![allow(clippy::manual_is_multiple_of)]

use crate::cores;
use crate::ext;
use crate::signer::{Job, Progress, Said, Seed};
use chain_core::bytes::{get_digest, get_u64, put_u64};
use chain_core::{DIGEST, Digest, SIGNATURE};
use moulin_majority::committee::{Committee, KEM_KEY, Shared};
use zeroize::Zeroizing;

/// How a root describes the committee of a move, from its number, term, holders and their keys.
pub trait Describe {
    fn committee(order: u64, domain: &Digest, holders: &[Digest], keys: &[Vec<u8>]) -> Option<Committee>;
}

/// The bytes of a record before the vector t: number, domain, name and the seed of the matrix.
const HEAD: usize = 8 + DIGEST + 64 + 32;
/// The bytes of one holder.
const LINE: usize = DIGEST + KEM_KEY;

/// The public part of a sharing, with the number of its move, its term and its holders' identities.
#[derive(Clone)]
pub struct Record {
    pub order: u64,
    pub domain: Digest,
    pub holders: Vec<Digest>,
    pub shared: Shared,
}

impl Record {
    pub fn encode(&self) -> Vec<u8> {
        let (shared, mut out) = (&self.shared, Vec::new());
        put_u64(&mut out, self.order);
        out.extend_from_slice(&self.domain);
        out.extend_from_slice(&shared.name);
        out.extend_from_slice(&cores::write_key(&shared.key));
        for i in 0..self.holders.len() {
            out.extend_from_slice(&self.holders[i]);
            out.extend_from_slice(shared.committee.key(i as u8 + 1));
        }
        out
    }

    pub fn decode<D: Describe>(input: &[u8]) -> Option<Self> {
        let end = HEAD + cores::t_bytes();
        if input.len() < end || (input.len() - end) % LINE != 0 || !cores::t_fits(&input[HEAD..end]) {
            return None;
        }
        let (mut holders, mut keys) = (Vec::new(), Vec::new());
        for i in 0..(input.len() - end) / LINE {
            let at = end + LINE * i;
            holders.push(get_digest(input, at));
            keys.push(input[at + DIGEST..at + LINE].to_vec());
        }
        let (order, domain, mut name, mut rho) = (get_u64(input, 0), get_digest(input, 8), [0; 64], [0; 32]);
        name.copy_from_slice(&input[8 + DIGEST..HEAD - 32]);
        rho.copy_from_slice(&input[HEAD - 32..HEAD]);
        let key = cores::read_key(&rho, &input[HEAD..end]);
        let committee = D::committee(order, &domain, &holders, &keys)?;
        Some(Self { order, domain, holders, shared: Shared { name, committee, key } })
    }

    /// What the key signs to prove this record.
    pub fn claim(&self) -> Vec<u8> {
        joined(b"side-signer/holds", &ext::hash(b"side-signer/record", &self.encode()))
    }
}

/// The newest sharing that is known to serve, with its proof once there is one.
pub type Serving = Option<(Record, Option<Vec<u8>>)>;

/// One more than the number of the serving record if it is proved, else 0.
pub fn proved(serving: &Serving) -> u64 {
    match serving {
        Some((record, Some(_))) => record.order.saturating_add(1),
        _ => 0,
    }
}

/// Whether the serving record names this holder.
pub fn names(serving: &Serving, id: &Digest) -> bool {
    match serving {
        Some((record, _)) => record.holders.contains(id),
        None => false,
    }
}

/// The holders of the serving record who are no members.
pub fn leavers(serving: &Serving, members: &[Digest]) -> Vec<Digest> {
    match serving {
        Some((record, _)) => without(&record.holders, members),
        None => Vec::new(),
    }
}

/// Whether the key has yet to move in the term with this domain.
pub fn stale(serving: &Serving, domain: &Digest, first: bool) -> bool {
    match serving {
        Some((record, _)) => record.domain != *domain && !first,
        None => true,
    }
}

/// Whether a part that the proved record does not name still has to hand that record on.
pub fn hands(serving: &Serving, me: &Digest, heard: usize) -> bool {
    match serving {
        Some((record, Some(_))) => {
            !record.holders.contains(me) && heard <= chain_core::committee::faults(record.holders.len())
        }
        _ => false,
    }
}

/// The proof and the record, as a notice.
fn whole(serving: &Serving) -> Option<Vec<u8>> {
    match serving {
        Some((record, Some(proof))) => Some(joined(proof, &record.encode())),
        _ => None,
    }
}

/// The answer to a greeting.
fn greeted(
    serving: &Serving,
    heard: &mut Vec<Digest>,
    me: &Digest,
    from: &Digest,
    theirs: u64,
) -> Option<Said> {
    let own = proved(serving);
    if names(serving, from) && theirs >= own && !heard.contains(from) {
        heard.push(*from);
    }
    if own == theirs && !(names(serving, me) && !names(serving, from)) {
        return None;
    }
    let answer = if own > theirs { whole(serving)? } else { own.to_be_bytes().to_vec() };
    Some(Said::Back(answer))
}

/// Reads a notice. A greeting draws the whole record from a part that is ahead, and a greeting from one
/// behind. A holder also tells any other part that the same record serves with it, which that part
/// notes in `heard`. A newer record counts with its proof under `key`.
pub fn hear<D: Describe>(
    serving: &Serving,
    key: &[u8],
    heard: &mut Vec<Digest>,
    me: &Digest,
    from: &Digest,
    notice: &[u8],
) -> Result<(Record, Vec<u8>), Option<Said>> {
    if notice.len() == 8 {
        return Err(greeted(serving, heard, me, from, get_u64(notice, 0)));
    }
    if notice.len() < SIGNATURE {
        return Err(None);
    }
    let proof = &notice[..SIGNATURE];
    let Some(record) = Record::decode::<D>(&notice[SIGNATURE..]) else { return Err(None) };
    let newer = record.order.saturating_add(1) > proved(serving) && ext::verify(key, &record.claim(), proof);
    if newer { Ok((record, proof.to_vec())) } else { Err(None) }
}

/// A seed for the use `k` of one call.
pub fn derive(seed: &Seed, k: [u8; 2]) -> Seed {
    let mut out = [0; 64];
    mldsa::Xof::labelled(b"side-signer/seed").with(seed).with(&k).finish().squeeze(&mut out);
    out
}

/// The message of FIPS 204 for the empty context string.
pub fn framed(message: &[u8]) -> Vec<u8> {
    joined(&[0, 0], message)
}

/// Two public strings in a row.
pub fn joined(first: &[u8], second: &[u8]) -> Vec<u8> {
    let mut out = first.to_vec();
    out.extend_from_slice(second);
    out
}

/// The first place of `id`.
pub fn position(list: &[Digest], id: &Digest) -> Option<usize> {
    let mut at = None;
    for i in 0..list.len() {
        if at.is_none() && list[i] == *id {
            at = Some(i);
        }
    }
    at
}

/// The identities of `list` that `out` lacks.
pub fn without(list: &[Digest], out: &[Digest]) -> Vec<Digest> {
    let mut kept = Vec::new();
    for i in 0..list.len() {
        if !out.contains(&list[i]) {
            kept.push(list[i]);
        }
    }
    kept
}

/// Whether each key has the length of an encapsulation key.
pub fn sized(keys: &[Vec<u8>]) -> bool {
    let mut sized = true;
    for i in 0..keys.len() {
        sized = sized && keys[i].len() == KEM_KEY;
    }
    sized
}

/// Drops the items whose mark is not set, in place.
pub fn keep<T>(items: &mut Vec<T>, marks: &[bool]) {
    let mut i = items.len();
    while i > 0 {
        i -= 1;
        if !marks[i] {
            items.remove(i);
        }
    }
}

pub fn put_item(out: &mut Vec<u8>, tag: u8, bytes: &[u8]) {
    out.push(tag);
    put_u64(out, bytes.len() as u64);
    out.extend_from_slice(bytes);
}

/// An item, by its place in the bytes that hold it, so that no secret is copied.
#[derive(Clone, Copy)]
pub struct Item {
    pub tag: u8,
    from: usize,
    to: usize,
}

impl Item {
    pub fn of(self, input: &[u8]) -> &[u8] {
        &input[self.from..self.to]
    }
}

fn item_at(input: &[u8], at: usize) -> Option<Item> {
    if input.len() - at < 9 {
        return None;
    }
    let size = get_u64(input, at + 1);
    if size > (input.len() - at - 9) as u64 {
        return None;
    }
    Some(Item { tag: input[at], from: at + 9, to: at + 9 + size as usize })
}

pub fn get_items(input: &[u8]) -> Option<Vec<Item>> {
    let (mut out, mut at, mut formed) = (Vec::new(), 0, true);
    while formed && at < input.len() {
        match item_at(input, at) {
            Some(item) => {
                out.push(item);
                at = item.to;
            }
            None => formed = false,
        }
    }
    if formed { Some(out) } else { None }
}

/// The items, or none if the bytes are malformed.
pub fn any_items(input: &[u8]) -> Vec<Item> {
    get_items(input).unwrap_or_default()
}

/// The seed in these bytes, if they have its length.
pub fn seed_in(bytes: &[u8]) -> Option<&Seed> {
    bytes.try_into().ok()
}

/// The name of a sharing at the front of at least 64 bytes.
pub fn name_in(bytes: &[u8]) -> [u8; 64] {
    let mut name = [0; 64];
    name.copy_from_slice(&bytes[..64]);
    name
}

/// The keys of a committee.
pub fn keys(committee: &Committee) -> Vec<Vec<u8>> {
    let mut keys = Vec::new();
    for i in 0..committee.n() {
        keys.push(committee.key(i as u8 + 1).to_vec());
    }
    keys
}

/// The proof, or no bytes.
pub fn shown(proof: &Option<Vec<u8>>) -> Vec<u8> {
    match proof {
        Some(proof) => proof.clone(),
        None => Vec::new(),
    }
}

fn size(items: &[(u8, Zeroizing<Vec<u8>>)]) -> usize {
    let mut size = 0;
    for i in 0..items.len() {
        size += 9 + items[i].1.len();
    }
    size
}

/// The head and the items, with room for `spare` more bytes. The buffer never moves, so that no copy of a secret is
/// left behind.
pub fn laid(head: &[u8], items: &[(u8, Zeroizing<Vec<u8>>)], spare: usize) -> Zeroizing<Vec<u8>> {
    let mut out = Zeroizing::new(Vec::with_capacity(head.len() + size(items) + spare));
    out.extend_from_slice(head);
    for i in 0..items.len() {
        put_item(&mut out, items[i].0, &items[i].1);
    }
    out
}

pub fn moves(job: &Job) -> bool {
    matches!(job, Job::Move { .. })
}

pub fn proves(job: &Job) -> bool {
    matches!(job, Job::Prove)
}

/// The message of a job that signs one.
pub fn message(job: &Job) -> Vec<u8> {
    match job {
        Job::Sign(message) => message.clone(),
        _ => Vec::new(),
    }
}

pub fn or_failed(progress: Option<Progress>) -> Progress {
    match progress {
        Some(progress) => progress,
        None => Progress::Failed,
    }
}
