//! Cards, their three certificates, and the checks of a client.
//!
//! A card names a short-lived key, the members who hold its shares, and the headers that it may
//! sign. All functions here are pure and read public values alone.

use chain_core::bytes::{get_digest, get_u16, get_u64, put_u16, put_u64, same};
use chain_core::committee::{Committee, MAX_MEMBERS, faults, quorum};
use chain_core::header::Header;
use chain_core::{DIGEST, Digest, KEY, NONE, list};

pub use chain_core::vote::{ENDORSE, ENROL, VOUCH};

/// Bytes of the terms.
pub const TERMS: usize = DIGEST + 2 + 8;
/// The greatest depth of the tree over a batch of cards.
pub const MAX_DEPTH: usize = 11;

/// What a key may sign: final headers of one term, in one generation of heights, at the slots of
/// one coordinator.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Terms {
    /// The domain of the term.
    pub domain: Digest,
    /// The member who coordinates the key.
    pub coordinator: usize,
    /// The generation.
    pub generation: u64,
}

impl Terms {
    /// The encoding: domain, coordinator, generation.
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.domain);
        put_u16(&mut out, self.coordinator);
        put_u64(&mut out, self.generation);
        out
    }

    /// The terms that `input` encodes.
    pub fn decode(input: &[u8]) -> Option<Terms> {
        if input.len() != TERMS {
            return None;
        }
        Some(Terms {
            domain: get_digest(input, 0),
            coordinator: get_u16(&input[DIGEST..]),
            generation: get_u64(input, DIGEST + 2),
        })
    }

    /// Whether a key with these terms may sign the final header of this height and domain, in a
    /// committee of `n` with `slots` slots of each member in a generation.
    pub fn cover(&self, n: usize, slots: u64, height: u64, domain: &Digest) -> bool {
        n > 0
            && slots > 0
            && same(&self.domain, domain)
            && coordinator(n, height) == self.coordinator
            && generation(n, slots, height) == self.generation
    }
}

/// The member who coordinates `height`, for `n` at least 1.
pub fn coordinator(n: usize, height: u64) -> usize {
    (height % n as u64) as usize
}

/// The generation of `height`, for `n` and `slots` at least 1.
pub fn generation(n: usize, slots: u64, height: u64) -> u64 {
    height / n as u64 / slots
}

/// A short-lived key with its terms and signers.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Card {
    /// What the key may sign.
    pub terms: Terms,
    /// The number N of members of the committee.
    pub members: usize,
    /// The members who hold shares, in ascending order.
    pub signers: Vec<usize>,
    /// The ML-DSA-65 public key.
    pub key: Vec<u8>,
}

/// Bytes of a card over `n` members.
pub fn card_size(n: usize) -> usize {
    TERMS + list::head(n) + KEY
}

impl Card {
    /// The encoding: terms, N and a bitmap of the signers as in a list, key.
    pub fn encode(&self) -> Option<Vec<u8>> {
        if self.key.len() != KEY {
            return None;
        }
        let mut out = self.terms.encode();
        out.extend_from_slice(&list::encode_head(self.members, &self.signers)?);
        out.extend_from_slice(&self.key);
        Some(out)
    }

    /// The card that `input` encodes. Each card has one encoding.
    pub fn decode(input: &[u8]) -> Option<Card> {
        if input.len() < TERMS + 2 {
            return None;
        }
        let members = get_u16(&input[TERMS..]);
        if members == 0 || members > MAX_MEMBERS || input.len() != card_size(members) {
            return None;
        }
        let terms = Terms::decode(&input[..TERMS])?;
        let mut signers = Vec::new();
        let mut i = 0;
        while i < 8 * (list::head(members) - 2) {
            if (input[TERMS + 2 + i / 8] >> (i % 8)) & 1 == 1 {
                if i >= members {
                    return None;
                }
                signers.push(i);
            }
            i += 1;
        }
        Some(Card { terms, members, signers, key: input[input.len() - KEY..].to_vec() })
    }
}

/// The digest of an encoded card.
pub fn digest(card: &[u8]) -> Digest {
    crate::alt::ext::hash(b"side-signer/card", card)
}

/// The digest of an enrolment in the move `order` of the root key.
pub fn enrolment(order: u64, body: &[u8]) -> Digest {
    let mut both = Vec::new();
    put_u64(&mut both, order);
    both.extend_from_slice(body);
    crate::alt::ext::hash(b"side-signer/enrol", &both)
}

/// The body of a statement of `kind` on a card, for a vote key to sign.
pub fn statement(kind: u8, card: &Digest) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(kind);
    out.extend_from_slice(card);
    out
}

/// What a short-lived key signs for the header with this digest.
pub fn on_header(header: &Digest) -> Vec<u8> {
    let mut out = b"side-signer/final".to_vec();
    out.extend_from_slice(header);
    out
}

/// The digest of the header that `message` is about.
pub fn header_of(message: &[u8]) -> Option<Digest> {
    let prefix = b"side-signer/final";
    if message.len() == prefix.len() + DIGEST && same(&message[..prefix.len()], prefix) {
        Some(get_digest(message, prefix.len()))
    } else {
        None
    }
}

/// What the root key signs for a batch of cards whose tree has this depth and top.
pub fn on_batch(depth: usize, top: &Digest) -> Vec<u8> {
    let mut out = b"side-signer/cards".to_vec();
    out.push(depth as u8);
    out.extend_from_slice(top);
    out
}

/// What the root key signs for a turn.
pub fn on_turn(header: &Digest) -> Vec<u8> {
    let mut out = b"side-signer/turns".to_vec();
    out.extend_from_slice(header);
    out
}

/// A node of the tree over its two children.
fn node(left: &Digest, right: &Digest) -> Digest {
    let mut both = left.to_vec();
    both.extend_from_slice(right);
    crate::alt::ext::hash(b"side-signer/node", &both)
}

/// The depth of the tree over `count` cards.
pub fn depth(count: usize) -> usize {
    let mut depth = 0;
    while depth < MAX_DEPTH && (1usize << depth) < count {
        depth += 1;
    }
    depth
}

/// The level above `level`. A missing right child is [`NONE`].
fn above(level: &[Digest]) -> Vec<Digest> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < level.len() {
        let right = if i + 1 < level.len() { level[i + 1] } else { NONE };
        out.push(node(&level[i], &right));
        i += 2;
    }
    out
}

/// The top of the tree over `cards`, and the siblings on the way up from the card at `index`.
pub fn climb(cards: &[Digest], index: usize) -> Option<(Digest, Vec<Digest>)> {
    if index >= cards.len() || cards.len() > 1 << MAX_DEPTH {
        return None;
    }
    let mut level = cards.to_vec();
    let mut path = Vec::new();
    let mut at = index;
    while level.len() > 1 {
        let other = at ^ 1;
        path.push(if other < level.len() { level[other] } else { NONE });
        level = above(&level);
        at /= 2;
    }
    Some((level[0], path))
}

/// The certificate on the card at `index` of a batch: the index, the depth, the path, and `tail`,
/// which is the root's signature or a list of endorsements.
pub fn certificate(cards: &[Digest], index: usize, tail: &[u8]) -> Option<Vec<u8>> {
    let (_, path) = climb(cards, index)?;
    let mut out = Vec::new();
    put_u16(&mut out, index);
    out.push(path.len() as u8);
    let mut i = 0;
    while i < path.len() {
        out.extend_from_slice(&path[i]);
        i += 1;
    }
    out.extend_from_slice(tail);
    Some(out)
}

/// The message on the batch to which the path of `certificate` leads from `card`, and the place of
/// the tail.
pub fn batch_of(card: &[u8], certificate: &[u8]) -> Option<(Vec<u8>, usize)> {
    if certificate.len() < 3 {
        return None;
    }
    let index = get_u16(certificate);
    let depth = certificate[2] as usize;
    if depth > MAX_DEPTH || index >> depth != 0 || certificate.len() < 3 + depth * DIGEST {
        return None;
    }
    let mut top = digest(card);
    let mut i = 0;
    while i < depth {
        let sibling = get_digest(certificate, 3 + i * DIGEST);
        top = if (index >> i) & 1 == 0 { node(&top, &sibling) } else { node(&sibling, &top) };
        i += 1;
    }
    Some((on_batch(depth, &top), 3 + depth * DIGEST))
}

/// The body of a member's endorsement of the batch with this message.
pub fn endorsement(batch: &[u8]) -> Vec<u8> {
    statement(ENDORSE, &crate::alt::ext::hash(b"side-signer/batch", batch))
}

/// Whether `vouches` lists a vouch of each signer of `card`, a card of the term of `committee` and
/// `domain` with the chain's number `signers` of signers, which is above f. One of them is then honest,
/// and its share is in the key.
pub fn vouched(committee: &Committee, domain: &Digest, signers: usize, card: &[u8], vouches: &[u8]) -> bool {
    let parsed = match Card::decode(card) {
        Some(parsed) => parsed,
        None => return false,
    };
    let n = committee.size();
    let count = parsed.signers.len();
    let head = list::head(n);
    let body = match crate::alt::nilas::vouch_in(committee, signers, &parsed) {
        Some(body) => body,
        None => return false,
    };
    parsed.members == n
        && count == signers
        && count > faults(n)
        && same(&parsed.terms.domain, domain)
        && vouches.len() == list::size(n, count)
        && same(&vouches[..head], &card[TERMS..TERMS + head])
        && crate::alt::ext::check_list(committee, domain, &body, count, vouches)
}

/// Whether `vouches` lists f + 1 vouches on `card`, a card of the term of `committee` and `domain` that
/// names no signers. Its key is shared among all members, and an honest one has seen it made.
pub fn shared(committee: &Committee, domain: &Digest, card: &[u8], vouches: &[u8]) -> bool {
    let parsed = match Card::decode(card) {
        Some(parsed) => parsed,
        None => return false,
    };
    let (n, body) = (committee.size(), statement(VOUCH, &digest(card)));
    parsed.members == n
        && parsed.signers.is_empty()
        && same(&parsed.terms.domain, domain)
        && crate::alt::ext::check_list(committee, domain, &body, faults(n) + 1, vouches)
}

/// Whether `certificate` shows `card` in a batch that a quorum has endorsed in the term of `committee`
/// and `domain`.
pub fn endorsed(committee: &Committee, domain: &Digest, card: &[u8], certificate: &[u8]) -> bool {
    match batch_of(card, certificate) {
        Some((batch, at)) => {
            let count = quorum(committee.size());
            crate::alt::ext::check_list(committee, domain, &endorsement(&batch), count, &certificate[at..])
        }
        None => false,
    }
}

/// Whether `certificate` shows `card` in a batch that the key `root` has signed.
pub fn rooted(root: &[u8], card: &[u8], certificate: &[u8]) -> bool {
    match batch_of(card, certificate) {
        Some((batch, at)) => crate::alt::ext::verify(root, &batch, &certificate[at..]),
        None => false,
    }
}

/// Whether `signature` shows `header` final, under a card whose certificate has passed.
pub fn signed(slots: u64, card: &[u8], header: &Header, signature: &[u8]) -> bool {
    match Card::decode(card) {
        Some(parsed) => {
            parsed.terms.cover(parsed.members, slots, header.height, &header.domain)
                && crate::alt::ext::verify(&parsed.key, &on_header(&header.digest()), signature)
        }
        None => false,
    }
}

/// Whether `signature` is the root's on the turn `header`.
pub fn turned(root: &[u8], header: &Header, signature: &[u8]) -> bool {
    header.is_turn() && crate::alt::ext::verify(root, &on_turn(&header.digest()), signature)
}
