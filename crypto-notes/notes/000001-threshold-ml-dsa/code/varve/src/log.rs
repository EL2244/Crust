//! Posts on a log. A post has a signed head, which all parties read, and may have one part for each party,
//! which only that party needs and which the head binds by its digest. Nothing on the log is secret.
use crate::Abort;
use crate::ext::{self, SigningKey};
use crate::hash;
use crate::setup::Keyring;
use crate::wire::{DIGEST, Digest, digest_at, length_at, same};

const CONTEXT: &[u8] = b"varve-seed/post";

/// A range of bytes in a delivery.
#[derive(Clone, Copy)]
pub struct Span {
    /// The first place.
    pub from: usize,
    /// The place after the last.
    pub to: usize,
}

/// A post whose signature passed.
#[derive(Clone)]
pub struct Post {
    /// The party that signed it.
    pub sender: u16,
    /// The digest that it signed.
    pub id: Digest,
    /// The digests of its parts: one for each party, none, or one of zeros if the signed head is malformed.
    pub parts: Vec<Digest>,
    /// Its body.
    pub body: Span,
    /// The signature.
    pub signature: Span,
    /// The part for this reader, if it came and has the signed digest.
    pub part: Option<Span>,
    /// Whether the sender signed another post of this step and run, which proves a fault.
    pub twice: bool,
}

/// The digest of a part.
pub fn part_digest(part: &[u8]) -> Digest {
    hash::part(part)
}

/// What a party signs: the run, its own number and the head.
fn post_id(run: &Digest, sender: u16, head: &[u8]) -> Digest {
    hash::post(run, sender as u8, head)
}

/// The head of a post: the step, the digests of the parts and the body.
fn head(step: u8, body: &[u8], parts: &[Vec<u8>]) -> Vec<u8> {
    let mut head = vec![step, parts.len() as u8];
    for j in 0..parts.len() {
        head.extend_from_slice(&part_digest(&parts[j]));
    }
    head.extend_from_slice(body);
    head
}

/// The digest that a party signs for this post.
pub fn id_of(run: &Digest, sender: u16, step: u8, body: &[u8], parts: &[Vec<u8>]) -> Digest {
    post_id(run, sender, &head(step, body, parts))
}

/// Whether party j signed a post with this step and body and no parts.
pub fn signed(keys: &Keyring, run: &Digest, step: u8, j: u16, body: &[u8], signature: &[u8]) -> bool {
    keys.signed(j, CONTEXT, &id_of(run, j, step, body, &[]), signature)
}

fn push_sized(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(bytes);
}

/// The range that a length of four bytes at this place announces.
fn sized(bytes: &[u8], at: usize) -> Option<Span> {
    if bytes.len() < 4 || at > bytes.len() - 4 {
        return None;
    }
    let len = length_at(bytes, at);
    if len > bytes.len() - at - 4 {
        return None;
    }
    Some(Span { from: at + 4, to: at + 4 + len })
}

/// A signed post. parts is empty or has one entry for each party, which may be empty.
pub fn seal(
    key: &SigningKey,
    sender: u16,
    run: &Digest,
    step: u8,
    body: &[u8],
    parts: &[Vec<u8>],
    rnd: &[u8; 32],
) -> Result<Vec<u8>, Abort> {
    let head = head(step, body, parts);
    ct::open_slice(&head);
    match ext::sign(key, CONTEXT, &post_id(run, sender, &head), rnd) {
        Some(signature) => Ok(framed(&head, &signature, parts)),
        None => Err(Abort::Signing),
    }
}

fn framed(head: &[u8], signature: &[u8], parts: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    push_sized(&mut out, head);
    push_sized(&mut out, signature);
    for j in 0..parts.len() {
        push_sized(&mut out, &parts[j]);
    }
    out
}

/// The part for one reader among the parts from the place at on.
fn part_for(reply: &[u8], at: usize, reader: u16) -> Option<Span> {
    let mut part = Span { from: at, to: at };
    for _ in 0..reader {
        part = sized(reply, part.to)?;
    }
    Some(part)
}

/// The head with its signature, and the part for one reader, empty if the reply has none.
pub fn cut(reply: &[u8], reader: u16) -> Option<(Span, Span)> {
    let head = sized(reply, 0)?;
    let signed = Span { from: 0, to: sized(reply, head.to)?.to };
    match part_for(reply, signed.to, reader) {
        Some(part) => Some((signed, part)),
        None => Some((signed, Span { from: signed.to, to: signed.to })),
    }
}

/// The place after a part that starts at the place at, if it has this digest.
fn after_part(reply: &[u8], at: usize, digest: &Digest) -> Option<usize> {
    let part = sized(reply, at)?;
    if part_digest(&reply[part.from..part.to]) == *digest { Some(part.to) } else { None }
}

/// The place after the parts with these digests, which start at the place from.
fn after_parts(reply: &[u8], from: usize, digests: &[Digest]) -> Option<usize> {
    let mut at = from;
    for j in 0..digests.len() {
        at = after_part(reply, at, &digests[j])?;
    }
    Some(at)
}

/// The digests of the parts in a head.
fn digests(head: &[u8], count: usize) -> Vec<Digest> {
    let mut out = Vec::new();
    for j in 0..count {
        out.push(digest_at(head, 2 + DIGEST * j));
    }
    out
}

/// Whether a reply holds each part that its head names. A log admits no other post, so that a party cannot
/// withhold a part from some readers alone.
pub fn whole(reply: &[u8]) -> bool {
    let head = match sized(reply, 0) {
        Some(head) => head,
        None => return false,
    };
    let signature = match sized(reply, head.to) {
        Some(signature) => signature,
        None => return false,
    };
    if head.to - head.from < 2 {
        return false;
    }
    let count = reply[head.from + 1] as usize;
    if head.to - head.from < 2 + DIGEST * count {
        return false;
    }
    match after_parts(reply, signature.to, &digests(&reply[head.from..head.to], count)) {
        Some(end) => end == reply.len(),
        None => false,
    }
}

/// Appends one entry to a delivery: the sender, the head with its signature, and the part for the reader.
pub fn entry(sender: u16, signed: &[u8], part: &[u8], out: &mut Vec<u8>) {
    out.push(sender as u8);
    out.extend_from_slice(signed);
    push_sized(out, part);
}

/// The coordinator's work: what one reader gets of the replies of a round. replies has one entry for each
/// party, empty if it was silent or its reply was not whole.
pub fn deliver(replies: &[Vec<u8>], reader: u16) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..replies.len() {
        if let Some((signed, part)) = cut(&replies[i], reader) {
            entry(
                i as u16 + 1,
                &replies[i][signed.from..signed.to],
                &replies[i][part.from..part.to],
                &mut out,
            );
        }
    }
    out
}

/// Whether a head names no part or one for each party, and holds their digests.
fn formed(n: usize, head: &[u8]) -> bool {
    head.len() >= 2 && (head[1] == 0 || head[1] as usize == n) && head.len() >= 2 + DIGEST * head[1] as usize
}

/// The post in these ranges, if it has this step and a valid signature. A malformed head gives a post with one
/// part that never comes, which no step uses.
fn check(
    n: usize,
    keys: &Keyring,
    run: &Digest,
    step: u8,
    reader: u16,
    incoming: &[u8],
    sender: u16,
    head: Span,
    signature: Span,
    part: Span,
) -> Option<Post> {
    let bytes = &incoming[head.from..head.to];
    if bytes.is_empty() || bytes[0] != step {
        return None;
    }
    let id = post_id(run, sender, bytes);
    if !keys.signed(sender, CONTEXT, &id, &incoming[signature.from..signature.to]) {
        return None;
    }
    if !formed(n, bytes) {
        let (parts, body) = (vec![[0; DIGEST]], Span { from: head.to, to: head.to });
        return Some(Post { sender, id, parts, body, signature, part: None, twice: false });
    }
    let count = bytes[1] as usize;
    let parts = digests(bytes, count);
    let came = count != 0 && part_digest(&incoming[part.from..part.to]) == parts[reader as usize - 1];
    let body = Span { from: head.from + 2 + DIGEST * count, to: head.to };
    Some(Post {
        sender,
        id,
        parts,
        body,
        signature,
        part: if came { Some(part) } else { None },
        twice: false,
    })
}

/// The head, the signature and the part of the entry at this place, which starts with the sender.
fn spans(incoming: &[u8], at: usize) -> Option<(Span, Span, Span)> {
    let head = sized(incoming, at + 1)?;
    let signature = sized(incoming, head.to)?;
    Some((head, signature, sized(incoming, signature.to)?))
}

/// Keeps the first post of a sender, marks it if another comes, and takes its part from a later copy.
fn admit(posts: &mut Vec<Post>, post: Post) {
    match by(posts, post.sender) {
        None => posts.push(post),
        Some(i) => {
            if posts[i].id != post.id {
                posts[i].twice = true;
            } else if post.part.is_some() {
                posts[i].part = post.part;
            }
        }
    }
}

fn rising(n: usize, posts: &[Post]) -> Vec<Post> {
    let mut out = Vec::new();
    for j in 1..n as u16 + 1 {
        if let Some(i) = by(posts, j) {
            out.push(posts[i].clone());
        }
    }
    out
}

/// The first post of each sender that has this run and step and a valid signature under these keys, by rising
/// sender. A delivery may hold other posts too.
pub fn read(
    n: usize,
    keys: &Keyring,
    run: &Digest,
    step: u8,
    reader: u16,
    incoming: &[u8],
) -> Result<Vec<Post>, Abort> {
    if reader < 1 || reader as usize > n {
        return Err(Abort::Order);
    }
    let mut posts = Vec::new();
    let mut at = 0;
    while at < incoming.len() {
        let sender = incoming[at] as u16;
        let (head, signature, part) = match spans(incoming, at) {
            Some(spans) => spans,
            None => return Err(Abort::Malformed),
        };
        if let Some(post) = check(n, keys, run, step, reader, incoming, sender, head, signature, part) {
            admit(&mut posts, post);
        }
        at = part.to;
    }
    Ok(rising(n, &posts))
}

/// The place of a party's post.
pub fn by(posts: &[Post], sender: u16) -> Option<usize> {
    for i in 0..posts.len() {
        if posts[i].sender == sender {
            return Some(i);
        }
    }
    None
}

fn plain(post: &Post, incoming: &[u8], body: &[u8]) -> bool {
    post.parts.is_empty() && same(&incoming[post.body.from..post.body.to], body)
}

/// How many posts have exactly this body and no parts.
pub fn count(posts: &[Post], incoming: &[u8], body: &[u8]) -> usize {
    let mut n = 0;
    for i in 0..posts.len() {
        if plain(&posts[i], incoming, body) {
            n += 1;
        }
    }
    n
}
