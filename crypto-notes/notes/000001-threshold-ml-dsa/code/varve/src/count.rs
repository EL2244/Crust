//! Which dealings count. Each member states good, a complaint or nothing on each dealer's post, and a dealer
//! answers a complaint by opening that one capsule.
use crate::deal::{Dealt, Frame, Shares, coins};
use crate::hash;
use crate::log::{self, Post};
use crate::source::Source;
use crate::wire::{CAPSULE, DIGEST, Digest, digest_at, key_at, length_at, same};

/// A statement on a dealer: nothing, as when its post or the part did not come.
pub const NOTHING: u8 = 0;
/// The part passed the check.
pub const GOOD: u8 = 1;
/// The signed part failed the check.
pub const COMPLAINT: u8 = 2;

/// A dealer's post as one member holds it.
pub struct Held {
    /// The dealer.
    pub dealer: u16,
    /// The digest that the dealer signed, which binds the run, the parts and the random sums.
    pub id: Digest,
    /// The digests of the parts.
    pub parts: Vec<Digest>,
    sums: Vec<Vec<u16>>,
    /// The member's points, if they passed.
    pub shares: Option<Shares>,
    passed: usize,
    complaints: Vec<u16>,
}

/// The well-formed posts of members, with this member's points, and its statement on each member in turn.
pub fn receive(
    frame: &Frame,
    me: u16,
    dk: &[u8],
    own: Shares,
    posts: &[Post],
    incoming: &[u8],
) -> (Vec<Held>, Vec<u8>) {
    let (mut held, mut statement) = (Vec::new(), Vec::new());
    let mut own = Some(own);
    for m in 0..frame.members.len() {
        let mut verdict = NOTHING;
        let mut id = [0; DIGEST];
        if let Some(mut h) = hold(frame, frame.members[m], posts, incoming) {
            if h.dealer == me {
                h.shares = own.take();
                verdict = GOOD;
            } else if let Some(part) = part_of(posts, h.dealer) {
                let bytes = &incoming[part.from..part.to];
                h.shares = frame.receive(h.dealer, me, &h.parts, &h.sums, dk, bytes);
                verdict = if h.shares.is_some() { GOOD } else { COMPLAINT };
            }
            if verdict != NOTHING {
                id = h.id;
            }
            held.push(h);
        }
        statement.push(verdict);
        statement.extend_from_slice(&id);
    }
    (held, statement)
}

fn part_of(posts: &[Post], dealer: u16) -> Option<log::Span> {
    posts[log::by(posts, dealer)?].part
}

/// Where the statement starts in a signed post: after the length of the head, the step and the number of parts.
const STATEMENT: usize = 6;

/// How often a signed statement holds this verdict. Its head names how many entries it has, n at most.
pub(crate) fn says(reply: &[u8], n: usize, verdict: u8) -> usize {
    let end = 4 + length_at(reply, 0);
    let mut count = 0;
    for m in 0..n {
        let at = STATEMENT + (1 + DIGEST) * m;
        if at < end {
            if reply[at] == verdict {
                count += 1;
            }
        }
    }
    count
}

/// Whether a join list with bodies of this length names these members, in order.
pub(crate) fn lists(joins: &[u8], body: usize, members: &[u16]) -> bool {
    if joins.len() != (1 + body) * members.len() {
        return false;
    }
    let mut all = true;
    for m in 0..members.len() {
        if joins[(1 + body) * m] as u16 != members[m] {
            all = false;
        }
    }
    all
}

/// The verdict on one dealer's post with this digest, read anew from the delivery.
fn again(
    frame: &Frame,
    me: u16,
    dk: &[u8],
    dealer: u16,
    id: &Digest,
    posts: &[Post],
    incoming: &[u8],
) -> Option<u8> {
    let h = hold(frame, dealer, posts, incoming)?;
    let part = part_of(posts, dealer)?;
    let shares = frame.receive(dealer, me, &h.parts, &h.sums, dk, &incoming[part.from..part.to]);
    if h.id != *id {
        None
    } else if shares.is_some() {
        Some(GOOD)
    } else {
        Some(COMPLAINT)
    }
}

/// Whether each complaint of a signed statement stands on a second reading.
pub(crate) fn fail_again(
    frame: &Frame,
    me: u16,
    dk: &[u8],
    reply: &[u8],
    posts: &[Post],
    incoming: &[u8],
) -> bool {
    let mut all = true;
    for m in 0..frame.members.len() {
        let at = STATEMENT + (1 + DIGEST) * m;
        if reply[at] == COMPLAINT {
            let id = digest_at(reply, at + 1);
            match again(frame, me, dk, frame.members[m], &id, posts, incoming) {
                Some(COMPLAINT) => {}
                _ => all = false,
            }
        }
    }
    all
}

fn hold(frame: &Frame, dealer: u16, posts: &[Post], incoming: &[u8]) -> Option<Held> {
    let post = &posts[log::by(posts, dealer)?];
    if post.parts.len() != frame.n {
        return None;
    }
    let sums = frame.sums(&incoming[post.body.from..post.body.to])?;
    let parts = post.parts.clone();
    Some(Held { dealer, id: post.id, parts, sums, shares: None, passed: 0, complaints: Vec::new() })
}

/// What a well-formed statement says on the member at this place, if it names this post.
pub fn verdict(frame: &Frame, statement: &[u8], at: usize, id: &Digest) -> u8 {
    let whole = statement.len() == (1 + DIGEST) * frame.members.len();
    if whole && digest_at(statement, (1 + DIGEST) * at + 1) == *id {
        statement[(1 + DIGEST) * at]
    } else {
        NOTHING
    }
}

fn tally_one(frame: &Frame, h: &mut Held, posts: &[Post], incoming: &[u8]) {
    let at = match crate::setup::place(&frame.members, h.dealer) {
        Some(at) => at,
        None => return,
    };
    for i in 0..posts.len() {
        let said = verdict(frame, &incoming[posts[i].body.from..posts[i].body.to], at, &h.id);
        let member = crate::setup::place(&frame.members, posts[i].sender).is_some();
        if member && said == GOOD {
            h.passed += 1;
        }
        if member && said == COMPLAINT && posts[i].sender != h.dealer {
            h.complaints.push(posts[i].sender);
        }
    }
}

/// Reads the statements. It says whether a complaint stands.
pub fn tally(frame: &Frame, held: &mut [Held], posts: &[Post], incoming: &[u8]) -> bool {
    let mut any = false;
    for k in 0..held.len() {
        tally_one(frame, &mut held[k], posts, incoming);
        any = any || !held[k].complaints.is_empty();
    }
    any
}

/// A dealer's answers to the complaints on its own post: for each, the complainer, the coins and the rest of
/// the part. More than f complaints cannot all be false, and get no answer.
pub fn answer(f: usize, me: u16, held: &[Held], dealt: &Dealt, seed: &Source) -> Vec<u8> {
    let mut out = Vec::new();
    for k in 0..held.len() {
        if held[k].dealer == me && held[k].complaints.len() <= f {
            answer_all(&held[k].complaints, dealt, seed, &mut out);
        }
    }
    out
}

fn answer_all(complaints: &[u16], dealt: &Dealt, seed: &Source, out: &mut Vec<u8>) {
    for c in 0..complaints.len() {
        let j = complaints[c];
        let rest = &dealt.parts[j as usize - 1][CAPSULE..];
        out.push(j as u8);
        out.extend_from_slice(&coins(seed, j)[..]);
        out.extend_from_slice(&(rest.len() as u32).to_le_bytes());
        out.extend_from_slice(rest);
    }
}

/// The place of the coins and the end of the first answer to j, if the body holds one.
fn find(body: &[u8], j: u16) -> Option<log::Span> {
    let mut at = 0;
    while body.len() - at >= 37 {
        let len = length_at(body, at + 33);
        if len > body.len() - at - 37 {
            return None;
        }
        if body[at] as u16 == j {
            return Some(log::Span { from: at + 1, to: at + 37 + len });
        }
        at += 37 + len;
    }
    None
}

fn reopened(frame: &Frame, h: &Held, j: u16, body: &[u8]) -> Option<Shares> {
    let found = find(body, j)?;
    frame.reopen(h.dealer, j, &h.parts, &h.sums, &key_at(body, found.from), &body[found.from + 36..found.to])
}

fn settle_one(frame: &Frame, h: &mut Held, body: &[u8]) {
    let mut open = Vec::new();
    for c in 0..h.complaints.len() {
        if reopened(frame, h, h.complaints[c], body).is_none() {
            open.push(h.complaints[c]);
        }
    }
    h.complaints = open;
}

/// Reads the answers. A complaint whose answer passes is closed. The complainer does not use the opened point.
pub fn settle(frame: &Frame, held: &mut [Held], posts: &[Post], incoming: &[u8]) {
    for k in 0..held.len() {
        if let Some(i) = log::by(posts, held[k].dealer) {
            settle_one(frame, &mut held[k], &incoming[posts[i].body.from..posts[i].body.to]);
        }
    }
}

/// The posts that count: need members said good, and no complaint stands.
pub fn counted(held: Vec<Held>, need: usize) -> Vec<Held> {
    let mut rest = held;
    let mut out = Vec::new();
    rest.reverse();
    while let Some(h) = rest.pop() {
        if h.passed >= need && h.complaints.is_empty() {
            out.push(h);
        }
    }
    out
}

/// The digest of the run and of the posts that count.
pub fn digest(run: &Digest, counted: &[Held]) -> Digest {
    let mut list = Vec::new();
    for k in 0..counted.len() {
        list.push(counted[k].dealer as u8);
        list.extend_from_slice(&counted[k].id);
    }
    hash::counted(run, &list)
}

/// The join list that names a run: sender and body of each join that `frame` takes.
pub fn joins(extra: usize, posts: &[Post], incoming: &[u8]) -> Vec<u8> {
    let mut joins = Vec::new();
    for i in 0..posts.len() {
        let body = &incoming[posts[i].body.from..posts[i].body.to];
        if body.len() == CAPSULE + extra && crate::ext::kem_key_valid(&body[..CAPSULE]) {
            joins.push(posts[i].sender as u8);
            joins.extend_from_slice(body);
        }
    }
    joins
}

/// Whether the join list gives this run under this context. A run that passes belongs to no other context.
pub fn names(context: &Digest, run: &Digest, joins: &[u8]) -> bool {
    same(&hash::run(context, joins), run)
}

/// The frame of a run, from the joins whose body is a valid key and extra more bytes. The run binds the context,
/// the members and their joins, so a party that starts again never meets its earlier pads or streams.
pub fn frame(n: usize, context: &Digest, extra: usize, posts: &[Post], incoming: &[u8]) -> Frame {
    let (mut members, mut keys, mut joins) = (Vec::new(), Vec::new(), Vec::new());
    for i in 0..posts.len() {
        let body = &incoming[posts[i].body.from..posts[i].body.to];
        if body.len() == CAPSULE + extra && crate::ext::kem_key_valid(&body[..CAPSULE]) {
            members.push(posts[i].sender);
            keys.push(body[..CAPSULE].to_vec());
            joins.push(posts[i].sender as u8);
            joins.extend_from_slice(body);
        }
    }
    Frame { run: hash::run(context, &joins), n, members, keys, sharings: Vec::new() }
}

/// The seed of a party's key for one run.
pub fn kem_seed(seed: &Source) -> zeroize::Zeroizing<[u8; 64]> {
    seed.wide(0, 0)
}

/// The signature keys that a seed gives, for the posts of one phase.
pub fn signer(seed: &Source) -> Option<(crate::ext::SigningKey, Vec<u8>)> {
    crate::ext::phase_pair(&seed.key(6, 0))
}
