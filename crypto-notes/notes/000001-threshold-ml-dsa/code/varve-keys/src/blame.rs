//! The replay of a void batch. Each post of an honest member follows from its seed and the posts before, so
//! with all seeds shown anyone forms the posts again and compares them with what was signed.
use crate::batch::{self, Step};
use crate::hash;
use varve::count::{self, COMPLAINT, GOOD};
use varve::deal::{Dealt, Frame, Shares};
use varve::log::{self, Post};
use varve::open::{Points, packed};
use varve::setup::{Setup, place};
use varve::source::Source;
use varve::wire::{DIGEST, Digest, digest_at, same};
use varve::{ext, field};
use zeroize::Zeroizing;

/// A post as it was read: the digest that was signed, and the body.
struct Seen {
    step: u8,
    sender: u16,
    id: Digest,
    body: Vec<u8>,
    twice: bool,
}

/// The posts that a member read up to and including the decisions, and those that `catch_up` adds later.
pub(crate) struct Record(Vec<Seen>);

impl Record {
    pub(crate) fn new() -> Record {
        Record(Vec::new())
    }

    /// Keeps the first post of each sender and step, and marks it if another comes.
    pub(crate) fn note(&mut self, step: Step, posts: &[Post], incoming: &[u8]) {
        for i in 0..posts.len() {
            self.add(step, &posts[i], incoming);
        }
    }

    /// Whether the record holds a post of this step from each sender.
    pub(crate) fn holds(&self, step: Step, posts: &[Post]) -> bool {
        let mut all = true;
        for i in 0..posts.len() {
            all = all && self.find(step, posts[i].sender).is_some();
        }
        all
    }

    fn add(&mut self, step: Step, post: &Post, incoming: &[u8]) {
        match self.find(step, post.sender) {
            Some(at) => {
                if post.twice || post.id != self.0[at].id {
                    self.0[at].twice = true;
                }
            }
            None => {
                let body = incoming[post.body.from..post.body.to].to_vec();
                self.0.push(Seen {
                    step: step as u8,
                    sender: post.sender,
                    id: post.id,
                    body,
                    twice: post.twice,
                });
            }
        }
    }

    /// The digest under which the members sign after the dealings, from the dealings that came.
    pub(crate) fn counted(&self, frame: &Frame) -> Digest {
        let mut list = Vec::new();
        for m in 0..frame.members.len() {
            if let Some(at) = self.find(Step::Deal, frame.members[m]) {
                list.push(frame.members[m] as u8);
                list.extend_from_slice(&self.0[at].id);
            }
        }
        varve::hash::counted(&frame.run, &list)
    }

    fn find(&self, step: Step, sender: u16) -> Option<usize> {
        let mut found = None;
        for i in 0..self.0.len() {
            if self.0[i].step == step as u8 && self.0[i].sender == sender {
                found = Some(i);
            }
        }
        found
    }
}

/// The parties at fault.
pub(crate) struct Found {
    pub(crate) named: Vec<u16>,
    pub(crate) silent: Vec<u16>,
    /// The silent parties whose post did not come at all.
    absent: Vec<u16>,
}

impl Found {
    fn any(&self) -> bool {
        !self.named.is_empty() || !self.silent.is_empty()
    }

    fn name(&mut self, j: u16) {
        if place(&self.named, j).is_none() {
            self.named.push(j);
        }
    }

    fn miss(&mut self, j: u16) {
        if place(&self.silent, j).is_none() {
            self.silent.push(j);
        }
    }

    fn lack(&mut self, j: u16) {
        self.miss(j);
        self.absent.push(j);
    }

    /// Whether a post is still to come from a party that is not named.
    pub(crate) fn open(&self) -> bool {
        let mut any = false;
        for i in 0..self.absent.len() {
            any = any || place(&self.named, self.absent[i]).is_none();
        }
        any
    }

    /// Compares j's post of this step with the one that its seed gives.
    fn compare(&mut self, record: &Record, step: Step, j: u16, id: &Digest) {
        match record.find(step, j) {
            None => self.lack(j),
            Some(i) => {
                if record.0[i].id != *id {
                    self.name(j);
                }
            }
        }
    }
}

/// Whether each active party's part came.
pub(crate) fn all_parts(active: &[u16], posts: &[Post]) -> bool {
    let mut came = 0;
    for i in 0..posts.len() {
        if posts[i].part.is_some() && place(active, posts[i].sender).is_some() {
            came += 1;
        }
    }
    came == active.len() && posts.len() == active.len()
}

/// The digest of the posts that a reader read.
pub(crate) fn read_digest(posts: &[Post]) -> Digest {
    let mut ids = Vec::new();
    for i in 0..posts.len() {
        ids.extend_from_slice(&posts[i].id);
    }
    hash::read(&ids)
}

/// The seed that party j shows, tested on the key with which it joined. A malformed key needs no seed.
fn seed(
    base: &Digest,
    j: u16,
    record: &Record,
    posts: &[Post],
    incoming: &[u8],
    found: &mut Found,
) -> Source {
    let mut seed = [0; 32];
    if let Some(at) = record.find(Step::Join, j) {
        if !ext::kem_key_valid(&record.0[at].body) {
            found.name(j);
        }
    }
    match log::by(posts, j) {
        None => found.lack(j),
        Some(i) => {
            let body = &incoming[posts[i].body.from..posts[i].body.to];
            if body.len() == 32 {
                seed.copy_from_slice(body);
            }
            let key = ext::kem_key(&count::kem_seed(&Source::new(&seed, j, base)));
            if posts[i].twice {
                found.name(j);
            }
            found.compare(record, Step::Join, j, &log::id_of(base, j, Step::Join as u8, &key, &[]));
        }
    }
    Source::new(&seed, j, base)
}

/// On true dealings, a complaint is false if the member's own check passes, and anything else but good is a lack.
fn statement(
    frame: &Frame,
    record: &Record,
    j: u16,
    seed: &Source,
    dealt: &[True],
    ids: &[Digest],
    found: &mut Found,
) {
    let at = match record.find(Step::State, j) {
        None => return found.lack(j),
        Some(at) => at,
    };
    let dk = ext::kem_expanded(&count::kem_seed(seed));
    for m in 0..ids.len() {
        let said = count::verdict(frame, &record.0[at].body, m, &ids[m]);
        if said == COMPLAINT {
            if frame.members[m] == j || receive(frame, frame.members[m], j, &dk, &dealt[m]).is_some() {
                found.name(j);
            }
        } else if said != GOOD {
            found.miss(j);
        }
    }
}

/// A dealing as its seed gives it, with the digests of its parts.
struct True {
    dealt: Dealt,
    digests: Vec<Digest>,
}

fn with_digests(dealt: Dealt) -> True {
    let mut digests = Vec::new();
    for k in 0..dealt.parts.len() {
        digests.push(log::part_digest(&dealt.parts[k]));
    }
    True { dealt, digests }
}

/// Member j's points of one true dealing.
fn receive(frame: &Frame, dealer: u16, j: u16, dk: &[u8], made: &True) -> Option<Shares> {
    let sums = frame.sums(&made.dealt.body)?;
    frame.receive(dealer, j, &made.digests, &sums, dk, &made.dealt.parts[j as usize - 1])
}

fn copied(shares: &[Zeroizing<Vec<u16>>]) -> Shares {
    let mut out = Vec::new();
    for k in 0..shares.len() {
        out.push(Zeroizing::new(shares[k].to_vec()));
    }
    out
}

/// The parts of the first round of the member at this place, or none if a capsule fails to open.
fn spread(setup: &Setup, frame: &Frame, at: usize, seed: &Source, dealt: &[True]) -> Vec<Vec<u8>> {
    let dk = ext::kem_expanded(&count::kem_seed(seed));
    let mut shares = Vec::new();
    for m in 0..dealt.len() {
        if m == at {
            shares.push(copied(&dealt[m].dealt.own));
        } else if let Some(points) = receive(frame, frame.members[m], frame.members[at], &dk, &dealt[m]) {
            shares.push(points);
        }
    }
    if shares.len() < dealt.len() { Vec::new() } else { batch::squares(setup, frame, &mut shares).1 }
}

/// On true parts, a reader must post the true values. A post that names other parts than these, or none, is a lack.
fn result(
    setup: &Setup,
    frame: &Frame,
    record: &Record,
    r: u16,
    parts: &[Vec<Vec<u8>>],
    read: &Digest,
    found: &mut Found,
) {
    let mut points = Points { xs: Vec::new(), rows: Vec::new(), len: batch::width(setup) };
    for m in 0..parts.len() {
        if let Some(row) = field::unpack(&parts[m][r as usize - 1], points.len) {
            points.xs.push(frame.members[m]);
            points.rows.push(row);
        }
    }
    let (values, at) = match (points.open(2 * setup.f, parts.len()), record.find(Step::Gather, r)) {
        (Some(values), Some(at)) => (packed(&values), at),
        _ => return found.lack(r),
    };
    let body = &record.0[at].body;
    if body.len() < DIGEST || !same(&body[..DIGEST], read) {
        found.miss(r);
    } else if !same(&body[DIGEST..], &values) {
        found.name(r);
    }
}

/// The dealings that the seeds give, compared with those that were signed.
fn dealings(frame: &Frame, record: &Record, seeds: &[Source], found: &mut Found) -> (Vec<True>, Vec<Digest>) {
    let (mut dealt, mut ids) = (Vec::new(), Vec::new());
    for m in 0..seeds.len() {
        if let Some(made) = batch::deal(frame, frame.members[m], &seeds[m]) {
            let id = log::id_of(&frame.run, frame.members[m], Step::Deal as u8, &made.body, &made.parts);
            found.compare(record, Step::Deal, frame.members[m], &id);
            ids.push(id);
            dealt.push(with_digests(made));
        }
    }
    (dealt, ids)
}

/// The two rounds on the squares.
fn squares(
    setup: &Setup,
    frame: &Frame,
    counted: &Digest,
    record: &Record,
    seeds: &[Source],
    dealt: &[True],
    found: &mut Found,
) {
    let (mut parts, mut read, mut whole) = (Vec::new(), Vec::new(), true);
    for m in 0..seeds.len() {
        let made = spread(setup, frame, m, &seeds[m], dealt);
        whole = whole && !made.is_empty();
        read.extend_from_slice(&log::id_of(counted, frame.members[m], Step::Spread as u8, &[], &made));
        parts.push(made);
    }
    for m in 0..seeds.len() {
        if whole {
            found.compare(record, Step::Spread, frame.members[m], &digest_at(&read, DIGEST * m));
        }
    }
    if whole && !found.any() {
        for m in 0..seeds.len() {
            result(setup, frame, record, frame.members[m], &parts, &hash::read(&read), found);
        }
    }
}

/// Replays the batch step by step, and stops at the first step that shows a fault.
pub(crate) fn replay(
    setup: &Setup,
    base: &Digest,
    active: &[u16],
    frame: &Option<Frame>,
    record: &Record,
    posts: &[Post],
    incoming: &[u8],
) -> Found {
    let mut found = Found { named: Vec::new(), silent: Vec::new(), absent: Vec::new() };
    for i in 0..record.0.len() {
        if record.0[i].twice {
            found.name(record.0[i].sender);
        }
    }
    let mut seeds = Vec::new();
    for m in 0..active.len() {
        seeds.push(seed(base, active[m], record, posts, incoming, &mut found));
    }
    let frame = match frame {
        Some(frame) => frame,
        None => return found,
    };
    if found.any() {
        return found;
    }
    let (dealt, ids) = dealings(frame, record, &seeds, &mut found);
    if found.any() || dealt.len() < seeds.len() {
        return found;
    }
    for m in 0..seeds.len() {
        statement(frame, record, frame.members[m], &seeds[m], &dealt, &ids, &mut found);
    }
    if !found.any() {
        squares(setup, frame, &record.counted(frame), record, &seeds, &dealt, &mut found);
    }
    found
}
