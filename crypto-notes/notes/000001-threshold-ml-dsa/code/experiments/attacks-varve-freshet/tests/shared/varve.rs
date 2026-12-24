//! Sessions of Varve on a log, and what a thief computes from the log. A play that includes this file also includes
//! shared/memory.rs as memory.
#![allow(dead_code)]
use crate::memory::{self, within};
use harness::seed::Seeds;
use std::collections::BTreeMap;
use varve::deal::{Frame, Sharing, coins};
use varve::ext::{self, CAPSULE, VERIFYING};
use varve::setup::{COIN, Keyring, WIDTH};
use varve::source::Source;
use varve::{
    Carry, Identity, Listing, Member, Plan, Setup, Step, Table, Voter, count, field, hash, lab, log,
};

pub type Posts = Vec<Vec<u8>>;
pub type Seed = [u8; 32];

/// The parties with their lasting secrets.
pub struct Committee {
    pub identities: Vec<Identity>,
    pub listings: Vec<Listing>,
    pub seeds: Seeds,
}

impl Committee {
    pub fn new(n: usize, seeds: Seeds) -> Committee {
        let pair = |i| Identity::new(&seeds.get("sign", i, 0), &seeds.get("secret", i, 0)).unwrap();
        let (identities, listings) = (0..n).map(pair).unzip();
        Committee { identities, listings, seeds }
    }

    pub fn of(&self, j: u16) -> &Identity {
        &self.identities[j as usize - 1]
    }

    pub fn all(&self) -> Vec<u16> {
        (1..=self.listings.len() as u16).collect()
    }

    /// The session of an attempt for an epoch, on the chain with this tag.
    pub fn setup(&self, tag: u8, epoch: u64, attempt: u64, plan: Plan) -> Setup {
        let name = [&[tag; 16][..], &epoch.to_le_bytes(), &attempt.to_le_bytes()].concat();
        Setup::new(&name.try_into().unwrap(), plan, &self.listings).unwrap()
    }

    /// Fresh bytes for the processes of these parties. Each draw has its own number.
    pub fn fresh(&self, parties: &[u16], draw: u64) -> Vec<(u16, [u8; 32])> {
        parties.iter().map(|&j| (j, self.seeds.get("fresh", j as usize, draw))).collect()
    }
}

/// What the log holds after a session that ends, and what the members keep.
pub struct Ran {
    pub table: Table,
    pub proof: Vec<u8>,
    pub joins: Vec<u8>,
    pub posts: BTreeMap<u8, Posts>,
    pub carries: Vec<Option<Carry>>,
}

impl Ran {
    /// What a voter reads.
    pub fn fixed(&self) -> (&Table, &[u8]) {
        (&self.table, &self.joins)
    }
}

/// One process for each listed party, each on its own heap. All read all posts. "after" runs after each round. It
/// gives nothing if the members stop.
pub fn session(
    c: &Committee,
    s: &Setup,
    processes: &[(u16, [u8; 32])],
    after: impl FnMut(Step),
) -> Option<Ran> {
    session_less(c, s, processes, None, after)
}

/// The same on a log that drops all posts of one step.
pub fn session_less(
    c: &Committee,
    s: &Setup,
    processes: &[(u16, [u8; 32])],
    lost: Option<Step>,
    mut after: impl FnMut(Step),
) -> Option<Ran> {
    let new = |(j, fresh): &(u16, [u8; 32])| (*j, within(*j, || Member::at(s, c.of(*j), *j, fresh).unwrap()));
    let mut members: Vec<_> = processes.iter().map(new).collect();
    let (mut posts, mut last) = (BTreeMap::new(), Posts::new());
    while members[0].1.posted().0 != Some(Step::Show) {
        let mut next = vec![Vec::new(); s.n];
        for (j, m) in &mut members {
            let incoming = log::deliver(&last, *j);
            next[*j as usize - 1] = within(*j, || m.round(s, c.of(*j), &incoming)).ok()?;
        }
        let step = members[0].1.posted().0.unwrap();
        posts.insert(step as u8, next.clone());
        last = if lost == Some(step) { Posts::new() } else { next };
        after(step);
    }
    let (mut carries, mut ends): (Vec<_>, _) = ((0..s.n).map(|_| None).collect(), Vec::new());
    let joins = members[0].1.joins().unwrap().to_vec();
    for (j, m) in &mut members {
        assert!(m.erased());
        let incoming = log::deliver(&last, *j);
        let done = within(*j, || m.finish(s, &incoming)).ok()?;
        carries[*j as usize - 1] = done.carry;
        ends.push((done.table, done.proof));
    }
    let (table, proof) = ends.swap_remove(0);
    Some(Ran { table, proof, joins, posts, carries })
}

/// The field that party j puts in its vote on a view.
pub fn field_of(s: &Setup, me: &Identity, j: u16, table: &Table, joins: &[u8], view: u64) -> Option<Vec<u8>> {
    let voter = Voter::on(s, me, j, &table.head, &table.capsules, joins)?;
    voter.field(s, &table.head, &table.rows[table.place_of(s, view)?], view)
}

/// The seed that the votes of these T parties open. Judges call this.
pub fn opened(
    c: &Committee,
    s: &Setup,
    (table, joins): (&Table, &[u8]),
    view: u64,
    voters: &[u16],
) -> Option<Seed> {
    let fields: Option<Vec<_>> =
        voters.iter().map(|&j| field_of(s, c.of(j), j, table, joins, view)).collect();
    Some(table.rows[table.place_of(s, view)?].open_seed(s, &table.head, view, voters, &fields?)?.0)
}

/// The seed of a view for a claimed value of P(0).
pub fn seed_of(table: &Table, view: u64, value: &[u16]) -> Seed {
    hash::seed(&table.head.run, view, &varve::open::packed(&value[..WIDTH]))
}

/// The judge: how many of these claims on the seeds of the views 1, 2, .. are true.
pub fn right(c: &Committee, s: &Setup, ran: &Ran, claims: &[Seed]) -> usize {
    let truth = |view| opened(c, s, ran.fixed(), view, &c.all()[..s.t]).unwrap();
    (1..).zip(claims).filter(|(view, claim)| truth(*view) == **claim).count()
}

/// The claims that follow from points of each row, through as many as there are, and T at most.
pub fn from_points(s: &Setup, table: &Table, points: impl Fn(usize) -> BTreeMap<u16, Vec<u16>>) -> Vec<Seed> {
    let claim = |u: usize| {
        let (at, rows): (Vec<_>, Vec<_>) = points(u).into_iter().take(s.t).unzip();
        seed_of(table, u as u64, &field::through(&at, &rows, WIDTH, 0))
    };
    (1..=s.plan.views).map(claim).collect()
}

/// The points of the row of a view that the fields of these parties show, from their votes or their lasting secrets.
pub fn points_of(
    c: &Committee,
    s: &Setup,
    (table, joins): (&Table, &[u8]),
    parties: &[u16],
    view: usize,
) -> BTreeMap<u16, Vec<u16>> {
    let point = |&j: &u16| {
        let field = field_of(s, c.of(j), j, table, joins, view as u64)?;
        Some((j, table.rows[table.place_of(s, view as u64)?].check(s, &table.head, view as u64, j, &field)?))
    };
    parties.iter().filter_map(point).collect()
}

/// What anyone reads off the joins: the frame of the dealing and the session keys for signatures.
pub fn public(s: &Setup, joins: &Posts) -> (Frame, Keyring) {
    let phases = if s.plan.count > 0 { 2 } else { 1 };
    let bytes = log::deliver(joins, 1);
    let posts = log::read(s.n, &s.keys, &s.sid, Step::Join as u8, 1, &bytes).unwrap();
    let mut frame = count::frame(s.n, &s.sid, phases * VERIFYING, &posts, &bytes);
    frame.sharings.push(Sharing { degree: s.f, len: s.plan.pairs_len() + COIN, zero: false });
    let mut ring = Keyring::new();
    for p in &posts {
        let at = p.body.from + CAPSULE;
        ring.add(p.sender, ext::phase_key(&bytes[at..at + VERIFYING]).unwrap());
    }
    assert_eq!(lab::joins(s, 1, &bytes).map(|list| hash::run(&s.sid, &list)), Some(frame.run));
    (frame, ring)
}

/// The candidate that gives the ML-KEM key which party j posted under this context, if there is one.
pub fn seed_among(candidates: &[[u8; 32]], j: u16, context: &hash::Digest, posted: &[u8]) -> Option<Source> {
    let source = |seed: &[u8; 32]| Source::new(seed, j, context);
    candidates.iter().map(source).find(|seed| ext::kem_key(&count::kem_seed(seed)) == posted)
}

/// The process seeds that the heaps of these parties hold now, as candidates.
pub fn read_keys(parties: &[u16]) -> Vec<(u16, Vec<[u8; 32]>)> {
    parties.iter().map(|&j| (j, memory::keys(&memory::read(j)))).collect()
}

/// The values at 0 of the first sharing of each dealer, from the seeds of some members and the posts of the dealing.
/// The seed of a member opens the parts to it and the parts from it. With f points or fewer the result is a guess.
pub fn dealt(
    n: usize,
    frame: &Frame,
    ring: &Keyring,
    step: u8,
    deals: &Posts,
    seeds: &[Source],
) -> Vec<Vec<u16>> {
    let one = |&dealer: &u16| {
        let own = seeds.iter().find(|seed| seed.owner() == dealer);
        let point = |&j: &u16| {
            let bytes = log::deliver(deals, j);
            let posts = log::read(n, ring, &frame.run, step, j, &bytes).unwrap();
            let post = &posts[log::by(&posts, dealer)?];
            let part = &bytes[post.part?.from..post.part?.to];
            let sums = frame.sums(&bytes[post.body.from..post.body.to])?;
            let shares = match (own, seeds.iter().find(|seed| seed.owner() == j)) {
                (Some(own), _) => {
                    let m = coins(&own.under(&frame.run), j);
                    frame.reopen(dealer, j, &post.parts, &sums, &m, &part[CAPSULE..])
                }
                (None, Some(seed)) => {
                    let dk = ext::kem_expanded(&count::kem_seed(seed));
                    frame.receive(dealer, j, &post.parts, &sums, &dk, part)
                }
                (None, None) => None,
            };
            Some((j, shares?[0].to_vec()))
        };
        let others = frame.members.iter().filter(|&&j| j != dealer);
        let (at, rows): (Vec<_>, Vec<_>) =
            others.filter_map(point).take(frame.sharings[0].degree + 1).unzip();
        field::through(&at, &rows, frame.sharings[0].len, 0)
    };
    frame.members.iter().map(one).collect()
}

/// The claims on all seeds from candidates for process seeds and the log, with the number of seeds found.
pub fn from_processes(s: &Setup, ran: &Ran, candidates: &[(u16, Vec<[u8; 32]>)]) -> (usize, Vec<Seed>) {
    let (frame, ring) = public(s, &ran.posts[&(Step::Join as u8)]);
    let posted = |j: u16| &frame.keys[frame.members.iter().position(|&m| m == j).unwrap()];
    let seeds: Vec<_> =
        candidates.iter().filter_map(|(j, list)| seed_among(list, *j, &s.sid, posted(*j))).collect();
    let pads = dealt(s.n, &frame, &ring, Step::Deal as u8, &ran.posts[&(Step::Deal as u8)], &seeds);
    let base = |u: usize| {
        let pad = |(j, row): (&u16, &Vec<u16>)| (*j, row[s.plan.pad_at(u)..][..WIDTH].to_vec());
        frame.members.iter().zip(&pads).filter(|(j, _)| ran.table.head.dealers.contains(j)).map(pad).collect()
    };
    (seeds.len(), from_points(s, &ran.table, base))
}
