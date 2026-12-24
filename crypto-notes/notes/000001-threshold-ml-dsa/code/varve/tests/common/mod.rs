//! One run of the session on the simulated network, shared by demo, tests and benchmark.
#![allow(dead_code)]
use harness::seed::Seeds;
use harness::{Meter, Phase, To};
use std::sync::Mutex;
use varve::deal::{ROWS, coins};
use varve::ext;
use varve::hash::{self, DIGEST, Digest};
use varve::session::{phase_seed, process_seed};
use varve::setup::COIN;
use varve::{Done, Identity, Listing, Member, Plan, Setup, Step, Table, Voter, certified, count, field, log};

/// A committee with all its secrets.
pub struct World {
    pub setup: Setup,
    pub identities: Vec<Identity>,
    pub listings: Vec<Listing>,
    pub seeds: Seeds,
    /// The fresh bytes of each party's process.
    pub fresh: Vec<[u8; 32]>,
    /// The join lists that members were shown.
    pub lists: Mutex<Vec<Vec<u8>>>,
}

impl World {
    pub fn new(n: usize, plan: Plan, seeds: Seeds) -> World {
        let pairs =
            (0..n).map(|i| Identity::new(&seeds.get("sign", i, 0), &seeds.get("secret", i, 0)).unwrap());
        let (identities, listings): (Vec<_>, Vec<_>) = pairs.unzip();
        let setup = Setup::new(&ct::open(seeds.get("name", 0, 0)), plan, &listings).unwrap();
        let fresh = (0..n).map(|i| seeds.get("fresh", i, 0)).collect();
        World { setup, identities, listings, seeds, fresh, lists: Mutex::default() }
    }

    /// The voter of party j, on the join list that gives the table's run.
    pub fn voter(&self, j: u16, table: &Table) -> Option<Voter> {
        let (head, lists) = (&table.head, self.lists.lock().unwrap());
        lists.iter().find_map(|joins| Voter::on(&self.setup, self.of(j), j, head, &table.capsules, joins))
    }

    pub fn of(&self, j: u16) -> &Identity {
        &self.identities[j as usize - 1]
    }
}

/// A post taken apart, which a corrupt party can change and sign again.
pub struct Draft {
    pub sender: u16,
    pub step: u8,
    pub context: Digest,
    pub body: Vec<u8>,
    pub parts: Vec<Vec<u8>>,
}

impl Draft {
    pub fn of(sender: u16, context: Digest, reply: &[u8]) -> Draft {
        let sized = |at: usize| {
            let len = u32::from_le_bytes(reply[at..at + 4].try_into().unwrap()) as usize;
            &reply[at + 4..at + 4 + len]
        };
        let head = sized(0);
        let count = head[1] as usize;
        let mut at = 8 + head.len() + sized(4 + head.len()).len();
        let mut parts = Vec::new();
        for _ in 0..count {
            parts.push(sized(at).to_vec());
            at += 4 + parts.last().unwrap().len();
        }
        Draft { sender, step: head[0], context, body: head[2 + DIGEST * count..].to_vec(), parts }
    }

    pub fn seal(&self, world: &World) -> Vec<u8> {
        // Steps from 17 on are those of varve-keys, where the last alone takes the lasting key.
        let me = world.of(self.sender);
        let (sid, fresh) = (&world.setup.sid, &world.fresh[self.sender as usize - 1]);
        let seed = process_seed(me, self.sender, fresh, sid);
        let phase = count::signer(&if self.step < 17 { seed } else { phase_seed(&seed, self.sender, sid) })
            .unwrap()
            .0;
        let key = if [Step::Join as u8, Step::Show as u8, 27].contains(&self.step) {
            me.signing_key()
        } else {
            &phase
        };
        log::seal(key, self.sender, &self.context, self.step, &self.body, &self.parts, &[0; 32]).unwrap()
    }
}

/// What a test does to a run. The hooks do nothing by default.
pub trait Faults {
    /// Whether no hook acts, so that posts need not be taken apart.
    fn calm(&self) -> bool {
        false
    }
    /// A corrupt party changes its post (true), which is then signed again.
    fn change(&mut self, _draft: &mut Draft) -> bool {
        false
    }
    /// Whether a party's post of this step is lost for all.
    fn silent(&mut self, _sender: u16, _step: u8) -> bool {
        false
    }
    /// A corrupt coordinator gives one reader other replies than the rest.
    fn show(&mut self, _world: &World, _reader: u16, _replies: &[Vec<u8>]) -> Option<Vec<Vec<u8>>> {
        None
    }
}

/// No fault.
pub struct Calm;
impl Faults for Calm {
    fn calm(&self) -> bool {
        true
    }
}

/// The coordinator's side of one round: faults, the test that posts are whole, and the deliveries.
pub fn relay(
    meter: &mut Meter,
    world: &World,
    faults: &mut dyn Faults,
    posts: Vec<(usize, Digest, Vec<u8>)>,
    readers: &[usize],
) -> Vec<Vec<u8>> {
    let mut replies = vec![Vec::new(); world.setup.n];
    for (i, context, reply) in posts {
        if faults.calm() || !log::whole(&reply) {
            replies[i] = reply;
            continue;
        }
        let mut draft = Draft::of(i as u16 + 1, context, &reply);
        if !faults.silent(draft.sender, draft.step) {
            replies[i] = if faults.change(&mut draft) { draft.seal(world) } else { reply };
        }
    }
    let shown: Vec<_> = readers.iter().map(|&r| faults.show(world, r as u16 + 1, &replies)).collect();
    meter.coordinator(|| {
        replies.iter_mut().filter(|reply| !log::whole(reply)).for_each(Vec::clear);
        let each = readers.iter().zip(&shown);
        each.map(|(&r, other)| log::deliver(other.as_ref().unwrap_or(&replies), r as u16 + 1)).collect()
    })
}

/// Runs the session among the parties that are not late. The result has one entry for each party.
pub fn session(meter: &mut Meter, world: &World, late: &[u16], faults: &mut dyn Faults) -> Vec<Option<Done>> {
    let (setup, n) = (&world.setup, world.setup.n);
    let new = |i: usize| Member::at(setup, &world.identities[i], i as u16 + 1, &world.fresh[i]);
    let mut members: Vec<_> = (0..n).map(new).collect();
    let mut active: Vec<usize> =
        (0..n).filter(|&i| members[i].is_some() && !late.contains(&(i as u16 + 1))).collect();
    let mut messages = vec![Vec::new(); active.len()];
    meter.begin(Phase::Offline);
    let step = |m: &Option<Member>| m.as_ref().unwrap().posted().0;
    while !active.is_empty() && active.iter().all(|&i| step(&members[i]) != Some(Step::Show)) {
        let replies = meter.round(&active, &mut members, To::Each(&messages), |i, m, incoming| {
            m.as_mut().unwrap().round(setup, &world.identities[i], incoming)
        });
        drop(messages);
        let context = |i: usize| members[i].as_ref().unwrap().posted().1;
        let posts: Vec<_> =
            active.iter().zip(replies).filter_map(|(&i, r)| Some((i, context(i), r.ok()?))).collect();
        active = posts.iter().map(|p| p.0).collect();
        messages = relay(meter, world, faults, posts, &active);
    }
    let lists = members.iter().flatten().filter_map(Member::joins).map(<[u8]>::to_vec);
    world.lists.lock().unwrap().extend(lists);
    let states: Vec<_> = active.iter().map(|&i| members[i].take().unwrap()).collect();
    let ends = meter.deliver_by_value(&active, states, To::Each(&messages), |_, mut m, incoming| {
        m.finish(setup, incoming)
    });
    let mut done: Vec<_> = (0..n).map(|_| None).collect();
    for (&i, end) in active.iter().zip(ends) {
        done[i] = end.ok();
    }
    done
}

/// Adds 1 to the packed value at this even place.
pub fn bump(bytes: &mut [u8], value: usize) {
    let at = value / 2 * 3;
    let x = (bytes[at] as u16 | (bytes[at + 1] as u16 & 15) << 8) as u32;
    let y = ((x + 1) % varve::field::P) as u16;
    bytes[at] = y as u8;
    bytes[at + 1] = bytes[at + 1] & 0xf0 | (y >> 8) as u8;
}

type Change<'a> = Box<dyn FnMut(&mut Draft) -> bool + 'a>;
type Silent<'a> = Box<dyn FnMut(u16, u8) -> bool + 'a>;
type Show<'a> = Box<dyn FnMut(&World, u16, &[Vec<u8>]) -> Option<Vec<Vec<u8>>> + 'a>;

/// Faults given as closures.
pub struct With<'a> {
    pub change: Change<'a>,
    pub silent: Silent<'a>,
    pub show: Show<'a>,
}

impl<'a> With<'a> {
    pub fn nothing() -> With<'a> {
        With { change: Box::new(|_| false), silent: Box::new(|_, _| false), show: Box::new(|_, _, _| None) }
    }

    pub fn change(change: impl FnMut(&mut Draft) -> bool + 'a) -> With<'a> {
        With { change: Box::new(change), ..With::nothing() }
    }

    /// The listed parties edit their posts of one step.
    pub fn edit(parties: &'a [u16], step: Step, mut edit: impl FnMut(&mut Draft) + 'a) -> With<'a> {
        With::change(move |draft| {
            let hit = draft.step == step as u8 && parties.contains(&draft.sender);
            if hit {
                edit(draft);
            }
            hit
        })
    }
}

impl Faults for With<'_> {
    fn change(&mut self, draft: &mut Draft) -> bool {
        (self.change)(draft)
    }
    fn silent(&mut self, sender: u16, step: u8) -> bool {
        (self.silent)(sender, step)
    }
    fn show(&mut self, world: &World, reader: u16, replies: &[Vec<u8>]) -> Option<Vec<Vec<u8>>> {
        (self.show)(world, reader, replies)
    }
}

/// A small generator for test inputs.
#[derive(Clone)]
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next() >> 16) as usize % n
    }

    pub fn values(&mut self, n: usize) -> Vec<u16> {
        (0..n).map(|_| self.below(varve::field::P as usize) as u16).collect()
    }
}

/// All rising lists of k parties out of 1 to n.
pub fn subsets(n: usize, k: usize) -> Vec<Vec<u16>> {
    let all = (0u32..1 << n).filter(|bits| bits.count_ones() as usize == k);
    all.map(|bits| (1..=n as u16).filter(|j| bits >> (j - 1) & 1 == 1).collect()).collect()
}

/// The field of party j on a row, if it can vote.
pub fn field_of(world: &World, table: &Table, j: u16, row: usize) -> Option<Vec<u8>> {
    let voter = world.voter(j, table)?;
    voter.field(&world.setup, &table.head, &table.rows[row - 1], row as u64)
}

/// Checks that the parties which must end did so with one certified table, that each of the voters has a
/// field on each row, and that all their quorums open one value. It gives the table.
#[track_caller]
pub fn one_table(world: &World, done: Vec<Option<Done>>, ended: &[u16], voters: &[u16]) -> Table {
    let setup = &world.setup;
    for &j in ended {
        assert!(done[j as usize - 1].is_some(), "party {j} did not end");
    }
    let done: Vec<Done> = done.into_iter().flatten().collect();
    let root = done[0].table.root();
    assert!(done.iter().all(|d| d.table.root() == root && certified(setup, &root, &d.proof)));
    let table = done.into_iter().next().unwrap().table;
    for row in &table.rows {
        let field =
            |&j: &u16| field_of(world, &table, j, row.u).unwrap_or_else(|| panic!("party {j} cannot vote"));
        let fields: Vec<_> = voters.iter().map(field).collect();
        let mut values = Vec::new();
        for places in subsets(voters.len(), setup.t) {
            let quorum: Vec<_> = places.iter().map(|&p| voters[p as usize - 1]).collect();
            let chosen: Vec<_> = places.iter().map(|&p| fields[p as usize - 1].clone()).collect();
            values
                .push(row.open(setup, &table.head, row.u as u64, &quorum, &chosen).expect("a quorum opens"));
        }
        assert!(!values.is_empty() && values.iter().all(|v| *v == values[0]), "two quorums differ");
    }
    table
}

/// A plan with a keyed view and spare rows, small enough for many runs.
pub const SMALL: Plan = Plan { views: 3, spare: 2, first: 2, every: 1, count: 1, timely: false };

/// A committee from fixed seeds, on the small plan.
pub fn small(n: usize) -> World {
    World::new(n, SMALL, Seeds::Fixed("test"))
}

/// A run on a meter of its own.
pub fn run(world: &World, late: &[u16], faults: &mut dyn Faults) -> Vec<Option<Done>> {
    session(&mut Meter::new(world.setup.n), world, late, faults)
}

/// The parties 1 to n, less some.
pub fn all_but(n: usize, out: &[u16]) -> Vec<u16> {
    varve::setup::others(n, out)
}

/// A corrupt dealer among these members edits its parts, and makes the random sums anew for the new digests.
/// So the check fails only for the members whose parts changed.
pub fn redeal(world: &World, members: &[u16], draft: &mut Draft, edit: impl FnOnce(&mut Vec<Vec<u8>>)) {
    let (setup, run, me) = (&world.setup, draft.context, draft.sender);
    let seed = |j: u16| process_seed(world.of(j), j, &world.fresh[j as usize - 1], &setup.sid);
    let (bound, len) = (seed(me).under(&run), setup.plan.pairs_len() + COIN);
    let after = members.iter().cycle().skip_while(|&&j| j != me).skip(1);
    let next: Vec<u16> = after.take(setup.f + 1).copied().collect();
    let point = |&j: &u16| {
        let key = ext::encapsulate(&ext::kem_key(&count::kem_seed(&seed(j))), &coins(&bound, j)).unwrap().1;
        let h = hash::start(b"varve-seed/stream", &run).with(&[0, me as u8, j as u8]).with(&key[..]);
        let (mut point, rest) = (hash::values(h, len + ROWS), &draft.parts[j as usize - 1][ext::CAPSULE..]);
        if !rest.is_empty() {
            field::add_assign(&mut point, &field::unpack(rest, len + ROWS).unwrap());
        }
        point
    };
    let mut rows: Vec<_> = next.iter().map(point).collect();
    let zero = field::combine(&field::weights(&next, 0), &rows, &field::first(next.len()), 0, len + ROWS);
    rows.pop();
    rows.insert(0, zero);
    edit(&mut draft.parts);
    let digests: Vec<u8> = draft.parts.iter().flat_map(|part| log::part_digest(part)).collect();
    let h = hash::start(b"varve-seed/weigh", &run).with(&[0, me as u8]).with(&digests);
    let (g, mut sums) = (hash::values(h, len + ROWS - 1), Vec::new());
    for row in rows {
        let mut sum = field::hankel::<ROWS>(&g, &row[..len]);
        field::add_assign(&mut sum, &row[len..]);
        sums.extend(sum);
    }
    draft.body = varve::open::packed(&sums);
}
