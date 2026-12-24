//! Small firm runs with their accounts and audits.
use super::dealt;
use super::moves::SEEDS;
use mldsa::Q;
use mldsa::keccak::Stream;
use seed_engine::firm::Fault;
use seed_engine::firm::account::{self, Account, Record, Sent, Sheet, Unread};
use seed_engine::firm::audit::{self, Audit, Draft};
use seed_engine::firm::claims::{Roster, Signer};
use seed_engine::firm::mirror::Mirror;
use seed_engine::firm::rule;
use seed_engine::hash::{self, Digest};
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::program::{Check, Dot, Form, Plan, Program, Ring, View, Wire, members};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::{Abort, Set, fp, name};

pub const KID: Digest = [5; 64];
/// Test slots in each slot, rows, terms, lanes of Top and lanes of Low.
pub const J: usize = 3;
pub const H: usize = 4;
pub const I: usize = 5;
pub const TOP: usize = 21;
pub const LOW: usize = 12;

/// A given wire: the points of all holders less the public terms, and these terms.
pub struct Item {
    pub wire: Wire,
    pub ring: Ring,
    pub points: Vec<Vec<u32>>,
    pub public: Vec<u32>,
}

pub fn planes(m: usize, x: &[u32]) -> Vec<u64> {
    let w = x.len().div_ceil(64);
    let mut out = vec![0; m * w];
    (0..m * x.len()).for_each(|i| {
        let (c, l) = (i / x.len(), i % x.len());
        out[c * w + l / 64] |= ((x[l] >> c) as u64 & 1) << (l % 64)
    });
    out
}

pub struct Play {
    pub t: Terms,
    pub online: Set,
    pub plan: Plan,
    pub checks: Vec<Check>,
    pub items: Vec<Item>,
    pub names: Vec<Digest>,
}

pub fn view(wire: Wire, row: isize, step: isize) -> View {
    View { wire, start: 0, row, step }
}

impl Play {
    /// A small signer on all slots. It has no check if checked is false.
    pub fn new(f: usize, online: Set, attempts: usize, checked: bool, seed: u8) -> Play {
        let t = Terms { n: 3 * f + 1, f, holders: [3; 64], long: Long::Aes, slots: f + 1 };
        let (mut p, s) = (Program::firm_run(&t, online), &mut hash::oracle("accounts", &[&[seed]]));
        let (mut items, mut checks, flat) = (Vec::new(), Vec::new(), online.count_ones() as usize > 3 * f);
        let mut give = |p: &mut Program, ring, count, slot, ready| {
            p.turn_to(slot);
            let wire = p.given(ring, count, ready, 0);
            items.push(item(&t, wire, ring, count, slot, s));
            wire
        };
        for a in 0..attempts {
            p.named(a, 0);
            for slot in 0..t.slots {
                let top = give(&mut p, Ring::Bit, TOP + slot, slot, 0);
                p.pack(true);
                p.open(Form::linear(top), online, 0);
                let (e, b) =
                    (give(&mut p, Ring::Short, H * I, slot, 1), give(&mut p, Ring::Short, J * I, slot, 1));
                let (x, zeta) =
                    (give(&mut p, Ring::Short, H * J, slot, 1), give(&mut p, Ring::Short, J, slot, 1));
                let (i, j) = (I as isize, J);
                let fetch =
                    Dot { left: view(e, i, 1), right: view(b, i, 1), outer: 1, rows: H, cols: j, inner: I };
                if flat {
                    let early = p.early(view(x, 0, 1), fetch, zeta, 2).0;
                    p.late(early, 1);
                    p.pack(false);
                } else {
                    let y = p.keep_dot(fetch, online, 1);
                    p.pack(false);
                    let shift = Dot {
                        left: view(x, 0, 1),
                        right: view(y, 0, 1),
                        outer: j,
                        rows: 1,
                        cols: 1,
                        inner: H,
                    };
                    p.open_dot(shift, Some(zeta), online, 2);
                }
            }
            let (slot, r) = (a % t.slots, 3 - flat as usize);
            let sides = [give(&mut p, Ring::Bit, 3 * 7, slot, r), give(&mut p, Ring::Bit, 3 * 7, slot, r)];
            let lambda = give(&mut p, Ring::Bit, 7, slot, r);
            let (left, right) = (view(sides[0], 0, 1), view(sides[1], 0, 1));
            p.open_dot(Dot { left, right, outer: 7, rows: 1, cols: 1, inner: 3 }, Some(lambda), online, r);
        }
        if checked {
            p.named(0, 1);
            let first = if flat { p.tally(2, 2) } else { p.tally(4, 4) };
            let r = p.reveal(first);
            let low = give(&mut p, Ring::Residue, LOW, f, r);
            let panel = members(online)[..f + 1].iter().fold(0, |u, j| u | 1 << j);
            p.bare(low, panel, r);
            p.named(0, 2);
            checks = vec![first, p.tally(r + 1, r + 1)];
        }
        let names = (0..attempts).map(|a| name::item(&[seed; 64], a as u16)).collect();
        Play { t, online, plan: p.grow().unwrap(), checks, items, names }
    }

    /// Fills a mirror: at a holder with its points, and else with the public terms.
    pub fn fill(&self, mut mirror: Mirror, holder: Option<usize>) -> Mirror {
        for x in &self.items {
            let values = holder.map_or(&x.public, |l| &x.points[l]);
            match x.ring {
                Ring::Bit => mirror.give_bits(x.wire, planes(self.t.small().m, values)),
                _ => mirror.give_residues(x.wire, values.clone()),
            }
        }
        mirror
    }
}

pub fn item(t: &Terms, wire: Wire, ring: Ring, count: usize, slot: usize, s: &mut Stream) -> Item {
    let (e, m) = (t.small(), if ring == Ring::Short { fp::MOD } else { Q });
    let mut below = |top: u32| (0..count).map(|_| hash::below_q(s) % top).collect::<Vec<_>>();
    let (value, range) = if ring == Ring::Bit { (2, 1 << e.m) } else { (m, m) };
    let (hidden, public, rest): (_, _, Vec<_>) =
        (below(value), below(value), (0..t.f).map(|_| below(range)).collect());
    let point = |j: usize, i: usize| {
        let step = |a: u32, c: &Vec<u32>| match ring {
            Ring::Bit => e.mul((a ^ c[i]) as u8, (j as u8 + 1) ^ t.slot(slot)) as u32,
            _ => ((a + c[i]) as u64 * (j + 1 + slot) as u64 % m as u64) as u32,
        };
        let sum = rest.iter().fold(0, step);
        if ring == Ring::Bit { sum ^ hidden[i] } else { (sum + hidden[i]) % m }
    };
    Item {
        wire,
        ring,
        points: (0..t.n).map(|j| (0..count).map(|i| ct::secret(point(j, i))).collect()).collect(),
        public,
    }
}

/// The parties of a run, by rank, and the coordinator.
pub struct Ran {
    pub runs: Vec<Run>,
    pub relay: Relay,
    /// The check that failed, and the last round.
    pub failed: Option<usize>,
    pub done: usize,
}

pub type Lie<'a> = &'a dyn Fn(usize, usize, &mut Vec<u8>, &mut Run);

/// Rounds until a tally fails or the plan ends. lie(round, party, message) changes what the coordinator takes.
pub fn drive(
    keys: &[Keys],
    online: Set,
    mut ran: Ran,
    give: &dyn Fn(&mut Run, usize),
    lie: Lie,
) -> Result<Ran, Fault> {
    let (list, mut tallies) = (members(online), 0);
    for r in 1..=ran.done {
        let mut sent = Vec::new();
        for (run, &j) in ran.runs.iter_mut().zip(&list) {
            give(run, j);
            sent.push(run.send(&keys[j]).unwrap());
            lie(r, j, sent.last_mut().unwrap(), run);
        }
        let replies = ran.relay.round_firm(&sent)?;
        let passed = ran.relay.passed();
        for ((run, &j), reply) in ran.runs.iter_mut().zip(&list).zip(&replies) {
            let _ = run.take(&keys[j], reply);
        }
        if passed == Some(false) {
            ran.failed = Some(tallies);
            break;
        }
        tallies += passed.is_some() as usize;
    }
    ran.runs.iter_mut().for_each(Run::close);
    Ok(ran)
}

pub fn run(keys: &[Keys], p: &Play, number: u8, lie: Lie) -> Result<Ran, Fault> {
    upto(keys, p, number, p.plan.rounds(), lie)
}

pub fn upto(keys: &[Keys], p: &Play, number: u8, done: usize, lie: Lie) -> Result<Ran, Fault> {
    let g = name::run(&[number]);
    let open = |j: usize| {
        Run::open_firm(&keys[j], &g, &p.names, p.plan.clone(), &ct::secret([j as u8 ^ number; 64])).unwrap()
    };
    let ran = Ran {
        runs: members(p.online).into_iter().map(open).collect(),
        relay: Relay::open(p.plan.clone(), &g),
        failed: None,
        done,
    };
    drive(keys, p.online, ran, &|run, j| give(p, run, j), lie)
}

fn add_mod(a: u32, b: u32, m: u32) -> u32 {
    if m == Q { mldsa::ring::add(a, b) } else { fp::add(a, b) }
}

/// The given wires of the next round.
pub fn give(p: &Play, run: &mut Run, j: usize) {
    let done = run.done();
    for x in p.items.iter().filter(|x| p.plan.ready(x.wire) == done) {
        let m = if x.ring == Ring::Short { fp::MOD } else { Q };
        let add = |(a, b): (&u32, &u32)| if x.ring == Ring::Bit { a ^ b } else { add_mod(*a, *b, m) };
        let points: Vec<_> = x.points[j].iter().zip(&x.public).map(add).collect();
        match x.ring {
            Ring::Bit => run.give_bits(x.wire, planes(p.t.small().m, &points)),
            _ => run.give_residues(x.wire, points),
        }
    }
}

pub struct World {
    pub keys: Vec<Keys>,
    pub signers: Vec<Signer>,
    pub roster: Roster,
}

impl World {
    pub fn new(t: &Terms) -> World {
        let made: Vec<_> = (0..t.n)
            .map(|j| Signer::new(&ct::secret([j as u8; 32]), j, &ct::secret([j as u8 + 1; 64])).unwrap())
            .collect();
        let roster = Roster::new(&KID, &made.iter().map(|x| x.1.clone()).collect::<Vec<_>>()).unwrap();
        World { keys: dealt(t, SEEDS), signers: made.into_iter().map(|x| x.0).collect(), roster }
    }
}

/// Who builds a sheet: a holder, the prover's shadow on its own run, or a shadow on the coordinator's messages.
#[derive(Clone, Copy)]
pub enum Role {
    Holder(usize),
    Own,
    Kept,
}

/// Where a sheet finds the messages of the prover.
#[derive(Clone, Copy)]
pub enum Said<'a> {
    Unread,
    Own(&'a Run),
    Kept(&'a Relay),
}

impl Sent for Said<'_> {
    fn closed(&self) -> bool {
        match self {
            Said::Unread => Unread.closed(),
            Said::Own(run) => run.closed(),
            Said::Kept(relay) => relay.closed(),
        }
    }

    fn message(&self, r: usize, j: usize) -> &[u8] {
        match self {
            Said::Unread => Unread.message(r, j),
            Said::Own(run) => Sent::message(*run, r, j),
            Said::Kept(relay) => Sent::message(*relay, r, j),
        }
    }

    fn shadow(&self, done: usize) -> Result<(Mirror, Record), Abort> {
        match self {
            Said::Unread => Unread.shadow(done),
            Said::Own(run) => run.shadow(done),
            Said::Kept(relay) => relay.shadow(done),
        }
    }
}

/// The audit of these attempts (plan, last round, number), which goes on after a refusal.
pub fn audit_of(first: &Plan, closed: &[(&Plan, usize, usize)]) -> Result<Audit, Abort> {
    let mut draft = Draft::new(first, 9);
    closed.iter().for_each(|c| _ = draft.take(c.0, c.1, c.2));
    draft.finish()
}

/// A party's part of an audit.
pub fn opened(
    audit: &Audit,
    keys: &Keys,
    names: (&Digest, &Digest),
    runs: &[&Run],
    coins: &[u8; 64],
) -> Result<Run, Abort> {
    let mut run = audit.open(keys, names, coins)?;
    runs.iter().enumerate().try_for_each(|(i, from)| audit.pour(i, &mut run, from))?;
    Ok(run)
}

/// The statement of j on a failed check of one run, or on a failed audit of several runs.
pub fn sheet(
    keys: &[Keys],
    runs: &[(&Play, &Ran)],
    audit: Option<&(Audit, Ran)>,
    j: usize,
    role: Role,
    rules: u64,
) -> Result<Sheet, Abort> {
    let (t, rank) = (runs[0].0.t, members(runs[0].0.online).iter().position(|&l| l == j).unwrap());
    let holder = if let Role::Holder(l) = role { Some(l) } else { None };
    let own = holder.map(|l| &keys[l]);
    let mut out = Sheet::new(&t, j, own).without(rules, None);
    let parts = |plan: &Plan, ran: &'_ Ran, done| match role {
        Role::Holder(_) => (Mirror::holder(plan.clone()), Record::of_relay(&ran.relay, done)),
        Role::Own => (Mirror::of_run(&ran.runs[rank]), ran.runs[rank].shadow(done).map(|x| x.1)),
        Role::Kept => (Mirror::of_relay(&ran.relay), ran.relay.shadow(done).map(|x| x.1)),
    };
    fn sent(role: Role, ran: &Ran, rank: usize) -> Said<'_> {
        match role {
            Role::Holder(_) => Said::Unread,
            Role::Own => Said::Own(&ran.runs[rank]),
            Role::Kept => Said::Kept(&ran.relay),
        }
    }
    let mut mirrors = Vec::new();
    for (p, ran) in runs {
        let check = p.checks.get(ran.failed.unwrap_or(0)).filter(|_| audit.is_none());
        let (mirror, record) = parts(&p.plan, ran, check.map_or(ran.done, |c| p.plan.commit(*c)));
        let (mut mirror, record) = (p.fill(mirror, holder), Record::decode(&record?.encode())?.0);
        mirror.serve(if j.is_multiple_of(2) { p.online } else { 0 });
        let (seen, said) = ((&p.names[..], &record), sent(role, ran, rank));
        match audit {
            Some(_) => out.closed(own, &mut mirror, seen, &said, 0)?,
            None => out.check(own, &mut mirror, seen, &said, p.checks[ran.failed.unwrap_or(0)])?,
        }
        mirrors.push(mirror);
    }
    if let Some((audit, ran)) = audit {
        let (mut mirror, record) = parts(&audit.plan, ran, audit.plan.commit(audit.check));
        let record = record?;
        mirrors.iter().enumerate().try_for_each(|(i, from)| audit.fill(i, &mut mirror, from))?;
        let names = &runs[0].0.names[..1];
        out.check(own, &mut mirror, (names, &record), &sent(role, ran, rank), audit.check)?;
    }
    Ok(out)
}

/// How a cheater behaves in accounts.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Way {
    /// It proves its true messages.
    True,
    /// It signs what the coordinator holds.
    Signs,
    /// The same, with a changed input, or with x fitted to theta.
    Bends(usize),
}

/// All accounts. It gives the named and the late parties.
pub fn accounts(
    w: &mut World,
    runs: &[(&Play, &Ran)],
    audit: Option<&(Audit, Ran)>,
    c: usize,
    way: Way,
    rules: u64,
) -> (Set, Set) {
    let (mut named, mut late) = (0, 0);
    for j in members(runs[0].0.online) {
        let (cheats, case) = (j == c && way != Way::True, b"a case");
        let lie = if let (true, Way::Bends(i)) = (cheats, way) { Some(i) } else { None };
        let off = rules | if cheats { rule::TRUE_ROWS } else { 0 };
        let own = sheet(&w.keys, runs, audit, j, Role::Holder(j), off).unwrap().without(off, lie);
        let shadow =
            sheet(&w.keys, runs, audit, j, if cheats { Role::Kept } else { Role::Own }, rules).unwrap();
        let message = account::prove(&mut w.signers[j], &w.keys[j], &KID, case, own, shadow).unwrap();
        let kept = sheet(&w.keys, runs, audit, j, Role::Kept, rules).unwrap();
        match account::summarize(&w.roster, &KID, case, kept, &message) {
            Err(Fault::Late(u)) => late |= u,
            Err(other) => panic!("{other:?}"),
            Ok(held) => {
                named |= answers(w, runs, audit, &held, if way == Way::True { c } else { 31 }, rules).1.named
            }
        }
    }
    (named, late)
}

/// The values of all other holders, where the cheater changes its own, and the decision.
pub fn answers(
    w: &World,
    runs: &[(&Play, &Ran)],
    audit: Option<&(Audit, Ran)>,
    held: &Account,
    c: usize,
    rules: u64,
) -> (Vec<(usize, Vec<u8>)>, account::Decision) {
    let (t, mut all) = (runs[0].0.t, Vec::new());
    for l in (0..t.n).filter(|&l| l != held.j) {
        let holder = sheet(&w.keys, runs, audit, held.j, Role::Holder(l), rules).unwrap();
        all.push((l, account::answer(&w.roster, &w.keys[l], &KID, b"a case", &held.tail, holder).unwrap()));
        all.last_mut().unwrap().1[0] ^= (l == c && held.j == 0) as u8;
    }
    let end = account::decide(&t, held, &all);
    assert!(end.cleared.is_some());
    (all, end)
}

pub const SETS: [(usize, Set); 7] =
    [(1, 0b1111), (1, 0b1101), (2, 0b1111111), (2, 0b1101111), (2, 0b1011011), (3, 0x3ff), (3, 0b1011110111)];

pub fn none(_: usize, _: usize, _: &mut Vec<u8>, _: &mut Run) {}

/// Changes the first byte of the message of party c in round r.
pub fn flip(r: usize, c: usize) -> impl Fn(usize, usize, &mut Vec<u8>, &mut Run) {
    move |round, j, m, _| m.iter_mut().take(1).for_each(|x| *x ^= (round == r && j == c) as u8)
}

/// Runs with no check, closed after their last round, and their audit.
pub fn audited(
    w: &World,
    plays: &[Play],
    lies: &[Lie],
    in_audit: Lie,
    fixed: Option<Digest>,
) -> (Vec<Ran>, (Audit, Ran)) {
    let rans: Vec<_> =
        plays.iter().enumerate().map(|(i, p)| run(&w.keys, p, i as u8, lies[i]).unwrap()).collect();
    let closed: Vec<_> = plays.iter().map(|p| (&p.plan, p.plan.rounds(), 0)).collect();
    let audit = audit_of(&plays[0].plan, &closed).unwrap();
    let listed: Vec<_> = rans.iter().zip(0..).map(|(x, i)| ([7; 64], i, x.relay.digest())).collect();
    assert!(audit::name(&KID, &[listed[0], listed[0]]).is_err() && audit::name(&KID, &[]).is_err());
    let g = fixed.unwrap_or(audit::name(&KID, &listed).unwrap());
    let open = |(rank, j): (usize, usize)| {
        let runs: Vec<_> = rans.iter().map(|x| &x.runs[rank]).collect();
        opened(&audit, &w.keys[j], (&g, &plays[0].names[0]), &runs, &ct::secret([j as u8 + 40; 64])).unwrap()
    };
    let runs = members(plays[0].online).into_iter().enumerate().map(open).collect();
    let ran = Ran { runs, relay: audit.relay(&g), failed: None, done: audit.plan.rounds() };
    let ran = drive(&w.keys, plays[0].online, ran, &|_, _| {}, in_audit).unwrap();
    (rans, (audit, ran))
}
