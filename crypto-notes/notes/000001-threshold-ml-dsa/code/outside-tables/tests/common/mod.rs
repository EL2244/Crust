//! Runs of pair keys, set-up, key generation, batches and signing through a coordinator, on meters.
#![allow(dead_code)]
use harness::meter::{Meter, Phase, Silence, To, all};
use harness::seed::Seeds;
use outside_tables::coordinator::{Schedule, Turn};
use outside_tables::key::{Host, Keygen, Record, Share};
use outside_tables::order::Order;
use outside_tables::pairs::{self, Pairing, Pairs};
use outside_tables::profile::{Holders, Profile};
use outside_tables::view::COMMITMENT;
use outside_tables::{Abort, Approval, Coordinator, Helper, Signer};
use seed_engine::keys::{Keys, Long, Terms};
use seed_engine::setup::{self, Setup};

/// Why a run ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fail {
    /// A party refused, or a message to it or from it was dropped.
    Party(usize, Silence<Abort>),
    /// The coordinator refused.
    Coordinator(Abort),
    /// The last batch that the caller allows has run.
    Stop,
}

/// A party in one of both roles.
pub enum Node {
    Helper(Box<Helper>),
    Signer(Box<Signer>),
}

impl Node {
    pub fn helper(&mut self) -> &mut Helper {
        if let Node::Helper(x) = self { x } else { panic!("a helper") }
    }

    pub fn signer(&mut self) -> &mut Signer {
        if let Node::Signer(x) = self { x } else { panic!("a signer") }
    }
}

pub fn of<T>(ids: &[usize], replies: Vec<Result<T, Silence<Abort>>>) -> Result<Vec<T>, Fail> {
    all(replies).map_err(|(i, why)| Fail::Party(ids[i], why))
}

/// A run in which each step consumes the state, for the first count parties.
pub fn run<S: Send, T: Send>(
    m: &mut Meter,
    (count, rounds): (usize, usize),
    first: impl Fn(usize) -> Result<(S, Vec<u8>), Abort> + Sync,
    relay: impl Fn(usize, &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Abort>,
    step: impl Fn(S, &[u8]) -> Result<(S, Vec<u8>), Abort> + Sync,
    finish: impl Fn(S, &[u8]) -> Result<T, Abort> + Sync,
) -> Result<Vec<T>, Fail> {
    let ids: Vec<usize> = (0..count).collect();
    let mut moves = m.round_by_value(&ids, vec![(); count], To::All(&[]), |j, (), _| first(j));
    for round in 1.. {
        let (states, sent): (Vec<_>, Vec<_>) = of(&ids, moves)?.into_iter().unzip();
        let replies = m.coordinator(|| relay(round, &sent)).map_err(Fail::Coordinator)?;
        if round == rounds {
            return of(&ids, m.deliver_by_value(&ids, states, To::Each(&replies), |_, s, b| finish(s, b)));
        }
        moves = m.round_by_value(&ids, states, To::Each(&replies), |_, s, b| step(s, b));
    }
    unreachable!()
}

pub fn terms(pairs: &Pairs, long: Long) -> Terms {
    let p = pairs.profile();
    Terms { n: p.m, f: p.h, holders: *pairs.helpers(), long, slots: p.slots() }
}

/// Pair keys and a set-up on ML-KEM keys. It begins the phase of key generation.
pub fn set_up(m: &mut Meter, p: &Profile, long: Long, seeds: Seeds) -> Result<(Vec<Pairs>, Vec<Keys>), Fail> {
    let secret: Vec<_> = (0..p.parties()).map(|j| seeds.get("kem", j, 0)).collect();
    let kems: Vec<_> = secret.iter().map(setup::kem_key).collect();
    let own: Vec<_> = (0..p.m).map(|j| seeds.get("kem", j, 1)).collect();
    let engine: Vec<_> = own.iter().map(setup::kem_key).collect();
    let lists = (&kems[..], &engine[..]);
    m.begin(Phase::Keygen);
    let first = |j: usize| Pairing::new(p, j, lists, &secret[j], &seeds.get("pairs", j, 0));
    let relay = |r, sent: &[Vec<u8>]| pairs::relay(p, r, sent);
    let pairs = run(m, (p.parties(), pairs::ROUNDS), first, relay, Pairing::step, Pairing::finish)?;
    let terms = terms(&pairs[0], long);
    let first = |j: usize| Setup::new(&terms, j, &engine, &own[j], &seeds.get("set-up", j, 0));
    let relay = |r, sent: &[Vec<u8>]| setup::relay(&terms, r, sent);
    let keys = run(m, (p.m, setup::ROUNDS), first, relay, Setup::step, Setup::finish)?;
    Ok((pairs, keys))
}

/// One key generation among the helpers, and the messages that all holders have admitted.
pub fn generate(
    m: &mut Meter,
    (pairs, keys): (&[Pairs], &[Keys]),
    (seeds, run): (Seeds, u64),
) -> Result<(Vec<Share>, Vec<Vec<u8>>), Fail> {
    let p = *pairs[0].profile();
    let (ids, holders): (Vec<usize>, Vec<usize>) = ((0..p.m).collect(), (p.m..p.parties()).collect());
    let host = m.coordinator(|| Host::new(&p, &keys[0].terms, &keys[0].name, &pairs[0].tie()));
    let mut host = host.map_err(Fail::Coordinator)?;
    let first = |j: usize, (), _: &[u8]| Keygen::new(&keys[j], &pairs[j], &seeds.get("keygen", j, run));
    let mut moves = m.round_by_value(&ids, vec![(); p.m], To::All(&[]), first);
    loop {
        let (states, sent): (Vec<Keygen>, Vec<_>) = of(&ids, moves)?.into_iter().unzip();
        let replies = m.coordinator(|| host.round(&sent)).map_err(Fail::Coordinator)?;
        if states[0].waits_for_verdict() {
            let end = |j: usize, s: Keygen, b: &[u8]| {
                let share = s.finish(&keys[j], &pairs[j], b, &seeds.get("own", j, run))?;
                let macs = share.macs(&keys[j], &pairs[j])?;
                Ok((share, macs))
            };
            let ends = m.round_by_value(&ids, states, To::Each(&replies), end);
            let (shares, macs): (Vec<Share>, Vec<_>) = of(&ids, ends)?.into_iter().unzip();
            let told = m.coordinator(|| host.record()?.tell(&macs)).map_err(Fail::Coordinator)?;
            let admit = |j: usize, (), b: &[u8]| Record::admit(&pairs[j], b);
            let records = m.deliver_by_value(&holders, vec![(); p.n], To::Each(&told), admit);
            return of(&holders, records).map(|_| (shares, told));
        }
        let step = |j: usize, mut s: Keygen, b: &[u8]| s.step(&keys[j], b).map(|out| (s, out));
        moves = m.round_by_value(&ids, states, To::Each(&replies), step);
    }
}

/// All parties and one coordinator.
pub struct World {
    pub p: Profile,
    pub record: Record,
    pub terms: Terms,
    pub nodes: Vec<Node>,
    pub coordinator: Coordinator,
    pub seeds: Seeds,
    /// The most bytes that a helper and a holder store, and the most that pooled gave after a batch.
    pub stored: [usize; 2],
    pub pool: usize,
    /// The entries on the last list, by their kinds.
    steps: [usize; 9],
    /// The batches so far, the attempts of the next one, and whether it runs on short circuits.
    pub batches: u64,
    pub size: usize,
    pub short: bool,
    /// Signing stops when it wants a batch after this many.
    pub last: u64,
    pub enrolled: Vec<Holders>,
    /// The key in the clear, if it was dealt.
    pub secret: Vec<i32>,
}

/// Bytes of the shares of the key that a list expands, packed as in an enrolment.
pub const KEYED: usize = 7657;

pub const TWO: Schedule = Schedule { width: 2, early: false, length: 6, least: 6 };

impl World {
    /// A key with no dealer. Each retry counts whole.
    pub fn made(m: &mut Meter, p: &Profile, long: Long, seeds: Seeds) -> World {
        let (pairs, keys) = set_up(m, p, long, seeds).expect("a set-up");
        let (shares, told) =
            (0..8).find_map(|run| generate(m, (&pairs, &keys), (seeds, run)).ok()).expect("a key");
        World::on(Some(m), (shares, &told), keys, &pairs, seeds)
    }

    /// Dealt keys, with rules left out at all parties.
    #[cfg(feature = "lab")]
    pub fn dealt(p: &Profile, seeds: Seeds, rules: u64) -> World {
        let pairs = Pairs::deal(p, &seeds.get("pairs", 0, 0));
        let keys =
            seed_engine::keys::deal(&terms(&pairs[0], Long::Aes), &[5; 64], &seeds.get("set-up", 0, 0))
                .unwrap();
        let (shares, secret) = frazil::lab::deal(&p.inner, &keys, &seeds.get("key", 0, 0));
        let shares: Vec<_> =
            shares.into_iter().enumerate().map(|(a, s)| Share::dealt(s, &keys[a], &pairs[a])).collect();
        let macs: Vec<_> = (0..p.m).map(|a| shares[a].macs(&keys[a], &pairs[a]).unwrap()).collect();
        let told = shares[0].record().tell(&macs).unwrap();
        let mut w = World { secret, ..World::of((shares, &told), keys, &pairs, seeds) };
        for node in &mut w.nodes {
            match node {
                Node::Helper(x) => x.leave_out(rules),
                Node::Signer(x) => x.leave_out(rules),
            }
        }
        w.coordinator.leave_out(rules);
        w
    }

    pub fn of(made: (Vec<Share>, &[Vec<u8>]), keys: Vec<Keys>, pairs: &[Pairs], seeds: Seeds) -> World {
        World::on(None, made, keys, pairs, seeds)
    }

    /// The same, with the making of each role on a meter.
    fn on(
        m: Option<&mut Meter>,
        (shares, told): (Vec<Share>, &[Vec<u8>]),
        keys: Vec<Keys>,
        pairs: &[Pairs],
        seeds: Seeds,
    ) -> World {
        let (p, terms) = (*pairs[0].profile(), keys[0].terms);
        let (own, most) = (pairs[0].encode().len(), keys.iter().map(Keys::stored_bytes).max().unwrap());
        let stored = [Share::stored_bytes(&p) + most + own, told[0].len() + own];
        let mut parts: Vec<_> = shares.into_iter().zip(keys).map(Some).collect();
        parts.resize_with(p.parties(), || None);
        let node = |j: usize, part: &mut Option<(Share, Keys)>| match part.take() {
            Some((s, k)) => Node::Helper(Box::new(Helper::new(s, k, &pairs[j]).expect("they fit"))),
            None => Node::Signer(Box::new(Signer::new(&pairs[j], &told[j - p.m]).unwrap())),
        };
        let record = Record::admit(&pairs[p.m], &told[0]).expect("a record");
        let lead = || Coordinator::new(&record, &terms, TWO).unwrap();
        let (nodes, coordinator) = match m {
            Some(m) => {
                (m.local(&(0..parts.len()).collect::<Vec<_>>(), &mut parts, node), m.coordinator(lead))
            }
            None => (parts.iter_mut().enumerate().map(|(j, part)| node(j, part)).collect(), lead()),
        };
        let size = p.slots() * (36.0 / p.slots() as f64).round() as usize;
        let (enrolled, secret) = (Vec::new(), Vec::new());
        World {
            p,
            record,
            terms,
            nodes,
            coordinator,
            seeds,
            stored,
            pool: 0,
            steps: [0; 9],
            batches: 0,
            size,
            short: false,
            last: u64::MAX,
            enrolled,
            secret,
        }
    }

    /// Batches of a few attempts, and lists of any length.
    pub fn small(mut self, size: usize) -> World {
        self.size = size;
        self.coordinator.reschedule(Schedule { least: 1, ..self.coordinator.schedule() }).unwrap();
        self
    }

    /// The T holders from number first on, in a circle.
    pub fn signers(&self, first: usize) -> Holders {
        (0..self.p.t).fold(0, |s, i| s | 1 << ((first + i) % self.p.n))
    }

    pub fn discard(&mut self) {
        self.nodes[self.p.m..].iter_mut().for_each(|x| x.signer().discard());
        self.coordinator.discard();
    }

    /// The work of an enrolment once more, which a spare coordinator takes. It begins the offline phase.
    pub fn enrol_again(&mut self, m: &mut Meter, signers: Holders) -> Result<(), Fail> {
        let spare = Coordinator::new(&self.record, &self.terms, TWO).unwrap();
        let kept = std::mem::replace(&mut self.coordinator, spare);
        m.begin(Phase::Offline);
        let end = self.enrol(m, signers);
        self.coordinator = kept;
        end
    }

    pub fn enrol(&mut self, m: &mut Meter, signers: Holders) -> Result<(), Fail> {
        let (ids, ask): (Vec<usize>, _) = ((0..self.p.m).collect(), signers.to_le_bytes());
        let rows = |_, x: &mut Node, b: &[u8]| {
            x.helper().enrol(u64::from_le_bytes(b.try_into().map_err(|_| Abort::Malformed)?))
        };
        let rows = of(&ids, m.round(&ids, &mut self.nodes, To::All(&ask), rows))?;
        m.coordinator(|| self.coordinator.enrolled(signers, &rows)).map_err(Fail::Coordinator)?;
        self.enrolled.push(signers);
        Ok(())
    }

    /// A batch with its hand-off. If it does not pass everywhere, all give it up.
    pub fn batch(&mut self, m: &mut Meter, order: &Order) -> Result<(), Fail> {
        m.begin(Phase::Offline);
        self.begun(m, order)
    }

    fn begun(&mut self, m: &mut Meter, order: &Order) -> Result<(), Fail> {
        self.batches += 1;
        let end = self.prepare(m, order);
        if end.is_err() {
            self.nodes[..self.p.m].iter_mut().for_each(|x| x.helper().abandon());
            self.nodes[self.p.m..].iter_mut().for_each(|x| x.signer().abandon());
            self.discard();
            self.coordinator.fail();
        }
        end
    }

    fn prepare(&mut self, m: &mut Meter, order: &Order) -> Result<(), Fail> {
        let (ids, signers): (Vec<usize>, _) = ((0..self.p.m).collect(), self.p.numbers(order.signers));
        let (both, seeds, number) = ([&ids[..], &signers].concat(), self.seeds, self.batches);
        let salt = |i, x: &mut Node, _: &[u8]| match x {
            Node::Helper(x) => x.salt(&seeds.get("salt", i, number)),
            Node::Signer(x) => x.salt(&seeds.get("salt", i, number)),
        };
        let salts = of(&both, m.round(&both, &mut self.nodes, To::All(&[]), salt))?;
        let request = m.coordinator(|| self.coordinator.request(order, &salts)).map_err(Fail::Coordinator)?;
        of(&signers, m.deliver(&signers, &mut self.nodes, To::All(&request), |_, x, b| x.signer().join(b)))?;
        let mut sent =
            of(&ids, m.round(&ids, &mut self.nodes, To::All(&request), |_, x, b| x.helper().join(b)))?;
        loop {
            let (replies, last) =
                m.coordinator(|| self.coordinator.batch(&sent)).map_err(Fail::Coordinator)?;
            let next = |i, x: &mut Node, b: &[u8]| {
                if last { x.helper().verdict(&seeds.get("noise", i, number), b) } else { x.helper().step(b) }
            };
            sent = of(&ids, m.round(&ids, &mut self.nodes, To::Each(&replies), next))?;
            if last {
                let told = m.coordinator(|| self.coordinator.handed(&sent)).map_err(Fail::Coordinator)?;
                let taken =
                    m.deliver(&signers, &mut self.nodes, To::Each(&told), |_, x, b| x.signer().take(b));
                of(&signers, taken)?;
                signers.iter().for_each(|&j| self.pool = self.pooled(j).max(self.pool));
                return Ok(());
            }
        }
    }

    /// What a signer has in memory, packed: each commitment with its digest, what keepers have committed to
    /// on attempts and coins, and each open list, which counts as the last one, with all its positions.
    pub fn pooled(&mut self, j: usize) -> usize {
        let ([attempts, _, coins, lists], each) = (self.nodes[j].signer().held(), 64 * self.p.keepers());
        let attempts = attempts + lists * self.coordinator.schedule().length;
        attempts * (COMMITMENT + 64 + each) + (coins + lists) * each + lists * (KEYED + self.working())
    }

    /// What the last list holds beside its items and the key: two digests, the seeds, a pick with its digest from Mask
    /// on, and the shares of a kit from Mask and Open up to Answer.
    pub fn working(&self) -> usize {
        let [_, seeds, masks, opens, answers, ..] = self.steps;
        let kit =
            |from: usize, x: [usize; 2]| from.saturating_sub(answers) * ((49 * x[0]).div_ceil(8) + 32 * x[1]);
        let kits = kit(masks, self.p.wires()) + kit(opens, self.p.products());
        128 + seeds * (131 + 32 * self.p.keepers()) + masks * (2 + 768 + 48 + 64) + kits
    }

    /// Counts the entries of a Step by their kinds.
    fn stepped(&mut self, entries: &[u8]) {
        let (mut at, seeds) = (0, 32 * self.p.keepers());
        while at < entries.len() {
            self.steps[entries[at] as usize] += 1;
            at += 12 + [0, seeds, 0, 7, 57, 0, 1 + seeds, 0, 0][entries[at] as usize];
        }
    }

    /// Signs a message under the stock verifiers, and runs enrolments and batches when they are wanted.
    pub fn sign(&mut self, m: &mut Meter, signers: Holders, message: &[u8]) -> Result<Vec<u8>, Fail> {
        let (ids, before, record) = (self.p.numbers(signers), self.coordinator.counts, self.record.clone());
        if !self.enrolled.contains(&signers) {
            m.begin(Phase::Offline);
            self.enrol(m, signers)?;
        }
        m.begin(Phase::Online);
        let mut turn = m.coordinator(|| self.coordinator.begin(signers, b"", message));
        let sig = loop {
            let (entries, list) = match turn.map_err(Fail::Coordinator)? {
                Turn::List(x) => (x, true),
                Turn::Step(x) => (x, false),
                Turn::Signed(sig) => break sig,
                Turn::Empty if self.batches == self.last => {
                    m.attempts(self.coordinator.counts.tested - before.tested, 0);
                    return Err(Fail::Stop);
                }
                Turn::Empty => {
                    m.begin(Phase::Offline);
                    let order = m.coordinator(|| self.coordinator.order(signers, self.size, self.short));
                    self.begun(m, &order.unwrap())?;
                    m.begin(Phase::Online);
                    turn = m.coordinator(|| self.coordinator.resume());
                    continue;
                }
            };
            let answer = |_, x: &mut Node, b: &[u8]| {
                x.signer().sign(Approval::new(&record, signers, b"", message).filter(|_| list), b)
            };
            let answers = of(&ids, m.round(&ids, &mut self.nodes, To::All(&entries), answer));
            if answers.is_err() {
                self.coordinator.abandon();
            }
            let answers = answers?;
            if list {
                self.steps = [0; 9];
            } else {
                self.stepped(&entries);
            }
            turn = m.coordinator(|| self.coordinator.round(&answers));
        };
        m.attempts(self.coordinator.counts.tested - before.tested, 1);
        m.signed_stock(record.group().pk(), b"", message, &sig);
        Ok(sig)
    }
}
