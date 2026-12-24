//! A key of Frazil for outside signers from real runs, its stored forms, and a coordinator by hand.
#![allow(dead_code)]
#[path = "../../../../outside-tables/tests/common/mod.rs"]
pub mod runs;

use attacks_frazil::forges;
use frazil::keygen::Host;
use frazil::view::{Picked, offsets, picked};
use harness::Meter;
use harness::seed::{Seeds, fixed};
use mldsa::{Poly, ring};
use outside_tables::batch::Made;
use outside_tables::forms::{self, Both, Enrolled};
use outside_tables::hand::{self, Handed};
use outside_tables::key::{Keygen, Record, Share};
use outside_tables::order::Order;
use outside_tables::pairs::Pairs;
use outside_tables::profile::{Holders, Profile, set};
use outside_tables::view::{self, Name};
use outside_tables::{Abort, Approval, Helper, Signer, streams};
use runs::World;
use seed_engine::hash::{self, Digest};
use seed_engine::k::K;
use seed_engine::keys::{Keys, Long};
use seed_engine::name::Request;
use seed_engine::relay::Relay;
use seed_engine::wire;
use std::sync::{Arc, Mutex, OnceLock};

pub type Messages = Vec<Vec<u8>>;
/// Helpers, corrupt helpers, holders and signers.
pub type Cell = (usize, usize, usize, usize);
pub const SEEDS: Seeds = Seeds::Fixed("outside");

/// All stores, and the replies of the key generation: the request, and then those to Join and to each round.
pub struct Key {
    pub p: Profile,
    pub pairs: Vec<Pairs>,
    pub keys: Vec<Keys>,
    pub shares: Vec<Share>,
    pub told: Messages,
    pub record: Record,
    pub host: Host,
    pub stand_in: Digest,
    pub run: u64,
    pub replies: Vec<Messages>,
}

pub fn gain(key: bool) -> &'static str {
    if key { "the key" } else { "no key" }
}

/// One key serves all plays on a cell.
pub fn key(cell: Cell) -> Arc<Key> {
    type Once = Arc<OnceLock<Arc<Key>>>;
    static ALL: Mutex<Vec<(Cell, Once)>> = Mutex::new(Vec::new());
    let once = {
        let mut all = ALL.lock().unwrap();
        if all.iter().all(|x| x.0 != cell) {
            all.push((cell, Once::default()));
        }
        all.iter().find(|x| x.0 == cell).unwrap().1.clone()
    };
    once.get_or_init(|| Arc::new(Key::new(cell, 0))).clone()
}

impl Key {
    /// The first key that passes its test from this run of key generation on. Pair keys and set-up follow from the cell.
    pub fn new((m, h, n, t): Cell, from: u64) -> Key {
        let p = Profile::row(m, h, n, t).unwrap();
        let (pairs, keys) = runs::set_up(&mut Meter::new(p.parties()), &p, Long::Aes, SEEDS).unwrap();
        let (terms, tie) = (keys[0].terms, pairs[0].tie());
        let stand_in = hash::digest("frazil-outside/stand-in", &[&p.encode(), &terms.encode(), &tie]);
        let one = |run| {
            let mut host = Host::new(&p.inner, &terms, &keys[0].name).unwrap();
            let new = |a: usize| Keygen::new(&keys[a], &pairs[a], &SEEDS.get("keygen", a, run)).unwrap();
            let (mut all, first): (Vec<_>, Messages) = (0..m).map(new).unzip();
            let mut replies = vec![host.named(&stand_in, &first).unwrap()];
            while !all[0].waits_for_verdict() {
                let next = (0..m).map(|a| all[a].step(&keys[a], &replies.last().unwrap()[a]).ok());
                let sent: Messages = next.collect::<Option<_>>()?;
                replies.push(host.round(&sent).unwrap());
            }
            let end = |(a, x): (usize, Keygen)| {
                x.finish(&keys[a], &pairs[a], &replies.last().unwrap()[a], &SEEDS.get("own", a, run)).ok()
            };
            let shares: Vec<_> = all.into_iter().enumerate().map(end).collect::<Option<_>>()?;
            Some((run, host, shares, replies))
        };
        let (run, host, shares, replies) = (from..from + 8).find_map(one).unwrap();
        let record = Record::claim(&p, &tie, &host.group().unwrap().encode()).unwrap();
        let macs: Vec<_> = (0..m).map(|a| shares[a].macs(&keys[a], &pairs[a]).unwrap()).collect();
        let told = record.tell(&macs).unwrap();
        Key { p, pairs, keys, shares, told, record, host, stand_in, run, replies }
    }

    pub fn title(&self) -> String {
        let p = &self.p;
        format!("{} helpers, h = {}, {} of {} holders", p.m, p.h, p.t, p.n)
    }

    fn stores(&self, a: usize) -> (Share, Keys) {
        let share = Share::decode(&self.p, &self.shares[a].encode()).unwrap();
        (share, Keys::decode(&self.keys[a].encode()).unwrap())
    }

    /// A new process on the stores of helper a.
    pub fn helper(&self, a: usize) -> Helper {
        let (share, keys) = self.stores(a);
        Helper::new(share, keys, &self.pairs[a]).unwrap()
    }

    /// A new process on the stores of the holder with number j.
    pub fn signer(&self, j: usize) -> Signer {
        Signer::new(&self.pairs[j], &self.told[j - self.p.m]).unwrap()
    }

    /// New processes of all parties, with the coordinator of the crate.
    pub fn world(&self) -> World {
        let (shares, keys) = (0..self.p.m).map(|a| self.stores(a)).unzip();
        World::of((shares, &self.told), keys, &self.pairs, SEEDS)
    }

    pub fn signs(&self, s: &[u32]) -> bool {
        forges(self.record.group().pk(), self.record.group().t(), s)
    }

    /// The sums of an enrolment, for which no holder is asked.
    pub fn enrolled(&self, signers: Holders) -> Enrolled {
        let rows: Vec<_> = (0..self.p.m).map(|a| self.helper(a).enrol(signers).unwrap()).collect();
        hand::enrolled(&self.p, signers, &rows).unwrap()
    }

    pub fn request(&self, order: &Order, helpers: &Messages, signers: &Messages) -> Request {
        let (body, salts) =
            (order.encode(&signers.concat()), helpers.iter().map(|x| x[..].try_into().unwrap()));
        let (kid, setup) = (*self.record.kid(), self.record.group().setup);
        Request { kid, setup, preparers: self.p.inner.all(), outsiders: 0, body, salts: salts.collect() }
    }
}

/// What the coordinator holds of a batch. The points in made serve judges.
pub struct Batch {
    pub number: u64,
    pub request: Vec<u8>,
    pub rid: Digest,
    pub handed: Handed,
    pub takes: Messages,
    pub made: Vec<Made>,
}

/// A list, and the items at one of its positions.
#[derive(Clone)]
pub struct List {
    pub coin: Name,
    pub attempt: Name,
    pub kit: Name,
    position: usize,
    message: Vec<u8>,
    first: Digest,
    seeds: Vec<u8>,
}

impl List {
    /// The same list, this many positions on.
    pub fn on(&self, by: usize) -> List {
        let next = |x: Name| Name { index: x.index + by, ..x };
        List {
            attempt: next(self.attempt),
            kit: next(self.kit),
            position: self.position + by,
            ..self.clone()
        }
    }
}

/// The coordinator for the first T holders of a key, with their processes.
pub struct Lead {
    pub key: Arc<Key>,
    pub signers: Vec<Signer>,
    pub enrolled: Enrolled,
    pub approvals: usize,
    /// All entries so far, each List with its message.
    pub log: Vec<(Option<Vec<u8>>, Vec<u8>)>,
    batches: u64,
}

impl Lead {
    pub fn new(cell: Cell) -> Lead {
        let key = key(cell);
        let (signers, all) =
            ((key.p.m..key.p.m + key.p.t).map(|j| key.signer(j)).collect(), (1 << key.p.t) - 1);
        Lead { enrolled: key.enrolled(all), key, signers, approvals: 0, log: Vec::new(), batches: 0 }
    }

    fn all(&self) -> Holders {
        (1 << self.key.p.t) - 1
    }

    /// A batch that all take. change acts on what each helper has made, before its hand-off.
    pub fn batch(&mut self, counts: [usize; 3], change: impl Fn(usize, &mut Made)) -> Batch {
        self.bent(counts, change, |_, _, _| {})
    }

    /// The same, and bend acts on the hand-off of helper 0.
    pub fn bent(
        &mut self,
        counts: [usize; 3],
        change: impl Fn(usize, &mut Made),
        bend: impl Fn(&Helper, &Digest, &mut Vec<u8>),
    ) -> Batch {
        self.batches += 1;
        let (key, number) = (self.key.clone(), self.batches);
        let (p, order) = (key.p, Order { counts, short: true, turn: 0, signers: self.all() });
        let mut helpers: Vec<_> = (0..p.m).map(|a| key.helper(a)).collect();
        let first: Vec<_> =
            (0..p.m).map(|a| helpers[a].salt(&SEEDS.get("salt", a, number)).unwrap()).collect();
        let second: Vec<_> =
            (0..p.t).map(|i| self.signers[i].salt(&SEEDS.get("salt", p.m + i, number)).unwrap()).collect();
        let request = key.request(&order, &first, &second);
        let (rid, plan) =
            (request.name(&[]), frazil::batch::plan(&p.inner, &key.keys[0].terms, &order.inner()));
        let (request, mut relay) = (request.encode(), Relay::new(plan.unwrap(), &rid));
        let mut sent: Vec<_> = helpers.iter_mut().map(|x| x.join(&request).unwrap()).collect();
        let mut made: Vec<_> = loop {
            let replies = relay.round(&sent).unwrap();
            let both = helpers.iter_mut().zip(&replies);
            if relay.ended() {
                break both.map(|(x, b)| x.made(b).unwrap()).collect();
            }
            sent = both.map(|(x, b)| x.step(b).unwrap()).collect();
        };
        made.iter_mut().enumerate().for_each(|(a, x)| change(a, x));
        let mut sent: Vec<_> =
            (0..p.m).map(|a| helpers[a].hand(&made[a], &SEEDS.get("noise", a, number))).collect();
        bend(&helpers[0], &rid, &mut sent[0]);
        let handed = hand::add(&p, &order, &sent).unwrap();
        let mut all: Vec<u8> =
            handed.attempts.iter().flat_map(|x| [bytes(&x.w), x.shown.clone()].concat()).collect();
        all.extend(handed.coins.concat());
        let takes: Messages = handed.macs.iter().map(|mac| [&all[..], mac].concat()).collect();
        for (x, take) in self.signers.iter_mut().zip(&takes) {
            x.join(&request).and_then(|_| x.take(take)).unwrap();
        }
        Batch { number, request, rid, handed, takes, made }
    }

    /// Signer i draws its salt from the bytes with this number, joins the recorded request and takes the batch. It
    /// refuses the bytes of its newest salt, so other bytes come between.
    pub fn again(&mut self, b: &Batch, i: usize, number: u64) -> Result<(), Abort> {
        self.signers[i].salt(&[7; 64])?;
        self.signers[i].salt(&SEEDS.get("salt", self.key.p.m + i, number))?;
        self.signers[i].join(&b.request)?;
        self.signers[i].take(&b.takes[i])
    }

    /// A new process of signer i on the old bytes.
    pub fn copy(&mut self, b: &Batch, i: usize) {
        self.signers[i] = self.key.signer(self.key.p.m + i);
        self.again(b, i, b.number).unwrap();
    }

    /// The same, led through these entries. It stands for a copy of the first process after them.
    pub fn resume(&mut self, b: &Batch, i: usize, entries: &[(Option<Vec<u8>>, Vec<u8>)]) {
        self.copy(b, i);
        for (message, entry) in entries {
            let approval = message.as_ref().and_then(|m| Approval::new(&self.key.record, self.all(), b"", m));
            self.signers[i].sign(approval, entry).unwrap();
        }
    }

    fn ask(&mut self, message: Option<&[u8]>, entry: &[u8], mut sum: Both) -> Result<Both, Abort> {
        self.log.push((message.map(<[u8]>::to_vec), entry.to_vec()));
        let (all, lens) = (self.all(), [sum.p.len(), sum.k.len()]);
        for x in &mut self.signers {
            let approval = message.and_then(|m| Approval::new(&self.key.record, all, b"", m));
            sum.add(&hand::take(&x.sign(approval, entry)?, lens).unwrap(), &(1, K::ONE));
        }
        Ok(sum)
    }

    fn entry(&mut self, l: &List, kind: u8, told: &[u8], sum: Both) -> Result<Both, Abort> {
        self.ask(None, &[&[kind], &l.coin.short()[..], &[l.position as u8], told].concat(), sum)
    }

    /// List and Seeds for one position, on attempt, kit and coin with these indices.
    pub fn list(&mut self, b: &Batch, items: [usize; 3], message: &[u8]) -> Result<List, Abort> {
        self.long(b, items, 1, message)
    }

    /// The same for count positions, from these indices on. Each honest signer approves once more.
    pub fn long(
        &mut self,
        b: &Batch,
        [y, k, c]: [usize; 3],
        count: usize,
        message: &[u8],
    ) -> Result<List, Abort> {
        let name = |kind, index| Name { rid: b.rid, kind, index };
        let (attempt, kit, coin, record) = (name(0, y), name(1, k), name(2, c), &self.key.record);
        let mu = mldsa::hash::mu(record.group().tr(), b"", message).unwrap();
        let position =
            |i: usize| (view::attempt(&name(0, y + i), &bytes(&b.handed.attempts[y + i].w)), name(1, k + i));
        let positions: Vec<_> = (0..count).map(position).collect();
        let first = view::list(record, (self.all(), &mu), (&coin, &b.handed.coins[c]), &positions);
        let mut entry = [&[view::LIST, count as u8], &coin.short()[..]].concat();
        entry.extend((0..count).flat_map(|i| [name(0, y + i).short(), name(1, k + i).short()].concat()));
        let mut l =
            List { coin, attempt, kit, position: 0, message: message.to_vec(), first, seeds: Vec::new() };
        self.approvals += 1;
        hand::put(&self.ask(Some(message), &entry, Both::zeros([0, self.key.p.keepers()]))?, &mut l.seeds);
        self.entry(&l, view::SEEDS, &l.seeds, Both::default()).map(|_| l)
    }

    pub fn pick(&self, b: &Batch, l: &List) -> Picked {
        let record = &self.key.record;
        let mu = mldsa::hash::mu(record.group().tr(), b"", &l.message).unwrap();
        let coin = view::coin(record, &l.coin, &l.seeds);
        let w = &b.handed.attempts[l.attempt.index].w;
        picked((record.group(), &offsets(record.group())), (&mu, &coin, &l.first), l.position, w).unwrap()
    }

    pub fn challenge(&self, b: &Batch, l: &List) -> Poly {
        self.pick(b, l).pick.c.map(ring::reduce_signed)
    }

    pub fn mask(&mut self, b: &Batch, l: &List) -> Result<u64, Abort> {
        let (u, kit) = (&b.handed.attempts[l.attempt.index].u[0], &b.handed.kits[l.kit.index][0]);
        let own = forms::mask(&self.pick(b, l).pick, u, &self.enrolled, kit);
        Ok(self.entry(l, view::MASK, &[], Both { p: vec![own], k: Vec::new() })?.p[0])
    }

    pub fn open(&mut self, b: &Batch, l: &List, d: u64) -> Result<Both, Abort> {
        let (u, kit) = (&b.handed.attempts[l.attempt.index].u[1], &b.handed.kits[l.kit.index]);
        let own = forms::open(&self.key.p, &self.pick(b, l).pick, d, u, &self.enrolled, kit);
        self.entry(l, view::OPEN, &d.to_le_bytes()[..7], own)
    }

    /// The sums for the tokens, with the wraps taken off.
    pub fn answer(&mut self, b: &Batch, l: &List, e: &Both) -> Result<Both, Abort> {
        let (p, mut told) = (self.key.p, Vec::new());
        hand::put(e, &mut told);
        let mut sum =
            self.entry(l, view::ANSWER, &told, forms::answer(&p, e, &b.handed.kits[l.kit.index]))?;
        sum.add(&b.handed.attempts[l.attempt.index].wraps, &(1, K::ONE));
        for (k, a) in p.keepers_of(0, l.attempt.index).into_iter().enumerate() {
            let mut wrap = streams::wrap(self.key.record.kid(), &l.attempt, a, &sum.p[6 * k..6 * k + 6]);
            streams::mix_k(&mut wrap, &mut sum.k);
        }
        Ok(sum)
    }

    /// The sum of the responses, which is c s_1 under the masks of the keepers.
    pub fn respond(&mut self, b: &Batch, l: &List) -> Result<Vec<u32>, Abort> {
        let (entry, mut z) =
            ([&[view::RESPOND], &l.coin.short()[..], &[l.position as u8]].concat(), vec![0; 1280]);
        for x in &mut self.signers {
            let part = wire::take_residues(&x.sign(None, &entry)?, 1280).unwrap();
            z.iter_mut().zip(part).for_each(|(z, x)| *z = ring::add(*z, x));
        }
        forms::respond(&self.pick(b, l).pick, &self.enrolled.s1, &mut z);
        Ok(z)
    }

    /// Whether the accept tokens among these open a short response.
    pub fn opens(&mut self, b: &Batch, l: &List, tokens: &Both) -> bool {
        let mut z = self.respond(b, l).unwrap();
        for (k, a) in self.key.p.keepers_of(0, l.attempt.index).into_iter().enumerate() {
            let both = (&tokens.p[6 * k..6 * k + 6], &tokens.k[2 * k + 1]);
            streams::mix_q(&mut streams::cover(self.key.record.kid(), &l.attempt, a, both, 0), &mut z, true);
        }
        let y = &b.handed.attempts[l.attempt.index].y;
        z.iter().zip(y).all(|(z, y)| ring::centre(ring::add(*z, *y)).abs() < 1 << 20)
    }

    pub fn close(&mut self, l: &List) {
        self.entry(l, view::CLOSE, &[], Both::default()).map(drop).unwrap();
    }

    /// The judge reads the verdict bit of a kit at a number.
    pub fn bit(&self, b: &Batch, l: &List, d: u64) -> u8 {
        let (p, k) = (&self.key.p, l.kit.index);
        let (e, panel, slot) = (p.inner.small(), set(&p.arc(0, p.keepers())), p.inner.slot(k % p.slots()));
        let term = |a: usize| e.mul(b.made[a].bits[k][p.inner.first_cell(d)], e.lagrange_at(panel, a, slot));
        (0..p.keepers()).fold(0, |s, a| s ^ term(a))
    }
}

fn bytes(w: &[u16]) -> Vec<u8> {
    let mut out = Vec::new();
    wire::put_values(&mut out, &w.iter().map(|&x| x as u32).collect::<Vec<_>>(), 14);
    out
}

/// Bytes that stand for the salts of signers in a request that no signer sees.
pub fn made_up(count: usize) -> Messages {
    (0..count).map(|i| fixed::<64>("no signer", i as u64).to_vec()).collect()
}
