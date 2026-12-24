//! A coordinator that sends single entries to single signers, on real batches. It adds answers up once all have come.
#[path = "mod.rs"]
pub mod common;

use common::World;
use frazil::view::{offsets, picked};
use harness::seed::Seeds;
use moulin_core::pick::OffsetTable;
use outside_tables::forms::{self, Both, Enrolled};
use outside_tables::hand::{self, Handed};
use outside_tables::order::Order;
use outside_tables::profile::{Holders, Profile};
use outside_tables::view::{self, ANSWER, LIST, MASK, Name, OPEN, SEEDS, SHOW};
use outside_tables::{Abort, Approval, Signer, streams};
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::name::Request;
use seed_engine::wire;
use std::collections::HashMap;

pub struct Batch {
    pub rid: Digest,
    pub order: Order,
    pub handed: Handed,
    /// The messages of Take.
    pub takes: Vec<Vec<u8>>,
}

pub struct Run {
    pub signers: Holders,
    pub coin: Name,
    pub positions: Vec<[Name; 2]>,
    mu: Digest,
    first: Digest,
    /// The answers on true values, and the true value that each later entry tells.
    got: HashMap<(u8, usize), HashMap<usize, Vec<u8>>>,
    pub told: HashMap<(u8, usize), Vec<u8>>,
}

pub struct Play {
    pub w: World,
    pub p: Profile,
    keys: HashMap<Holders, Enrolled>,
    pub batches: Vec<Batch>,
    table: OffsetTable,
}

impl Play {
    /// Four helpers, and two of three holders.
    pub fn new(rules: u64, seed: u64) -> Play {
        let p = Profile::row(4, 1, 3, 2).unwrap();
        let w = World::dealt(&p, Seeds::Run(seed), rules);
        Play { table: offsets(w.record.group()), w, p, keys: HashMap::new(), batches: Vec::new() }
    }

    pub fn signer(&mut self, j: usize) -> &mut Signer {
        self.w.nodes[j].signer()
    }

    /// The request of a batch, which nobody has joined.
    pub fn request(&mut self, signers: Holders, counts: [usize; 3]) -> (Order, Vec<u8>) {
        let (m, w) = (self.p.m, &mut self.w);
        if !self.keys.contains_key(&signers) {
            let rows: Vec<_> = w.nodes[..m].iter_mut().map(|x| x.helper().enrol(signers).unwrap()).collect();
            w.coordinator.enrolled(signers, &rows).unwrap();
            self.keys.insert(signers, hand::enrolled(&self.p, signers, &rows).unwrap());
        }
        w.batches += 1;
        let (order, seeds, number) =
            (Order { counts, short: true, turn: w.batches as usize % m, signers }, w.seeds, w.batches);
        let fresh = |j| seeds.get("salt", j, number);
        let mut salts: Vec<_> = (0..m).map(|a| w.nodes[a].helper().salt(&fresh(a)).unwrap()).collect();
        salts.extend(
            self.p.numbers(signers).into_iter().map(|j| w.nodes[j].signer().salt(&fresh(j)).unwrap()),
        );
        (order, w.coordinator.request(&order, &salts).unwrap())
    }

    /// All join and run up to the replies to Verdict.
    pub fn until_verdict(&mut self, order: &Order, request: &[u8]) -> Vec<Vec<u8>> {
        self.p.numbers(order.signers).into_iter().for_each(|j| self.signer(j).join(request).unwrap());
        let helpers = &mut self.w.nodes[..self.p.m];
        let mut sent: Vec<_> = helpers.iter_mut().map(|x| x.helper().join(request).unwrap()).collect();
        loop {
            let (replies, last) = self.w.coordinator.batch(&sent).unwrap();
            if last {
                return replies;
            }
            sent = helpers.iter_mut().zip(&replies).map(|(x, b)| x.helper().step(b).unwrap()).collect();
        }
    }

    /// A batch up to the messages of Take.
    pub fn prepare(&mut self, signers: Holders, counts: [usize; 3]) -> usize {
        let (order, request) = self.request(signers, counts);
        let (replies, number) = (self.until_verdict(&order, &request), self.w.batches as u8);
        let each = self.w.nodes.iter_mut().zip(&replies);
        let sent: Vec<_> = each.map(|(x, b)| x.helper().verdict(&[number; 48], b).unwrap()).collect();
        let (handed, takes) =
            (hand::add(&self.p, &order, &sent).unwrap(), self.w.coordinator.handed(&sent).unwrap());
        self.batches.push(Batch { rid: Request::decode(&request).unwrap().name(&[]), order, handed, takes });
        self.batches.len() - 1
    }

    /// A whole batch.
    pub fn batch(&mut self, signers: Holders, counts: [usize; 3]) -> usize {
        let b = self.prepare(signers, counts);
        for (i, j) in self.p.numbers(signers).into_iter().enumerate() {
            self.w.nodes[j].signer().take(&self.batches[b].takes[i]).unwrap();
        }
        b
    }

    pub fn name(&self, b: usize, kind: u8, index: usize) -> Name {
        Name { rid: self.batches[b].rid, kind, index }
    }

    fn of(&self, name: &Name) -> &Batch {
        self.batches.iter().find(|b| b.rid == name.rid).unwrap()
    }

    pub fn plan(&self, coin: Name, positions: &[[Name; 2]]) -> Run {
        let (mu, signers) =
            (mldsa::hash::mu(self.w.record.group().tr(), b"", b"m").unwrap(), self.of(&coin).order.signers);
        let digest = |x: &[Name; 2]| {
            let (w, mut bytes) = (&self.of(&x[0]).handed.attempts[x[0].index].w, Vec::new());
            wire::put_values(&mut bytes, &w.iter().map(|&v| v as u32).collect::<Vec<_>>(), 14);
            (view::attempt(&x[0], &bytes), x[1])
        };
        let (digests, shown): (Vec<_>, _) =
            (positions.iter().map(digest).collect(), &self.of(&coin).handed.coins[coin.index]);
        let first = view::list(&self.w.record, (signers, &mu), (&coin, shown), &digests);
        let positions = positions.to_vec();
        Run { signers, coin, positions, mu, first, got: HashMap::new(), told: HashMap::new() }
    }

    /// The entry with the true value, or with zeros while it is not known.
    pub fn entry(&self, run: &Run, kind: u8, i: usize) -> Vec<u8> {
        if kind == LIST {
            let names = run.positions.iter().flatten().flat_map(Name::short);
            return [LIST, run.positions.len() as u8]
                .into_iter()
                .chain(run.coin.short())
                .chain(names)
                .collect();
        }
        let len = [0, 64, 0, 7, 57, 0, 65, 0][kind as usize];
        let told = run.told.get(&(kind, i)).cloned().unwrap_or(vec![0; len]);
        [&[kind], &run.coin.short()[..], &[i as u8], &told].concat()
    }

    /// Any message to signer j, with an approval for these signers.
    pub fn raw(&mut self, j: usize, signers: Option<Holders>, b: &[u8]) -> Result<Vec<u8>, Abort> {
        let approval = signers.and_then(|s| Approval::new(&self.w.record, s, b"", b"m"));
        self.signer(j).sign(approval, b)
    }

    /// The entry with the true value to signer j.
    pub fn ask(&mut self, run: &mut Run, kind: u8, i: usize, j: usize) -> Result<(), Abort> {
        let answer = self.raw(j, Some(run.signers), &self.entry(run, kind, i))?;
        let all = run.got.entry((kind, i)).or_default();
        all.insert(j, answer);
        if all.len() == self.p.t {
            self.add(run, kind, i);
        }
        Ok(())
    }

    /// The same to all signers.
    pub fn all(&mut self, run: &mut Run, kind: u8, i: usize) -> Result<(), Abort> {
        self.p.numbers(run.signers).into_iter().try_for_each(|j| self.ask(run, kind, i, j))
    }

    /// Mask, Open and Answer. It gives the verdict.
    pub fn test(&mut self, run: &mut Run, i: usize) -> u8 {
        [MASK, OPEN, ANSWER].into_iter().for_each(|kind| self.all(run, kind, i).unwrap());
        run.told[&(SHOW, i)][0]
    }

    fn add(&self, run: &mut Run, kind: u8, i: usize) -> Option<()> {
        let [name, kit] = run.positions[i];
        let (batch, kit, key) =
            (self.of(&name), &self.of(&kit).handed.kits[kit.index], &self.keys[&run.signers]);
        let (kept, kid) = (&batch.handed.attempts[name.index], self.w.record.kid());
        let view = |seeds: &Vec<u8>| {
            let coin = view::coin(&self.w.record, &run.coin, seeds);
            picked((self.w.record.group(), &self.table), (&run.mu, &coin, &run.first), i, &kept.w)
        };
        let pick = || Some(view(run.told.get(&(SEEDS, 0))?)?.pick);
        let told = |lens| hand::take(run.told.get(&(kind, i))?, lens).ok();
        let mut sum = match kind {
            LIST => Both::zeros([0, 2]),
            MASK => Both { p: vec![forms::mask(&pick()?, &kept.u[0], key, &kit[0])], k: Vec::new() },
            OPEN => forms::open(&self.p, &pick()?, told([1, 0])?.p[0], &kept.u[1], key, kit),
            ANSWER => forms::answer(&self.p, &told([4, 1])?, kit),
            _ => return None,
        };
        let (lens, mut out) = ([sum.p.len(), sum.k.len()], Vec::new());
        run.got[&(kind, i)].values().for_each(|b| sum.add(&hand::take(b, lens).unwrap(), &(1, K::ONE)));
        if kind == ANSWER {
            let keepers = self.p.keepers_of(batch.order.turn, name.index);
            sum.add(&kept.wraps, &(1, K::ONE));
            for k in 0..2 {
                streams::mix_k(
                    &mut streams::wrap(kid, &name, keepers[k], &sum.p[6 * k..6 * k + 6]),
                    &mut sum.k,
                );
            }
            let fits = |b: &usize| {
                streams::show(kid, &name, keepers[0], *b, &sum.k[*b]) == kept.shown[32 * b..][..32]
            };
            let b = (0..2).find(fits)?;
            out.push(b as u8);
            (0..2).for_each(|k| sum.k[2 * k + b].encode(&mut out));
        } else {
            hand::put(&sum, &mut out);
        }
        run.told.insert(([SEEDS, 0, OPEN, ANSWER, SHOW][kind as usize], i), out);
        Some(())
    }
}
