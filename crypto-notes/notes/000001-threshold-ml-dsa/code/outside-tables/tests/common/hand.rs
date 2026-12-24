//! A coordinator by hand on real batches. It sees all sums, and tests read true values beside it.
#[path = "mod.rs"]
mod common;

use common::World;
use frazil::profile::PLACES;
use frazil::view::{Picked, offsets, picked};
use harness::seed::Seeds;
use mldsa::ring;
use moulin_core::pick::OffsetTable;
use outside_tables::batch::Made;
use outside_tables::forms::{self, Both, Enrolled};
use outside_tables::hand::{self, Handed, Kept};
use outside_tables::order::Order;
use outside_tables::profile::{Holders, Profile, set};
use outside_tables::streams::{self, Label};
use outside_tables::view::{self, Name};
use outside_tables::{Approval, Signer};
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::name::Request;
use seed_engine::{gr, large, wire};

pub struct Batch {
    pub rid: Digest,
    pub order: Order,
    pub made: Vec<Made>,
    pub sent: Vec<Vec<u8>>,
    pub handed: Handed,
}

pub struct Run {
    pub coin: Name,
    pub positions: Vec<[Name; 2]>,
    pub mu: Digest,
    pub first: Digest,
    pub seeds: Vec<u8>,
}

pub struct Hand {
    pub w: World,
    pub p: Profile,
    pub rules: u64,
    pub signers: Holders,
    pub key: Enrolled,
    pub batches: Vec<Batch>,
    /// The items that no list has named.
    pub free: [Vec<Name>; 3],
    table: OffsetTable,
}

pub fn same(a: &K, b: &K) -> bool {
    a.0 == b.0
}

fn bytes(w: &[u16]) -> Vec<u8> {
    let mut out = Vec::new();
    wire::put_values(&mut out, &w.iter().map(|&x| x as u32).collect::<Vec<_>>(), 14);
    out
}

impl Hand {
    /// These helpers and three signers.
    pub fn new(m: usize, h: usize, rules: u64, seed: u64) -> Hand {
        let p = Profile::row(m, h, 3, 3).unwrap();
        let mut w = World::dealt(&p, Seeds::Run(seed), rules);
        let rows: Vec<_> = w.nodes[..m].iter_mut().map(|x| x.helper().enrol(7).unwrap()).collect();
        w.coordinator.enrolled(7, &rows).unwrap();
        let (key, table) = (hand::enrolled(&p, 7, &rows).unwrap(), offsets(w.record.group()));
        Hand { w, p, rules, signers: 7, key, batches: Vec::new(), free: Default::default(), table }
    }

    /// Four helpers, of which one is corrupt.
    pub fn among_four(rules: u64, seed: u64) -> Hand {
        Hand::new(4, 1, rules, seed)
    }

    pub fn each(&mut self) -> impl Iterator<Item = &mut Signer> {
        self.w.nodes[self.p.m..].iter_mut().map(|x| x.signer())
    }

    /// A batch up to its hand-offs.
    pub fn prepare(&mut self, counts: [usize; 3]) {
        let order = Order { counts, short: true, turn: 0, signers: self.signers };
        let (m, seeds, w) = (self.p.m, self.w.seeds, &mut self.w);
        w.batches += 1;
        let fresh = |j| seeds.get("salt", j, w.batches);
        let mut salts: Vec<_> = (0..m).map(|a| w.nodes[a].helper().salt(&fresh(a)).unwrap()).collect();
        salts.extend((m..m + 3).map(|j| w.nodes[j].signer().salt(&fresh(j)).unwrap()));
        let request = w.coordinator.request(&order, &salts).unwrap();
        w.nodes[m..].iter_mut().for_each(|x| x.signer().join(&request).unwrap());
        let mut sent: Vec<_> = w.nodes[..m].iter_mut().map(|x| x.helper().join(&request).unwrap()).collect();
        let made: Vec<_> = loop {
            let (replies, last) = w.coordinator.batch(&sent).unwrap();
            let both = w.nodes.iter_mut().zip(&replies);
            if last {
                break both.map(|(x, b)| x.helper().made(b).unwrap()).collect();
            }
            sent = both.map(|(x, b)| x.helper().step(b).unwrap()).collect();
        };
        let (rid, sent) = (Request::decode(&request).unwrap().name(&[]), self.hand_off(&made, 0));
        let handed = hand::add(&self.p, &order, &sent).unwrap();
        self.batches.push(Batch { rid, order, made, sent, handed });
    }

    /// The hand-offs on fresh bytes with this number.
    pub fn hand_off(&mut self, made: &[Made], number: u64) -> Vec<Vec<u8>> {
        let (seeds, run) = (self.w.seeds, self.w.batches << 16 | number);
        let each = self.w.nodes.iter_mut().zip(made).enumerate();
        each.map(|(a, (x, made))| x.helper().hand(made, &seeds.get("noise", a, run))).collect()
    }

    /// Take on the last batch, as its sums stand. Its items join the free ones.
    pub fn take(&mut self) -> bool {
        let b = self.batches.last().unwrap();
        let mut all: Vec<u8> =
            b.handed.attempts.iter().flat_map(|x| [bytes(&x.w), x.shown.clone()].concat()).collect();
        all.extend(b.handed.coins.concat());
        let (rid, counts, macs) = (b.rid, b.order.counts, b.handed.macs.clone());
        let taken =
            self.each().zip(&macs).filter_map(|(x, mac)| x.take(&[&all[..], mac].concat()).ok()).count();
        for kind in 0..3 {
            self.free[kind].retain(|x| x.rid != rid);
            self.free[kind].extend((0..counts[kind]).map(|index| Name { rid, kind: kind as u8, index }));
        }
        taken == 3
    }

    pub fn batch(&mut self, counts: [usize; 3]) {
        self.prepare(counts);
        assert!(self.take());
    }

    pub fn of(&self, name: &Name) -> &Batch {
        self.batches.iter().find(|b| b.rid == name.rid).unwrap()
    }

    pub fn kept(&self, name: &Name) -> &Kept {
        &self.of(name).handed.attempts[name.index]
    }

    /// A coin and new positions, from a new batch if they are lacking.
    pub fn stock(&mut self, count: usize) -> (Name, Vec<[Name; 2]>) {
        if self.free[0].len() < count || self.free[1].len() < count || self.free[2].is_empty() {
            self.batch([8, 8usize.next_multiple_of(self.p.slots()), 8]);
        }
        let positions = (0..count).map(|_| [self.free[0].remove(0), self.free[1].remove(0)]).collect();
        (self.free[2].remove(0), positions)
    }

    pub fn coin(&mut self) -> Name {
        if self.free[2].is_empty() {
            self.batch([0, self.p.slots(), 32]);
        }
        self.free[2].remove(0)
    }

    /// mu and d_1, with no seeds.
    pub fn plan(&self, message: &[u8], coin: Name, positions: &[[Name; 2]]) -> Run {
        let mu = mldsa::hash::mu(self.w.record.group().tr(), b"", message).unwrap();
        let digests: Vec<_> =
            positions.iter().map(|x| (view::attempt(&x[0], &bytes(&self.kept(&x[0]).w)), x[1])).collect();
        let shown = &self.of(&coin).handed.coins[coin.index];
        let first = view::list(&self.w.record, (self.signers, &mu), (&coin, shown), &digests);
        Run { coin, positions: positions.to_vec(), mu, first, seeds: Vec::new() }
    }

    /// List, with a message for each signer. The run holds the sum for the seeds.
    pub fn list_on(&mut self, messages: [&[u8]; 3], coin: Name, positions: &[[Name; 2]]) -> Option<Run> {
        let (mut run, record) = (self.plan(messages[0], coin, positions), self.w.record.clone());
        let mut entry = [&[view::LIST, positions.len() as u8], &coin.short()[..]].concat();
        entry.extend(positions.iter().flatten().flat_map(Name::short));
        let ask = |(x, m): (&mut Signer, _)| x.sign(Approval::new(&record, 7, b"", m), &entry).ok();
        let all: Vec<_> = self.each().zip(messages).map(ask).collect();
        let all: Vec<_> = all.into_iter().collect::<Option<_>>()?;
        hand::put(&self.sum(Both::zeros([0, self.p.keepers()]), &all), &mut run.seeds);
        Some(run)
    }

    /// List and Seeds.
    pub fn start(&mut self, message: &[u8], coin: Name, positions: &[[Name; 2]]) -> Option<Run> {
        let run = self.list_on([message; 3], coin, positions)?;
        self.send(view::SEEDS, &run, 0, &run.seeds).map(|_| run)
    }

    /// The same on new items.
    pub fn fresh(&mut self, count: usize) -> Run {
        let (coin, positions) = self.stock(count);
        self.start(b"x", coin, &positions).unwrap()
    }

    /// One entry to all signers.
    pub fn send(&mut self, kind: u8, run: &Run, i: usize, told: &[u8]) -> Option<Vec<Vec<u8>>> {
        let entry = [&[kind], &run.coin.short()[..], &[i as u8], told].concat();
        let all: Vec<_> = self.each().map(|x| x.sign(None, &entry).ok()).collect();
        all.into_iter().collect()
    }

    fn sum(&self, mut to: Both, all: &[Vec<u8>]) -> Both {
        let lens = [to.p.len(), to.k.len()];
        all.iter().for_each(|b| to.add(&hand::take(b, lens).unwrap(), &(1, K::ONE)));
        to
    }

    pub fn pick(&self, run: &Run, i: usize) -> Option<Picked> {
        let keys = (self.w.record.group(), &self.table);
        let coin = view::coin(&self.w.record, &run.coin, &run.seeds);
        picked(keys, (&run.mu, &coin, &run.first), i, &self.kept(&run.positions[i][0]).w)
    }

    fn kit(&self, run: &Run, i: usize) -> &[Both; 2] {
        &self.of(&run.positions[i][1]).handed.kits[run.positions[i][1].index]
    }

    pub fn mask(&mut self, run: &Run, i: usize) -> Option<u64> {
        let all = self.send(view::MASK, run, i, &[])?;
        let u = &self.kept(&run.positions[i][0]).u[0];
        let own = forms::mask(&self.pick(run, i)?.pick, u, &self.key, &self.kit(run, i)[0]);
        Some(self.sum(Both { p: vec![own], k: Vec::new() }, &all).p[0])
    }

    pub fn open(&mut self, run: &Run, i: usize, d: u64) -> Option<Both> {
        let all = self.send(view::OPEN, run, i, &d.to_le_bytes()[..7])?;
        let (pick, u) = (self.pick(run, i)?.pick, &self.kept(&run.positions[i][0]).u[1]);
        Some(self.sum(forms::open(&self.p, &pick, d, u, &self.key, self.kit(run, i)), &all))
    }

    /// The sums for the tokens, and the verdict that the commitments tell. The wrap of the keeper at place 0, the
    /// cheater, comes off by its own token, and the others by the sums.
    pub fn answer(&mut self, run: &Run, i: usize, e: &Both) -> Option<(Both, Option<usize>)> {
        let (mut told, name) = (Vec::new(), run.positions[i][0]);
        hand::put(e, &mut told);
        let all = self.send(view::ANSWER, run, i, &told)?;
        let (mut sum, kid) =
            (self.sum(forms::answer(&self.p, e, self.kit(run, i)), &all), *self.w.record.kid());
        let keepers = self.p.keepers_of(0, name.index);
        if self.rules & outside_tables::rule::WRAPS == 0 {
            sum.add(&self.kept(&name).wraps, &(1, K::ONE));
            for (k, &a) in keepers.iter().enumerate() {
                let token =
                    if k == 0 { self.tokens(&name, 0).p.clone() } else { sum.p[6 * k..6 * k + 6].to_vec() };
                streams::mix_k(&mut streams::wrap(&kid, &name, a, &token), &mut sum.k);
            }
        }
        let fits = |b: usize| {
            let shown = |k: usize| streams::show(&kid, &name, keepers[k], b, &sum.k[2 * k + b]);
            (0..keepers.len()).all(|k| shown(k) == self.kept(&name).shown[64 * k + 32 * b..][..32])
        };
        let b = [1, 0].into_iter().find(|&b| fits(b));
        Some((sum, b))
    }

    /// Mask, Open and Answer on true values.
    pub fn ask(&mut self, run: &Run, i: usize) -> Option<(Both, Option<usize>)> {
        let d = self.mask(run, i)?;
        let e = self.open(run, i, d)?;
        self.answer(run, i, &e)
    }

    /// The sum of the responses, which is c s_1 plus the masks.
    pub fn respond(&mut self, run: &Run, i: usize) -> Option<Vec<u32>> {
        let (all, mut z) = (self.send(view::RESPOND, run, i, &[])?, vec![0; 1280]);
        for b in &all {
            let part = wire::take_residues(b, 1280).unwrap();
            z.iter_mut().zip(part).for_each(|(z, x)| *z = ring::add(*z, x));
        }
        forms::respond(&self.pick(run, i)?.pick, &self.key.s1, &mut z);
        Some(z)
    }

    /// Whether these tokens, with those for b as accept tokens, open the response.
    pub fn opens(&mut self, run: &Run, i: usize, tokens: &Both, b: usize) -> bool {
        let (name, Some(mut z)) = (run.positions[i][0], self.respond(run, i)) else { return false };
        for (k, a) in self.p.keepers_of(0, name.index).into_iter().enumerate() {
            let both = (&tokens.p[6 * k..6 * k + 6], &tokens.k[2 * k + b]);
            let mut s = streams::cover(self.w.record.kid(), &name, a, both, self.rules);
            streams::mix_q(&mut s, &mut z, true);
        }
        z.iter_mut().zip(&self.kept(&name).y).for_each(|(z, y)| *z = ring::add(*z, *y));
        let mut want = self.y(&name, &self.kept(&name).y.clone());
        forms::respond(&self.pick(run, i).unwrap().pick, &self.s1(), &mut want);
        z == want
    }

    pub fn show(&mut self, run: &Run, i: usize, b: usize, tokens: &Both) -> bool {
        let mut told = vec![b as u8];
        (0..self.p.keepers()).for_each(|k| tokens.k[2 * k + b].encode(&mut told));
        self.send(view::SHOW, run, i, &told).is_some()
    }

    pub fn close(&mut self, run: &Run) {
        self.send(view::CLOSE, run, 0, &[]).unwrap();
    }

    /// A masked list of one position with this true verdict, and D.
    pub fn one(&mut self, want: Option<u8>) -> (Run, u64) {
        loop {
            let run = self.fresh(1);
            let d = self.mask(&run, 0).unwrap();
            if want.is_none_or(|b| self.bits(&run.positions[0][1])[self.p.inner.first_cell(d)] == b) {
                return (run, d);
            }
            self.close(&run);
        }
    }

    /// The true tokens of the keeper at a place.
    pub fn tokens(&mut self, name: &Name, place: usize) -> Both {
        let (a, mut out, rules) = (self.p.keepers_of(0, name.index)[place], Both::zeros([6, 2]), self.rules);
        for j in self.p.numbers(self.signers) {
            let key = self.w.nodes[a].helper().own().1[j];
            streams::tokens(&key, name, (a, j), rules, &mut out.p, &mut out.k);
        }
        out
    }

    pub fn s1(&self) -> Vec<u32> {
        self.w.secret[..1280].iter().map(|&x| ring::from_signed(x)).collect()
    }

    /// The true y under the sum of the messages for it.
    pub fn y(&mut self, name: &Name, sum: &[u32]) -> Vec<u32> {
        let (mut y, kid) = (sum.to_vec(), *self.w.record.kid());
        for (k, a) in self.p.keepers_of(0, name.index).into_iter().enumerate() {
            let tokens = self.tokens(name, k);
            streams::mix_q(
                &mut streams::cover(&kid, name, a, (&tokens.p, &tokens.k[1]), self.rules),
                &mut y,
                true,
            );
            for j in self.p.numbers(self.signers) {
                let key = self.w.nodes[a].helper().own().1[j];
                streams::mix_q(
                    &mut streams::stream(&key, &Label::Hand(*name), streams::LONG, a, j),
                    &mut y,
                    true,
                );
            }
        }
        y
    }

    /// The true values of points modulo P and in K at a slot, from the last h + 1 helpers.
    pub fn clear(&self, slot: usize, of: &dyn Fn(usize) -> Both) -> Both {
        let panel = self.p.arc(self.p.m - self.p.keepers(), self.p.keepers());
        let mut out = Both::zeros([of(0).p.len(), of(0).k.len()]);
        panel.iter().for_each(|&a| out.add(&of(a), &streams::weight(&self.p, set(&panel), a, slot)));
        out
    }

    /// The verdict bits of a kit.
    pub fn bits(&self, kit: &Name) -> Vec<u8> {
        let (e, panel, slot) =
            (self.p.inner.small(), set(&self.p.arc(0, self.p.keepers())), kit.index % self.p.slots());
        let term = |a: usize, j: usize| {
            e.mul(self.of(kit).made[a].bits[kit.index][j], e.lagrange_at(panel, a, self.p.inner.slot(slot)))
        };
        (0..self.p.inner.cells()).map(|j| (0..self.p.keepers()).fold(0, |s, a| s ^ term(a, j))).collect()
    }

    /// The second form of u.
    pub fn u(&self, name: &Name) -> Vec<u64> {
        let of = |a: usize| Both { p: self.of(name).made[a].u[name.index].clone(), k: Vec::new() };
        let all: Vec<_> = (0..self.p.slots()).map(|s| self.clear(s, &of)).collect();
        (0..256).map(|i| all[i % self.p.slots()].p[i]).collect()
    }

    /// A part of the nonce.
    pub fn x(&self, name: &Name, part: usize) -> Vec<i64> {
        let (p, panel) = (&self.p.inner, set(&self.p.arc(0, self.p.keepers())));
        let (e, n, mut sum) = (p.small(), p.ring(part), vec![0; p.small().m * PLACES[part]]);
        for a in 0..self.p.keepers() {
            let weight = gr::lagrange(e, panel, a, p.slot(name.index % p.slots));
            gr::add_scaled(e, &mut sum, &self.of(name).made[a].x[name.index][part], &weight, n);
        }
        sum[..PLACES[part]].iter().map(|&v| (v << (64 - n)) as i64 >> (64 - n)).collect()
    }

    /// T(c) at a position.
    pub fn number(&self, run: &Run, i: usize) -> u64 {
        let scaled = |g: &i64| large::mul(g.rem_euclid(large::P as i64) as u64, self.p.inner.factor());
        let p = frazil::lab::gamma(&self.w.secret).iter().map(scaled).collect();
        let key = Enrolled { s1: Vec::new(), wires: Both { p, k: Vec::new() }, products: Both::default() };
        forms::mask(
            &self.pick(run, i).unwrap().pick,
            &self.u(&run.positions[i][0]),
            &key,
            &Both::zeros([1, 0]),
        )
    }
}
