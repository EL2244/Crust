//! A coordinator that tests move by hand, with holder 0 as a cheater that refuses nothing, on ideal batches.
use frazil::garble::{self, Left, Walk};
use frazil::items::Order;
use frazil::key::{Group, Share};
use frazil::profile::{Form, Profile};
use frazil::view::{self, Name, Picked};
use frazil::{Approval, Party, commit, ideal, lab, rule};
use mldsa::{Q, Set::MlDsa65, ring};
use moulin_core::pick::OffsetTable;
use seed_engine::hash::{self, Digest};
use seed_engine::keys::{Long, Terms, deal};
use seed_engine::large::{self, Six};
use seed_engine::program::members;
use seed_engine::{Set, fq, wire};

/// The first signer set.
pub const FIRST: Set = 0b111;
/// An attempt with its kit, or twice the attempt in two rounds.
pub type Position = (Name, Name);
/// One key for each holder.
pub type Ring = Vec<Vec<u8>>;

/// What was sent for an attempt, and its values in the clear.
pub struct Held {
    pub name: Name,
    pub e: Vec<u32>,
    pub w: Vec<u16>,
    pub d: Digest,
    pub left: Option<Left>,
    pub parts: Vec<Vec<u8>>,
    pub x: Vec<i64>,
}

/// The bodies of a position, with the digest of their step and the keys of keepers that come before them.
#[derive(Clone, Default)]
pub struct Bodies {
    pub d: Option<Digest>,
    pub of: Vec<Vec<u8>>,
    pub keepers: Vec<Vec<u8>>,
}

/// A list.
pub struct Run {
    pub signers: Set,
    pub who: Vec<usize>,
    pub mu: Digest,
    pub coin: Name,
    pub positions: Vec<Position>,
    pub kappa: Vec<u8>,
    pub first: Digest,
    pub d: Digest,
    pub named: usize,
    pub chains: Vec<Digest>,
    pub masked: Vec<u64>,
    pub bodies: Vec<Bodies>,
    /// For each opened position the bodies with their covers off, the keys that were read and the response.
    pub opened: Vec<Vec<Vec<u8>>>,
    pub keys: Vec<Ring>,
    pub z: Vec<Option<Vec<u32>>>,
}

pub struct Hand {
    pub p: Profile,
    pub group: Group,
    pub parties: Vec<Party>,
    pub s: Vec<i32>,
    pub rules: u64,
    pub held: Vec<Held>,
    /// The mask and the verdict bits of each kit.
    pub kits: Vec<(Name, u64, Vec<u8>)>,
    pub coins: Vec<Name>,
    /// The byte that d_1 hashes under a key with two forms of lists, which is 1 if the index goes first.
    pub index: Option<u8>,
    shares: Vec<Share>,
    table: OffsetTable,
    seed: u8,
    batches: u16,
}

pub fn xor(a: &mut [u8], b: &[u8]) {
    a.iter_mut().zip(b).for_each(|(x, y)| *x ^= y);
}

impl Hand {
    pub fn new(p: Profile, rules: u64, seed: u8) -> Option<Hand> {
        let terms = Terms { n: p.n, f: p.f, holders: [7; 64], long: Long::Aes, slots: p.slots };
        let keys = deal(&terms, &[5; 64], &[seed; 64]).unwrap();
        let (all, s) = lab::deal(&p, &keys, &[seed; 64]);
        let (shares, group) = (lab::deal(&p, &keys, &[seed; 64]).0, all[0].group().clone());
        let cheats =
            rule::FREE | rule::DISTINCT | rule::SHOWING | rule::FORGET | rule::KIT_MARK | rule::COMMIT_ONCE;
        let party = |(x, k): (Share, _)| {
            let rules = if x.me() == 0 { rules | cheats } else { rules };
            Party::without(x, k, (rules, 0)).ok()
        };
        let (parties, table) =
            (all.into_iter().zip(keys).map(party).collect::<Option<_>>()?, view::offsets(&group));
        let (held, kits, coins, index) = Default::default();
        Some(Hand { p, group, parties, s, rules, held, kits, coins, index, shares, table, seed, batches: 0 })
    }

    pub fn among_four(form: Form, rules: u64, seed: u8) -> Hand {
        Hand::new(Profile::row(form, 3, 4, 1).unwrap(), rules, seed).unwrap()
    }

    fn two(&self) -> bool {
        self.p.form == Form::Two
    }

    /// A batch with this many attempts, twice as many kits and four coins.
    pub fn prepare(&mut self, count: usize) -> Vec<Position> {
        self.batches += 1;
        let (p, two, number) = (self.p, self.two(), self.batches.to_le_bytes());
        let name = |what: u8| hash::digest("frazil/test", &[&[self.seed, what], &number]);
        let turn = if two { self.batches as usize % p.n } else { 0 };
        let order = Order { attempts: count, kits: 2 * count * !two as usize, coins: 4, short: false, turn };
        let ((made, clear), batch) =
            (ideal::batch(&self.shares, &self.s, order, &name(0), &name(1)), name(1));
        let fresh = |j: usize| core::array::from_fn(|i| name(2 + j as u8)[i]);
        let fresh: Vec<[u8; 48]> = (0..p.n).map(fresh).collect();
        let sent: Vec<_> =
            made.into_iter().enumerate().map(|(j, m)| self.parties[j].hold(m, &fresh[j])).collect();
        let mut at: Vec<[usize; 2]> =
            (0..p.n).map(|j| [0, (0..count).map(|a| commit::sent_bytes(&p, a, j)).sum()]).collect();
        let mut message = batch[..8].to_vec();
        for (index, x) in clear.x.into_iter().enumerate() {
            let mut cut = |j: usize, side: usize, len: usize| {
                at[j][side] += len;
                sent[j][at[j][side] - len..at[j][side]].to_vec()
            };
            let first: Vec<_> = (0..p.n).map(|j| cut(j, 0, commit::sent_bytes(&p, index, j))).collect();
            let more = |j| if two { garble::sent_bytes(&p, turn, index, j) } else { 0 };
            let second: Vec<_> = (0..p.n).map(|j| cut(j, 1, more(j))).collect();
            let ((e, w), name, from) =
                (commit::add(&self.group, index, &first).unwrap(), Name { batch, index }, message.len());
            wire::put_values(&mut message, &w.iter().map(|x| *x as u32).collect::<Vec<_>>(), 14);
            let left = two.then(|| garble::keep(&p, turn, index, &second).unwrap());
            let (d, parts) = (view::attempt(&name, &message[from..]), second);
            self.held.push(Held { name, e, w, d, left, parts, x });
        }
        self.parties.iter_mut().for_each(|x| x.take(&message).unwrap());
        self.kits
            .extend(clear.kits.into_iter().enumerate().map(|(index, k)| (Name { batch, index }, k.0, k.1)));
        self.coins.extend((0..4).map(|index| Name { batch, index }));
        (0..count).map(|index| (Name { batch, index }, Name { batch, index })).collect()
    }

    pub fn attempt(&self, name: &Name) -> &Held {
        self.held.iter().find(|x| x.name == *name).unwrap()
    }

    /// The verdict bits of a kit.
    pub fn bits(&self, name: &Name) -> &[u8] {
        &self.kits.iter().find(|x| x.0 == *name).unwrap().2
    }

    pub fn coin(&mut self) -> Name {
        if self.coins.is_empty() {
            self.prepare(1);
        }
        self.coins.pop().unwrap()
    }

    /// The message List.
    pub fn list(&self, signers: Set, coin: &Name, positions: &[Position]) -> Vec<u8> {
        let items = positions.iter().flat_map(|x| if self.two() { vec![x.0] } else { vec![x.0, x.1] });
        let names: Vec<Name> = [*coin].into_iter().chain(items).collect();
        let mut out =
            [&[5 * self.index.unwrap_or(0)][..], &signers.to_le_bytes(), &[names.len() as u8]].concat();
        names.iter().for_each(|x| out.extend(&x.batch[..8]));
        out.push(positions.len() as u8);
        names
            .iter()
            .enumerate()
            .for_each(|(i, x)| out.extend([i as u8, x.index as u8, (x.index >> 8) as u8]));
        out
    }

    /// A run before its first round.
    pub fn plan(&self, signers: Set, who: Set, message: &[u8], coin: Name, positions: &[Position]) -> Run {
        let mu = mldsa::hash::mu(self.group.tr(), b"", message).unwrap();
        let digests: Vec<_> = positions.iter().map(|x| (self.attempt(&x.0).d, x.1)).collect();
        let (first, n) = (view::list(&self.group, signers, &mu, &coin, &digests), positions.len());
        let first = self.index.map_or(first, |x| hash::digest("frazil/form", &[&first, &[x]]));
        let (positions, kappa, bodies) = (positions.to_vec(), vec![0; 64], vec![Bodies::default(); n]);
        let (chains, masked, opened, keys, z) = Default::default();
        let who = members(who);
        Run {
            signers,
            who,
            mu,
            coin,
            positions,
            kappa,
            first,
            d: first,
            named: 0,
            chains,
            masked,
            bodies,
            opened,
            keys,
            z,
        }
    }

    /// The first round, at the members of who. None if one refuses.
    pub fn start_at(
        &mut self,
        signers: Set,
        who: Set,
        message: &[u8],
        coin: Name,
        positions: &[Position],
    ) -> Option<Run> {
        let (mut run, list) =
            (self.plan(signers, who, message, coin, positions), self.list(signers, &coin, positions));
        let approval = || Approval::new(&self.group, signers, b"", message);
        let all: Vec<_> = run.who.iter().map(|&j| self.parties[j].sign(approval(), &list).ok()).collect();
        for terms in all {
            xor(&mut run.kappa, &terms?);
        }
        Some(run)
    }

    pub fn start(&mut self, signers: Set, message: &[u8], positions: &[Position]) -> Option<Run> {
        let coin = self.coin();
        self.start_at(signers, signers, message, coin, positions)
    }

    /// One more round, on the true reply or on these numbers.
    pub fn step(&mut self, run: &mut Run, count: usize, told: Option<&[u64]>) -> bool {
        let (p, two, sent) = (self.p, self.two(), run.bodies.iter().filter(|b| b.d.is_some()).count());
        let mut reply = if run.d == run.first { run.kappa.clone() } else { Vec::new() };
        wire::put_wide(&mut reply, told.unwrap_or(&run.masked[sent.min(run.masked.len())..]), 49);
        let message = self.entry(view::STEP, run, &[&[count as u8], &reply[..]].concat());
        let all: Option<Vec<_>> =
            run.who.iter().map(|&j| self.parties[j].sign(None, &message).ok()).collect();
        let Some(all) = all else { return false };
        let (now, mut at) = (if two { count } else { run.named - sent }, 0);
        let mut named = Vec::new();
        (run.named..run.named + count)
            .for_each(|i| view::challenge(&self.pick(run, i).unwrap().pick, &mut named));
        (run.d, run.named) = (view::step(&run.d, count, &named, &reply), run.named + count);
        if sent == 0 && now > 0 {
            let (mut keys, signers) = (vec![0; 32 * p.t], members(run.signers));
            all.iter().for_each(|m| xor(&mut keys, m));
            let len = if self.rules & rule::COIN_KEY == 0 { 32 } else { 0 };
            run.chains = vec![[0; 64]; p.n];
            (0..p.t).for_each(|l| {
                run.chains[signers[l]] = view::chain(&run.first, signers[l], &keys[32 * l..][..len])
            });
            at += 32 * p.t;
        }
        for _ in 0..if !two && now > 0 { p.f + 1 } else { 0 } {
            let (mut key, take) = (Vec::new(), |m: &Vec<u8>| Six::decode(&m[at..at + Six::BYTES]).unwrap());
            all.iter().map(take).fold(Six::default(), |s, x| s.plus(&x)).encode(&mut key);
            key.truncate(if self.rules & rule::KEEPER_KEY == 0 { Six::BYTES } else { 0 });
            run.bodies[sent].keepers.push(key);
            at += Six::BYTES;
        }
        for i in sent..sent + now {
            run.bodies[i].d = Some(run.d);
            run.bodies[i].of = all.iter().map(|m| m[at..at + self.each()].to_vec()).collect();
            at += self.each();
        }
        for i in 0..if two { 0 } else { count } {
            run.masked
                .push(all.iter().fold(0, |s, m| large::add(s, large::take(&m[at..], count).unwrap()[i])));
        }
        true
    }

    /// Bytes of a body, or of the terms and eight zero bytes.
    pub fn each(&self) -> usize {
        let cut = if self.index == Some(1) { wire::bytes(self.p.bundles(), 23) - 8 } else { 0 };
        view::body_bytes(&self.p) - cut
    }

    pub fn pick(&self, run: &Run, i: usize) -> Option<Picked> {
        let w = &self.attempt(&run.positions[i].0).w;
        view::picked((&self.group, &self.table), (&run.mu, &run.kappa, &run.first), i, w)
    }

    /// The bodies of position i with the covers of the present chains off.
    pub fn unwrap(&self, run: &Run, i: usize) -> Vec<Vec<u8>> {
        let mut out = run.bodies[i].of.clone();
        let d = run.bodies[i].d.unwrap();
        out.iter_mut().zip(&run.who).for_each(|(b, &j)| view::wrap(&d, i, &run.chains[j], b));
        out
    }

    /// The points of the response in opened bodies, under these keys.
    pub fn points(&self, run: &Run, i: usize, bodies: &[Vec<u8>], keys: &Ring) -> Option<Vec<Vec<u32>>> {
        let len = wire::bytes(self.p.bundles(), 23);
        let one = |(b, &j): (&Vec<u8>, &usize)| {
            let mut z = b[b.len() - len..].to_vec();
            view::lock(&run.bodies[i].d.unwrap(), i, j, &keys[j], &mut z);
            wire::take_residues(&z, self.p.bundles()).ok()
        };
        bodies.iter().zip(&run.who).map(one).collect()
    }

    /// The response less the public shift, if these keys open the points of position i and it is short.
    pub fn response(&self, run: &Run, i: usize, keys: &Ring) -> Option<Vec<u32>> {
        let (points, mut z) =
            (self.points(run, i, &run.opened[i], keys)?, self.attempt(&run.positions[i].0).e.clone());
        for (at, (k, &j)) in (0..1280).flat_map(|at| run.who.iter().enumerate().map(move |x| (at, x))) {
            let (lanes, all) = (self.p.lanes(), run.signers);
            z[at] = ring::add(
                z[at],
                ring::mul(weight(all, j, Q - 1 - (at % lanes) as u32), points[k][at / lanes]),
            );
        }
        z.iter().all(|x| ring::centre(*x).abs() < 1 << 21).then_some(z)
    }

    pub fn name(&self, name: &Name) -> garble::Name {
        garble::Name { kid: self.group.kid, batch: name.batch, index: name.index }
    }

    /// The keys that the opened bodies of position i offer for b = 0 and for b = 1.
    pub fn offered(&self, run: &Run, i: usize) -> Option<[Ring; 2]> {
        let (bodies, name) = (&run.opened[i], run.positions[i].0);
        if let Some(left) = &self.attempt(&name).left {
            let terms: Vec<_> = bodies.iter().map(|b| b[..garble::term_bytes(&self.p)].to_vec()).collect();
            let keys = garble::open(&self.group, (&name.batch, name.index), left, &terms, self.rules)?;
            return Some(keys.map(|all| all.iter().map(|k| k.to_vec()).collect()));
        }
        let (mut sum, mut keys) = (vec![0; 32 * self.p.t], vec![Vec::new(); self.p.n]);
        bodies.iter().for_each(|b| xor(&mut sum, b));
        members(run.signers).into_iter().zip(sum.chunks(32)).for_each(|(l, k)| keys[l] = k.to_vec());
        Some([keys.clone(), keys])
    }

    /// Opens the next position. True with a response, else false. None, in two rounds only, if nothing opens.
    pub fn open(&self, run: &mut Run) -> Option<bool> {
        let i = run.opened.len();
        for (g, key) in members(run.signers).into_iter().zip(run.bodies[i].keepers.clone()) {
            run.chains[g] = view::kept(&run.chains[g], &key);
        }
        run.opened.push(self.unwrap(run, i));
        let offered = self.offered(run, i);
        let [reject, accept] =
            offered.clone().unwrap_or([vec![Vec::new(); self.p.n], vec![Vec::new(); self.p.n]]);
        run.z.push(self.response(run, i, &accept));
        for j in members(run.signers) {
            let key: &[u8] = if self.rules & rule::REJECT_KEY == 0 { &reject[j] } else { &[] };
            run.chains[j] = view::rejected(&run.chains[j], key);
        }
        run.keys.push(if run.z[i].is_some() { accept } else { reject });
        offered.map(|_| run.z[i].is_some())
    }

    /// All bodies of a started list, and the outcomes of its first positions.
    pub fn finish(&mut self, run: &mut Run, upto: usize) -> Option<Vec<Option<bool>>> {
        let (n, two) = (run.positions.len(), self.two());
        let sent = self.step(run, n, None) && (two || self.step(run, 0, None));
        sent.then(|| (0..upto).map(|_| self.open(run)).collect())
    }

    pub fn play(
        &mut self,
        signers: Set,
        message: &[u8],
        positions: &[Position],
        upto: usize,
    ) -> Option<(Run, Vec<Option<bool>>)> {
        let mut run = self.start(signers, message, positions)?;
        self.finish(&mut run, upto).map(|out| (run, out))
    }

    /// An entry on the coin of a list.
    pub fn entry(&self, kind: u8, run: &Run, tail: &[u8]) -> Vec<u8> {
        let mut out = vec![kind];
        run.coin.put(8, &mut out);
        [&out, tail].concat()
    }

    /// Closes a list at all holders.
    pub fn close(&mut self, run: &Run) {
        let message = self.entry(view::CLOSE, run, &[]);
        self.parties.iter_mut().for_each(|x| drop(x.sign(None, &message)));
    }

    /// Fresh lists of n positions until the first outcomes are these.
    pub fn until(&mut self, want: &[bool], n: usize) -> Run {
        for _ in 0..200 {
            let positions = self.prepare(n);
            if let Some((run, out)) = self.play(FIRST, b"first", &positions, want.len()) {
                if out.iter().zip(want).all(|(x, y)| *x == Some(*y)) {
                    return run;
                }
                self.close(&run);
            }
        }
        panic!("no such list")
    }

    /// Shows a key for position i to holder j.
    pub fn show(&mut self, run: &Run, i: usize, j: usize, key: &[u8]) -> bool {
        let message = self.entry(view::SHOW, run, &[&[i as u8], key].concat());
        self.parties[j].sign(None, &message).is_ok()
    }

    /// Shows the keys that position i gave to all signers.
    pub fn reclaim(&mut self, run: &Run, i: usize) -> bool {
        members(run.signers).into_iter().filter(|&j| !self.show(run, i, j, &run.keys[i][j])).count() == 0
    }

    /// The coefficients of s_1 that two responses on one attempt give.
    pub fn key_from(
        &self,
        a: (&Run, usize, Option<&Vec<u32>>),
        b: (&Run, usize, Option<&Vec<u32>>),
    ) -> usize {
        let (Some(z), Some(other)) = (a.2, b.2) else { return 0 };
        let (c, d) = (self.pick(a.0, a.1).unwrap().pick.c, self.pick(b.0, b.1).unwrap().pick.c);
        let mut by: [u32; 256] = core::array::from_fn(|i| ring::from_signed((c[i] - d[i]) as i32));
        ring::ntt(&mut by);
        let by = by.map(fq::inverse);
        let part = |l: usize| {
            let mut gap = core::array::from_fn(|i| ring::sub(z[256 * l + i], other[256 * l + i]));
            ring::ntt(&mut gap);
            ring::multiply_out(&gap, &by)
        };
        (0..5).flat_map(part).zip(&self.s).filter(|(x, s)| ring::centre(*x) == **s).count()
    }

    /// Lists an answered attempt once more, and opens its response under the accept keys that are known.
    pub fn again(&mut self, run: &Run, i: usize) -> usize {
        let kit = if self.two() { run.positions[i].1 } else { self.prepare(1)[0].1 };
        let Some((second, _)) = self.play(FIRST, b"second", &[(run.positions[i].0, kit)], 1) else {
            return 0;
        };
        let z = second.z[0].clone().or(self.response(&second, 0, &run.keys[i]));
        self.key_from((run, i, run.z[i].as_ref()), (&second, 0, z.as_ref()))
    }

    /// Whether z is the response of position i: it lies near the step times x.
    pub fn is_response(&self, run: &Run, i: usize, z: Option<&Vec<u32>>) -> bool {
        let (step, x) = (self.step_size(), &self.attempt(&run.positions[i].0).x);
        z.is_some_and(|z| {
            z.iter().zip(x).all(|(z, x)| (ring::centre(*z) as f64 - step * *x as f64).abs() < 16.0 * step)
        })
    }

    /// Minus theta over L at position i, from the values in the clear.
    pub fn ratio(&self, run: &Run, i: usize) -> f64 {
        let (c, x) = (self.pick(run, i).unwrap().pick.c, &self.attempt(&run.positions[i].0).x);
        let shift = |at: usize| -> i64 {
            let term = |b: usize| c[b] * self.s[at / 256 * 256 + (256 + at - b) % 256] as i64;
            (0..256).map(|b| if b <= at % 256 { term(b) } else { -term(b) }).sum()
        };
        let one = |at: usize| match (shift(at), at < 1280) {
            (v, true) => (x[at] * v) as f64 + (v * v) as f64 / (2.0 * self.step_size()),
            (v, false) => (2 * x[at] * v) as f64 + (12 * v * v) as f64 / (2.0 * self.step_size()),
        };
        (0..2816).map(one).sum::<f64>()
            / (ideal::variance(&self.p, 0) * self.step_size() * ideal::circle(&self.p))
    }

    /// The step of the wide part.
    pub fn step_size(&self) -> f64 {
        self.p.scale(0) as f64 * Q as f64 / (1 << self.p.ring(0)) as f64
    }

    /// The signature of position i, if the format holds.
    pub fn signature(&self, run: &Run, i: usize) -> Option<Vec<u8>> {
        let (picked, mut z, mut w1) = (self.pick(run, i)?, [[0; 256]; 5], [[0; 256]; 6]);
        let own = run.z[i].as_ref()?;
        (0..1280).for_each(|k| z[k / 256][k % 256] = ring::add(own[k], picked.shift[k]));
        (0..1536).for_each(|k| w1[k / 256][k % 256] = picked.pick.w1[k] as u32);
        let (key, mut sig) = (mldsa::verify::PublicKey::expand(MlDsa65, self.group.pk())?, vec![0; 3309]);
        key.assemble(&picked.pick.ctilde, &z, &w1, &mut sig).then_some(sig)
    }

    /// The accept keys that all rows offer, from the vectors K and Delta of each garbler and prime.
    pub fn both(&self, name: &Name, k: &[Vec<u64>], delta: &[Vec<u64>]) -> Vec<Ring> {
        let (walk, left) = (Walk::new(&self.p), self.attempt(name).left.as_ref().unwrap());
        let one = |v: u64| {
            let label = |i: usize| {
                let p = walk.primes[i % 5].0;
                k[i].iter().zip(&delta[i]).map(|(k, d)| p.add(*k, v % p.m * d)).collect()
            };
            let labels: Vec<Vec<u64>> = (0..k.len()).map(label).collect();
            let key = |(g, &j): (usize, &usize)| {
                garble::walk_to(&walk, &self.name(name), j, &left.garbled[g], v, &labels[5 * g..5 * g + 5])
            };
            let keys: Option<Vec<_>> = members(left.garblers).iter().enumerate().map(key).collect();
            let seeds = garble::uncover(&self.name(name), left, walk.arcs[walk.end(v)], &keys?, self.rules);
            Some(
                garble::keys_of(&self.p, &self.name(name), left, &seeds, 1)
                    .iter()
                    .map(|k| k.to_vec())
                    .collect(),
            )
        };
        (0..walk.whole.m).step_by(walk.whole.m as usize / 97).filter_map(one).collect()
    }

    /// The first of these lists of keys that opens the response of position i.
    pub fn first(&self, run: &Run, i: usize, offers: Vec<Ring>) -> Option<(Vec<u32>, Ring)> {
        offers.into_iter().find_map(|keys| Some((self.response(run, i, &keys)?, keys)))
    }

    /// v and the labels of an opened position.
    pub fn labels(&self, run: &Run, i: usize) -> Option<(u64, Vec<Vec<u64>>)> {
        let terms: Vec<_> = run.opened[i].iter().map(|b| b[..garble::term_bytes(&self.p)].to_vec()).collect();
        garble::sums(&self.p, &Walk::new(&self.p), &terms)
    }
}

/// The weight of holder j modulo q in interpolation at a point from the points of a set.
pub fn weight(set: Set, j: usize, at: u32) -> u32 {
    let others = members(set & !(1 << j)).into_iter();
    others.fold(1, |w, l| {
        ring::mul(w, ring::mul(ring::sub(at, l as u32 + 1), fq::inverse(ring::sub(j as u32, l as u32))))
    })
}

/// x with m x = b modulo q, for rows that hold m and then b.
pub fn solve(mut rows: Vec<Vec<u32>>) -> Vec<Vec<u32>> {
    for i in 0..rows.len() {
        let at = (i..rows.len()).find(|&r| rows[r][i] != 0).unwrap();
        rows.swap(i, at);
        let over = fq::inverse(rows[i][i]);
        let pivot: Vec<u32> = rows[i].iter().map(|x| ring::mul(*x, over)).collect();
        for row in &mut rows {
            let by = row[i];
            row.iter_mut().zip(&pivot).for_each(|(x, y)| *x = ring::sub(*x, ring::mul(by, *y)));
        }
        rows[i] = pivot;
    }
    rows
}
