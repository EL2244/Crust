//! The coordinator resumes a copy of a dealer on false replies to a coin of the link (Algorithm 3 of
//! specs/seed-engine.md), and solves what the copy then lists. It reads public values only.
use crate::bits::System;
use crate::{each, residues};
use harness::seed::fixed;
use mldsa::{Q, ring};
use seed_engine::hash::{self, Digest};
use seed_engine::k::K;
use seed_engine::keys::{self, Keys};
use seed_engine::lab::Dealer;
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Plan, Wire};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::{Abort, rule, sealed, setup};

/// For each round, from Join on, the bytes from or to each holder.
pub type Rounds = Vec<Vec<Vec<u8>>>;
/// A process that has joined. It takes a reply and gives its next message.
pub type Process = Box<dyn FnMut(&[u8]) -> Result<Vec<u8>, Abort>>;
/// Starts a new process of a holder on its old store and bytes, and lets it join the recorded request.
pub type Again<'a> = &'a (dyn Fn(usize) -> Process + Sync);

/// The numbers of a dealer, if a system fixes them.
pub type Found = Option<Vec<u32>>;

/// The digest of the build, for sealed keys.
const BUILD: Digest = [4; 64];

/// The public key of the dealer of set-ups.
pub const DEALER: &[u8] = &[5; 32];

/// The ML-KEM keys of n holders, and their digest.
pub fn holders(n: usize) -> (Vec<Vec<u8>>, Digest) {
    let kems: Vec<_> = (0..n as u64).map(|j| setup::kem_key(&fixed("holders", j))).collect();
    let digest = setup::holders(&kems).unwrap();
    (kems, digest)
}

/// The stores of a dealt set-up.
pub fn stores(terms: &keys::Terms, seal: bool, label: &str) -> Vec<Vec<u8>> {
    let one = |k: Keys| {
        let lasting = fixed(label, 100 + k.me as u64);
        let k =
            if seal { sealed::attach(k, &lasting, &mut sealed::Process::new(&BUILD)).unwrap() } else { k };
        k.encode().to_vec()
    };
    let keys::Origin::Dealt(dealer) = keys::Origin::of(DEALER) else { unreachable!() };
    keys::deal(terms, &dealer, &fixed(label, 0)).unwrap().into_iter().map(one).collect()
}

/// A new process reads a store.
pub fn read(store: &[u8]) -> Keys {
    Keys::decode(store).or_else(|_| sealed::load(store, &mut sealed::Process::new(&BUILD))).unwrap()
}

/// Keys for holder j from the seeds of these holders, with zeros for all other seeds and for the keys of pairs.
pub fn pooled(from: &[Keys], j: usize) -> Keys {
    let (t, mut b) = (from[0].terms, from[0].terms.encode());
    b.push(j as u8);
    b.extend(from[0].name);
    b.resize(b.len() + 32 * (t.n - 1), 0);
    for u in keys::sets(t.n, t.f, 1 << j) {
        b.extend(from.iter().find_map(|k| k.seed(u)).unwrap_or([0; 32]));
    }
    b.resize(b.len() + 32 * t.covers_of(j).len() + 193, 0);
    Keys::forged(&b)
}

/// A batch as the coordinator has recorded it.
pub struct Record {
    /// The plan.
    pub plan: Plan,
    /// The request.
    pub request: Request,
    /// What the holders take from memory for the name.
    pub held: Vec<u8>,
    /// The messages.
    pub sent: Rounds,
    /// The replies.
    pub replies: Rounds,
    /// The first vectors of ties, in the order of the program, each with its dealer. Their numbers have the factor 1.
    pub ties: Vec<(usize, Wire)>,
}

/// What a resumption shows: the replies to both coins, the digest of the view and the next message of the copy.
struct Shown {
    coins: [Vec<u8>; 2],
    view: Digest,
    message: Vec<u8>,
}

/// The last pair of a list and the pair that ends the level before, as listed, with the factor of each bit in the first
/// and in the second, and of each product in the second.
struct Pairs {
    factors: [Vec<K>; 3],
    listed: [[K; 2]; 2],
}

/// A dealer with a copy, and the cheaters beside it.
pub struct Hit<'a> {
    /// The batch.
    pub record: &'a Record,
    /// The dealer.
    pub me: usize,
    /// The cheaters. They run again only under seals, where they give their tags on the false view.
    pub cheaters: &'a [usize],
    /// New processes.
    pub again: Again<'a>,
}

impl Record {
    /// The name of the batch.
    pub fn rid(&self) -> Digest {
        self.request.name(&self.held)
    }

    /// A run on these keys that has drawn its sources.
    pub fn drawn(&self, mut keys: Keys) -> Run {
        let kid = &self.request.kid;
        let salt = Salt::sealed(&mut keys, kid, &[0; 64], &[1; 64])
            .unwrap_or_else(|_| Salt::draw(&keys, kid, &[1; 64]));
        let start =
            Run::start_without(&keys, salt, &self.request, &self.held, self.plan.clone(), rule::OWN_SALT);
        let mut run = start.unwrap().0;
        let join = run.kept().to_vec();
        run.take(&keys, &join).unwrap();
        run
    }

    /// Step 2: for each sum, the factors of the numbers of dealer j.
    fn weights(&self, j: usize, coin: &[u8]) -> Vec<Vec<u32>> {
        let key = hash::digest("seed-engine/coin", &[&self.rid(), &[1], coin]);
        let page = |p: u128| {
            let mut out = vec![0; 1088];
            hash::oracle("seed-engine/long", &[&key, &p.to_le_bytes()]).squeeze(&mut out);
            out
        };
        let mut bytes = (0..).flat_map(page);
        let three = || Some((0..3).fold(0, |x, i| x | (bytes.next().unwrap() as u32) << (8 * i)) & 0x7f_ffff);
        let (mut below, mut out) = (std::iter::from_fn(three).filter(|&x| x < Q), vec![Vec::new(); 9]);
        for &(owner, wire) in &self.ties {
            for t in 0..9 {
                let here: Vec<_> = below.by_ref().take(self.plan.count(wire)).collect();
                out[t].extend(here.into_iter().filter(|_| owner == j));
            }
        }
        out
    }
}

/// x to a power under 2^23.
fn power(x: &K, e: u32) -> K {
    (0..23).rev().fold(K::ONE, |y, i| if e >> i & 1 == 1 { y.square().times(x) } else { y.square() })
}

/// The powers of x by the weights of gamma.
fn gamma(x: &K) -> [K; 23] {
    let (mut out, mut square, mut all) = ([K::ONE; 23], *x, K::ONE);
    for i in 0..10 {
        (out[i], all) = (square, all.times(&square));
        square = square.square();
    }
    for i in 10..23 {
        out[i] = all;
        all = all.square();
    }
    out
}

/// The values of eq(s, n) for all n.
fn eq(s: &[K]) -> Vec<K> {
    let mut out = vec![K::ONE];
    for s in s {
        let high: Vec<_> = out.iter().map(|e| e.times(s)).collect();
        out.iter_mut().zip(&high).for_each(|(e, y)| *e = e.plus(y));
        out.extend(high);
    }
    out
}

fn bits_of(x: u64, count: usize) -> impl Iterator<Item = bool> {
    (0..count).map(move |i| x >> i & 1 == 1)
}

impl Hit<'_> {
    fn dealer(&self) -> Dealer {
        self.record.plan.dealers().into_iter().find(|d| d.owner == self.me).unwrap()
    }

    /// The wires of its numbers.
    fn wires(&self) -> Vec<Wire> {
        self.record.ties.iter().filter(|x| x.0 == self.me).map(|x| x.1).collect()
    }

    /// The count of its numbers.
    pub fn count(&self) -> usize {
        self.wires().iter().map(|&w| self.record.plan.count(w)).sum()
    }

    /// Resumption number i on a false reply to a coin. Number 0 is the recorded run.
    fn resume(&self, which: usize, i: usize) -> Shown {
        let (x, me) = (self.record, self.me);
        let (places, mut relay) = (x.plan.coins(), Relay::new(x.plan.clone(), &x.rid()));
        let r = x.plan.round(places[which]);
        (0..r).for_each(|k| assert!(relay.round(&x.sent[k]).unwrap() == x.replies[k]));
        let (mut bent, mut now) = (x.sent[r].clone(), x.sent[r + 1].clone());
        let from = (0..bent.len()).find(|&j| !x.plan.sent_at(places[which], j).is_empty()).unwrap();
        let change = if i == 0 { [0; 32] } else { fixed("coin", i as u64) };
        bent[from][x.plan.sent_at(places[which], from)].iter_mut().zip(change).for_each(|(a, b)| *a ^= b);
        let replies = relay.round(&bent).unwrap();
        let cheaters = self.cheaters.iter().filter(|_| x.plan.guards() != 0);
        for &j in cheaters.chain([&me]).filter(|_| i > 0) {
            let mut process = (self.again)(j);
            (0..r).for_each(|k| assert!(process(&x.replies[k][j]).unwrap() == x.sent[k + 1][j]));
            now[j] = process(&replies[j]).unwrap();
        }
        let coin = |c: usize| {
            let reply = if c == which { &replies } else { &x.replies[x.plan.round(places[c])] };
            reply[me][x.plan.reply_at(places[c], me)].to_vec()
        };
        Shown { coins: [coin(0), coin(1)], view: relay.digest(), message: relay.opened(&now).swap_remove(me) }
    }

    /// The nine equations modulo q from each of this many resumptions on the first coin: a note less the recorded one.
    fn notes(&self, count: usize) -> Vec<Vec<u32>> {
        let at = self.record.plan.sent_at(self.dealer().gaps, self.me);
        let one = |&i: &usize| {
            let shown = self.resume(0, i);
            let mut rows = self.record.weights(self.me, &shown.coins[0]);
            let note = seed_engine::wire::take_values(&shown.message[at.clone()], 9, 23);
            (0..9).for_each(|t| rows[t].push(note.as_ref().map_or(0, |e| e[t] % Q)));
            rows
        };
        let all = each(&(0..=count).collect::<Vec<_>>(), one);
        let less = |(a, b): (&Vec<u32>, &Vec<u32>)| a.iter().zip(b).map(|(a, b)| ring::sub(*a, *b)).collect();
        all[1..].iter().flat_map(|rows| rows.iter().zip(&all[0]).map(less)).collect()
    }

    /// Step 5: the position of each bit among the leaves, number by number and then for the N_t and the k_t.
    fn positions(&self) -> Vec<usize> {
        let (mut out, mut at) = (Vec::new(), 0);
        for lanes in self.wires().iter().map(|&w| self.record.plan.count(w)) {
            let run = lanes.next_multiple_of(64);
            out.extend((0..23 * lanes).map(|b| at + b % 23 * run + b / 23));
            at += 23 * run;
        }
        out.extend((at..at + 9 * 23).chain(at + 256..at + 256 + 9 * 43));
        out
    }

    /// The pairs of bits at neighbouring positions, whose products the level above the leaves holds. Those under the
    /// first value of its pair come first.
    fn products(&self) -> Vec<[usize; 2]> {
        let mut bit = vec![None; 1 << self.dealer().depth];
        self.positions().iter().enumerate().for_each(|(b, &p)| bit[p] = Some(b));
        let side = |s| bit.chunks(2).skip(s).step_by(2).filter_map(|x| Some([x[0]?, x[1]?]));
        side(0).chain(side(1)).collect()
    }

    /// The bits at even positions, those at odd positions, and the products.
    fn unknowns(&self) -> [usize; 3] {
        let odd = self.positions().iter().filter(|&p| p & 1 == 1).count();
        [self.positions().len() - odd, odd, self.products().len()]
    }

    /// Steps 4 to 6 for the last pair of the list and for the one that ends the level before.
    fn pairs(&self, i: usize) -> Pairs {
        let (x, d, shown) = (self.record, self.dealer(), self.resume(1, i));
        let mut s = hash::oracle("seed-engine/coin", &[&x.rid(), &[2], &shown.coins[1]]);
        let chi = std::iter::repeat_with(|| K::draw(&mut s).0).filter(|c| *c != [u64::MAX; 4]);
        let bases: Vec<_> = chi.take(9).map(|c| K::GENERATOR.power(&c)).collect();
        let (weights, mut powers) = (x.weights(self.me, &shown.coins[0]), Vec::new());
        for l in 0..weights[0].len() {
            let base = (0..23).rev().fold(K::ONE, |y, b| {
                (0..9).filter(|&t| weights[t][l] >> b & 1 == 1).fold(y.square(), |y, t| y.times(&bases[t]))
            });
            powers.extend(gamma(&base));
        }
        bases.iter().for_each(|w| powers.extend(gamma(&w.inverse())));
        let doubled =
            |w: &K| std::iter::successors(Some(power(&w.inverse(), Q)), |y| Some(y.square())).take(43);
        bases.iter().for_each(|w| powers.extend(doubled(w)));
        let (list, mut h, mut coins) =
            (&shown.message[x.plan.sent_at(d.list, self.me)], shown.view, Vec::new());
        for (number, part) in (1u16..).zip(list.chunks(64)) {
            let tail = [&shown.view[..], &[self.me as u8], &number.to_le_bytes(), &h, part];
            let mut s = hash::oracle("seed-engine/link", &tail);
            s.squeeze(&mut h);
            coins.push(K::draw(&mut s));
        }
        assert_eq!(coins.len(), d.depth * (d.depth + 1) / 2);
        // The level with k rounds ends with part number (k + 1)(k + 2) / 2, counted from 1.
        let ends = [d.depth - 1, d.depth - 2].map(|k| (k, (k + 1) * (k + 2) / 2 - 1));
        let ([last, before], at) = (ends.map(|(k, end)| eq(&coins[end - k..end])), self.positions());
        powers.iter_mut().for_each(|w| *w = w.plus(&K::ONE));
        let scaled =
            |eq: &[K], by| powers.iter().zip(&at).map(|(w, p)| w.times(&eq[p / by])).collect::<Vec<_>>();
        let product = |&[a, b]: &[usize; 2]| powers[a].times(&powers[b]).times(&before[at[a] / 4]);
        let factors = [scaled(&last, 2), scaled(&before, 4), self.products().iter().map(product).collect()];
        Pairs { factors, listed: ends.map(|x| [0, 32].map(|from| K::decode(&list[64 * x.1 + from..]))) }
    }

    /// Hands on what each of this many resumptions on the second coin shows, less what the recorded run has shown.
    fn gaps(&self, count: usize, mut take: impl FnMut(usize, Pairs)) {
        let first = self.pairs(0);
        for part in (1..=count).collect::<Vec<_>>().chunks(8) {
            for (i, mut x) in part.iter().zip(each(part, |&i| self.pairs(i))) {
                let all = x.factors.iter_mut().flatten().chain(x.listed.as_flattened_mut());
                let old = first.factors.iter().flatten().chain(first.listed.as_flattened());
                all.zip(old).for_each(|(a, b)| *a = a.plus(b));
                take(i - 1, x);
            }
        }
    }

    fn numbers(&self, bits: &[bool]) -> Vec<u32> {
        let word = |bits: &[bool]| bits.iter().rev().fold(0, |b, x| 2 * b + *x as u32);
        bits[..23 * self.count()].chunks(23).map(word).map(|b| b - (b >> 10)).collect()
    }

    /// The numbers from the last pairs of this many resumptions, if these fix all bits.
    fn by_last_pair(&self, count: usize) -> Found {
        let (at, [even, odd, _]) = (self.positions(), self.unknowns());
        let mut systems = [even, odd].map(|n| System::new(n, count));
        self.gaps(count, |i, x| {
            for side in 0..2 {
                let here: Vec<_> =
                    (0..at.len()).filter(|&b| at[b] & 1 == side).map(|b| x.factors[0][b]).collect();
                systems[side].put(i, &here, &x.listed[0][side]);
            }
        });
        let [even, odd] = systems.map(System::solve);
        let mut sides = [even?.into_iter(), odd?.into_iter()];
        Some(self.numbers(&at.iter().map(|p| sides[p & 1].next().unwrap()).collect::<Vec<_>>()))
    }

    /// The same from both pairs, with the products as further unknowns. These come first, then the bits at even
    /// positions, and the rows of the earlier pair come first, so that many steps of the solver skip many rows.
    fn by_two_pairs(&self, count: usize) -> Found {
        let (at, products, [even, odd, more]) = (self.positions(), self.products(), self.unknowns());
        let mut next = [more.., more + even..];
        let column: Vec<_> = at.iter().map(|p| next[p & 1].next().unwrap()).collect();
        let mut system = System::new(more + even + odd, 4 * count);
        self.gaps(count, |i, x| {
            for (level, side) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
                let mut row = vec![K::ZERO; more + even + odd];
                let here = |b: &usize| at[*b] >> level & 1 == side;
                (0..at.len()).filter(here).for_each(|b| row[column[b]] = x.factors[level][b]);
                (0..level * more).filter(|&m| here(&products[m][0])).for_each(|m| row[m] = x.factors[2][m]);
                system.put((2 * (1 - level) + side) * count + i, &row, &x.listed[level][side]);
            }
        });
        let all = system.solve()?;
        Some(self.numbers(&column.iter().map(|&c| all[c]).collect::<Vec<_>>()))
    }

    /// The numbers in each of the three ways, at the least count of resumptions that gives as many equations as
    /// unknowns, with a line that counts how many meet the true ones. It also gives the notes.
    pub fn three_ways(&self, store: &[u8]) -> (String, [Found; 3], Vec<Vec<u32>>) {
        let (n, [even, odd, more], truth) = (self.count(), self.unknowns(), self.truth(read(store)));
        let counts = [n.div_ceil(9), even.max(odd).div_ceil(256), (even + odd + more).div_ceil(1024)];
        let notes = self.notes(counts[0]);
        let found =
            [residues::solve(notes.clone()), self.by_last_pair(counts[1]), self.by_two_pairs(counts[2])];
        let right = found.each_ref().map(|x| x.iter().flatten().zip(&truth).filter(|y| y.0 == y.1).count());
        let sizes = format!("{n} numbers, {even} and {odd} bits, {more} products");
        (format!("{sizes}. Resumptions {counts:?}, numbers right {right:?}"), found, notes)
    }

    /// The judge: the true numbers, from the keys of the dealer.
    fn truth(&self, keys: Keys) -> Vec<u32> {
        let run = self.record.drawn(keys);
        self.wires().iter().flat_map(|&w| run.known_residues(w).to_vec()).collect()
    }

    /// The judge: how many equations from four resumptions on each coin hold on the true values.
    pub fn holding(&self, store: &[u8]) -> String {
        let (v, q) = (self.truth(read(store)), Q as u64);
        let sum = |row: &[u32]| v.iter().zip(row).map(|(a, b)| *a as u64 * *b as u64).sum::<u64>();
        let notes = self.notes(4).iter().filter(|row| sum(row) % q == row[v.len()] as u64).count();
        let nu = self.record.drawn(read(store)).known_residues(self.dealer().nu.0).to_vec();
        let larger = |x: &u32| bits_of((x + x / 1023).min((1 << 23) - 1) as u64, 23);
        let mut bits: Vec<_> = v.iter().chain(&nu).flat_map(larger).collect();
        for (row, nu) in self.record.weights(self.me, &self.resume(1, 0).coins[0]).iter().zip(&nu) {
            let (z, nu) = (sum(row), *nu as u64);
            bits.extend(bits_of((z + q - (z + q - nu) % q - nu) / q, 43));
        }
        let (at, mut pairs) = (self.positions(), 0);
        self.gaps(4, |_, x| {
            for side in 0..2 {
                let set = (0..at.len()).filter(|&b| at[b] & 1 == side && bits[b]);
                pairs += (set.fold(K::ZERO, |s, b| s.plus(&x.factors[0][b])) == x.listed[0][side]) as usize;
            }
        });
        let form = if self.record.plan.guards() == 0 { "plain" } else { "sealed" };
        format!("{form}: {notes} of 36 notes and {pairs} of 8 values of last pairs hold")
    }
}
