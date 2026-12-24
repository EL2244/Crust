//! Lists of Frazil for large groups by hand, on any row. Hand::new deals key, batches and pair keys. The coordinator and the
//! cheaters read only messages and the state of the cheaters. The functions named judge read true values.
#![allow(dead_code)]
use crate::common::World;
use frazil_large::coordinator::{Kept, entry, xor};
use frazil_large::profile::{Profile, first_cell};
use frazil_large::stock::{Attempt, E, Kit};
use frazil_large::view::{self, LIST, NUMBER, Name, POINT, Picked};
use frazil_large::{Approval, ideal, rule};
use harness::{Meter, seed::Seeds};
use large_engine::base::{Bit, Q, Wide};
use large_engine::hash::{self, Digest};
use large_engine::points::{self, Element};
use mldsa::{Poly, ring};
use moulin_core::pick::OffsetTable;
use seed_engine::{k::K, wire};

pub type Challenge = [i64; 256];

/// The first T holders sign, and up to f of them cheat.
pub struct Hand {
    pub w: World,
    pub p: Profile,
    /// The rules that honest parties leave out.
    pub rules: u64,
    pub signers: Vec<usize>,
    pub cheaters: Vec<usize>,
    pub honest: Vec<usize>,
    pub table: OffsetTable,
}

/// An attempt and a kit, with what the cheaters hold of them and the places of the true values for the judge.
pub struct Items {
    pub names: [Name; 2],
    pub kept: Kept,
    pub own: Vec<(Attempt, Kit)>,
    batches: usize,
}

/// A list after Number. Points and MACs are what lies under the wraps, if these have opened.
pub struct Run {
    pub name: Name,
    pub picks: Vec<Picked>,
    pub d: Digest,
    pub keys: Vec<u8>,
    pub points: Vec<Vec<Element>>,
    pub macs: Vec<Vec<u8>>,
}

pub fn embed(x: &Element) -> K {
    K::embed(E, (0..8).fold(0, |s, c| s | (x[c] as u8) << c))
}

impl Hand {
    /// The cheaters release in any case.
    pub fn new(p: &Profile, rules: u64, cheaters: &[usize], seed: u64) -> Hand {
        let mut w = World::ideal(p, Seeds::Run(seed), (rules, 0));
        cheaters.iter().for_each(|&j| w.parties[j].leave_out((rules | rule::TRUE, 0)));
        let (signers, table): (Vec<_>, _) = ((0..p.t).collect(), view::offsets(w.parties[0].group()));
        let honest = signers.iter().copied().filter(|j| !cheaters.contains(j)).collect();
        Hand { w, p: *p, rules, signers, cheaters: cheaters.to_vec(), honest, table }
    }

    /// The next attempt and kit. Two batches run if none is left.
    pub fn draw(&mut self) -> Items {
        if self.w.coordinator.free().contains(&0) {
            self.w.discard();
            self.w.sizes = [2 * self.p.values(); 2];
            [false, true]
                .iter()
                .for_each(|kits| self.w.batch(&mut Meter::new(self.p.terms.n), *kits).unwrap());
        }
        let (attempt, kept, kit) = self.w.coordinator.draw();
        let held = |&j: &usize| {
            let x = &self.w.parties[j];
            (x.attempt(&attempt).unwrap().clone(), x.kit(&kit).unwrap().clone())
        };
        let (own, batches) = (self.cheaters.iter().map(held).collect(), self.w.clear.len().saturating_sub(2));
        Items { names: [attempt, kit], kept, own, batches }
    }

    pub fn send(&mut self, message: &dyn Fn(usize) -> Vec<u8>) -> Option<Vec<Vec<u8>>> {
        let all: Vec<_> = (0..self.p.t).map(|j| self.w.parties[j].sign(None, &message(j))).collect();
        all.into_iter().map(Result::ok).collect()
    }

    pub fn mu(&self, ctx: &[u8]) -> Digest {
        mldsa::hash::mu(self.w.parties[0].group().tr(), ctx, b"message").unwrap()
    }

    /// List and Number on the true coin. Each signer approves the message under its own context. The coordinator
    /// takes the view of the cheaters. It gives d_1 and the coin too.
    pub fn start(
        &mut self,
        at: &[&Items],
        ctx: &dyn Fn(usize) -> &'static [u8],
    ) -> Option<(Run, Digest, Vec<u8>)> {
        let (group, set, t) = (self.w.parties[0].group().clone(), self.p.put_set(&self.signers), self.p.t);
        let (name, skip, n) = (at[0].names[0], !self.p.chain as usize, at.len());
        let names: Vec<u8> = at.iter().flat_map(|x| x.names).skip(skip).flat_map(|x| x.bytes(8)).collect();
        let list = entry(LIST, &name, &[&names, &set]);
        let approval = |j| Approval::new(&group, &self.signers, ctx(j), b"message");
        let sent: Vec<_> = (0..t).map(|j| self.w.parties[j].sign(approval(j), &list).unwrap()).collect();
        let (coin, mu) = (xor(&sent, 0, 32), self.mu(ctx(self.cheaters[0])));
        let named: Vec<_> = at.iter().map(|x| (x.kept.d, x.names[1])).collect();
        let read = if self.rules & rule::MU == 0 { mu } else { [0; 64] };
        let first = view::list(&group, &set, &read, &name, &named);
        let mut tails = self.send(&|_| entry(NUMBER, &name, &[&coin]))?;
        let pick = |i: usize| view::picked((&group, &self.table), (&mu, &coin, &first), i, &at[i].kept.w);
        let picks: Vec<_> = (0..n).map(pick).collect::<Option<_>>()?;
        let d = view::number(&first, &coin, &picks[..n * (self.rules & rule::CHALLENGE == 0) as usize]);
        let keys = xor(&tails, 0, 32 * t);
        (0..t).for_each(|j| view::wrap(&d, j, &keys[32 * j..][..32], &mut tails[j][32 * t..]));
        let point = |i: usize| tails.iter().map(|x| view::take_point(&x[32 * t + POINT * i..])).collect();
        let macs = tails.iter().map(|x| x[32 * t + POINT * n..].to_vec()).collect();
        Some((Run { name, picks, d, keys, points: (0..n).map(point).collect(), macs }, first, coin))
    }

    /// The points at all signers, and the value in slot 0, of the polynomial through these nodes. The node T stands for
    /// slot 0.
    pub fn through(&self, nodes: &[usize], x: &[Element]) -> (Vec<Element>, Element) {
        let place = |&j: &usize| if j == self.p.t { [0; 8] } else { self.p.terms.point::<Wide>(j) };
        let at: Vec<_> = (0..=self.p.t).map(|j| place(&j)).collect();
        let weights = points::lagrange::<Wide>(&nodes.iter().map(place).collect::<Vec<_>>(), &at);
        let mut all: Vec<_> = weights.chunks(nodes.len()).map(|w| view::combine(w, x)).collect();
        let value = all.pop().unwrap();
        (all, value)
    }

    /// What keeper g is given: the points of the other keepers, and the sum of the MACs of those in from. A cheater
    /// makes its MAC on the point that the list shows, and an honest MAC is the one that was sent.
    pub fn tail(&self, run: &Run, g: usize, shown: &[Vec<Element>], from: &[usize]) -> Vec<u8> {
        let put = |j: usize| shown.iter().flat_map(|x| view::put_point(&x[j])).collect::<Vec<_>>();
        let mac = |&j: &usize| {
            if !self.cheaters.contains(&j) {
                return run.macs[j][32 * (g - (j < g) as usize)..][..32].to_vec();
            }
            let (share, layer) = self.w.parties[j].secrets();
            let parts: [&[u8]; 4] = [share.group().kid(), &run.d, &[j as u8, g as u8], &put(j)];
            hash::short(&layer[g], "frazil-large/mac", &parts).to_vec()
        };
        let macs: Vec<_> = from.iter().filter(|&&j| j != g).map(mac).collect();
        view::given(&self.p, g).into_iter().flat_map(put).chain(xor(&macs, 0, 32)).collect()
    }

    /// The points under the locks of a position, if all are residues. The bodies start with their terms.
    pub fn unlock(&self, d: &Digest, i: usize, bodies: &[Vec<u8>], keys: &[u8]) -> Option<Vec<Vec<u32>>> {
        self.unlock_each(&|_| *d, i, bodies, keys)
    }

    /// The same under the digest of each signer.
    pub fn unlock_each(
        &self,
        d: &dyn Fn(usize) -> Digest,
        i: usize,
        bodies: &[Vec<u8>],
        keys: &[u8],
    ) -> Option<Vec<Vec<u32>>> {
        let one = |j: usize| {
            let mut b = bodies[j][bodies[j].len() - 23 * self.p.bundles() / 8..].to_vec();
            view::lock(&d(j), i, j, &keys[32 * j..][..32], &mut b);
            wire::take_residues(&b, self.p.bundles()).ok().map(|x| x.to_vec())
        };
        (0..self.p.t).map(one).collect()
    }

    /// The weights, at these places, of the points of these holders and of the slots from number first on.
    fn weights(&self, holders: &[usize], first: usize, at: &[Element]) -> Vec<Vec<u32>> {
        let mut nodes = view::nodes::<Q>(&self.p, holders);
        nodes.extend((first..self.p.terms.slots).map(|s| self.p.terms.slot::<Q>(s)));
        let all = points::lagrange::<Q>(&nodes, at);
        all.chunks(nodes.len()).map(|w| w.iter().map(|x| x[0] as u32).collect()).collect()
    }

    /// The values at these places of the bundles through the points of f + kappa_z holders and the empty slots.
    pub fn bundles(&self, holders: &[usize], z: &[&Vec<u32>], at: &[Element]) -> Vec<Vec<u32>> {
        let sum =
            |w: &Vec<u32>, t: usize| z.iter().zip(w).fold(0, |s, (x, y)| ring::add(s, ring::mul(x[t], *y)));
        let one = |w: &Vec<u32>| (0..self.p.bundles()).map(|t| sum(w, t)).collect();
        self.weights(holders, self.p.turns(), at).iter().map(one).collect()
    }

    /// The points of a cheater on the bundles of c s_1, from its stored turns.
    pub fn times(&self, j: usize, c: &Challenge) -> Vec<u32> {
        let (turns, all, each) =
            (self.p.turns(), &self.w.parties[j].secrets().0.points().turns.data, self.p.bundles() / 5);
        let term = |t: usize, e: usize| {
            let (back, a) = (e / turns, t % each);
            let x = all[5 * each * (e % turns) + t - a + (a + each - back) % each];
            ring::mul(x, ring::from_signed(if a < back { -c[e] } else { c[e] } as i32))
        };
        let one = |t| (0..256).filter(|&e| c[e] != 0).fold(0, |s, e| ring::add(s, term(t, e)));
        (0..5 * each).map(one).collect()
    }

    /// The response of the cheaters on a challenge.
    pub fn own_response(&self, x: &Items, c: &Challenge) -> Vec<Vec<u32>> {
        let one = |(&j, own): (&usize, &(Attempt, Kit))| {
            self.times(j, c).iter().zip(&own.0.mu).map(|(a, b)| ring::add(*a, *b)).collect()
        };
        self.cheaters.iter().zip(&x.own).map(one).collect()
    }

    /// Equations on each polynomial of s_1 from the point of holder j on the bundles of c s_1.
    pub fn equations(&self, j: usize, c: &Challenge, point: &[u32], m: &mut [Vec<(Vec<u32>, u32)>; 5]) {
        let (f, turns, each) = (self.cheaters.len(), self.p.turns(), self.p.bundles() / 5);
        let w = self.weights(&self.cheaters, 0, &[self.p.terms.point::<Q>(j)]).remove(0);
        let own: Vec<_> = self.cheaters.iter().map(|&i| self.times(i, c)).collect();
        let factor =
            |r: usize, x: usize| ring::from_signed(if x <= r { c[r - x] } else { -c[256 + r - x] } as i32);
        for t in 0..5 * each {
            let entry = |x| {
                (0..turns)
                    .fold(0, |s, k| ring::add(s, ring::mul(w[f + k], factor(turns * (t % each) + k, x))))
            };
            let known = (0..f).fold(0, |s, i| ring::add(s, ring::mul(w[i], own[i][t])));
            m[t / each].push(((0..256).map(entry).collect(), ring::sub(point[t], known)));
        }
    }

    /// Whether these equations give a key that signs a new message under the stock verifiers.
    pub fn forges(&self, m: &[Vec<(Vec<u32>, u32)>; 5]) -> bool {
        let solve = |rows: &Vec<(Vec<u32>, u32)>| {
            let (a, b): (Vec<_>, Vec<_>) = rows.iter().cloned().unzip();
            if a.len() < 256 { None } else { attacks_frazil::solve(a, b) }
        };
        m.iter().map(solve).collect::<Option<Vec<_>>>().is_some_and(|s| self.signs(&s.concat()))
    }

    /// Whether this s_1 signs a new message under the stock verifiers.
    pub fn signs(&self, s: &[u32]) -> bool {
        let group = self.w.parties[0].group();
        let t = wire::take_residues(&group.encode()[165..], 1536).unwrap();
        let t: [Poly; 6] = t.as_chunks().0.try_into().unwrap();
        attacks_frazil::forges(group.pk(), &t, s)
    }

    /// The judge: the true number of a position, and whether its verdict is a refusal.
    pub fn judge_number(&self, x: &Items, picked: &Picked) -> (u64, bool) {
        let (u, kit) = (
            &self.w.clear[x.batches].u[x.names[0].index],
            &self.w.clear[x.batches + 1].kits[x.names[1].index],
        );
        let number = ideal::number(&picked.pick.c, &picked.pick.cc, u, self.w.secret.as_ref().unwrap());
        let d = number.wrapping_add(kit.0);
        (d, kit.1[first_cell(d)] == 0)
    }

    /// The judge: whether the points of the honest signers lie on the bundles of mu + c s_1.
    pub fn judge_response(&self, x: &Items, c: &Challenge, z: &[Vec<u32>]) -> bool {
        self.judge_beside(x, c, z, &self.own_response(x, c))
    }

    /// The same beside these points of the cheaters.
    pub fn judge_beside(&self, x: &Items, c: &Challenge, z: &[Vec<u32>], own: &[Vec<u32>]) -> bool {
        let (s, mu) = (self.w.secret.as_ref().unwrap(), &self.w.clear[x.batches].mu[x.names[0].index]);
        let term = |i: usize, e: usize| {
            c[e] * s[i - i % 256 + (i + 256 - e) % 256] * if e > i % 256 { -1 } else { 1 }
        };
        let want = |i: usize| ring::add(mu[i], ring::reduce_signed((0..256).map(|e| term(i, e)).sum()));
        let turns = self.p.turns();
        let slots: Vec<_> = (0..turns).map(|s| self.p.terms.slot::<Q>(s)).collect();
        let holders = [&self.cheaters[..], &self.honest[..turns]].concat();
        let from: Vec<_> = own.iter().chain(self.honest[..turns].iter().map(|&j| &z[j])).collect();
        let values = self.bundles(&holders, &from, &slots);
        (0..1280).all(|i| values[i % turns][i / turns] == want(i))
    }

    /// The weight of signer j over K, and the weights at j of slot 0 and of the points of the cheaters.
    pub fn over_k(&self, j: usize) -> (K, Vec<K>) {
        let mut nodes = vec![[0; 8]];
        nodes.extend(view::nodes::<Bit>(&self.p, &self.cheaters));
        let by = points::lagrange::<Bit>(&nodes, &[self.p.terms.point::<Bit>(j)]);
        (embed(&view::weights::<Bit>(&self.p, &self.signers, j, 1)[0]), by.iter().map(embed).collect())
    }
}
