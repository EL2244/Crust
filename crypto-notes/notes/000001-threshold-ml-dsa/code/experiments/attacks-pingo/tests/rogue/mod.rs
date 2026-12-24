//! A table of five signers in the plain form of Pingo, on a dealt key and the real engine. Honest signers run the crate.
//! The coordinator and the corrupt signers run the code below, which follows section 9 of the specification, makes no
//! test and lets a play choose what they send. Honest keys reach only honest steps and the functions named judge.
#![allow(dead_code, clippy::type_complexity)]
#[path = "../../../../glaze/shared/tests/common/keys.rs"]
mod keys;
use attacks_pingo::plain::{approval, read_proof, score};
use glaze::draw::Draw;
use harness::seed::Seeds;
use mldsa::{Poly, ring};
use pingo::Abort;
use pingo::engine::{Coins, Layout, Relay, Replies};
use pingo::field::Fe;
use pingo::hash::{self, Digest, number};
use pingo::key::{Group, Key};
use pingo::lab::Cheat;
use pingo::latent::{self, Fixed};
use pingo::names::{self, HASH, KAPPA_SIZES, SD};
use pingo::params::{self, DIM, Derived, ENDS, ENTRIES, FOLD, KAPPA, LEAF, SIZES, at, centre};
use pingo::relation::lab::{self, Dropped};
use pingo::relation::{self, Statement, Witness};
use pingo::session::Pool;
use pingo::steer::{self, Pick};
use pingo::wire::{self, Reader};
use pingo::{nonce, seeds, stream, tree};
use std::sync::Arc;

pub const MESSAGE: &[u8] = b"approved";

/// The keys of the first five parties of a row.
pub fn dealt(n: usize, active: usize) -> Vec<Arc<Key>> {
    let (row, set) = (params::row(5, n, active).unwrap(), [0, 1, 2, 3, 4]);
    (0..8).find_map(|s| keys::deal(&row, &set, &Seeds::Fixed("rogue").get("deal", 0, s)).ok()).unwrap().1
}

/// What a corrupt signer fixes before the toss.
#[derive(Clone, Copy, Default)]
pub struct Plan {
    /// It claims kappa = 0.
    pub no_kappa: bool,
    /// Each odd leaf holds minus the direction of the leaf before it, with the same u.
    pub mirrored: bool,
}

/// A corrupt signer.
pub struct Rogue {
    pub key: Arc<Key>,
    plan: Plan,
    /// For each own block its directions, salts and tree.
    early: Vec<Option<(Vec<Fixed>, Vec<[u8; 32]>, Vec<Digest>)>>,
}

/// What a corrupt signer knows of one attempt, once it has the challenge.
#[derive(Clone)]
pub struct Attempt {
    pub d: Derived,
    pub c: [i64; 256],
    pub matrix: Vec<i32>,
    pub shift: u64,
    pub a: [i64; DIM],
    pub u: u64,
    pub kappa: [i64; KAPPA],
    pub sums: [u16; 13],
    /// The leaf that it opens.
    pub leaf: usize,
}

impl Attempt {
    /// The shell of the rank.
    pub fn shell(&self) -> usize {
        latent::shell((self.u + self.shift) & 0xffff_ffff)
    }

    /// The product of (R7).
    pub fn product(&self) -> i128 {
        let mut whole = [0; 256];
        whole[..KAPPA].copy_from_slice(&self.kappa);
        (1..KAPPA).for_each(|t| whole[256 - t] = -self.kappa[t]);
        let mut k = glaze::ring::mul_sparse(&self.c, &whole).to_vec();
        k.push((self.d.b * self.d.b - k.iter().map(|v| v * v).sum::<i64>()).isqrt());
        let row = |i: usize| (0..DIM).map(|j| self.matrix[i * DIM + j] as i64 * self.a[j]).sum::<i64>();
        (0..DIM).filter(|&i| k[i] != 0).map(|i| k[i] as i128 * row(i) as i128).sum()
    }

    /// The highest score that (R8) and (R9) allow at this radius.
    pub fn top(&self, radius: i64) -> i64 {
        ((self.d.tolerance - self.d.half - radius as i128 * self.product()) >> 63) as i64
    }

    /// The least and the highest lawful score, each with its radius: 0 or the end of the shell.
    pub fn lawful(&self) -> [(i64, i64); 2] {
        let (end, up) = (ENDS[self.shell()], self.product() < 0);
        let (low, high) = if up { (0, end) } else { (end, 0) };
        let least = -((self.d.tolerance + self.d.half + low as i128 * self.product()) >> 63);
        [(least as i64, low), (self.top(high), high)]
    }

    /// The value that is sent for a score.
    pub fn sent(&self, score: i64) -> u16 {
        (score - seeds::mask_of(&self.sums) as i64).rem_euclid(8192) as u16
    }

    /// The entries that the crate forms for a score and radius in the true shell, true or not.
    pub fn entries(&self, score: i64, radius: i64) -> Vec<i128> {
        let st = Statement {
            name: &[],
            c: &self.c,
            rotation: &self.matrix,
            shift: self.shift,
            sent: self.sent(score),
        };
        let (a, u, kappa, sums) = (&self.a, self.u, &self.kappa, &self.sums);
        relation::entries(&self.d, st, Witness { a, u, shell: self.shell(), radius, kappa, score, sums }).0
    }
}

/// What a corrupt signer claims in a call: the attempt as it opens it, the sent score and the entries. The entries may
/// read the masks of the later entries.
pub struct Claim {
    pub on: Attempt,
    pub sent: u16,
    pub entries: Box<dyn Fn(&[i128]) -> Vec<i128>>,
}

impl Claim {
    /// A score with fixed entries.
    pub fn new(on: &Attempt, score: i64, entries: Vec<i128>) -> Claim {
        Claim { on: on.clone(), sent: on.sent(score), entries: Box::new(move |_| entries.clone()) }
    }

    /// The highest lawful score.
    pub fn best(on: &Attempt) -> Claim {
        let (score, radius) = on.lawful()[1];
        Claim::new(on, score, on.entries(score, radius))
    }
}

/// A pool.
pub struct Table {
    pub keys: Vec<Arc<Key>>,
    pub g: Arc<Group>,
    pub layout: Layout,
    pub seeds: Seeds,
    pub number: u64,
    pub off: Dropped,
    pub pools: Vec<Option<Pool>>,
    pub rogues: Vec<Option<Rogue>>,
    pub pid: Digest,
    pub coins: Coins,
    pub roots: Vec<Vec<u8>>,
    pub lst: Digest,
    pub points: Vec<Fe>,
    pub tr: Digest,
    /// Whether the corrupt side takes each sum as key and blind of one hidden piece, and divides by 1 + Delta.
    pub divides: bool,
}

/// A block after Score.
pub struct Block {
    pub b: usize,
    pub ct: Digest,
    pub picks: Vec<Option<Box<Pick>>>,
    /// The replies of the honest active signers, by slot.
    pub scores: Vec<Option<Vec<u8>>>,
    nonces: Vec<Vec<Vec<Poly>>>,
}

impl Rogue {
    fn draws(&self, pid: &Digest, b: usize, step: u8) -> Draw {
        Draw::new("rogue", &[pid, &number(b), &number(self.key.place()), &[step]])
    }

    fn kappa(&self, turn: usize) -> [i64; KAPPA] {
        if self.plan.no_kappa { [0; KAPPA] } else { self.key.turns[turn].as_ref().unwrap().kappa_half() }
    }

    fn leaf(&self, pid: &Digest, b: usize, f: &Fixed) -> Vec<i128> {
        let mask = self.key.seeds.known(
            "pingo/early",
            &names::input(pid, &[b, self.key.place()]),
            &SIZES[..LEAF],
            0,
        );
        let plain = f.a.iter().map(|&x| x as i128).chain([f.u as i128 - centre(at::U)]);
        plain.zip(&mask.ints).map(|(x, m)| x + m).collect()
    }

    /// The message of Roots.
    fn roots(&mut self, pid: &Digest, layout: Layout) -> Vec<u8> {
        let (d, p, mut out) = (self.key.group().d, self.key.place(), Vec::new());
        for turn in (0..names::turns(&d.row, layout)).filter(|&t| names::slot(&d.row, t, p).is_some()) {
            let mask = self.key.seeds.known("pingo/kappa", &names::input(pid, &[turn, p]), &KAPPA_SIZES, 0);
            let masked: Vec<i128> =
                self.kappa(turn).iter().zip(&mask.ints).map(|(&k, m)| k as i128 + m).collect();
            wire::pack_masked(&masked, &KAPPA_SIZES, d.extra, &mut out);
        }
        for b in 0..layout.blocks {
            let early = names::slot(&d.row, b % d.row.turns(), p).map(|_| {
                let (mut r, name) = (self.draws(pid, b, 4), names::input(pid, &[b, p]));
                let mut fixed: Vec<Fixed> = (0..layout.attempts).map(|_| latent::fix(&mut r)).collect();
                for k in (1..layout.attempts).step_by(2).filter(|_| self.plan.mirrored) {
                    let f = &fixed[k - 1];
                    fixed[k] = Fixed {
                        direction: f.direction.iter().map(|x| -x).collect(),
                        a: f.a.map(|x| -x),
                        u: f.u,
                    };
                }
                let salts: Vec<[u8; 32]> = fixed.iter().map(|_| r.key()).collect();
                let leaf = |k: usize| names::leaf(&name, k, &salts[k], &self.leaf(pid, b, &fixed[k]));
                let nodes = tree::build(&name, &(0..layout.attempts).map(leaf).collect::<Vec<_>>());
                out.extend(nodes[1]);
                (fixed, salts, nodes)
            });
            self.early.push(early);
        }
        out
    }
}

/// The value at x of a polynomial with these coefficients.
pub fn value(coefficients: &[Fe], x: usize) -> Fe {
    coefficients.iter().rev().fold(Fe::ZERO, |s, &c| s * Fe::small(x as u64) + c)
}

/// The coefficients of the polynomial of least degree through these points.
pub fn through(points: &[(usize, Fe)]) -> Vec<Fe> {
    let mut out = vec![Fe::ZERO; points.len()];
    for &(x, y) in points {
        let (mut basis, mut below) = (vec![Fe::ONE], Fe::ONE);
        for &(other, _) in points.iter().filter(|p| p.0 != x) {
            basis.insert(0, Fe::ZERO);
            (0..basis.len() - 1).for_each(|i| basis[i] = basis[i] - basis[i + 1] * Fe::small(other as u64));
            below = below * Fe::signed(x as i128 - other as i128);
        }
        let weight = y * below.inverse();
        out.iter_mut().zip(basis).for_each(|(o, b)| *o = *o + weight * b);
    }
    out
}

pub fn encode(values: &[Fe]) -> Vec<u8> {
    values.iter().flat_map(Fe::encode).collect()
}

impl Table {
    /// Name, with these places corrupt. Honest signers leave out the equations that off names.
    pub fn named(
        keys: &[Arc<Key>],
        layout: Layout,
        number: u64,
        corrupt: &[(usize, Plan)],
        off: u64,
    ) -> (Table, Vec<u8>) {
        let (g, seeds, off) =
            (keys[0].group().clone(), Seeds::Fixed("table"), Dropped { equations: off, late: false });
        let request = names::request(keys[0].set(), layout);
        let name = |k: &Arc<Key>| {
            Pool::name(k.clone(), &request, layout, &seeds.get("name", k.place(), number)).unwrap()
        };
        let (mut pools, list): (Vec<_>, Vec<_>) = keys.iter().map(name).map(|x| (Some(x.0), x.1)).unzip();
        pools.iter_mut().flatten().for_each(|x| x.cheat(Cheat { off, ..Cheat::default() }));
        let rogue = |p: usize| corrupt.iter().find(|c| c.0 == p).map(|c| c.1);
        let rogue = |p: usize| rogue(p).map(|plan| Rogue { key: keys[p].clone(), plan, early: Vec::new() });
        let (list, coins) = (list.concat(), Coins { masked: Vec::new(), digest: [0; 64] });
        let (pid, rogues) = (names::pool(&g.kid, &request, &list), (0..5).map(rogue).collect());
        let (keys, roots, points, lst, tr) = (keys.to_vec(), Vec::new(), Vec::new(), [0; 64], [0; 64]);
        (
            Table {
                keys,
                g,
                layout,
                seeds,
                number,
                off,
                pools,
                rogues,
                pid,
                coins,
                roots,
                lst,
                points,
                tr,
                divides: false,
            },
            list,
        )
    }

    /// A pool up to the points of the toss. In the engine all signers follow the rules.
    pub fn tossed(
        keys: &[Arc<Key>],
        layout: Layout,
        number: u64,
        corrupt: &[(usize, Plan)],
        off: u64,
    ) -> Table {
        let (mut t, list) = Table::named(keys, layout, number, corrupt, off);
        let mut sent: Vec<_> = t.pools.iter_mut().flatten().map(|x| x.start(&list).unwrap()).collect();
        let mut relay = Relay::new(&t.g.d, &t.pid, layout);
        let last = loop {
            match relay.round(&sent).unwrap() {
                Replies::All(m) => {
                    sent = t.pools.iter_mut().flatten().map(|x| x.coins(&m).unwrap()).collect()
                }
                Replies::Last(each, coins) => break (t.coins = coins, each).1,
            }
        };
        t.toss(&|p, x, fresh| x.roots(&last[p], fresh).unwrap());
        t
    }

    /// Roots, by the given call at honest signers, and Toss.
    pub fn toss(&mut self, roots: &dyn Fn(usize, &mut Pool, &[u8; 32]) -> Vec<u8>) {
        for p in 0..5 {
            let sent = match &mut self.rogues[p] {
                Some(r) => (self.pools[p] = None, r.roots(&self.pid, self.layout)).1,
                None => roots(p, self.pools[p].as_mut().unwrap(), &self.seeds.get("roots", p, self.number)),
            };
            self.roots.push(sent);
        }
        self.lst = names::list(&self.pid, &self.roots);
        for p in 0..5 {
            let others: Vec<u8> = (0..5).filter(|&j| j != p).flat_map(|j| self.roots[j].clone()).collect();
            self.points.push(match (&mut self.pools[p], &self.rogues[p]) {
                (Some(x), _) => Reader::new(&x.toss(&others).unwrap()).field().unwrap(),
                (_, r) => r.as_ref().unwrap().key.seeds.common("pingo/toss", &self.lst),
            });
        }
    }

    /// The true coefficients of the toss.
    pub fn true_toss(&self) -> Vec<Fe> {
        through(&[0, 1, 2].map(|p| (p + 1, self.points[p])))
    }

    /// The tr that these bytes give.
    pub fn turn(&self, coefficients: &[u8]) -> Digest {
        names::turn(&self.lst, &self.coins, coefficients)
    }

    /// Ready on these bytes at all honest signers.
    pub fn ready(&mut self, coefficients: &[u8]) -> Result<(), Abort> {
        self.tr = self.turn(coefficients);
        self.pools.iter_mut().flatten().map(|x| x.ready(coefficients)).fold(Ok(()), Result::and)
    }

    /// A ready pool on the true toss.
    pub fn new(keys: &[Arc<Key>], layout: Layout, number: u64, corrupt: &[(usize, Plan)], off: u64) -> Table {
        let mut t = Table::tossed(keys, layout, number, corrupt, off);
        t.ready(&encode(&t.true_toss())).unwrap();
        t
    }

    pub fn actives(&self, b: usize) -> Vec<usize> {
        self.g.d.row.actives(b % self.g.d.row.turns())
    }

    /// Commit, Reveal and Score at the honest signers.
    pub fn scored(&mut self, b: usize) -> Block {
        let (actives, count, f) = (self.actives(b), self.layout.attempts, self.g.d.row.f);
        let (mut cms, mut sum, mut sds) =
            (Vec::new(), vec![0u32; count * names::CELLS], vec![[0; SD]; actives.len()]);
        let (mut nonces, turn) = (vec![Vec::new(); actives.len()], b % self.g.d.row.turns());
        let bytes = |what, p| self.seeds.get(what, p, (self.number << 16) + b as u64);
        for (a, &p) in actives.iter().enumerate() {
            let (cm, cells) = match (&mut self.pools[p], &self.rogues[p]) {
                (Some(x), _) => {
                    let sent = x.commit(&number(b), &bytes("commit", p)).unwrap();
                    (sent[..64].to_vec(), wire::unpack(&sent[64..], 10, sum.len()).unwrap())
                }
                (_, r) => {
                    let r = r.as_ref().unwrap();
                    let mut draw = r.draws(&self.tr, b, 5);
                    draw.fill(&mut sds[a]);
                    let (cm, mut cells) = names::commit(&names::input(&self.pid, &[b, p]), &sds[a], count);
                    for (k, fixed) in r.early[b].as_ref().unwrap().0.iter().enumerate() {
                        let g = latent::draw(&mut draw, fixed, &latent::twist(&self.tr, b, k, p));
                        let y = nonce::build(
                            &mut draw,
                            &self.g,
                            r.key.turns[turn].as_ref().unwrap(),
                            &g.g[..256],
                        );
                        let mine = &mut cells[k * names::CELLS..(k + 1) * names::CELLS];
                        mine.iter_mut().zip(y.cells.as_flattened()).for_each(|(x, &c)| *x += c as u32);
                        nonces[a].push(y.y[..5].iter().map(glaze::fips::reduce).collect());
                    }
                    (cm.to_vec(), cells)
                }
            };
            cms.extend(cm);
            sum.iter_mut().zip(cells).for_each(|(x, c)| *x = (*x + c) & 1023);
        }
        let mut padded = Vec::new();
        wire::pack(&sum, 10, &mut padded);
        let mu = mldsa::hash::mu(&self.g.public.tr, b"", MESSAGE).unwrap();
        let digest = names::sum(&self.pid, b, &padded);
        let ct = names::content(&self.tr, b, &mu, &cms, &digest);
        let mut gates = Vec::new();
        for p in 0..5 {
            let slot = actives.iter().position(|&x| x == p);
            let request = [&number(b)[..], &cms, if slot.is_some() { &padded } else { &digest }].concat();
            match (&mut self.pools[p], &self.rogues[p], slot) {
                (Some(x), _, _) => {
                    let sent = x.reveal_for(&request, &approval(&self.keys[p], MESSAGE)).unwrap();
                    match slot {
                        Some(a) => sds[a] = sent[..].try_into().unwrap(),
                        None => gates.push((p, sent)),
                    }
                }
                (_, Some(r), None) => {
                    let mut sent = vec![0; 32 * (f + 1)];
                    for (out, &i) in sent.chunks_mut(32).zip(&actives) {
                        let input = names::input(&ct, &[p, i]);
                        stream::one("pingo/gate", &r.key.pairs[i], r.key.pair(i), &input).squeeze(out);
                    }
                    gates.push((p, sent));
                }
                _ => {}
            }
        }
        for (a, &i) in actives.iter().enumerate().filter(|x| x.0 <= f && self.pools[*x.1].is_some()) {
            gates.iter().for_each(|(j, g)| names::cover(&ct, *j, i, &g[32 * a..32 * a + 32], &mut sds[a]));
        }
        let cells = names::open(&self.pid, b, &actives, &cms, &padded, &sds).unwrap();
        let picks = cells.chunks(6).map(|x| steer::steer(&self.g.steering, &mu, x, actives.len())).collect();
        let request = [&number(b)[..], &sds.concat()].concat();
        let send =
            |&p: &usize| self.pools[p].as_mut().map(|x| x.score(&request, &bytes("score", p)).unwrap());
        Block { b, ct, picks, scores: actives.iter().map(send).collect(), nonces }
    }

    /// What the corrupt signer at place p knows of attempt k under a tr, on a challenge, if it opens this leaf.
    pub fn attempt(&self, tr: &Digest, p: usize, b: usize, k: usize, c: &[i64; 256], leaf: usize) -> Attempt {
        let (r, d) = (self.rogues[p].as_ref().unwrap(), self.g.d);
        let (twist, f) = (latent::twist(tr, b, k, p), &r.early[b].as_ref().unwrap().0[leaf]);
        let slot = names::slot(&d.row, b % d.row.turns(), p).unwrap();
        let sums = r.key.seeds.bit_sums(&names::input(&self.pid, &[b]), d.row.active, slot, k + 1)[k];
        let kappa = r.kappa(b % d.row.turns());
        Attempt { d, c: *c, matrix: twist.matrix(), shift: twist.shift, a: f.a, u: f.u, kappa, sums, leaf }
    }

    /// The best score of such an attempt for kappa = 0, within a unit, from the last coordinate of the turned direction.
    pub fn forecast(&self, tr: &Digest, p: usize, b: usize, k: usize) -> i64 {
        let (f, d) = (&self.rogues[p].as_ref().unwrap().early[b].as_ref().unwrap().0[k], self.g.d);
        let twist = latent::twist(tr, b, k, p);
        let last = twist.rotation.apply(&f.a.map(|x| (x as i128) << 64))[DIM - 1] >> 40;
        let end = ENDS[latent::shell((f.u + twist.shift) & 0xffff_ffff)] as i128;
        ((d.tolerance - d.half - end * (d.b as i128 * last).min(0)) >> 63) as i64
    }

    /// The attempts of the corrupt active signers on the pick of attempt k, by slot.
    pub fn attempts(&self, x: &Block, k: usize) -> Vec<Option<Attempt>> {
        let c = &x.picks[k].as_ref().unwrap().c;
        let one = |&p: &usize| self.rogues[p].as_ref().map(|_| self.attempt(&self.tr, p, x.b, k, c, k));
        self.actives(x.b).iter().map(one).collect()
    }

    /// The sum that has opened once the honest signers have scored: coin and honest scores, as the corrupt side reads
    /// it from d, the sent scores and its own masks.
    pub fn opened(&self, x: &Block, k: usize) -> i64 {
        let sent: i64 = x.scores.iter().flatten().map(|s| score(s, k) as i64).sum();
        let (input, actives) = (names::input(&self.pid, &[x.b]), self.actives(x.b));
        let mask = |(a, &p): (usize, &usize)| {
            let sums = self.rogues[p].as_ref()?.key.seeds.bit_sums(&input, actives.len(), a, k + 1);
            Some(seeds::mask_of(&sums[k]) as i64)
        };
        let own: i64 = actives.iter().enumerate().filter_map(mask).sum();
        (self.coins.masked[x.b * self.layout.attempts + k] as i64 + sent - own + 1024).rem_euclid(8192) - 1024
    }

    /// The proof, and its check value, which its maker computes from the values of its masks.
    fn proof(&self, p: usize, x: &Block, k: usize, claim: &Claim) -> (Vec<u8>, Fe) {
        let (r, d, on) = (self.rogues[p].as_ref().unwrap(), &self.g.d, &claim.on);
        let (fixed, salts, nodes) = r.early[x.b].as_ref().unwrap();
        let hash = &x.picks[k].as_ref().unwrap().c_tilde[..HASH];
        let name = names::statement(&names::input(&self.pid, &[x.b, p]), &x.ct, k, hash);
        let st = Statement { name: &name, c: &on.c, rotation: &on.matrix, shift: on.shift, sent: claim.sent };
        let late = r.key.seeds.known("pingo/late", &names::input(&x.ct, &[k, p]), &SIZES[LEAF..], FOLD);
        let entries = (claim.entries)(&late.ints);
        let mut masked = r.leaf(&self.pid, x.b, &fixed[on.leaf]);
        masked.extend((LEAF..ENTRIES).map(|i| entries[i] - centre(i) + late.ints[i - LEAF]));
        // An entry that is too long for its place is cut to the edge of its length, since the message has no more room.
        let mut entries = entries;
        for i in (LEAF..ENTRIES)
            .filter(|&i| !wire::masked_fit(&masked[i..=i], &SIZES[i..=i], d.extra))
            .collect::<Vec<_>>()
        {
            masked[i] = masked[i].signum() * ((1 << (d.bits(SIZES[i]) - 1)) - 1);
            entries[i] = masked[i] + centre(i) - late.ints[i - LEAF];
        }
        let folding = if self.off.equations == 0 {
            relation::prove(d, st, &entries, &on.kappa, &on.sums, &masked, &late.fields)
        } else {
            let (kappa, sums) =
                (on.kappa.map(|v| Fe::signed(v.into())), on.sums.map(|v| Fe::small(v.into())));
            let (entries, masked) = (relation::lift(&entries), relation::lift(&masked));
            lab::prove(d, &st, &entries, &kappa, &sums, &masked, &late.fields, self.off)
        };
        let mut out = [&salts[on.leaf][..], &tree::path(nodes, on.leaf).concat()].concat();
        wire::pack_masked(&masked, &SIZES, d.extra, &mut out);
        let early = r.key.seeds.known("pingo/early", &names::input(&self.pid, &[x.b, p]), &SIZES[..LEAF], 0);
        let (masks, kappa) =
            (relation::lift(&[&early.ints[..], &late.ints].concat()), on.kappa.map(i128::from));
        let (kappa, sums) = (relation::lift(&kappa), on.sums.map(|v| Fe::small(v.into())));
        let value = relation::point(d, st, &masked, &folding, &masks, &late.fields, &kappa, &sums);
        ([out, encode(&folding)].concat(), value)
    }

    /// The reply to Answer of a corrupt signer on a call and its proofs.
    fn answer(&self, p: usize, x: &Block, k: usize, call: &[u8], proofs: &[Vec<u8>]) -> Vec<u8> {
        let (key, d, actives) = (&self.rogues[p].as_ref().unwrap().key, &self.g.d, self.actives(x.b));
        let (turn, hash) = (x.b % d.row.turns(), &call[2..2 + HASH]);
        let ((vw, weights), (c, small)) = (names::view(&x.ct, call, proofs), names::challenge(hash));
        let sums = key.seeds.bit_points(&names::input(&self.pid, &[x.b]), &actives, k);
        let mut delta = Fe::ZERO;
        for (a, &i) in actives.iter().enumerate() {
            let points =
                |label, input: &[u8], sizes: &[u8], fields| key.seeds.points(i, label, input, sizes, fields);
            let (masked, folding) = read_proof(key, self.layout, &proofs[a]);
            let block = names::input(&self.pid, &[x.b, i]);
            let late = points("pingo/late", &names::input(&x.ct, &[k, i]), &SIZES[LEAF..], FOLD);
            let masks = [&points("pingo/early", &block, &SIZES[..LEAF], 0).ints[..], &late.ints].concat();
            let under = points("pingo/kappa", &names::input(&self.pid, &[turn, i]), &KAPPA_SIZES, 0);
            let sent = names::read_roots(d, self.layout, i, &self.roots[i]).unwrap();
            let kappa: Vec<Fe> =
                sent.kappa[turn].iter().zip(&under.ints).map(|(&v, &m)| Fe::signed(v) - m).collect();
            let (twist, name) =
                (latent::twist(&self.tr, x.b, k, i), names::statement(&block, &x.ct, k, hash));
            let (matrix, folding) = (twist.matrix(), folding[..].try_into().unwrap());
            let sent = score(&call[2 + HASH..], a);
            let st = Statement { name: &name, c: &small, rotation: &matrix, shift: twist.shift, sent };
            let point = if self.off.equations == 0 {
                relation::point(d, st, &masked, folding, &masks, &late.fields, &kappa, &sums[a])
            } else {
                let masked = relation::lift(&masked);
                lab::point(d, &st, &masked, folding, &masks, &late.fields, &kappa, &sums[a], self.off)
            };
            delta = delta + weights[a] * point;
        }
        let locks = key.seeds.locks(&vw, &actives[..d.row.f + 1]);
        let part = |m: usize| seeds::lagrange(5)[p] * (locks.keys[m] + locks.blinds[m] * delta);
        let mut parts: Vec<Fe> = (0..d.row.f + 1).map(part).collect();
        for j in (0..5).filter(|&j| j != p) {
            let mut s = stream::one("pingo/pad", &key.pairs[j], key.pair(j), &vw);
            let mut next = || hash::field(&mut s);
            parts.iter_mut().for_each(|v| *v = if j > p { *v + next() } else { *v - next() });
        }
        let mut out = encode(&parts);
        if let Some(a) = actives.iter().position(|&i| i == p) {
            let share = &key.turns[turn].as_ref().unwrap().share;
            let mut z = x.nonces[a][k].clone();
            (0..5).for_each(|l| ring::add_assign(&mut z[l], &ring::multiply(&c, &share[l])));
            for &j in actives.iter().filter(|&&j| j != p) {
                names::shift(&mut stream::one("pingo/mask", &key.pairs[j], key.pair(j), &vw), j > p, &mut z);
            }
            locks.own.iter().for_each(|v| names::shift(&mut names::lock(&vw, p, v), true, &mut z));
            z.iter().for_each(|l| wire::pack(l, 23, &mut out));
        }
        out
    }

    /// Calls attempt k, with the claims of the corrupt active signers by slot. shown gives the scores that the honest
    /// signer at a place is shown at Prove (false) or Answer (true), from the list of the sent ones. It gives the
    /// signature if all honest signers answer, Combine gives one and the stock verifiers accept it.
    pub fn call(
        &mut self,
        x: &Block,
        k: usize,
        claims: &[Option<Claim>],
        shown: &dyn Fn(usize, bool, &mut [u16]),
    ) -> Result<Option<Vec<u8>>, Abort> {
        let (actives, pick, f) = (self.actives(x.b), x.picks[k].as_ref().unwrap(), self.g.d.row.f);
        let sent =
            |a: usize| claims[a].as_ref().map_or_else(|| score(x.scores[a].as_ref().unwrap(), k), |c| c.sent);
        let sent: Vec<u16> = (0..actives.len()).map(sent).collect();
        let list = |p: usize, last: bool| {
            let mut list = sent.clone();
            shown(p, last, &mut list);
            list.iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<u8>>()
        };
        let (mut proofs, mut values) = (Vec::new(), vec![Fe::ZERO; actives.len()]);
        for (a, &p) in actives.iter().enumerate() {
            proofs.push(match &claims[a] {
                Some(claim) => {
                    let (proof, value) = self.proof(p, x, k, claim);
                    (values[a] = value, proof).1
                }
                None => {
                    let request = [&number(x.b)[..], &number(k), &list(p, false)].concat();
                    self.pools[p].as_mut().unwrap().prove(&request)?
                }
            });
        }
        let head = [&number(k)[..], &pick.c_tilde[..HASH]].concat();
        let call = [head.clone(), sent.iter().flat_map(|v| v.to_le_bytes()).collect()].concat();
        let (vw, mut keys, mut z) =
            (names::view(&x.ct, &call, &proofs).0, vec![Fe::ZERO; f + 1], [[0; 256]; 5]);
        for p in 0..5 {
            let others = actives.iter().zip(&proofs).filter(|y| *y.0 != p).flat_map(|y| y.1.clone());
            let request = [number(x.b).to_vec(), head.clone(), list(p, true), others.collect()].concat();
            let reply = match self.pools[p].as_mut() {
                Some(pool) => pool.answer(&request)?,
                None => self.answer(p, x, k, &call, &proofs),
            };
            (0..=f).for_each(|m| keys[m] = keys[m] + Reader::new(&reply[32 * m..]).field().unwrap());
            if actives.contains(&p) {
                let values = wire::unpack(&reply[32 * (f + 1)..], 23, 1280).unwrap();
                z.as_flattened_mut().iter_mut().zip(values).for_each(|(s, v)| *s = ring::add(*s, v));
            }
        }
        if self.divides {
            let weights = names::view(&x.ct, &call, &proofs).1;
            let delta = weights.iter().zip(&values).fold(Fe::ZERO, |s, (&w, &v)| s + w * v);
            (0..=f).for_each(|m| keys[m] = self.divided(&vw, actives[m], m, keys[m], delta));
        }
        (0..=f).for_each(|m| names::shift(&mut names::lock(&vw, actives[m], &keys[m]), false, &mut z));
        let (c, mut sum) = (names::challenge(&pick.c_tilde).0, steer::offset(params::FORMAT, pick));
        for l in 0..5 {
            ring::sub_assign(&mut z[l], &ring::multiply(&c, &self.g.fraction[l]));
            for i in 0..256 {
                sum[l][i] = ring::centre((sum[l][i] + z[l][i] as i64).rem_euclid(params::Q) as u32) as i64;
            }
        }
        let signature = self.g.public.finish(&pick.c_tilde, &sum, &pick.w1);
        Ok(signature.filter(|s| harness::stock::verifies(&self.g.public.pk, b"", MESSAGE, s)))
    }

    /// The key of keeper number m at place i, from the sum toward it and the pieces that the corrupt signers hold.
    fn divided(&self, vw: &Digest, i: usize, m: usize, sum: Fe, delta: Fe) -> Fe {
        let (mut key, mut blind, mut seen) = (Fe::ZERO, Fe::ZERO, std::collections::BTreeSet::new());
        for s in self.rogues.iter().flatten().map(|r| &r.key.seeds) {
            for u in (0..s.sets.len()).filter(|&u| seen.insert(s.sets[u])) {
                let piece = |label| {
                    let mut stream = stream::one(label, &s.seeds[u], s.groups[u], vw);
                    (0..=m).fold(Fe::ZERO, |_, _| hash::field(&mut stream))
                };
                key = if (s.sets[u] >> i) & 1 == 0 { key + piece(seeds::KEY) } else { key };
                blind = blind + piece(seeds::BLIND);
            }
        }
        let hidden = (sum - key - blind * delta) * (Fe::ONE + delta).inverse();
        if self.rogues[i].is_some() { key } else { key + hidden }
    }

    /// The true coin of each attempt, from the fair bits of all set seeds, by section 6 of the specification.
    pub fn judge_coins(&self) -> Vec<u16> {
        let (row, width) = (self.g.d.row, 8 * self.layout.count().div_ceil(64));
        let (mut fair, mut seen) = (vec![0u8; width * (94 + row.chain)], std::collections::BTreeSet::new());
        for s in self.keys.iter().map(|k| &k.seeds) {
            for i in (0..s.sets.len()).filter(|&i| seen.insert(s.sets[i])) {
                let mut piece = vec![0; fair.len()];
                stream::one("pingo/coin-draw", &s.seeds[i], s.groups[i], &self.pid).squeeze(&mut piece);
                fair.iter_mut().zip(piece).for_each(|(x, y)| *x ^= y);
            }
        }
        let bit = |k: usize, i: usize| u64::from(fair[i * width + k / 8] >> (k % 8) & 1);
        let low = |k, from: usize, count: usize| (0..count).map(|s| bit(k, from + s) << s).sum::<u64>();
        let high = |k, from: usize| (0..43).map(|s| bit(k, from + s) << (42 - s)).sum::<u64>();
        let coin = |k| {
            let (cells, rest) = ([low(k, 0, 4), low(k, 47, 4)], [high(k, 4), high(k, 51)]);
            pingo::coin::of_bits(&self.g.d, low(k, 94, row.chain), cells, rest)
        };
        (0..self.layout.count()).map(coin).collect()
    }

    /// The true sum of the honest scores of attempt k.
    pub fn judge_scores(&self, x: &Block, k: usize) -> i64 {
        let (input, actives) = (names::input(&self.pid, &[x.b]), self.actives(x.b));
        let one = |(a, sent): (usize, &Option<Vec<u8>>)| {
            let mask =
                seeds::mask_of(&self.keys[actives[a]].seeds.bit_sums(&input, actives.len(), a, k + 1)[k]);
            Some((score(sent.as_ref()?, k) as i64 + mask as i64 + 4096) % 8192 - 4096)
        };
        x.scores.iter().enumerate().filter_map(one).sum()
    }

    /// How far the true coin and honest scores lie from all totals that lawful scores of the corrupt signers, on the
    /// leaves of this attempt, put in the window: below it (negative), above it, or 0.
    pub fn judge_gap(&self, x: &Block, k: usize) -> i64 {
        let total = self.judge_coins()[x.b * self.layout.attempts + k] as i64 + self.judge_scores(x, k);
        let ends = self.attempts(x, k).iter().flatten().map(Attempt::lawful).collect::<Vec<_>>();
        let (least, most) =
            (ends.iter().map(|e| e[0].0).sum::<i64>(), ends.iter().map(|e| e[1].0).sum::<i64>());
        (total + most - self.g.d.low as i64).min(0) + (total + least - self.g.d.high as i64 + 1).max(0)
    }
}
