//! What the plays with many releases share: the sum that a release shows, least squares at the roots, and the judge.
pub mod repeat;
pub mod replay;

use crate::common::keys;
use attacks_pingo::fit::{C, Roots, Slope, back, cosine, least_squares, rms, roots};
use attacks_pingo::plain::{approval, read_proof, score};
use glaze::draw::Draw;
use harness::seed::Seeds;
use mldsa::{Poly, ring};
use pingo::coordinator::{Coordinator, Session};
use pingo::engine::Layout;
use pingo::field::Fe;
use pingo::hash::{Digest, number};
use pingo::key::{Group, Key};
use pingo::names::{self, CELL_BYTES, CELLS, HASH, SD};
use pingo::params::{CELL, DIM, Q, Row};
use pingo::session::Pool;
use pingo::wire::{self, Reader};
use pingo::{latent, nonce, shape, stream};
use std::sync::Arc;

pub const MESSAGE: &[u8] = b"approved";
/// The unit of scores, in nats.
pub const DELTA: f64 = std::f64::consts::LN_2 / 256.0;
/// The mean radius of a latent.
pub const RADIUS: f64 = 16.016;

/// Eleven polynomials with small coefficients.
pub type Long = Box<[[i32; 256]; 11]>;

/// What the coordinator holds after Answer on attempt k of block b.
pub struct Call {
    pub b: usize,
    pub k: usize,
    pub view: Digest,
    pub hash: Vec<u8>,
    /// The cells of attempt k, by slot.
    pub cells: Vec<Vec<u32>>,
    /// The replies to Answer, by place.
    pub replies: Vec<Vec<u8>>,
    /// Under late binding, the input of the veils.
    pub veils: Option<Vec<u8>>,
}

/// The cells of attempt k in a reply to Commit, with the pad taken off.
pub fn cells(commit: &[u8], pad: &[u32], k: usize) -> Vec<u32> {
    let padded = wire::unpack(&commit[64 + k * CELL_BYTES..64 + (k + 1) * CELL_BYTES], 10, CELLS).unwrap();
    (0..CELLS).map(|x| padded[x].wrapping_sub(pad[k * CELLS + x]) & 1023).collect()
}

/// The nonces of the active signers whose keys the adversary lacks, summed, plus c times the key. held lists the keys
/// that it has. Their pair keys take masks and veils off, their shares complete c times the first part of the key, and
/// cells and t give the second part up to the rounding of the cells.
pub fn shown(g: &Group, set: &[usize], call: &Call, held: &[&Key]) -> Long {
    let row = &g.d.row;
    let (actives, parts) = (row.actives(call.b % row.turns()), 32 * (row.f + 1));
    let key = |p: usize| held.iter().find(|k| k.place() == p);
    let c = names::challenge(&call.hash).0;
    let (mut z, mut w) = (vec![[0u32; 256]; 5], vec![[0u32; 256]; 6]);
    for (a, &p) in actives.iter().enumerate() {
        if let Some(k) = key(p) {
            let share = &k.turns[call.b % row.turns()].as_ref().unwrap().share;
            (0..5).for_each(|l| ring::add_assign(&mut z[l], &ring::multiply(&c, &share[l])));
            for &other in actives.iter().filter(|&&o| key(o).is_none()) {
                let mut mask = stream::one("pingo/mask", &k.pairs[other], k.pair(other), &call.view);
                names::shift(&mut mask, other > p, &mut z);
            }
            if let Some(input) = &call.veils {
                let veil = nonce::late::veil(k, &nonce::late::label(), &actives, input);
                (0..6).for_each(|l| ring::add_assign(&mut w[l], &veil[l]));
            }
            continue;
        }
        let response = wire::unpack(&call.replies[p][parts..], 23, 1280).unwrap();
        (0..1280).for_each(|x| z[x / 256][x % 256] = ring::add(z[x / 256][x % 256], response[x]));
        if a <= row.f {
            let part = |r: &Vec<u8>| Reader::new(&r[32 * a..]).field().unwrap();
            let xi = call.replies.iter().fold(Fe::ZERO, |sum, r| sum + part(r));
            names::shift(&mut names::lock(&call.view, set[p], &xi), false, &mut z);
        }
        let middle = |x: usize| (CELL * call.cells[a][x] as i64 + CELL / 2) as u32;
        (0..CELLS).for_each(|x| w[x / 256][x % 256] = ring::add(w[x / 256][x % 256], middle(x)));
    }
    (0..5).for_each(|l| ring::sub_assign(&mut z[l], &ring::multiply(&c, &g.fraction[l])));
    let mut first = [[0i64; 256]; 11];
    (0..5).for_each(|l| first[l] = z[l].map(|x| ring::centre(x) as i64));
    let image = g.public.image(&first);
    for l in 0..6 {
        let t: Poly = std::array::from_fn(|i| {
            (((g.public.t1[l][i] as i64) << 13) + g.public.t0[l][i]).rem_euclid(Q) as u32
        });
        ring::sub_assign(&mut w[l], &image[l]);
        ring::add_assign(&mut w[l], &ring::multiply(&c, &t));
    }
    Box::new(std::array::from_fn(|l| if l < 5 { z[l] } else { w[l - 5] }.map(ring::centre)))
}

pub fn at_roots(z: &Long) -> Vec<Roots> {
    z.iter().map(|p| roots(&p.map(f64::from))).collect()
}

/// The variance of each polynomial of the integer draw of a nonce, and omega^2 of Shape. All are public.
pub fn widths(g: &Group) -> ([f64; 11], f64) {
    let v = shape::variances(&g.d.row).map(|x| x as f64);
    let spare = (32.0 * 1183f64.powi(2) / v[0]).max(1200f64.powi(2) / v[1]);
    (std::array::from_fn(|l| v[usize::from(l >= 5)]), spare)
}

/// The public rotation of an attempt.
pub fn rotation(tr: &Digest, b: usize, k: usize, party: usize) -> Vec<i32> {
    latent::twist(tr, b, k, party).matrix()
}

/// The latent on a direction, given in the units of a leaf, and a radius.
pub fn turned(matrix: &[i32], a: &[f64], radius: f64) -> Vec<f64> {
    let row = |r: usize| (0..DIM).map(|t| matrix[r * DIM + t] as f64 * a[t]).sum::<f64>();
    (0..DIM).map(|r| row(r) * radius / 2f64.powi(24 + 13)).collect()
}

/// The row, and the first seed on which a dealer's key for the first T parties passes its check.
fn dealer(t: usize, n: usize, active: usize) -> (Row, [u8; 64], Vec<Arc<Key>>) {
    let (row, set) = (pingo::params::row(t, n, active).unwrap(), Vec::from_iter(0..t));
    let deal = |s| Seeds::Fixed("regress").get("deal", 0, s);
    (0..8).find_map(|s| keys::deal(&row, &set, &deal(s)).ok().map(|k| (row, deal(s), k.1))).unwrap()
}

/// The keys of the first T parties.
pub fn dealt(t: usize, n: usize, active: usize) -> Vec<Arc<Key>> {
    dealer(t, n, active).2
}

/// The part of the rest of a party in turn 0 that the stores of other parties give with no release: the rest with the
/// pieces and noises that they lack put to zero.
pub fn known(g: &Group, party: usize, others: &[usize]) -> Vec<[f64; 256]> {
    let (row, seed, _) = dealer(g.d.row.t, g.d.row.n, g.d.row.active);
    let (all, mask) = (keys::pieces(&row, &[], &seed).unwrap(), others.iter().map(|p| 1 << p).sum::<u64>());
    let (active, mut sums) = (g.active(&Vec::from_iter(0..row.t), 0), vec![0; g.ramp.width()]);
    let both = |u: &u64| u & mask != 0 && u >> party & 1 == 1;
    for (&u, seed) in all.holders.iter().zip(&all.seeds).filter(|x| both(x.0)) {
        let mut piece = [[0; 256]; 11];
        assert!(g.ramp.piece(&g.sid, &g.salt, u, seed, &mut piece));
        g.ramp.add_pieces(&[active], &[u], &piece, &mut sums);
    }
    let rest = &g.ramp.finish(party, active, &sums, &all.noises(mask).unwrap()).1;
    rest.iter().map(|p| p.map(|x| x as f64 / g.ramp.scale() as f64)).collect()
}

/// kappa^2 (1 - omega^2) at each root for a rest, as Shape forms it.
pub fn energy(g: &Group, rest: &[[f64; 256]]) -> [f64; 128] {
    let (v, x) = (widths(g).0, Vec::from_iter(rest.iter().map(roots)));
    std::array::from_fn(|r| (0..11).map(|l| x[l][r].norm2() / v[l]).sum())
}

/// Joins kappa from scores with the value that the known part of the rest suggests, each by its precision.
pub fn joined(g: &Group, scored: &[f64; 128], known: &[[f64; 256]]) -> [f64; 128] {
    let (part, spare, mean) = (energy(g, known), widths(g).1, |x: &[f64]| x.iter().sum::<f64>() / 128.0);
    let guess = |more: f64| part.map(|e| ((e + more) / (1.0 - spare)).sqrt());
    let (mut low, mut high) = (0.0, rms(*scored).powi(2));
    for _ in 0..40 {
        let mid = (low + high) / 2.0;
        *(if mean(&guess(mid)) < mean(scored) { &mut low } else { &mut high }) = mid;
    }
    let (prior, spread) = (guess(low), mean(&part.map(|e| (2.0 * e + low) * low / 44.0 / (e + low).powi(2))));
    let apart = rms((0..128).map(|r| scored[r] / prior[r] - 1.0)).powi(2).max(spread);
    std::array::from_fn(|r| prior[r] + (scored[r] - prior[r]) * spread / apart)
}

/// The judge's view of the private draws of a step in the plain form.
pub fn draws(key: &Key, pid: &Digest, b: usize, step: u8, fresh: &[u8; 32]) -> Draw {
    let (own, party) = (&key.pairs[key.place()], key.set()[key.place()]);
    Draw::new("pingo/draw", &[own, pid, &number(b), &number(party), &[step], fresh])
}

pub fn head(g: &[f64]) -> Roots {
    roots(g[..256].try_into().unwrap())
}

/// Least squares of each polynomial of released sums on a latent. The slope is the rest over kappa.
#[derive(Clone, Default)]
pub struct Slopes([Slope; 11]);

impl Slopes {
    pub fn add(&mut self, g: &Roots, z: &[Roots]) {
        (0..11).for_each(|l| self.0[l].add(g, &z[l]));
    }

    /// The slopes times kappa, given in nats at each root.
    pub fn times(&self, kappa: &[f64; 128]) -> Vec<[f64; 256]> {
        let one = |s: &Slope| back(&std::array::from_fn(|r| s.value()[r].times(kappa[r])));
        self.0.iter().map(one).collect()
    }
}

/// One score beside its challenge and an estimate of its latent.
pub struct Scored {
    pub c: [i64; 256],
    pub g: Vec<f64>,
    pub o: u16,
}

/// kappa in nats at each root, from groups of scores. The scores of a group lie under one mask, so each is taken less
/// the mean of its group.
pub fn kappa_from(groups: &[Vec<Scored>]) -> [f64; 128] {
    let (mut rows, mut y) = (Vec::new(), Vec::new());
    for group in groups {
        let feature = |s: &Scored| {
            let (c, g) = (roots(&s.c.map(|x| x as f64)), head(&s.g));
            let along = (0..128).map(move |r| -(c[r] * g[r].conj()).0 / 128.0);
            along.chain([s.g[256]]).collect::<Vec<f64>>()
        };
        let (f, n): (Vec<_>, _) = (group.iter().map(feature).collect(), group.len() as f64);
        let o: Vec<f64> = group.iter().map(|s| DELTA * moved(s.o, group[0].o)).collect();
        let (mean, middle): (Vec<f64>, f64) =
            ((0..129).map(|j| f.iter().map(|x| x[j]).sum::<f64>() / n).collect(), o.iter().sum::<f64>() / n);
        rows.extend(f.iter().map(|x| (0..129).map(|j| x[j] - mean[j]).collect::<Vec<_>>()));
        y.extend(o.iter().map(|x| x - middle));
    }
    least_squares(&rows, &y).map_or([0.0; 128], |x| x[..128].try_into().unwrap())
}

/// The difference of two scores under one mask.
pub fn moved(o: u16, from: u16) -> f64 {
    f64::from(o.wrapping_sub(from).wrapping_add(4096) & 8191) - 4096.0
}

/// The judge's view of a rest.
pub fn rest(key: &Key, turn: usize) -> Vec<[f64; 256]> {
    let s = &key.turns[turn].as_ref().unwrap().shape;
    s.rest.iter().map(|p| p.map(|x| x as f64 / s.scale as f64)).collect()
}

/// The judge's view of kappa, in nats at each root.
pub fn kappa(key: &Key, turn: usize) -> [f64; 128] {
    in_nats(&key.turns[turn].as_ref().unwrap().shape.kappa)
}

pub fn in_nats(kappa: &[i64; 256]) -> [f64; 128] {
    roots(&kappa.map(|x| x as f64)).map(|x| x.0 * DELTA / 16384.0)
}

/// How close an estimate lies to a rest, on the part that the adversary's stores do not give.
pub struct Near {
    /// The root of the mean square of the error on the second part, and of the hidden part there.
    pub error: f64,
    pub hidden: f64,
    /// The cosine of the estimate and the rest on the second part, both less the known part.
    pub cosine: f64,
}

impl std::fmt::Display for Near {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        write!(f, "error {:.2}, cosine {:.2} on the hidden part", self.error, self.cosine)
    }
}

pub fn near(found: &[[f64; 256]], truth: &[[f64; 256]], known: &[[f64; 256]]) -> Near {
    let less = |x: &[[f64; 256]]| {
        Vec::from_iter((1280..2816).map(|i| x.as_flattened()[i] - known.as_flattened()[i]))
    };
    let (x, y) = (less(found), less(truth));
    Near {
        error: rms(x.iter().zip(&y).map(|(a, b)| a - b)),
        hidden: rms(y.iter().copied()),
        cosine: cosine(&x, &y),
    }
}

/// The sizes of the second part of a rest and of its hidden part, which is the error before any release.
pub fn sizes(truth: &[[f64; 256]], known: &[[f64; 256]]) -> String {
    let whole = rms(truth[5..].as_flattened().iter().copied());
    format!("second part of size {whole:.2}, hidden part {:.2}", near(known, truth, known).hidden)
}

/// The error on the second part that least squares on known latents should leave after n releases with this many unread
/// nonces in each sum: their deviation times kappa, over 16 times the root of n.
pub fn rule(g: &Group, kappa: &[f64; 128], unread: usize, n: f64) -> f64 {
    let one = widths(g).0[5] + (CELL * CELL) as f64 / 12.0;
    (one * unread as f64).sqrt() * rms(*kappa) / 16.0 / n.sqrt()
}

/// The median over the roots of the cosine between two lists of vectors with eleven complex entries.
pub fn alike(x: &[[C; 11]], y: &[[C; 11]]) -> f64 {
    let size = |v: &[C; 11]| v.iter().map(|e| e.norm2()).sum::<f64>();
    let dot = |u: &[C; 11], v: &[C; 11]| (0..11).fold(C::default(), |s, l| s + u[l].conj() * v[l]);
    let mut all: Vec<f64> =
        x.iter().zip(y).map(|(u, v)| (dot(u, v).norm2() / size(u) / size(v)).sqrt()).collect();
    all.sort_by(f64::total_cmp);
    all[all.len() / 2]
}

/// A block of a plain pool up to its scores.
pub struct Block {
    pub b: usize,
    pub s: Session,
    pub commits: Vec<Vec<u8>>,
    pub request: Vec<u8>,
    pub scores: Vec<Vec<u8>>,
}

/// Commit, Reveal and Score at all signers, on bytes with this number.
pub fn scored(
    c: &Coordinator,
    keys: &[Arc<Key>],
    pools: &mut [Pool],
    b: usize,
    seeds: Seeds,
    bytes: u64,
) -> Block {
    let (actives, bytes) = (c.actives(b), (bytes << 16) + b as u64);
    let commit = |&p: &usize| pools[p].commit(&c.commit(b), &seeds.get("commit", p, bytes)).unwrap();
    let commits: Vec<_> = actives.iter().map(commit).collect();
    let (mut s, each) = c.reveal(c.committed(b, &commits).unwrap(), b"", MESSAGE).unwrap();
    let reveal = |p: usize| pools[p].reveal_for(&each[p], &approval(&keys[p], MESSAGE)).unwrap();
    let reveals: Vec<_> = (0..keys.len()).map(reveal).collect();
    let request = c.revealed(&mut s, &reveals).unwrap();
    let score = |&p: &usize| pools[p].score(&request, &seeds.get("score", p, bytes)).unwrap();
    let scores = actives.iter().map(score).collect();
    Block { b, s, commits, request, scores }
}

impl Block {
    /// The cells of attempt k by slot, from the seeds that have shown.
    pub fn cells(&self, pid: &Digest, parties: &[usize], layout: Layout, k: usize) -> Vec<Vec<u32>> {
        let one = |(a, &i): (usize, &usize)| {
            let sd = self.request[2 + SD * a..2 + SD * (a + 1)].try_into().unwrap();
            cells(
                &self.commits[a],
                &names::commit(&names::input(pid, &[self.b, i]), &sd, layout.attempts).1,
                k,
            )
        };
        parties.iter().enumerate().map(one).collect()
    }

    /// Prove and Answer at all signers on the first attempt that passes: the call and the proofs by slot. A refusal
    /// ends the play.
    pub fn answered(
        &mut self,
        c: &Coordinator,
        key: &Key,
        pools: &mut [Pool],
        layout: Layout,
    ) -> Option<(Call, Vec<Vec<u8>>)> {
        let (k, request) = c.scored(&mut self.s, &self.scores).unwrap()?;
        let actives = c.actives(self.b);
        let proofs: Vec<_> = actives.iter().map(|&p| pools[p].prove(&request).unwrap()).collect();
        let each = c.proved(&mut self.s, &proofs).unwrap();
        let replies = (0..pools.len()).map(|p| pools[p].answer(&each[p]).unwrap()).collect();
        let parties: Vec<_> = actives.iter().map(|&p| key.set()[p]).collect();
        let (cells, hash) = (self.cells(c.names()[0], &parties, layout, k), each[0][4..4 + HASH].to_vec());
        Some((Call { b: self.b, k, view: *self.s.view(), hash, cells, replies, veils: None }, proofs))
    }

    pub fn score(&self, slot: usize, k: usize) -> u16 {
        score(&self.scores[slot], k)
    }
}

/// The masked direction in a proof.
pub fn masked_direction(key: &Key, layout: Layout, proof: &[u8]) -> Vec<i128> {
    read_proof(key, layout, proof).0[..DIM].to_vec()
}

/// Each masked direction less the mean of all, which takes their common mask off.
pub fn less_mean(masked: &[Vec<i128>]) -> Vec<Vec<f64>> {
    let from = |m: &Vec<i128>| (0..DIM).map(|t| (m[t] - masked[0][t]) as f64).collect::<Vec<_>>();
    let all: Vec<_> = masked.iter().map(from).collect();
    let mean: Vec<f64> = (0..DIM).map(|t| all.iter().map(|x| x[t]).sum::<f64>() / all.len() as f64).collect();
    all.iter().map(|x| (0..DIM).map(|t| x[t] - mean[t]).collect()).collect()
}

/// The values that a call gives on a range of numbers, in order. The calls run on threads of their own, since the meter
/// shares its rounds out among the threads of rayon.
pub fn each<T: Send>(range: std::ops::Range<u64>, call: impl Fn(u64) -> Option<T> + Sync) -> Vec<T> {
    let threads = std::thread::available_parallelism().map_or(4, usize::from);
    let mut all: Vec<(u64, T)> = std::thread::scope(|s| {
        let part = |first: usize| {
            let (mine, call) = (range.clone().skip(first).step_by(threads), &call);
            let work = move || mine.filter_map(|j| call(j).map(|x| (j, x))).collect::<Vec<_>>();
            std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(s, work).unwrap()
        };
        let running: Vec<_> = (0..threads).map(part).collect();
        running.into_iter().flat_map(|t| t.join().unwrap()).collect()
    });
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}
