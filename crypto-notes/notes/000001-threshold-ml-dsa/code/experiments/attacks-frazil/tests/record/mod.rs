//! Real batches and lists with their record, the state that a holder forms from its own store and bytes, and
//! equations on s_1.
#![allow(dead_code)]
use crate::common::play::Play;
use crate::common::{World, keys};
use attacks_frazil::{forges, solve};
use frazil::batch::Batch;
use frazil::items::{Made, Order};
use frazil::key::{GROUP_BYTES, Group, Share};
use frazil::profile::{Form, Profile};
use frazil::view::{self, Name, Picked};
use frazil::{Abort, Party, commit};
use mldsa::Set::MlDsa65;
use mldsa::{Q, ring};
use moulin_core::pick::OffsetTable;
use seed_engine::hash::{self, Digest};
use seed_engine::keys::Keys;
use seed_engine::name::{Request, Salt};
use seed_engine::program::members;
use seed_engine::{Set, fq, gr, wire};

/// T, N and f.
pub type Cell = (usize, usize, usize);
pub type Challenge = [i64; 256];
/// The place of the own key in a stored share, which its digest and its vectors follow.
pub const OWN: usize = GROUP_BYTES + 1;

pub fn row(form: Form, (t, n, f): Cell) -> Profile {
    Profile::row(form, t, n, f).unwrap()
}

/// Both forms on each cell.
pub fn both(cells: &[Cell]) -> Vec<Profile> {
    cells.iter().flat_map(|&x| [row(Form::Three, x), row(Form::Two, x)]).collect()
}

pub fn named(p: &Profile) -> String {
    let rounds = if p.form == Form::Three { "three" } else { "two" };
    format!("{} of {}, f = {}, {rounds} rounds", p.t, p.n, p.f)
}

/// How a call ends.
pub fn word<T, E: core::fmt::Debug>(end: &Result<T, E>) -> String {
    end.as_ref().map_or_else(|e| format!("refused ({e:?})"), |_| "taken".into())
}

/// The stored share of holder j.
pub fn stored(w: &World, j: usize) -> Vec<u8> {
    w.parties[j].secrets().0.encode().to_vec()
}

/// Forms the digest in a stored share anew.
pub fn bind(b: &mut [u8], keys: &Keys) {
    let at = OWN + 32;
    let last = if keys.sealed() { keys.digest().to_vec() } else { keys.encode().to_vec() };
    let digest = hash::digest("frazil/keys", &[&b[..at], &b[at + 64..], &last]);
    b[at..at + 64].copy_from_slice(&digest);
}

/// New processes on changed shares. Each must load.
pub fn rewritten(w: &World, change: impl Fn(usize, &mut Vec<u8>, &Keys)) -> World {
    let one = |j: usize| {
        let (mut b, keys) = (stored(w, j), keys::again(w.parties[j].secrets().1));
        change(j, &mut b, &keys);
        (Share::decode(&b).unwrap(), keys)
    };
    let (shares, keys) = (0..w.p.n).map(one).unzip();
    World::of(shares, keys, w.seeds, (0, 0))
}

/// A new process on the store of holder j.
pub fn restart(w: &World, j: usize) -> Party {
    let mut out =
        Party::new(Share::decode(&stored(w, j)).unwrap(), keys::again(w.parties[j].secrets().1)).unwrap();
    out.admit(&[w.named]);
    out
}

/// What the coordinator records of a batch.
pub struct Record {
    pub number: u64,
    pub order: Order,
    pub request: Vec<u8>,
    /// The messages and the replies of each round, from Join on.
    pub sent: Vec<Vec<Vec<u8>>>,
    pub replies: Vec<Vec<Vec<u8>>>,
    pub commits: Vec<Vec<u8>>,
    pub shown: Vec<u8>,
    pub digest: Digest,
}

impl Record {
    pub fn name(&self, index: usize) -> Name {
        Name { batch: self.digest, index }
    }
}

/// What a lying coordinator or a cheater changes: the messages of a round, by its number, and at usize::MAX Commit.
pub type Lie<'a> = &'a dyn Fn(usize, &mut Vec<Vec<u8>>);

/// Attempts on short circuits, with a kit and a coin for each.
pub fn order(p: &Profile, attempts: usize, turn: usize) -> Order {
    Order { attempts, kits: attempts * (p.form == Form::Three) as usize, coins: attempts, short: true, turn }
}

/// A batch with these bytes for Commit. At a refusal all give it up, and it gives the ends of the holders.
pub fn try_batch(
    w: &mut World,
    order: Order,
    noise: &dyn Fn(usize) -> [u8; 48],
    lie: Lie,
) -> Result<Record, Vec<Option<Abort>>> {
    w.batches += 1;
    let (seeds, number, asks) = (w.seeds, w.batches, w.coordinator.ask());
    let salt = |(j, x): (usize, &mut Party)| x.salt(&seeds.get("salt", j, number), &asks[j]).unwrap();
    let salts: Vec<_> = w.parties.iter_mut().enumerate().map(salt).collect();
    let request = w.coordinator.request(&order, &salts).unwrap();
    let mut ends: Vec<_> = w.parties.iter_mut().map(|x| x.join(&request)).collect();
    let (mut sent, mut replies, mut last) = (Vec::new(), Vec::new(), false);
    loop {
        if ends.iter().any(Result::is_err) {
            break;
        }
        let mut now: Vec<_> = ends.iter().flatten().cloned().collect();
        lie(if last { usize::MAX } else { sent.len() }, &mut now);
        if last {
            let digest = w.coordinator.relay().unwrap().digest();
            let Ok(shown) = w.coordinator.committed(&now) else { break };
            w.parties.iter_mut().for_each(|x| x.take(&shown).unwrap_or(()));
            return Ok(Record { number, order, request, sent, replies, commits: now, shown, digest });
        }
        let Ok((to, end)) = w.coordinator.batch(&now) else { break };
        let next =
            |(j, x): (usize, &mut Party)| if end { x.verdict(&noise(j), &to[j]) } else { x.step(&to[j]) };
        ends = w.parties.iter_mut().enumerate().map(next).collect();
        (last, _, _) = (end, sent.push(now), replies.push(to));
    }
    w.parties.iter_mut().for_each(Party::abandon);
    w.coordinator.fail();
    Err(ends.into_iter().map(Result::err).collect())
}

/// An honest batch on the bytes that the sources give for its number.
pub fn batch(w: &mut World, order: Order) -> Record {
    let (seeds, number) = (w.seeds, w.batches + 1);
    try_batch(w, order, &|j| seeds.get("noise", j, number), &|_, _| {}).unwrap()
}

/// Leads a process that has drawn its salt through the recorded batch, and gives its messages and its Commit.
pub fn replay(x: &mut Party, r: &Record, j: usize, noise: &[u8; 48]) -> Result<Vec<Vec<u8>>, Abort> {
    let (last, rest) = r.replies.split_last().unwrap();
    let mut out = vec![x.join(&r.request)?];
    for replies in rest {
        out.push(x.step(&replies[j])?);
    }
    out.push(x.verdict(noise, &last[j])?);
    x.take(&r.shown).unwrap_or(());
    Ok(out)
}

/// What a holder has at its pass, from its store and the record. The code of a reader tests no salt.
pub fn made((share, keys): (&Share, &Keys), r: &Record) -> Made {
    let (request, kid, b) = (Request::decode(&r.request).unwrap(), &share.group().kid, share.encode());
    let digest = hash::digest("frazil/share", &[&b[..OWN], &b[OWN + 96..]]);
    let sealed = || Salt::sealed(&mut keys::again(keys), kid, &digest, &[0; 64]).unwrap();
    let any = if keys.sealed() { sealed() } else { Salt::draw(keys, kid, &[1; 64]) };
    let rules = (0, seed_engine::rule::OWN_SALT);
    let mut run = Batch::start(share, keys, any, (&request, &[]), &r.order, rules).unwrap().0;
    let (last, rest) = r.replies.split_last().unwrap();
    rest.iter().for_each(|to| drop(run.step(share, (keys, keys), &to[keys.me]).unwrap()));
    run.finish(share, &last[keys.me]).unwrap()
}

/// The same from the store of holder j.
pub fn made_at(w: &World, r: &Record, j: usize) -> Made {
    let (share, keys, _) = w.parties[j].secrets();
    made((share, keys), r)
}

/// A list on true replies, with all positions in one step. None if a signer refuses. All then close it.
pub fn list(
    w: &mut World,
    signers: Set,
    message: &[u8],
    coin: Name,
    positions: &[(Name, Name)],
) -> Option<Play> {
    let mut play = Play::new(w, signers, message, coin, positions);
    let mut run = || {
        play.round(w)?;
        play.go(w, positions.len())?;
        if w.p.form == Form::Three { play.go(w, 0) } else { Ok(()) }
    };
    let end = run();
    w.parties.iter_mut().for_each(Party::withdraw);
    end.ok().map(|_| play)
}

/// The challenge at a position.
pub fn challenge(w: &World, play: &Play, i: usize) -> Challenge {
    let hash = w.coordinator.challenge((&play.mu, &play.shown, &play.first), i, &play.positions[i].0);
    mldsa::sample::challenge(MlDsa65, &hash[..48]).map(|x| ring::centre(x) as i64)
}

pub fn pick(w: &World, table: &OffsetTable, play: &Play, i: usize) -> Option<Picked> {
    let kept = w.coordinator.kept(&play.positions[i].0)?;
    view::picked((w.parties[0].group(), table), (&play.mu, &play.shown, &play.first), i, &kept.w)
}

/// The signature from a response less its public part, if the stock verifiers take it.
pub fn signature(g: &Group, message: &[u8], picked: &Picked, z: &[u32]) -> Option<Vec<u8>> {
    let (mut sum, mut high, mut out) = ([[0; 256]; 5], [[0; 256]; 6], vec![0; MlDsa65.sig_len()]);
    (0..1280).for_each(|i| sum[i / 256][i % 256] = ring::add(z[i], picked.shift[i]));
    (0..1536).for_each(|i| high[i / 256][i % 256] = picked.pick.w1[i] as u32);
    let key = mldsa::verify::PublicKey::expand(MlDsa65, g.pk())?;
    let good = key.assemble(&picked.pick.ctilde, &sum, &high, &mut out);
    (good && harness::stock::verifies(g.pk(), b"", message, &out)).then_some(out)
}

/// The private seed of an attempt in the plain form.
pub fn seed(fresh: &[u8; 48], own: &[u8], j: usize, digest: &Digest, a: usize) -> Digest {
    hash::digest("frazil/noise", &[fresh, own, &[j as u8], digest, &(a as u16).to_le_bytes()])
}

/// The places of a part of attempt a at which holder j sends, in order, each with its piece.
pub fn places(p: &Profile, part: usize, a: usize, j: usize) -> Vec<(usize, usize)> {
    let on = (0..p.n).filter(|&k| p.panel(part, a, k) >> j & 1 == 1);
    on.flat_map(|k| (p.piece(part, k).0..p.piece(part, k).1).map(move |i| (i, k))).collect()
}

/// The noise of holder j on the finer grid, by place, from a private seed. A sealed key names its kid in the streams.
pub fn noise(p: &Profile, (part, a, j): (usize, usize, usize), seed: &Digest, kid: &[u8]) -> Vec<i64> {
    let (at, mut out) = (places(p, part, a, j), vec![0; 1280 + 256 * part]);
    let streams = [0, 1, 2, 3].map(|i| moulin_core::hash::seeded(seed, kid, 4 * part as u64 + i));
    let width = commit::noise(p, part, p.panels[part] - p.cheaters);
    let drawn = moulin_core::gauss::sample(streams, width, at.len());
    at.iter().enumerate().for_each(|(k, x)| out[x.0] = drawn[k]);
    out
}

/// The numbers a of holder j in the ring of a part, by place, from its points of the nonce.
pub fn numbers(p: &Profile, (part, a, j): (usize, usize, usize), made: &Made) -> Vec<u64> {
    let (nonce, e, mut out) = (&made.nonces[a], p.small(), vec![0; 1280 + 256 * part]);
    for k in (0..p.n).filter(|&k| p.panel(part, a, k) >> j & 1 == 1) {
        let all = gr::first(e, &nonce.x[part], &gr::lagrange(e, p.panel(part, a, k), j, p.slot(nonce.slot)));
        let (from, to) = p.piece(part, k);
        (from..to).for_each(|i| out[i] = all[i].wrapping_mul(p.scale(part)) & gr::mask(p.ring(part)));
    }
    out
}

/// The wide terms y that a holder has sent in Commit, by attempt and place, with its masks and pads taken off.
pub fn sent_terms(w: &World, r: &Record, j: usize, made: &Made) -> Vec<Vec<u32>> {
    let (p, keys, kid, mut at) = (w.p, w.parties[j].secrets().1, w.parties[j].group().kid, 0);
    let stream = |l: usize| {
        let mut layer = [0; 32];
        (l != j).then(|| keys.pair(l, "frazil/layer", &[&kid], &mut layer));
        hash::prf(&layer, "frazil/commit", &[&kid, &r.digest, &[j.min(l) as u8, j.max(l) as u8]])
    };
    let mut pads: Vec<_> = (0..p.n).map(stream).collect();
    let one = |a: usize| {
        let (on, mut out) = (places(&p, 0, a, j), vec![0; 1280]);
        let sent = wire::take_residues(&r.commits[j][at..at + wire::bytes(on.len(), 23)], on.len()).unwrap();
        at += commit::sent_bytes(&p, a, j);
        for (&(i, k), x) in on.iter().zip(sent) {
            out[i] = ring::add(x, ring::mul(fq::lagrange(p.panel(0, a, k), j), made.nonces[a].mask[i]));
        }
        for (part, k) in
            (0..2 * p.n).map(|x| (x / p.n, x % p.n)).filter(|x| p.panel(x.0, a, x.1) >> j & 1 == 1)
        {
            let (from, to) = p.piece(part, k);
            for l in members(p.panel(part, a, k) & !(1 << j)) {
                let mut pad = vec![0; to - from];
                hash::residues(&mut pads[l], &mut pad);
                let off =
                    |(x, y): (&mut u32, &u32)| *x = if j < l { ring::sub(*x, *y) } else { ring::add(*x, *y) };
                out[from.min(1280)..].iter_mut().zip(&pad).take((to - from) * (1 - part)).for_each(off);
            }
        }
        out
    };
    (0..r.order.attempts).map(one).collect()
}

/// The term y of a holder, from its number and its noise.
pub fn term(a: u64, e: i64, n: usize) -> u32 {
    ring::reduce_signed(((a & gr::mask(n)) as i64 * Q as i64 + e + (1 << (n - 1))) >> n)
}

/// x modulo q, from -q / 2 on.
pub fn centred(x: f64) -> f64 {
    x - (x / Q as f64).round() * Q as f64
}

/// The factor of coefficient x in coefficient r of a product by c.
pub fn times(c: &Challenge, r: usize, x: usize) -> i64 {
    if x <= r { c[r - x] } else { -c[256 + r - x] }
}

/// Equations on s_1, each the coefficient at one place of its product by a challenge.
#[derive(Default)]
pub struct Equations(Vec<(usize, Challenge, f64)>);

impl Equations {
    pub fn add(&mut self, c: &Challenge, values: &[(usize, f64)]) {
        self.0.extend(values.iter().map(|x| (x.0, *c, x.1)));
    }

    fn of(&self, l: usize) -> impl Iterator<Item = (Vec<i64>, f64)> {
        let row = |x: &(usize, Challenge, f64)| ((0..256).map(|a| times(&x.1, x.0 % 256, a)).collect(), x.2);
        self.0.iter().filter(move |x| x.0 / 256 == l).map(row)
    }

    /// Whether they give the key, read as exact.
    pub fn exact(&self, g: &Group) -> bool {
        let residue = |x: i64| ring::from_signed(x as i32);
        let one = |l| {
            let all =
                self.of(l).map(|x| (x.0.into_iter().map(residue).collect(), residue(x.1.round() as i64)));
            let (m, b) = all.unzip();
            solve(m, b)
        };
        (0..5).map(one).collect::<Option<Vec<_>>>().is_some_and(|s| forges(g.pk(), g.t(), &s.concat()))
    }

    /// The same by least squares, for small errors.
    pub fn nearest(&self, g: &Group) -> bool {
        let one = |l| {
            let mut m = vec![vec![0.0; 257]; 256];
            for (row, value) in self.of(l) {
                let on: Vec<_> = (0..256).filter(|&a| row[a] != 0).collect();
                for &a in &on {
                    on.iter().for_each(|&b| m[a][b] += (row[a] * row[b]) as f64);
                    m[a][256] += row[a] as f64 * value;
                }
            }
            for a in 0..256 {
                let pivot = m[a].clone();
                if pivot[a] < 1e-6 {
                    return None;
                }
                for (_, line) in m.iter_mut().enumerate().filter(|x| x.0 != a) {
                    let by = line[a] / pivot[a];
                    (a..257).for_each(|b| line[b] -= by * pivot[b]);
                }
            }
            let value = |a: usize| ring::from_signed((m[a][256] / m[a][a]).round().clamp(-9.0, 9.0) as i32);
            Some((0..256).map(value).collect::<Vec<_>>())
        };
        (0..5).map(one).collect::<Option<Vec<_>>>().is_some_and(|s| forges(g.pk(), g.t(), &s.concat()))
    }
}
