//! Records of batches, copies of holders, lists by hand and the algebra on points of responses.
#![allow(dead_code)]
use crate::common::play::Play;
use crate::common::{World, keys};
use attacks_frazil::{forges, inverse, quotient, solve};
use frazil::coordinator::{entry, response, xor};
use frazil::items::Order;
use frazil::key::Share;
use frazil::profile::{Form, Profile};
use frazil::sealed::{self, Guards};
use frazil::{Abort, Party, families, garble, view};
use harness::Meter;
use harness::seed::{Seeds, fixed};
use mldsa::Set::MlDsa65;
use mldsa::{Poly, Q, ring};
use seed_engine::k::K;
use seed_engine::keys::{Keys, Long};
use seed_engine::large::Six;
use seed_engine::program::members;
use seed_engine::{Set, wire};
use std::sync::{Arc, Mutex, OnceLock};

pub type Cell = (usize, usize, usize);
type Sent = Result<Vec<u8>, Abort>;
/// A difference of challenges, with the difference of the points of one holder.
pub type Gap = (Poly, Vec<u32>);

/// Both forms on each cell.
pub fn rows(cells: &[Cell]) -> Vec<Profile> {
    let both = |&(t, n, f): &Cell| [Form::Three, Form::Two].map(|form| Profile::row(form, t, n, f).unwrap());
    cells.iter().flat_map(both).collect()
}

pub fn title(p: &Profile) -> String {
    format!("{} of {}, f = {}, {} rounds", p.t, p.n, p.f, if three(p) { "three" } else { "two" })
}

pub fn three(p: &Profile) -> bool {
    p.form == Form::Three
}

pub fn count(x: Option<usize>, of: &str) -> String {
    x.map_or("no key".into(), |n| format!("key after {n} {of}"))
}

/// The stored forms of holder j, read anew.
pub fn store(w: &World, j: usize) -> (Share, Keys) {
    let (share, own, _) = w.parties[j].secrets();
    let on = |family| Keys::decode_on(&family, &own.encode()).unwrap();
    (Share::decode(&share.encode()).unwrap(), families::covering(&w.p).map_or_else(|| keys::again(own), on))
}

/// New processes and a new coordinator on the stores of a generated key. One key serves a profile and a label.
pub fn world(p: &Profile, guards: Guards, label: &'static str) -> World {
    type Made = Arc<OnceLock<World>>;
    static ALL: Mutex<Vec<((Profile, &str), Made)>> = Mutex::new(Vec::new());
    let (name, seeds) = ((p.with_guards(guards), label), Seeds::Fixed(label));
    let made = {
        let mut all = ALL.lock().unwrap();
        if all.iter().all(|x| x.0 != name) {
            all.push((name, Made::default()));
        }
        all.iter().find(|x| x.0 == name).unwrap().1.clone()
    };
    let made = made.get_or_init(|| World::with_no_dealer(&mut Meter::new(p.n), &name.0, Long::Aes, seeds));
    let (shares, keys) = (0..p.n).map(|j| store(made, j)).unzip();
    World::of(shares, keys, seeds, (0, 0))
}

/// What the coordinator records of a batch. sent holds the salts, the messages of each round and Commit.
pub struct Record {
    pub number: u64,
    pub request: Vec<u8>,
    pub sent: Vec<Vec<Vec<u8>>>,
    pub replies: Vec<Vec<Vec<u8>>>,
    pub shown: Vec<u8>,
}

/// The 48 bytes of holder j for Commit in its first run of a batch.
pub fn old_noise(w: &World, j: usize, number: u64) -> [u8; 48] {
    w.seeds.get("noise", j, number)
}

/// A batch. The holders of new_noise take other bytes for Commit than in their first run. Those of a second set take
/// no part, and their messages come from a record.
pub fn batch(w: &mut World, order: &Order, new_noise: Set, recorded: Option<(&Record, Set)>) -> Record {
    w.batches += 1;
    let (seeds, number, asks) = (w.seeds, w.batches, w.coordinator.ask());
    let noise = |j: usize| seeds.get(if new_noise >> j & 1 == 1 { "new noise" } else { "noise" }, j, number);
    let (parties, mut sent, mut all) = (&mut w.parties, Vec::new(), Vec::new());
    let mut round = |sent: &mut Vec<Vec<_>>, call: &dyn Fn(usize, &mut Party) -> Sent| {
        let one = |(j, x): (usize, &mut Party)| match recorded {
            Some((r, set)) if set >> j & 1 == 1 => r.sent[sent.len()][j].clone(),
            _ => call(j, x).unwrap(),
        };
        let next = parties.iter_mut().enumerate().map(one).collect();
        sent.push(next);
    };
    round(&mut sent, &|j, x| x.salt(&seeds.get("salt", j, number), &asks[j]));
    let request = w.coordinator.request(order, &sent[0]).unwrap();
    round(&mut sent, &|_, x| x.join(&request));
    loop {
        let (replies, last) = w.coordinator.batch(sent.last().unwrap()).unwrap();
        round(&mut sent, &|j, x| if last { x.verdict(&noise(j), &replies[j]) } else { x.step(&replies[j]) });
        all.push(replies);
        if last {
            let shown = w.coordinator.committed(sent.last().unwrap()).unwrap();
            w.parties.iter_mut().for_each(|x| x.take(&shown).unwrap_or(()));
            return Record { number, request, sent, replies: all, shown };
        }
    }
}

/// All spend their items, and run a batch of a few attempts.
pub fn few(w: &mut World, attempts: usize) -> Record {
    w.discard();
    let kits = attempts * three(&w.p) as usize;
    batch(w, &Order { attempts, kits, coins: 2 * attempts, short: true, turn: 0 }, 0, None)
}

/// Leads a process that has drawn its salt through the recorded batch.
pub fn replay(x: &mut Party, r: &Record, j: usize, noise: &[u8; 48]) -> Result<(), Abort> {
    let (last, rest) = r.replies.split_last().unwrap();
    x.join(&r.request)?;
    rest.iter().try_for_each(|replies| x.step(&replies[j]).map(drop))?;
    x.verdict(noise, &last[j])?;
    x.take(&r.shown)
}

/// A new process on the store of holder j.
pub fn restart(w: &World, j: usize) -> Party {
    let (share, keys) = store(w, j);
    let mut x = Party::new(share, keys).unwrap();
    x.admit(&[w.named]);
    x
}

/// A copy of holder j after the pass of the recorded batch. A sealed salt reads the number of salts before it.
pub fn copy(w: &World, r: &Record, j: usize, noise: &[u8; 48]) -> Party {
    let mut x = restart(w, j);
    (1..=r.number).for_each(|k| drop(x.salt(&w.seeds.get("salt", j, k), &[]).unwrap()));
    replay(&mut x, r, j, noise).unwrap();
    x
}

/// The challenge of position i under a reported coin.
pub fn challenge_at(w: &World, play: &Play, coin: &[u8], i: usize) -> Option<Poly> {
    let named = w.coordinator.challenge((&play.mu, coin, &play.first), i, &play.positions[i].0);
    (!named.is_empty()).then(|| mldsa::sample::challenge(MlDsa65, &named[..48]))
}

/// The same for the first position.
pub fn challenge(w: &World, play: &Play, coin: &[u8]) -> Option<Poly> {
    challenge_at(w, play, coin, 0)
}

/// A false coin on which Pick succeeds.
pub fn false_coin(w: &World, play: &Play, number: u64) -> ([u8; 64], Poly) {
    let coins = (0..).map(|i| fixed::<64>("false coin", 1000 * number + i));
    coins.filter_map(|k| Some((k, challenge(w, play, &k)?))).next().unwrap()
}

/// The keys that open the body of one signer.
#[derive(Clone)]
pub struct Opens {
    pub coin: Vec<u8>,
    pub keeper: Option<Vec<u8>>,
    pub accept: Vec<u8>,
}

/// The body in an answer of holder j, with the stream of its chain taken off.
pub fn body(w: &World, play: &Play, (j, answer): (usize, &[u8]), by: &Opens) -> Vec<u8> {
    let (p, chain) = (w.p, view::chain(play.start(w), j, &by.coin));
    let at = 32 * p.t + Six::BYTES * (p.late() + 1) * three(&p) as usize;
    let mut out = answer[at..at + view::body_bytes(&p)].to_vec();
    view::wrap(&play.d, 0, &by.keeper.as_ref().map_or(chain, |key| view::kept(&chain, key)), &mut out);
    out
}

/// The bytes of the point in a body, with the lock taken off.
pub fn unlocked(w: &World, play: &Play, (j, body): (usize, &[u8]), accept: &[u8]) -> Vec<u8> {
    let mut out = body[body.len() - wire::bytes(w.p.bundles(), 23)..].to_vec();
    play.lock(w, &play.d, (0, j), accept, &mut out);
    out
}

/// The point in an answer of holder j, or zeros if these keys give no residues.
pub fn point(w: &World, play: &Play, (j, answer): (usize, &[u8]), by: &Opens) -> Vec<u32> {
    let bytes = unlocked(w, play, (j, &body(w, play, (j, answer), by)), &by.accept);
    wire::take_residues(&bytes, w.p.bundles()).unwrap_or(vec![0; w.p.bundles()])
}

/// What a list of one position has shown on true replies.
pub struct Seen {
    pub play: Play,
    pub c: Poly,
    /// The answers to List and the last answers by rank, and the reply to Mask.
    pub listed: Vec<Vec<u8>>,
    pub answers: Vec<Vec<u8>>,
    pub told: Vec<u8>,
    /// The keys by rank, as if the position had passed, and in two rounds such accept keys of all holders.
    pub keys: Vec<Opens>,
    pub accept: Vec<[u8; 64]>,
}

impl Seen {
    pub fn response(&self) -> Option<&Vec<u32>> {
        self.play.opened[0].1.as_ref()
    }

    pub fn rank(&self, j: usize) -> usize {
        members(self.play.signers).iter().position(|&l| l == j).unwrap()
    }

    /// The point of any holder on the polynomials of the released response.
    pub fn point(&self, w: &World, j: usize) -> Vec<u32> {
        let (all, mut out) = (members(self.play.signers), vec![0; w.p.bundles()]);
        let nodes: Vec<_> = all.iter().map(|&l| l as u32 + 1).collect();
        for (i, &l) in all.iter().enumerate() {
            let (x, by) = (
                point(w, &self.play, (l, &self.answers[i]), &self.keys[i]),
                lagrange(&nodes, i, j as u32 + 1),
            );
            out.iter_mut().zip(x).for_each(|(s, x)| *s = ring::add(*s, ring::mul(by, x)));
        }
        out
    }
}

/// Plays a list of one position on true replies. Test if Pick fails, which has a chance under 10^-8.
pub fn run(w: &mut World, mut play: Play) -> Result<Seen, Abort> {
    let (p, sent) = (w.p, |x: &Play| x.answers.iter().flatten().cloned().collect::<Vec<_>>());
    play.round(w)?;
    let (listed, c) = (sent(&play), challenge(w, &play, &play.reply).ok_or(Abort::Test)?);
    play.go(w, 1)?;
    let told = play.reply.clone();
    if three(&p) {
        play.go(w, 0)?;
    }
    let answers = sent(&play);
    let keeper = |g: usize| {
        let (at, mut key) = (32 * p.t + Six::BYTES * g, Vec::new());
        let term = |a: &Vec<u8>| Six::decode(&a[at..at + Six::BYTES]).unwrap();
        answers.iter().fold(Six::default(), |s, a| s.plus(&term(a))).encode(&mut key);
        key
    };
    let opens = |l: usize| Opens {
        coin: xor(&answers, 32 * l, 32),
        keeper: (three(&p) && l <= p.late()).then(|| keeper(l)),
        accept: play.opened[0].0[1][l].clone(),
    };
    let (keys, name): (Vec<_>, _) = ((0..p.t).map(opens).collect(), play.positions[0].0);
    let bundles = |left: &garble::Left| {
        let term = |(l, j): (usize, usize)| {
            body(w, &play, (j, &answers[l]), &keys[l])[..garble::term_bytes(&p)].to_vec()
        };
        let terms: Vec<_> = members(play.signers).into_iter().enumerate().map(term).collect();
        let [_, accept] = garble::open(w.parties[0].group(), (&name.batch, name.index), left, &terms, 0)?;
        Some(accept)
    };
    let accept = w.coordinator.kept(&name).unwrap().left.as_ref().and_then(bundles).unwrap_or_default();
    Ok(Seen { play, c, listed, answers, told, keys, accept })
}

/// Runs batches and lists until a list passes, or is refused by the test.
pub fn until(w: &mut World, signers: Set, passes: bool) -> (Record, Seen) {
    loop {
        let r = few(w, 2);
        for _ in 0..2 {
            let play = Play::fresh(w, signers, b"approved", 1);
            if let Some(seen) = run(w, play).ok().filter(|x| x.response().is_some() == passes) {
                return (r, seen);
            }
        }
    }
}

/// The steps after List at these processes, on a reported coin and a reply to Mask. No step takes an approval.
pub fn steps(
    w: &World,
    play: &mut Play,
    who: &mut [&mut Party],
    coin: &[u8],
    told: &[u8],
) -> Result<Vec<Vec<u8>>, Abort> {
    play.step(w, 1, coin);
    let sent: Vec<_> = who.iter_mut().map(|x| x.sign(None, &play.out)).collect::<Result<_, _>>()?;
    if !three(&w.p) {
        return Ok(sent);
    }
    play.step(w, 0, told);
    who.iter_mut().map(|x| x.sign(None, &play.out)).collect()
}

pub fn gap((c, z): (&Poly, &[u32]), (d, base): (&Poly, &[u32])) -> Gap {
    (
        core::array::from_fn(|i| ring::sub(c[i], d[i])),
        z.iter().zip(base).map(|x| ring::sub(*x.0, *x.1)).collect(),
    )
}

pub fn lagrange(nodes: &[u32], i: usize, at: u32) -> u32 {
    let factor = |k: usize| ring::mul(ring::sub(at, nodes[k]), inverse(ring::sub(nodes[i], nodes[k])));
    (0..nodes.len()).filter(|&k| k != i).fold(1, |x, k| ring::mul(x, factor(k)))
}

/// The factor of coefficient x in coefficient r of a product by c.
pub fn times(c: &Poly, r: usize, x: usize) -> u32 {
    if x <= r { c[r - x] } else { ring::sub(0, c[256 + r - x]) }
}

pub fn signs(w: &World, s: &[u32]) -> bool {
    let g = w.parties[0].group();
    forges(g.pk(), g.t(), s)
}

/// Whether the gaps at holder j and the points of the cheaters give the key.
pub fn key_at(w: &World, j: usize, cheaters: &[usize], gaps: &[Gap]) -> bool {
    let (p, lanes, mut m, mut b) = (w.p, w.p.lanes(), Vec::new(), Vec::new());
    if gaps.len() * p.bundles() < 1280 {
        return false;
    }
    let lane = |s: usize| {
        let nodes: Vec<_> =
            [Q - 1 - s as u32].into_iter().chain(cheaters.iter().map(|&l| l as u32 + 1)).collect();
        let weight = |i| ring::mul(view::lane_weight(&p, s, j), lagrange(&nodes, i, j as u32 + 1));
        let mut known = vec![0; 1280];
        for (i, &l) in cheaters.iter().enumerate() {
            let (by, points) = (weight(i + 1), &w.parties[l].secrets().0.points().0[s]);
            (0..1280).for_each(|a| known[a] = ring::add(known[a], ring::mul(by, points[a])));
        }
        (weight(0), known)
    };
    let parts: Vec<_> = (0..lanes).map(lane).collect();
    for (t, (c, gap)) in (0..p.bundles()).flat_map(|t| gaps.iter().map(move |x| (t, x))) {
        let (mut row, mut sum) = (vec![0; 1280], gap[t]);
        for (at, a) in (lanes * t..1280.min(lanes * (t + 1))).flat_map(|at| (0..256).map(move |a| (at, a))) {
            let (to, x, y) = (at / 256 * 256 + a, &parts[at % lanes], times(c, at % 256, a));
            row[to] = ring::add(row[to], ring::mul(x.0, y));
            sum = ring::sub(sum, ring::mul(y, x.1[to]));
        }
        m.push(row);
        b.push(sum);
    }
    solve(m, b).is_some_and(|s| signs(w, &s))
}

/// The least number of gaps that gives the key.
pub fn least(w: &World, j: usize, cheaters: &[usize], gaps: &[Gap]) -> Option<usize> {
    (1..=gaps.len()).find(|&n| key_at(w, j, cheaters, &gaps[..n]))
}

/// For each coefficient the sum over the lanes of weighted points of one holder, from its gaps alone.
pub fn own_sums(p: &Profile, gaps: &[Gap]) -> Option<Vec<u32>> {
    let (lanes, mut out) = (p.lanes(), Vec::new());
    for l in 0..5 {
        let inside = (0..p.bundles()).filter(|t| lanes * t >= 256 * l && lanes * (t + 1) <= 256 * (l + 1));
        let row =
            |(t, (c, gap)): (usize, &Gap)| ((0..256).map(|a| times(c, lanes * t % 256, a)).collect(), gap[t]);
        let (m, b) = inside.flat_map(|t| gaps.iter().map(move |x| (t, x))).map(row).unzip();
        out.extend(solve(m, b)?);
    }
    Some(out)
}

/// s_1 from the sums of these holders.
pub fn joined(p: &Profile, sums: &[(usize, Vec<u32>)]) -> Option<Vec<u32>> {
    let by = |i: usize| {
        let (j, others) = (sums[i].0, (0..sums.len()).filter(|&k| k != i));
        let apart = others.fold(1, |x, k| ring::mul(x, ring::sub(j as u32, sums[k].0 as u32)));
        inverse((0..p.lanes()).fold(apart, |x, s| ring::mul(x, (j + s + 2) as u32)))
    };
    let by: Vec<_> = (0..sums.len()).map(by).collect();
    let sum =
        |term: &dyn Fn(usize) -> u32| (0..by.len()).fold(0, |x, i| ring::add(x, ring::mul(by[i], term(i))));
    let taps: Vec<_> = (0..p.lanes()).map(|s| sum(&|i| view::lane_weight(p, s, sums[i].0))).collect();
    let row = |m: usize| {
        let mut row = vec![0; 256];
        let tap = |s: usize| if m + s < 256 { taps[s] } else { ring::sub(0, taps[s]) };
        (0..taps.len()).for_each(|s| row[(m + s) % 256] = tap(s));
        row
    };
    let mut out = Vec::new();
    for l in 0..5 {
        let right = (0..256).map(|m| sum(&|i| sums[i].1[256 * l + m])).collect();
        out.extend(solve((0..256).map(row).collect(), right)?);
    }
    Some(out)
}

/// How a signer comes to answer on the items of a list twice.
#[derive(Clone, Copy, PartialEq)]
pub enum Event {
    /// A new process meets the old bytes for its salt and new ones for Commit. It is a copy from before List.
    Pass,
    /// A copy of the process that has just answered List.
    List,
    /// The first process is told to spend the batch, and the bytes for its salt repeat.
    Spend,
    /// As Pass, but the copy lists the items on another message and is told the true coin.
    Message,
}

/// The list of a true run, not yet sent.
pub fn again(w: &World, seen: &Seen) -> Play {
    let x = &seen.play;
    Play::new(w, x.signers, &x.message, x.coin, &x.positions)
}

/// Hands the List to a process with a new approval of its caller, and counts the approval.
pub fn approved(w: &World, x: &mut Party, play: &Play, approvals: &mut usize) {
    *approvals += 1;
    x.sign(play.approval(w), &play.out).unwrap();
}

/// A copy of signer j as it stands after List in a true run. It is rebuilt by the calls of the first process on the
/// same bytes and the same approval.
pub fn after_list(w: &World, (r, seen): (&Record, &Seen), j: usize) -> Party {
    let (mut x, play) = (copy(w, r, j, &old_noise(w, j, r.number)), again(w, seen));
    assert_eq!(x.sign(play.approval(w), &play.out).unwrap(), seen.listed[seen.rank(j)]);
    x
}

/// Process x of signer j has answered a List on the items of a true run. It alone takes the steps on this coin, and
/// the keys that have shown are tried on its body. Under a sealed key the tags of the known signers are moved to the
/// new view.
pub fn alone(
    w: &World,
    (x, mut play): (&mut Party, Play),
    seen: &Seen,
    (j, known): (usize, &[usize]),
    (coin, c): (&[u8], Poly),
) -> Gap {
    let sent = steps(w, &mut play, &mut [x], coin, &seen.told).unwrap().remove(0);
    let mut by = seen.keys[seen.rank(j)].clone();
    if w.p.sealed() {
        let (mut key, inside) = (K::decode(&by.coin), |l: &&usize| play.signers >> **l & 1 == 1);
        for (&l, d) in known.iter().filter(inside).flat_map(|l| [(l, &seen.play.d), (l, &play.d)]) {
            key = key.plus(&sealed::tag(&w.parties[l].secrets().2[j], &w.parties[l].group().kid, d, l, j));
        }
        by.coin.clear();
        key.encode(&mut by.coin);
    }
    gap((&c, &point(w, &play, (j, &sent), &by)), (&seen.c, &seen.point(w, j)))
}

/// The same on the list of the true run and a false coin.
pub fn misled(w: &World, x: &mut Party, seen: &Seen, who: (usize, &[usize]), number: u64) -> Gap {
    let play = again(w, seen);
    let (coin, c) = false_coin(w, &play, number);
    alone(w, (x, play), seen, who, (&coin, c))
}

/// One resumption on the items of a true run. It counts the approvals that are given anew.
pub fn resume(
    w: &mut World,
    (r, seen): (&Record, &Seen),
    who: (usize, &[usize]),
    (event, number): (Event, u64),
    approvals: &mut usize,
) -> Gap {
    let (j, noise, play) = (who.0, fixed("resumed", number), again(w, seen));
    match event {
        Event::Pass => {
            let mut x = copy(w, r, j, &noise);
            approved(w, &mut x, &play, approvals);
            misled(w, &mut x, seen, who, number)
        }
        Event::List => misled(w, &mut after_list(w, (r, seen), j), seen, who, number),
        Event::Spend => {
            let other = restart(w, j);
            let mut x = core::mem::replace(&mut w.parties[j], other);
            // A party refuses the bytes of its newest salt, so other bytes come between.
            x.salt(&[7; 64], &[]).unwrap();
            x.salt(&w.seeds.get("salt", j, r.number), &entry(view::SPEND, &play.coin, &[&[3]])).unwrap();
            replay(&mut x, r, j, &noise).unwrap();
            approved(w, &mut x, &play, approvals);
            let out = misled(w, &mut x, seen, who, number);
            w.parties[j] = x;
            out
        }
        Event::Message => {
            let message = format!("approved too {number}");
            let play = Play::new(w, play.signers, message.as_bytes(), play.coin, &play.positions);
            let (mut x, c) = (copy(w, r, j, &noise), challenge(w, &play, &seen.play.shown).unwrap());
            approved(w, &mut x, &play, approvals);
            alone(w, (&mut x, play), seen, who, (&seen.play.shown, c))
        }
    }
}

/// One batch with this many releases, on messages of their own.
pub fn releases(w: &mut World, signers: Set, count: usize) -> (Record, Vec<Seen>) {
    loop {
        let r = few(w, 3 * count);
        let one = |i: usize| {
            let play = Play::fresh(w, signers, format!("approved {i}").as_bytes(), 1);
            run(w, play).ok().filter(|x| x.response().is_some())
        };
        let all: Vec<_> = (0..3 * count).filter_map(one).take(count).collect();
        if all.len() == count {
            return (r, all);
        }
    }
}

/// Whether two released responses on one attempt give the key.
pub fn divides(w: &World, (z, c): (&[u32], &Poly), (other, d): (&[u32], &Poly)) -> bool {
    quotient(z, other, c, d).is_some_and(|s| signs(w, &s))
}

/// The accept keys that have shown at the pass at position i of a list whose bodies came in one step, for the members
/// of a set. In three rounds only signers of this list have one.
fn shown_at(w: &World, play: &Play, i: usize, set: Set) -> Option<Vec<Vec<u8>>> {
    let (p, all, name) = (w.p, members(play.signers), play.positions[i].0);
    let Some(left) = &w.coordinator.kept(&name).unwrap().left else {
        return (set == play.signers).then(|| play.opened[i].0[1].clone());
    };
    let answers: Vec<_> = play.answers.iter().flatten().cloned().collect();
    let term = |l: usize| {
        let start = view::chain(play.start(w), all[l], &xor(&answers, 32 * l, 32));
        let chain = (0..i).fold(start, |x, k| view::rejected(&x, &play.opened[k].0[0][l]));
        let mut out = answers[l][32 * p.t + view::body_bytes(&p) * i..][..view::body_bytes(&p)].to_vec();
        view::wrap(&play.d, i, &chain, &mut out);
        out[..garble::term_bytes(&p)].to_vec()
    };
    let terms: Vec<_> = (0..p.t).map(term).collect();
    let [_, accept] = garble::open(w.parties[0].group(), (&name.batch, name.index), left, &terms, 0)?;
    Some(members(set).into_iter().map(|j| accept[j].to_vec()).collect())
}

/// The first set signs on a list of six positions. Then the holders of renewed are copies from the pass or cheat, and
/// the second set lists the released attempt again, with its kit and a new coin, on another message. If the test
/// refuses it, the accept keys of the release are tried on it. It gives the approved lists, the releases and the
/// resumptions of each copy up to the key, or the refusal of a signer.
pub fn twice(w: &mut World, (first, second): (Set, Set), renewed: Set) -> Result<Option<[usize; 3]>, Abort> {
    let [mut lists, mut releases, mut times] = [0; 3];
    while lists < 8 {
        let r = few(w, 6);
        let mut play = Play::fresh(w, first, b"approved", 6);
        play.round(w)?;
        play.go(w, 6)?;
        if three(&w.p) {
            play.go(w, 0)?;
        }
        lists += 1;
        let Some(i) = play.passed() else { continue };
        let (z, c) = (play.opened[i].1.as_ref().unwrap(), challenge_at(w, &play, &play.shown, i).unwrap());
        for j in members(renewed) {
            w.parties[j] = copy(w, &r, j, &fixed("resumed", j as u64));
        }
        let coin = w.coordinator.draw(2);
        let other = Play::new(w, second, b"approved too", coin, &play.positions[i..=i]);
        let other = run(w, other)?;
        (lists, times) = (lists + 1, times + 1);
        releases += 1 + other.response().is_some() as usize;
        let old = |keys: Vec<Vec<u8>>| {
            let (x, mut points) = (&other.play, other.play.locked.clone());
            let unlock = |(l, j): (usize, usize)| x.lock(w, &x.d, (0, j), &keys[l], &mut points[l]);
            members(second).into_iter().enumerate().for_each(unlock);
            response(&w.p, second, &points, &w.coordinator.kept(&x.positions[0].0).unwrap().e)
        };
        let found = other.response().cloned().or_else(|| shown_at(w, &play, i, second).and_then(old));
        if found.is_some_and(|x| divides(w, (z, &c), (&x, &other.c))) {
            return Ok(Some([lists, releases, times]));
        }
    }
    Ok(None)
}

/// The number of gaps that are the true ones. Only this judge reads the share of holder j.
pub fn opened(w: &World, j: usize, gaps: &[Gap]) -> String {
    let (p, points) = (w.p, w.parties[j].secrets().0.points().0);
    let right = |(c, gap): &&Gap| {
        let (mut want, mut by) = (vec![0; p.bundles()], *c);
        ring::ntt(&mut by);
        for (s, l) in (0..p.lanes()).flat_map(|s| (0..5).map(move |l| (s, l))) {
            let mut x: Poly = points[s][256 * l..256 * (l + 1)].try_into().unwrap();
            ring::ntt(&mut x);
            let (product, weight) = (ring::multiply_out(&x, &by), view::lane_weight(&p, s, j));
            for at in (256 * l..256 * (l + 1)).filter(|at| at % p.lanes() == s) {
                want[at / p.lanes()] = ring::add(want[at / p.lanes()], ring::mul(weight, product[at % 256]));
            }
        }
        want == *gap
    };
    format!("{} of {} bodies open", gaps.iter().filter(right).count(), gaps.len())
}
