//! New processes take up a recorded batch, or run ahead of a live one, on replies that the coordinator picks. All that
//! is computed here reads messages, public values and the state of cheaters, but for entered, which serves judges.
#![allow(dead_code)]
use crate::kit::common::replay::{Record, put, seal, started};
use crate::kit::{Done, Made, Rounds};
use mldsa::Q;
use seed_engine::hash::{self, Digest};
use seed_engine::keys::Keys;
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Plan, Wire, members};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::sealed::rule::SUM;
use seed_engine::{Set, wire};
use yedoma::Party;
use yedoma::batch::Batch;
use yedoma::deal::add_plane;
use yedoma::items::Order;
use yedoma::key::Group;
use yedoma::layout::Layout;

/// A process in a batch: an honest one, which only answers messages, or that of a cheater.
pub enum Process {
    Honest(Box<Party>),
    Cheater(Box<(Batch, Keys)>),
}

/// A cheater's move on its own run, before it sends.
pub type Hook<'a> = &'a mut dyn FnMut(usize, &Layout, &mut Run);
/// A change of the replies to a round.
pub type Edit<'a> = &'a mut dyn FnMut(usize, &mut [Vec<u8>]);

pub fn no_move(_: usize, _: &Layout, _: &mut Run) {}

pub fn no_change(_: usize, _: &mut [Vec<u8>]) {}

/// What the coordinator holds, round by round from round 1 at index 1.
pub struct Shown {
    /// The messages, with the seals off as far as the tags at hand serve.
    pub sent: Rounds,
    /// Its sums, before any change.
    pub sums: Rounds,
    /// The digest after each round at the first process.
    pub views: Vec<Digest>,
}

/// A cheater joins a request on its store and these bytes. It does not test the sum of tags toward it.
pub fn cheater(made: &Made, j: usize, fresh: &[u8; 64], request: &Request, order: &Order) -> (Batch, Keys) {
    let (mut keys, g) = (started(&made.keys[j]), &made.group);
    let salt = if keys.sealed() {
        let stored = made.shares[j].encode();
        Salt::sealed(&mut keys, &g.kid, stored[stored.len() - 64..].try_into().unwrap(), fresh).unwrap()
    } else {
        Salt::draw(&keys, &g.kid, fresh)
    };
    (Batch::start_without(g, &keys, salt, request, order, &[], SUM).unwrap().0, keys)
}

/// New processes on the old bytes join a request.
pub fn joined(
    made: &Made,
    fresh: &[[u8; 64]],
    (request, order): (&Request, &Order),
    copies: Set,
    cheaters: Set,
) -> Vec<Option<Process>> {
    let one = |j: usize| {
        if cheaters >> j & 1 == 1 {
            Some(Process::Cheater(Box::new(cheater(made, j, &fresh[j], request, order))))
        } else if copies >> j & 1 == 1 {
            let mut copy = made.party(j);
            copy.salt(&fresh[j], &[]).unwrap();
            copy.join(&request.encode()).unwrap();
            Some(Process::Honest(Box::new(copy)))
        } else {
            None
        }
    };
    (0..fresh.len()).map(one).collect()
}

/// The digest after round r at party v, from its reply and its own lists.
fn view(plan: &Plan, r: usize, before: &Digest, v: usize, reply: &[u8], own: &[u8]) -> Digest {
    let mut chain = hash::chain(r, before);
    for (place, senders, _) in plan.places(r) {
        let at = plan.reply_at(place, v);
        let listed = at.is_empty() && senders == 1 << v;
        chain.absorb(if listed { &own[plan.sent_at(place, v)] } else { &reply[at] });
    }
    hash::close(chain).0
}

/// Runs the processes up to their messages of round last. Lists pass on as they come, and each other place gets its
/// recorded reply. With no record it gets the sum if all its senders run, and else zeros. Then edit changes the replies.
pub fn resume(
    (g, plan, rid): (&Group, &Plan, &Digest),
    (join, rec): (&[Vec<u8>], Option<&Record>),
    who: &mut [Option<Process>],
    last: usize,
    hook: Hook,
    edit: Edit,
) -> Shown {
    let n = who.len();
    let set: Set = (0..n).filter(|&j| who[j].is_some()).map(|j| 1 << j).sum();
    let (mut relay, mut told, mut views) = (Relay::open(plan.clone(), rid), join.to_vec(), vec![*rid; n]);
    let mut shown = Shown { sent: vec![vec![]], sums: vec![vec![]], views: vec![*rid] };
    for r in 1..=last {
        let mut old: Vec<_> = (0..n).map(|j| vec![0; plan.sent(r, j)]).collect();
        if let Some(rec) = rec {
            old.clone_from(&rec.sent[r]);
        }
        let mut now = old.clone();
        for j in members(set) {
            let next = match who[j].as_mut().unwrap() {
                Process::Honest(party) => party.step(&told[j]),
                Process::Cheater(x) => x.0.step_with(g, &x.1, &told[j], &mut |l, run| hook(j, l, run)),
            };
            now[j] = next.expect("no process stops");
        }
        let (mut clear, mut relayed, mut shut) = (now.clone(), Vec::new(), !set);
        for j in 0..n {
            if let Some(rec) = rec {
                seal(plan, r, &rec.views[r], j, &rec.sent[r], &mut old[j]);
            }
            if set >> j & 1 == 1 {
                seal(plan, r, &views[j], j, &now, &mut clear[j]);
            } else {
                clear[j].clone_from(&old[j]);
            }
            // A seal stays shut if a guard has sent no tag on this view. The old bytes then stand for the message.
            let tagged = plan.guards() & !set == 0 || rec.is_some_and(|x| x.views[r] == views[j]);
            let mut message = clear[j].clone();
            if plan.sealers(r).0 >> j & 1 == 1 && !tagged {
                let tags = (plan.guards() >> j & 1) * (plan.sealers(r).0 & !(1 << j)).count_ones();
                let body = message.len() - 32 * tags as usize;
                message[..body].copy_from_slice(&old[j][..body]);
                shut |= 1 << j;
            }
            seal(plan, r, &relay.digest(), j, &now, &mut message);
            relayed.push(message);
        }
        let sums = relay.round(&relayed).unwrap();
        told.clone_from(&sums);
        for (place, senders, _) in plan.places(r) {
            let list = plan.reply_at(place, senders.trailing_zeros() as usize).is_empty();
            for v in members(if list { 0 } else { set }) {
                let at = plan.reply_at(place, v);
                match rec {
                    Some(rec) => told[v][at.clone()].copy_from_slice(&rec.replies[r][v][at]),
                    None if senders & shut != 0 => told[v][at].fill(0),
                    None => {}
                }
            }
        }
        edit(r, &mut told);
        for j in members(set) {
            views[j] = view(plan, r, &views[j], j, &told[j], &clear[j]);
        }
        shown.views.push(views[set.trailing_zeros() as usize]);
        shown.sent.push(clear);
        shown.sums.push(sums);
    }
    shown
}

/// One resumption of a recorded batch.
pub fn again(
    made: &Made,
    d: &Done,
    (copies, cheaters): (Set, Set),
    last: usize,
    hook: Hook,
    edit: Edit,
) -> Shown {
    let mut who = joined(made, &d.rec.fresh, (&d.request, &d.order), copies, cheaters);
    let scene = (&made.group, &d.plan, &d.rec.views[0]);
    resume(scene, (&d.rec.replies[0], Some(&d.rec)), &mut who, last, hook, edit)
}

/// The record as the coordinator holds it, with all seals off.
pub fn recorded(made: &Made, d: &Done) -> Rounds {
    let open = |r: usize, j: usize| {
        let mut message = d.rec.sent[r][j].clone();
        seal(&d.plan, r, &d.rec.views[r], j, &d.rec.sent[r], &mut message);
        message
    };
    let round = |r| (0..made.p.m).map(|j| if r == 0 { Vec::new() } else { open(r, j) }).collect();
    (0..=d.plan.rounds()).map(round).collect()
}

/// The public values of a recorded batch.
pub fn public(d: &Done) -> Relay {
    let mut relay = Relay::new(d.plan.clone(), &d.rec.views[0]);
    d.rec.sent.iter().for_each(|sent| drop(relay.round(sent).unwrap()));
    relay
}

/// The copies are told that no line of a nonce was kept.
pub fn no_tops(d: &Done) -> impl FnMut(usize, &mut [Vec<u8>]) + '_ {
    |r, replies| {
        for place in d.layout.slots[0].1.top.iter().map(|&p| d.plan.place_of_public(p)) {
            if d.plan.round(place) == r {
                put(&d.plan, replies, place, &vec![0; d.plan.reply_at(place, 0).len()]);
            }
        }
    }
}

/// The numbers under their masks, as the lists of j show them.
pub fn listed(plan: &Plan, sent: &Rounds, digits: &[Wire], j: usize) -> Vec<u32> {
    let mut out = vec![0; plan.count(digits[0])];
    for (b, &x) in digits.iter().enumerate() {
        let place = plan.place_of(x);
        let bytes = &sent[plan.round(place)][j][plan.sent_at(place, j)];
        (0..out.len()).for_each(|i| out[i] |= (bytes[i / 8] as u32 >> (i % 8) & 1) << b);
    }
    out
}

/// The numbers that a process knows on these digits.
pub fn known(run: &Run, digits: &[Wire]) -> Vec<u32> {
    let mut out = vec![0; run.plan().count(digits[0])];
    digits.iter().enumerate().for_each(|(b, &x)| add_plane(&mut out, run.known_bits(x), 1 << b));
    out
}

/// For judges: the numbers that holder j entered in a recorded batch.
pub fn entered(made: &Made, d: &Done, j: usize, digits: &[Wire]) -> Vec<u32> {
    let (round, mut out) = (d.plan.ready(digits[0]).max(1), Vec::new());
    let mut look = |_, _: &Layout, run: &mut Run| {
        if run.done() + 1 == round {
            out = known(run, digits);
        }
    };
    again(made, d, (0, 1 << j), round, &mut look, &mut no_change);
    out
}

/// A vector of numbers of a dealer in the link.
pub struct Numbers {
    pub owner: usize,
    pub digits: Vec<Wire>,
    /// Its vector of ties, and whether this lies modulo q.
    pub tie: usize,
    pub long: bool,
    /// Its place among the vectors of inputs, if it is one.
    pub bin: Option<usize>,
}

/// All vectors of numbers in the order of their calls: early inputs, gates, late inputs.
pub fn numbers(l: &Layout, plan: &Plan) -> Vec<Numbers> {
    let (mut out, mut tie) = (Vec::new(), 0);
    for late in [false, true] {
        for (i, b) in l.dealing.bins.iter().enumerate().filter(|b| (plan.ready(b.1.inputs[0]) > 1) == late) {
            let (digits, long) = (b.inputs.clone(), b.inputs.len() == 23);
            out.push(Numbers { owner: b.owner, digits, tie, long, bin: Some(i) });
            tie += 1;
        }
        for g in l.gates.iter().filter(|_| !late) {
            for (&owner, bits) in g.senders.iter().zip(&g.bits).take(l.profile.f) {
                out.push(Numbers { owner, digits: bits.clone(), tie, long: true, bin: None });
            }
            tie += 1;
        }
    }
    out
}

/// The weights of all ties, by vector, sum and lane, from the reply to the first coin.
pub fn weights(plan: &Plan, all: &[Numbers], rid: &Digest, coin: &[u8]) -> Vec<Vec<Vec<u32>>> {
    let (mut keys, mut out) = (hash::oracle("seed-engine/coin", &[rid, &[1], coin]), Vec::new());
    let mut streams = [true, false].map(|long| {
        let mut key = [0; 64];
        keys.squeeze(&mut key);
        below(key, long)
    });
    for x in all {
        if x.tie == out.len() {
            let (count, stream) = (plan.count(x.digits[0]), &mut streams[!x.long as usize]);
            out.push((0..if x.long { 9 } else { 20 }).map(|_| stream.take(count).collect()).collect());
        }
    }
    out
}

/// BelowQ or BelowP on the pages of a long stream.
pub fn below(key: Digest, long: bool) -> impl Iterator<Item = u32> {
    let page = move |p: u128| {
        let mut bytes = vec![0; 1088];
        hash::oracle("seed-engine/long", &[&key, &p.to_le_bytes()]).squeeze(&mut bytes);
        bytes
    };
    let (mut bytes, width, bits, bound) =
        ((0..).flat_map(page), 2 + long as usize, if long { 23 } else { 10 }, if long { Q } else { 1021 });
    let string = move || Some((0..width).fold(0, |x, i| x | (bytes.next().unwrap() as u32) << (8 * i)));
    std::iter::from_fn(string).map(move |x| x & ((1 << bits) - 1)).filter(move |&x| x < bound)
}

/// Residues modulo q or p from bytes that may be noise.
pub fn residues(bytes: &[u8], count: usize, long: bool) -> Vec<u32> {
    let (mut bytes, bits, modulus) =
        (bytes.to_vec(), if long { 23 } else { 10 }, if long { Q } else { 1021 });
    *bytes.last_mut().unwrap() &= 255 >> ((8 - bits * count % 8) % 8);
    wire::take_values(&bytes, count, bits).unwrap().into_iter().map(|x| x % modulus).collect()
}

/// The values of f on 0 to count - 1, on four threads.
pub fn each<T: Send>(count: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let part = |t: usize| (t..count).step_by(4).map(&f).collect::<Vec<_>>();
    let mut parts: Vec<_> = std::thread::scope(|s| {
        let all: Vec<_> = (0..4).map(|t| s.spawn(move || part(t))).collect();
        all.into_iter().map(|x| x.join().unwrap().into_iter()).collect()
    });
    (0..count).map(|i| parts[i % 4].next().unwrap()).collect()
}
