//! New processes in a recorded key generation.
use crate::kit::common::replay::started;
use crate::kit::{Made, Rounds, begun};
use seed_engine::hash::{self, Digest};
use seed_engine::keys::Keys;
use seed_engine::name::Request;
use seed_engine::program::{Plan, members};
use seed_engine::run::Run;
use seed_engine::{Abort, Set, rule, sealed};
use yedoma::keygen::{Keygen, Layout};

/// What a cheater reads of its run before it sends.
pub type Hook<'a> = &'a mut dyn FnMut(usize, &Layout, &mut Run);
/// A change of the replies to a round.
pub type Lie<'a> = &'a mut dyn FnMut(usize, &mut [Vec<u8>]);

pub fn no_hook(_: usize, _: &Layout, _: &mut Run) {}

/// The name of the recorded run.
pub fn name(m: &Made) -> Digest {
    Request::decode(&m.rec.request).unwrap().name(&[])
}

/// The processes of the cheaters and of the hit holders, with all messages of Join.
pub struct Again {
    cheaters: Set,
    who: Vec<Option<(Keygen, Keys)>>,
    pub joins: Vec<Vec<u8>>,
}

impl Again {
    /// They start on these stores and take the recorded request. A hit holder draws the bytes of the record again, and
    /// in the sealed form this is the first draw of a new process, as it was in the record. A cheater does not test
    /// its salt.
    pub fn on(m: &Made, stores: Vec<Keys>, cheaters: Set) -> Result<Again, Abort> {
        let mut out =
            Again { cheaters, who: (0..m.p.n).map(|_| None).collect(), joins: m.rec.sent[0].clone() };
        for mut keys in stores {
            let j = keys.me;
            let mut party = begun(&m.p, &mut keys, &m.rec.fresh[j])?.0;
            if cheaters >> j & 1 == 1 {
                party.leave_out(rule::OWN_SALT);
            }
            out.joins[j] = party.step(&keys, &m.rec.request)?;
            out.who[j] = Some((party, keys));
        }
        Ok(out)
    }

    /// The same on the stores of the recorded run.
    pub fn new(m: &Made, cheaters: Set, hit: Set) -> Again {
        Again::on(m, members(cheaters | hit).into_iter().map(|j| started(&m.keys[j])).collect(), cheaters)
            .unwrap()
    }

    /// The next message of j.
    pub fn step(&mut self, j: usize, reply: &[u8], hook: Hook) -> Result<Vec<u8>, Abort> {
        let (party, keys) = self.who[j].as_mut().unwrap();
        if self.cheaters >> j & 1 == 1 {
            party.step_with(keys, reply, &mut |l, run| hook(j, l, run))
        } else {
            party.step(keys, reply)
        }
    }
}

/// The tags at hand toward j in round r, and the length of its message without its own tags.
fn tags(plan: &Plan, r: usize, j: usize, messages: &[Vec<u8>]) -> (Vec<u8>, usize) {
    let own = |l: usize| (plan.sealers(r).0 & !(1 << l)) * (plan.guards() >> l & 1);
    let body = |l: usize| messages[l].len() - 32 * own(l).count_ones() as usize;
    let one = |l: usize| &messages[l][body(l) + 32 * (own(l) & ((1 << j) - 1)).count_ones() as usize..][..32];
    (members(plan.guards() & !(1 << j)).into_iter().flat_map(one).copied().collect(), body(j))
}

/// The message of j with its seal taken off on these tags.
fn opened(plan: &Plan, r: usize, view: &Digest, j: usize, messages: &[Vec<u8>]) -> Vec<u8> {
    let mut out = messages[j].clone();
    if plan.sealers(r).0 >> j & 1 == 1 {
        let (tags, body) = tags(plan, r, j, messages);
        sealed::open(plan.guards(), r, view, j, &tags, &mut out[..body]);
    }
    out
}

/// The digest after round r at holder v, from its reply and its own lists.
fn view(plan: &Plan, r: usize, before: &Digest, v: usize, reply: &[u8], own: &[u8]) -> Digest {
    let mut chain = hash::chain(r, before);
    for (place, senders, _) in plan.places(r) {
        chain.absorb(if senders == 1 << v {
            &own[plan.sent_at(place, v)]
        } else {
            &reply[plan.reply_at(place, v)]
        });
    }
    hash::close(chain).0
}

/// What the coordinator holds of round r, at index r: all messages, as far as the tags at hand open them, and the digest
/// on which each was sent.
pub struct Shown {
    pub sent: Rounds,
    pub views: Vec<Vec<Digest>>,
}

/// One resumption, up to the messages of round last. All other holders repeat their recorded messages. Each sum is told
/// as recorded, lists of the new processes pass on unless their seal stays shut, and lie then changes the replies.
pub fn resume(
    m: &Made,
    (cheaters, hit): (Set, Set),
    last: usize,
    lie: Lie,
    hook: Hook,
) -> Result<Shown, Abort> {
    let (plan, set, mut who) = (m.host.layout().0, cheaters | hit, Again::new(m, cheaters, hit));
    let (mut told, mut views, mut old) = (m.rec.replies[0].clone(), vec![name(m); m.p.n], name(m));
    let mut out = Shown { sent: vec![vec![]], views: vec![vec![]] };
    for r in 1..=last {
        let mut now = m.rec.sent[r].clone();
        for j in members(set) {
            let mut check = |j: usize, l: &Layout, run: &mut Run| {
                assert!(run.digest() == views[j], "a cheater forms the same digest");
                hook(j, l, run)
            };
            now[j] = who.step(j, &told[j], &mut check)?;
        }
        let open = |j| opened(plan, r, &views[j], j, if set >> j & 1 == 1 { &now } else { &m.rec.sent[r] });
        let clear: Vec<_> = (0..m.p.n).map(open).collect();
        told.clone_from(&m.rec.replies[r]);
        for (place, senders, _) in
            plan.places(r).into_iter().filter(|x| x.1.count_ones() == 1 && x.1 & set != 0)
        {
            let j = senders.trailing_zeros() as usize;
            let shut = plan.sealers(r).0 & senders != 0 && plan.guards() & !set != 0 && views[j] != old;
            for v in members(set & !senders).into_iter().filter(|_| !shut) {
                told[v][plan.reply_at(place, v)].copy_from_slice(&clear[j][plan.sent_at(place, j)]);
            }
        }
        for v in members(set & plan.sealers(r).1) {
            let (end, mut sum) = (told[v].len() - 32, [0; 32]);
            tags(plan, r, v, &now).0.iter().enumerate().for_each(|(i, x)| sum[i % 32] ^= x);
            told[v][end..].copy_from_slice(&sum);
        }
        lie(r, &mut told);
        out.views.push(views.clone());
        old = view(plan, r, &old, 0, &m.rec.replies[r][0], &opened(plan, r, &old, 0, &m.rec.sent[r]));
        for j in 0..m.p.n {
            views[j] = if set >> j & 1 == 1 { view(plan, r, &views[j], j, &told[j], &clear[j]) } else { old };
        }
        out.sent.push(clear);
    }
    Ok(out)
}

/// The record in the same form.
pub fn record(m: &Made, last: usize) -> Shown {
    resume(m, (0, 0), last, &mut |_, _| {}, &mut no_hook).unwrap()
}
