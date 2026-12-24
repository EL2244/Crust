//! Drivers for plays on sessions of rime-wider. They reach honest parties through on_offer to on_respond, and read the
//! public head that a state awaits. The adversary reads messages, public values, the stores in a list named corrupt and
//! what a play declares known. Else share, nonce and bare serve the judge alone on an honest store.
#![allow(dead_code)]
use crate::demo::{self, ran};
use crate::judge::forges;
use crate::params::{HASH, K, L, RESPONSE};
use crate::steer::Pick;
use crate::{
    Abort, Committed, Digest, Flagged, Group, HEAD, LONG_HEAD, Name, Parties, Party, Row, Session, Signer,
};
use crate::{bound, hash, labels, pack, padded, parts, party, piece, runs, sets, steer, wipe};
use attacks_earned::algebra::{self, from_responses};
use attacks_earned::source;
use harness::Meter;
use harness::seed::Seeds;
use mldsa::{Poly, Set, ring};
use std::collections::HashMap;
use std::sync::LazyLock;

/// Parties 1 to 7.
pub const SET: Parties = 0b111_1111;

/// The ramp at 7 of 10.
pub fn ramp() -> Row {
    Row::find(7, 10, 0).unwrap()
}

/// A generated key at 7 of 10.
pub static PLAIN: LazyLock<(Group, Vec<Signer>)> = LazyLock::new(|| {
    let made = demo::keygen_until(&mut Meter::new(10), &ramp(), Seeds::Fixed("ramp-sessions/plain")).unwrap();
    (made.0, made.1)
});

/// The same with bound sessions.
pub static BOUND: LazyLock<(bound::Group, Vec<bound::Signer>)> = LazyLock::new(|| {
    runs::until(|r| runs::keygen(&mut Meter::new(10), &ramp(), Seeds::Fixed("ramp-sessions/bound"), r))
        .unwrap()
});

/// f(0) to f(count - 1), on four threads.
pub fn spread<T: Send>(count: u64, f: impl Fn(u64) -> T + Sync) -> Vec<T> {
    let part = |w: u64| (w..count).step_by(4).map(|x| (x, f(x))).collect::<Vec<_>>();
    let mut all: Vec<(u64, T)> = std::thread::scope(|scope| {
        let start = |w| std::thread::Builder::new().stack_size(16 << 20).spawn_scoped(scope, move || part(w));
        let threads: Vec<_> = (0..4).map(|w| start(w).unwrap()).collect();
        threads.into_iter().flat_map(|t| t.join().unwrap()).collect()
    });
    all.sort_by_key(|x| x.0);
    all.into_iter().map(|x| x.1).collect()
}

/// Party i of a list of all parties.
pub fn at<T>(parties: &[T], i: Party) -> &T {
    &parties[usize::from(i) - 1]
}

/// The name of a numbered session.
pub fn name(purpose: &str, number: u64) -> Name {
    source(purpose, 0, number)
}

/// The first part of the share of a party in a set, mod q.
pub fn share(p: &Signer, set: Parties) -> Vec<Poly> {
    let (x, _, d) = parts::share(p, set).unwrap();
    let inverse = crate::group::power(d as u32, mldsa::Q - 2);
    x[..L].iter().map(|v| v.map(|a| ring::mul(ring::reduce_signed(a), inverse))).collect()
}

/// Adds b to a.
pub fn add(a: &mut [Poly], b: &[Poly]) {
    a.iter_mut().zip(b).for_each(|(x, y)| ring::add_assign(x, y));
}

/// s1, from the sum of the shares of the members of the set that are not listed as corrupt.
pub fn key_from(g: &Group, corrupt: &[&Signer], set: Parties, mut sum: Vec<Poly>) -> Vec<Poly> {
    for p in corrupt.iter().filter(|p| sets::has(set, p.party())) {
        add(&mut sum, &share(p, set));
    }
    sum.iter().zip(&g.fraction).map(|(x, phi)| algebra::minus(x, phi)).collect()
}

/// Whether s1 is short and signs. A long s1 gives no response within the bound of the format.
pub fn signs(g: &Group, s1: &[Poly]) -> bool {
    ring::vector_norm(s1, L) <= 4096 && forges(g.public_key(), s1)
}

/// What the links and the output of a session with an honest coordinator show.
pub struct Ran {
    /// The requests, from Commit on.
    pub requests: Vec<Vec<u8>>,
    /// The replies to each of them.
    pub replies: Vec<Vec<Vec<u8>>>,
    /// The attempts that all signers flagged, as bits.
    pub flagged: u64,
    pub signature: Option<Vec<u8>>,
    /// In a bound session, the replies to Offer and the request of Flag for each signer.
    pub offers: Vec<Vec<u8>>,
    pub flags: Vec<Vec<u8>>,
}

fn common(bits: &[Vec<u8>]) -> u64 {
    let word = |b: &Vec<u8>| b[LONG_HEAD..].iter().rev().fold(0, |w, &x| w << 8 | u64::from(x));
    bits.iter().map(word).fold(u64::MAX, |a, b| a & b)
}

/// A plain session with the crate's coordinator, in which party i draws bytes(i) and all approve the message.
pub fn honest(
    key: &(Group, Vec<Signer>),
    set: Parties,
    name: &Name,
    bytes: impl Fn(Party) -> [u8; 48],
    msg: &[u8],
) -> Ran {
    honest_on(key, set, name, bytes, msg, |_, _| true).unwrap()
}

/// The same, where party i calls Reveal on the message only if calls(i, the request) holds.
pub fn honest_on(
    key: &(Group, Vec<Signer>),
    set: Parties,
    name: &Name,
    bytes: impl Fn(Party) -> [u8; 48],
    msg: &[u8],
    calls: impl Fn(Party, &[u8]) -> bool,
) -> Result<Ran, Abort> {
    let (g, members) = (&key.0, sets::members(set));
    let p = |m: usize| at(&key.1, members[m]);
    let ask = Session::ask(g, name);
    let (states, first): (Vec<_>, Vec<_>) =
        (0..members.len()).map(|m| p(m).on_commit(&ask, &bytes(members[m])).unwrap()).unzip();
    let mut desk = Session::committed(g, set, name, &first).unwrap();
    let reveal = desk.reveal(g, b"", msg).unwrap();
    let step = |(m, c)| match calls(members[m], &reveal) {
        true => ran(p(m).on_reveal(c, &reveal, b"", msg)).map(|x| (Some(x.0), x.1)).unwrap(),
        false => (None, Vec::new()),
    };
    let (states, second): (Vec<_>, Vec<_>) = states.into_iter().enumerate().map(step).unzip();
    let flag = desk.revealed(g, &second)?;
    let step = |(m, r): (_, Option<_>)| ran(p(m).on_flag(r.unwrap(), &flag)).unwrap();
    let (states, third): (Vec<_>, Vec<_>) = states.into_iter().enumerate().map(step).unzip();
    let respond = desk.flagged(g, &third).unwrap();
    let (flagged, signature) = (common(&third), None);
    let (requests, replies) = (vec![ask, reveal, flag], vec![first, second, third]);
    let mut out = Ran { requests, replies, flagged, signature, offers: Vec::new(), flags: Vec::new() };
    if let Some(respond) = respond {
        let step = |(m, f)| ran(p(m).on_respond(f, &respond)).unwrap();
        let fourth: Vec<_> = states.into_iter().enumerate().map(step).collect();
        out.signature = desk.responded(g, &fourth).unwrap();
        out.requests.push(respond);
        out.replies.push(fourth);
    }
    Ok(out)
}

/// A bound session with the crate's coordinator, in which party i draws offer(i) and then commit(i).
pub fn honest_bound(
    set: Parties,
    name: &Name,
    offer: impl Fn(Party) -> [u8; 48],
    commit: impl Fn(Party) -> [u8; 48],
    msg: &[u8],
) -> Ran {
    let (g, members) = (&BOUND.0, sets::members(set));
    let p = |m: usize| at(&BOUND.1, members[m]);
    let ask = bound::Session::ask(g, name);
    let (states, offers): (Vec<_>, Vec<_>) =
        (0..members.len()).map(|m| p(m).on_offer(&ask, &offer(members[m])).unwrap()).unzip();
    let (mut desk, list) = bound::Session::offered(g, set, name, &offers).unwrap();
    let step = |(m, o)| ran(p(m).on_commit(o, &list, &commit(members[m]))).unwrap();
    let (states, first): (Vec<_>, Vec<_>) = states.into_iter().enumerate().map(step).unzip();
    desk.committed(g, &first).unwrap();
    let reveal = desk.reveal(g, b"", msg).unwrap();
    let step = |(m, c)| ran(p(m).on_reveal(c, &reveal, b"", msg)).unwrap();
    let (states, second): (Vec<_>, Vec<_>) = states.into_iter().enumerate().map(step).unzip();
    let flags = desk.revealed(g, &second).unwrap();
    let step = |(m, r): (usize, _)| ran(p(m).on_flag(r, &flags[m])).unwrap();
    let (states, third): (Vec<_>, Vec<_>) = states.into_iter().enumerate().map(step).unzip();
    let respond = desk.flagged(g, &third).unwrap();
    let (flagged, signature) = (common(&third), None);
    let (requests, replies) = (vec![list, reveal, flags[0].clone()], vec![first, second, third]);
    let mut out = Ran { requests, replies, flagged, signature, offers, flags };
    if let Some(respond) = respond {
        let step = |(m, f)| ran(p(m).on_respond(f, &respond)).unwrap();
        let fourth: Vec<_> = states.into_iter().enumerate().map(step).collect();
        out.signature = desk.responded(g, &fourth).unwrap();
        out.requests.push(respond);
        out.replies.push(fourth);
    }
    out
}

impl Ran {
    /// The picks on this message.
    pub fn picks(&self, g: &Group, msg: &[u8]) -> Vec<Option<Pick>> {
        let set = set_in(&self.requests[usize::from(self.offers.is_empty())]);
        let sum = &self.requests[1][self.requests[1].len() - g.row().attempts * g.row().padded_len()..];
        let (ssid, seeds) = self.requests[2][3..].split_at(64);
        picks(g, set, &g.mu(b"", msg).unwrap(), ssid.try_into().unwrap(), sum, seeds).0
    }

    /// The attempts that the request of Respond lists.
    pub fn asked(&self) -> Vec<usize> {
        self.requests.get(3).map_or(Vec::new(), |r| r[LONG_HEAD..].chunks(2).map(|k| k[0].into()).collect())
    }

    /// A copy of party i after Flag: a new process on the old bytes and the recorded requests. It gives its reply too.
    pub fn again(&self, p: &Signer, bytes: &[u8; 48], msg: &[u8]) -> (Flagged, Vec<u8>) {
        let c = p.on_commit(&self.requests[0], bytes).unwrap().0;
        let r = ran(p.on_reveal(c, &self.requests[1], b"", msg)).unwrap().0;
        ran(p.on_flag(r, &self.requests[2])).unwrap()
    }
}

/// The set that a request names after its head.
pub fn set_in(request: &[u8]) -> Parties {
    Parties::from_le_bytes(request[HEAD..HEAD + 8].try_into().unwrap())
}

/// The places of the ones in a word.
pub fn ones(bits: u64) -> Vec<usize> {
    (0..64).filter(|k| bits >> k & 1 == 1).collect()
}

/// The responses of a state on one or two attempts.
pub fn responses(p: &Signer, f: Flagged, wanted: &[usize]) -> Vec<Vec<Poly>> {
    let list: Vec<u8> = wanted.iter().flat_map(|&k| (k as u16).to_le_bytes()).collect();
    let request = [&f.awaits()[..], &list].concat();
    let reply = ran(p.on_respond(f, &request)).unwrap();
    reply[LONG_HEAD..].chunks(RESPONSE).map(|x| pack::take(x, 23, L)).collect()
}

/// The signature of a pick on the sum of all responses, if it fits the format.
pub fn combine(g: &Group, p: &Pick, sum: &[Poly]) -> Option<Vec<u8>> {
    let (mut z, mut sig) = (steer::offset(p.offset), vec![0; Set::MlDsa65.sig_len()]);
    add(&mut z, sum);
    z.iter_mut().zip(&g.fraction).for_each(|(z, phi)| ring::sub_assign(z, &ring::multiply(&p.c, phi)));
    g.key.assemble_for(&p.c, &p.hash, &z, &p.w1, &mut sig).then_some(sig)
}

/// The nonce of attempt k in a plain session, under a value for the own key of the party.
pub fn nonce(g: &Group, i: Party, own: &[u8; 32], bytes: &[u8; 48], k: usize) -> piece::Vector {
    let token = hash::token(g.id(), i, own, bytes);
    piece::draw(&g.nonce, &hash::nonce(&token.0, k as u16, g.nonce.blocks()).0).0.0.to_vec()
}

/// The response of a party with no mask.
pub fn bare(p: &Signer, set: Parties, bytes: &[u8; 48], k: usize, c: &Poly) -> Vec<Poly> {
    let y = nonce(p.group(), p.party(), &at(&p.keys, p.party()).0, bytes, k);
    let mut out: Vec<Poly> = share(p, set).iter().map(|x| ring::multiply(c, x)).collect();
    add(&mut out, &y[..L].iter().map(ring::lifted).collect::<Vec<_>>());
    out
}

/// The pairs among these sessions whose two signatures give a key that signs. It reads the signatures alone.
pub fn keys_in(g: &Group, sessions: &[Ran]) -> usize {
    let read = |x: &Ran| algebra::parts(Set::MlDsa65, x.signature.as_ref()?);
    let all: Vec<_> = sessions.iter().filter_map(read).collect();
    let pairs = all.iter().enumerate().flat_map(|(n, a)| all[..n].iter().map(move |b| (a, b)));
    let (mut count, mut known) = (0, None);
    for s1 in pairs.filter_map(|(a, b)| from_responses(&a.1, &a.0, &b.1, &b.0)) {
        if known.as_ref() == Some(&s1) || signs(g, &s1) {
            (count, known) = (count + 1, Some(s1));
        }
    }
    count
}

/// A session of a lying coordinator after Flag. It may wait for its request of Respond.
pub struct Open {
    pub set: Parties,
    pub picks: Vec<Option<Pick>>,
    /// The opened sums of the commitments.
    pub sums: Vec<Poly>,
    label: Digest,
    states: Vec<(Party, Flagged)>,
    /// The bits of each running process, and the attempts that all of them flagged.
    pub bits: Vec<u64>,
    pub flagged: u64,
}

/// The digests and the sum of a request of Reveal. A member with no reply to Commit gets a digest of a seed that the
/// coordinator makes up, and cells of zeros. The coordinator adds change to the cells of the sum.
fn request(
    g: &Group,
    set: Parties,
    reply: &dyn Fn(Party) -> Option<Vec<u8>>,
    turn: u64,
    change: &[Poly],
) -> (Vec<u8>, Vec<u8>) {
    let (row, mut digests, mut total) = (g.row(), Vec::new(), change.to_vec());
    for j in sets::members(set) {
        let made_up = || {
            let seed: [u8; 48] = source("made-up", j.into(), turn);
            let pads = hash::commit_pad(g.id(), j, &seed, 0, row.attempts, row.padded_len());
            [&[0; HEAD][..], &hash::commit(g.id(), j, &seed), &pads.0].concat()
        };
        let value = reply(j).unwrap_or_else(made_up);
        digests.extend(&value[HEAD..HEAD + 64]);
        padded::add(&pack::take(&value[HEAD + 64..], row.bits, K * row.attempts), row.bits, &mut total);
    }
    let mut sum = vec![0; row.attempts * row.padded_len()];
    pack::put(&total, row.bits, &mut sum, 0);
    (digests, sum)
}

/// A change of the sum that turns the top bit of one cell of each attempt, at a place that the number names.
pub fn turned(g: &Group, turn: u64) -> Vec<Poly> {
    let mut out = vec![[0; 256]; K * g.row().attempts];
    for k in 0..g.row().attempts {
        out[K * k + (turn as usize / 256) % K][turn as usize % 256] = 1 << (g.row().bits - 1);
    }
    out
}

/// A change of the sum at 7 of 10 by uniform cells.
pub fn uniform(purpose: &str, turn: u64) -> Vec<Poly> {
    pack::take(&source::<11_520>(purpose, 0, turn), 10, K * 6)
}

/// The picks, the label and the opened sums.
type Public = (Vec<Option<Pick>>, Digest, Vec<Poly>);

fn picks(g: &Group, set: Parties, mu: &Digest, ssid: &Digest, sum: &[u8], seeds: &[u8]) -> Public {
    let w = padded::open(g, &sets::members(set), sum, seeds, 0, g.row().attempts);
    let picks: Vec<_> = w.chunks(K).map(|w| steer::steer(&g.steer, g.row().hidden, mu, w)).collect();
    let field = |p: &Option<Pick>| p.as_ref().map_or(vec![0; 1 + HASH], |p| [&[1], &p.hash[..]].concat());
    let label = hash::label(ssid, &picks.iter().flat_map(field).collect::<Vec<u8>>());
    (picks, label, w)
}

fn opened(set: Parties, picks: Public, done: Vec<(Party, (Flagged, Vec<u8>))>) -> Open {
    let bits: Vec<u64> = done.iter().map(|x| common(std::slice::from_ref(&x.1.1))).collect();
    let flagged = bits.iter().fold(u64::MAX, |a, b| a & b);
    let states = done.into_iter().map(|x| (x.0, x.1.0)).collect();
    Open { set, picks: picks.0, label: picks.1, sums: picks.2, states, bits, flagged }
}

/// A state after Commit with its party and its reply.
pub type Waiting<S> = (Party, (S, Vec<u8>));

/// Reveal and Flag of a plain session on these states, each under its own head. Nobody runs at the other places.
pub fn lying(
    key: &(Group, Vec<Signer>),
    set: Parties,
    states: Vec<Waiting<Committed>>,
    msg: &[u8],
    turn: u64,
    change: &[Poly],
) -> Result<Open, Abort> {
    let g = &key.0;
    let reply = |j| states.iter().find(|x| x.0 == j).map(|x| x.1.1.clone());
    let (digests, sum) = request(g, set, &reply, turn, change);
    let body = [&set.to_le_bytes()[..], &digests, &sum].concat();
    let mut revealed = Vec::new();
    for (i, (c, _)) in states {
        let request = [&c.awaits()[..], &body].concat();
        revealed.push((i, ran(at(&key.1, i).on_reveal(c, &request, b"", msg))?));
    }
    let seed = |j: Party| match revealed.iter().find(|x| x.0 == j) {
        Some(x) => x.1.1[LONG_HEAD..].to_vec(),
        None => source::<48>("made-up", j.into(), turn).to_vec(),
    };
    let seeds: Vec<u8> = sets::members(set).into_iter().flat_map(seed).collect();
    let mut done = Vec::new();
    for (i, (r, _)) in revealed {
        let request = [&r.awaits()[..], &seeds].concat();
        done.push((i, ran(at(&key.1, i).on_flag(r, &request))?));
    }
    let mu = g.mu(b"", msg)?;
    Ok(opened(set, picks(g, set, &mu, &hash::session(g.id(), &mu, set, &digests, &sum), &sum, &seeds), done))
}

/// The same in a bound session on the list that the request of Commit names. The coordinator forms the gates of
/// corrupt members from their stores and sends zeros for a gate that it lacks. Under shown it files each seed that
/// opens, by its digest, and it takes a seed from there if the covers do not come off.
pub fn lying_bound(
    corrupt: &[&Signer],
    list: &[u8],
    states: Vec<Waiting<bound::Committed>>,
    msg: &[u8],
    turn: u64,
    shown: &mut HashMap<Vec<u8>, Vec<u8>>,
) -> Result<Open, Abort> {
    let (g, set) = (&BOUND.0.0, set_in(list));
    let reply = |j| states.iter().find(|x| x.0 == j).map(|x| x.1.1.clone());
    let (digests, sum) = request(g, set, &reply, turn, &turned(g, turn));
    let mu = g.mu(b"", msg)?;
    let ssid = labels::bound::session(g.id(), &mu, set, &digests, &sum, &list[HEAD + 8..]);
    let mut revealed = Vec::new();
    for (i, (c, _)) in states {
        let request = [&c.awaits()[..], &digests, &sum].concat();
        revealed.push((i, ran(at(&BOUND.1, i).on_reveal(c, &request, b"", msg))?));
    }
    let gate = |from: Party, to: Party| {
        let place = LONG_HEAD + 48 + 32 * sets::place(set & !sets::one(from), to);
        match (revealed.iter().find(|x| x.0 == from), corrupt.iter().find(|p| p.party() == from)) {
            (Some(x), _) => x.1.1[place..place + 32].to_vec(),
            (_, Some(p)) => labels::bound::gate(&p.keys[usize::from(to) - 1].0, &ssid, from, to).0.to_vec(),
            _ => vec![0; 32],
        }
    };
    let (mut seeds, mut sums) = (Vec::new(), HashMap::new());
    for (m, j) in sets::members(set).into_iter().enumerate() {
        let Some(x) = revealed.iter().find(|x| x.0 == j) else {
            seeds.extend(source::<48>("made-up", j.into(), turn));
            continue;
        };
        let (mut seed, mut total) = (x.1.1[LONG_HEAD..LONG_HEAD + 48].to_vec(), vec![0; 32]);
        for l in sets::members(set & !sets::one(j)) {
            wipe::xor(&mut seed, &labels::bound::cover(&ssid, l, j, &gate(l, j)).0[..]);
            wipe::xor(&mut total, &gate(l, j));
        }
        let digest = digests[64 * m..64 * m + 64].to_vec();
        if hash::commit(g.id(), j, &seed)[..] == digest {
            shown.insert(digest.clone(), seed.clone());
        }
        seeds.extend(shown.get(&digest).unwrap_or(&seed));
        sums.insert(j, total);
    }
    let mut done = Vec::new();
    for (i, (r, _)) in revealed {
        let request = [&r.awaits()[..], &seeds, &sums[&i]].concat();
        done.push((i, ran(at(&BOUND.1, i).on_flag(r, &request))?));
    }
    Ok(opened(set, picks(g, set, &mu, &ssid, &sum, &seeds), done))
}

impl Open {
    /// The challenge of attempt k.
    pub fn c(&self, k: usize) -> Poly {
        self.picks[k].as_ref().unwrap().c
    }

    /// Respond on one or two attempts. For each, the sum of the responses without the masks toward corrupt members.
    pub fn release(self, honest: &[&Signer], corrupt: &[&Signer], wanted: &[usize]) -> Vec<Vec<Poly>> {
        let mut out = vec![vec![[0; 256]; L]; wanted.len()];
        for (i, f) in self.states {
            let reply = responses(honest[usize::from(i) - 1], f, wanted);
            for (m, &k) in wanted.iter().enumerate() {
                add(&mut out[m], &reply[m]);
                for p in corrupt.iter().filter(|p| sets::has(self.set, p.party())) {
                    let mask = hash::mask(&parts::pair_key(p, i).unwrap(), &self.label, k as u16, 2560 * L);
                    party::add_mask(&mask.0, i > p.party(), &mut out[m]);
                }
            }
        }
        out
    }
}

/// How a hunt ends.
pub struct Hunt {
    /// The sessions that it opened, and the refusals among them.
    pub sessions: u64,
    pub refused: Vec<Abort>,
    /// The quotients (z - z') / (c - c') that it formed, and whether the last one was the gain.
    pub tried: u64,
    pub won: bool,
}

/// Opens up to cap sessions of one set and lets them wait after Flag. Once two of them have an attempt that all running
/// processes flagged, it asks both for this attempt and divides. It stops when gain takes the quotient.
pub fn hunt(
    honest: &[&Signer],
    corrupt: &[&Signer],
    cap: u64,
    mut open: impl FnMut(u64) -> Result<Open, Abort>,
    gain: impl Fn(Vec<Poly>) -> bool,
) -> Hunt {
    let (mut out, mut waiting) =
        (Hunt { sessions: 0, refused: Vec::new(), tried: 0, won: false }, Vec::<Open>::new());
    while out.sessions < cap && !out.won {
        out.sessions += 1;
        let new = match open(out.sessions) {
            Ok(new) => new,
            Err(why) => {
                out.refused.push(why);
                continue;
            }
        };
        let fits = |old: &Open, k: usize| {
            (old.flagged & new.flagged) >> k & 1 == 1
                && algebra::inverse(&algebra::minus(&old.c(k), &new.c(k))).is_some()
        };
        let both = |(n, old)| (0..new.picks.len()).find(|&k| fits(old, k)).map(|k| (n, k));
        let Some((n, k)) = waiting.iter().enumerate().find_map(both) else {
            waiting.push(new);
            continue;
        };
        let old = waiting.remove(n);
        let (c, d) = (old.c(k), new.c(k));
        let (z, y) = (old.release(honest, corrupt, &[k]), new.release(honest, corrupt, &[k]));
        out.tried += 1;
        out.won = gain(from_responses(&z[0], &c, &y[0], &d).unwrap());
    }
    out
}

/// The outcome of several hunts in words, with the mean count of sessions and its standard error.
pub fn told(all: &[Hunt], gain: &str) -> String {
    let won = all.iter().filter(|h| h.won).count();
    let (sessions, tried): (u64, u64) =
        (all.iter().map(|h| h.sessions).sum(), all.iter().map(|h| h.tried).sum());
    if won > 0 {
        let mean =
            |e| all.iter().filter(|h| h.won).map(|h| h.sessions.pow(e)).sum::<u64>() as f64 / won as f64;
        let error = ((mean(2) - mean(1).powi(2)) / won as f64).sqrt();
        return format!("{gain} in {won} runs of {}, after {:.1} +- {error:.1} sessions", all.len(), mean(1));
    }
    let refused: Vec<Abort> = all.iter().flat_map(|h| h.refused.clone()).collect();
    match refused.first() {
        Some(why) => {
            format!("{} of {sessions} sessions end in a refusal, the first with {why:?}", refused.len())
        }
        None => format!("{gain} in no run of {}, with {tried} quotients from {sessions} sessions", all.len()),
    }
}

/// References to all parties of a key.
pub fn all(parties: &[Signer]) -> Vec<&Signer> {
    parties.iter().collect()
}

/// The same for the bound key.
pub fn all_bound() -> Vec<&'static Signer> {
    BOUND.1.iter().map(|p| &p.0).collect()
}
