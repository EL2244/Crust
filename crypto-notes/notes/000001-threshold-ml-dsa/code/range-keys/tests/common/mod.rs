//! One driver for the demo and the tests.
#![allow(dead_code)]
pub mod evil;

use harness::meter::Silence;
use harness::seed::Seeds;
use harness::{Meter, Phase, To};
use mldsa::Set;
use nilas::list::List;
use range_keys::card::VOUCH;
use range_keys::coordinator::{Fault, Key, Opened, Outcome, lives, relay};
use range_keys::keygen::{JOIN, hello};
use range_keys::signer::Signer;
use range_keys::{Abort, Group, Identity, Shape, Terms};
use std::cell::RefCell;

pub const DOMAIN: [u8; 32] = [7; 32];

pub struct Committee {
    pub group: Group,
    pub list: Vec<u8>,
    pub identities: Vec<Identity>,
    /// The same keys as signers outside the crate, which take the contexts of joins and vouches.
    pub signers: Vec<nilas::certificate::Identity>,
    pub seeds: Seeds,
    /// The identity that the host hands to each party in round 9.
    pub voucher: fn(usize) -> usize,
    /// Whether the identity keys sign outside the calls of the crate.
    pub outside: bool,
}

pub fn committee(n: usize, seeds: Seeds) -> Committee {
    let both = |i| {
        let seed = seeds.get("identity", i, 0);
        let outside = nilas::certificate::Identity::from_seed(Set::MlDsa65, &seed).unwrap();
        (Identity::from_seed(Set::MlDsa65, &seed).unwrap(), outside)
    };
    let (identities, signers): (Vec<_>, Vec<_>) = (0..n).map(both).unzip();
    let keys: Vec<_> = identities.iter().map(|i| i.public_key().to_vec()).collect();
    let list = List::encode(Set::MlDsa65, (n - 1) / 3 + 1, 1 << 40, &keys);
    Committee {
        group: Group::new(&DOMAIN, &list).unwrap(),
        list,
        identities,
        signers,
        seeds,
        voucher: |i| i,
        outside: false,
    }
}

pub fn terms() -> Terms {
    Terms { not_before: 1000, not_after: 2000, note: Vec::new() }
}

thread_local! {
    /// Each refusal in key generation on this thread, with the number of the party less one.
    pub static REFUSALS: RefCell<Vec<(usize, Abort)>> = const { RefCell::new(Vec::new()) };
}

/// One round on the parties that are still in the session. A party that refuses or is cut off drops out.
fn step<P: Send, Q: Send>(
    meter: &mut Meter,
    states: Vec<Option<P>>,
    requests: &[Vec<u8>],
    call: impl Fn(usize, P, &[u8]) -> Result<(Q, Vec<u8>), Abort> + Sync,
) -> (Vec<Option<Q>>, Vec<Vec<u8>>) {
    let n = states.len();
    let ids: Vec<usize> = (0..n).filter(|&i| states[i].is_some()).collect();
    let each: Vec<Vec<u8>> = ids.iter().map(|&i| requests[i].clone()).collect();
    let moves = meter.round_by_value(&ids, states.into_iter().flatten().collect(), To::Each(&each), call);
    let mut next: Vec<Option<Q>> = (0..n).map(|_| None).collect();
    let mut replies = vec![Vec::new(); n];
    for (i, moved) in ids.into_iter().zip(moves) {
        match moved {
            Ok((state, reply)) => (next[i], replies[i]) = (Some(state), reply),
            Err(Silence::Aborted(why)) => REFUSALS.with_borrow_mut(|log| log.push((i, why))),
            Err(Silence::Dropped) => (),
        }
    }
    (next, replies)
}

pub struct Made {
    pub signers: Vec<Option<Signer>>,
    pub key: Key,
    pub card: Vec<u8>,
    pub named: Vec<u8>,
    pub next: usize,
    /// Parties that sent false shares. They are asked last.
    pub shunned: Vec<u8>,
}

/// The nine rounds. They count as offline signing work, since a key comes with its nonces.
pub fn keygen(meter: &mut Meter, c: &Committee, shape: Shape, number: u64) -> Result<Made, Fault> {
    keygen_among(meter, c, shape, number, c.group.n())
}

/// The same, with the first parties alone.
pub fn keygen_among(
    meter: &mut Meter,
    c: &Committee,
    shape: Shape,
    number: u64,
    present: usize,
) -> Result<Made, Fault> {
    let (g, n, seeds) = (&c.group, c.group.n(), c.seeds);
    let lasting = |i: usize| seeds.get::<32>("lasting", i, 0);
    let rnd = |i: usize, k: u64| seeds.get::<32>("rnd", i, 4 * number + k);
    let own = |k: u64| ct::open(seeds.get::<64>("coordinator", 0, 4 * number + k));
    let all = |request: Vec<u8>| vec![request; n];
    meter.begin(Phase::Offline);
    let first = (0..n).map(|i| (i < present).then_some(())).collect();
    let (states, hellos) = step(meter, first, &all(Vec::new()), |i, _, _| {
        hello(g, i + 1, &seeds.get("hello", i, number), &lasting(i))
    });
    let lives = meter.coordinator(|| lives(g, &hellos));
    let (states, joins) = step(meter, states, &all(lives.clone()), |i, p, m| {
        let identity = &c.identities[i];
        let seed = seeds.get("join", i, number);
        if !c.outside {
            return p.join(g, identity, shape, &terms(), m, &seed, &lasting(i), &rnd(i, 0));
        }
        let (p, keys) = p.join_unsigned(g, identity.public_key(), shape, &terms(), m, &seed, &lasting(i))?;
        let signature = c.signers[i].sign(&JOIN, &p.to_sign(), &rnd(i, 0)).unwrap();
        Ok((p, [keys, signature].concat()))
    });
    let (opened, requests) = meter.coordinator(|| Opened::new(g, shape, &terms(), &lives, &joins))?;
    let (states, dealings) = step(meter, states, &requests, |i, p, m| {
        p.deal(g, m, &seeds.get("deal", i, number), &lasting(i), &rnd(i, 1))
    });
    let (checking, requests) = meter.coordinator(|| opened.check(g, dealings))?;
    let (states, verdicts) = step(meter, states, &requests, |_, p, m| p.check(g, m));
    drop(requests);
    let salt = ct::open(seeds.get("salt", 0, number));
    let (counted, request) = meter.coordinator(|| checking.count(g, &verdicts, &[], &salt))?;
    let mut named = counted.named.clone();
    let (states, echoes) = step(meter, states, &all(request), |_, p, m| p.echo(g, m));
    let tags = meter.coordinator(|| relay(g, &echoes));
    let (states, spares) = step(meter, states, &tags, |_, p, m| p.spares(g, m));
    let (planned, request) = meter.coordinator(|| counted.plan(g, &spares, &own(0)))?;
    named.extend(&planned.named);
    let (states, echoes) = step(meter, states, &all(request), |_, p, m| p.echo(g, m));
    let tags = meter.coordinator(|| relay(g, &echoes));
    let (states, shares) = step(meter, states, &tags, |_, p, m| p.open(g, m));
    let (key, request) = meter.coordinator(|| planned.open(g, &shares, &own(1)))?;
    named.extend(&key.named);
    let (signers, vouches) = step(meter, states, &all(request), |i, p, m| {
        let identity = &c.identities[(c.voucher)(i)];
        if !c.outside {
            return p.vouch(g, identity, m, &rnd(i, 2));
        }
        let (p, statement) = p.vouch_unsigned(g, identity.public_key(), m)?;
        Ok((p, c.signers[(c.voucher)(i)].sign(&VOUCH, &statement, &rnd(i, 2)).unwrap()))
    });
    let card = meter.coordinator(|| key.card(g, &vouches))?;
    named.sort();
    named.dedup();
    Ok(Made { signers, key, card, named, next: 0, shunned: Vec::new() })
}

type Call<'a> = &'a (dyn Fn(&mut Signer, &[u8]) -> Result<Vec<u8>, Abort> + Sync);

/// One round on the listed signers. Replies fill their places in out.
fn ask(
    meter: &mut Meter,
    made: &mut Made,
    ids: &[usize],
    each: Vec<Vec<u8>>,
    call: Call,
    out: &mut [Vec<u8>],
) {
    let replies =
        meter.round(ids, &mut made.signers, To::Each(&each), |_, p, m| call(p.as_mut().unwrap(), m));
    for (&i, reply) in ids.iter().zip(replies) {
        let reply: Result<Vec<u8>, Silence<Abort>> = reply;
        out[i] = reply.unwrap_or_default();
    }
}

/// One attempt at the next index. In calm f + 1 parties, in turn, send shares, and the others are asked if that fails.
pub fn attempt(meter: &mut Meter, c: &Committee, made: &mut Made, message: &[u8]) -> Result<Outcome, Fault> {
    let (g, n, v) = (&c.group, c.group.n(), made.next);
    made.next += 1;
    let own = |k: u64| ct::open(c.seeds.get::<64>("decode", v, k));
    let head = (v as u32).to_le_bytes();
    let live: Vec<usize> = (0..n).filter(|&i| made.signers[i].is_some()).collect();
    let (mut at, request) = meter.coordinator(|| made.key.request(g, v, b"", message))?;
    let mut echoes = vec![Vec::new(); n];
    ask(meter, made, &live, vec![request; live.len()], &|p, m| p.echo(g, m, v, b"", message), &mut echoes);
    let tags = meter.coordinator(|| relay(g, &echoes));
    let live: Vec<usize> = live.into_iter().filter(|&i| !echoes[i].is_empty()).collect();
    let good: Vec<usize> = live.iter().copied().filter(|&i| !made.shunned.contains(&(i as u8 + 1))).collect();
    let turn = |k: usize| (k + good.len() - v * (g.f() + 1) % good.len()) % good.len() <= g.f();
    let first: Vec<usize> = (0..good.len()).filter(|&k| turn(k)).map(|k| good[k]).collect();
    let rest: Vec<usize> = live.iter().copied().filter(|i| !first.contains(i)).collect();

    let with_tags = |ids: &[usize]| ids.iter().map(|&i| [&head[..], &tags[i]].concat()).collect::<Vec<_>>();
    let mut shares = vec![Vec::new(); n];
    let each = meter.coordinator(|| with_tags(&first));
    ask(meter, made, &first, each, &|p, m| p.open(g, m), &mut shares);
    let mut openings = meter.coordinator(|| made.key.open(g, &mut at, &shares, &own(0)));
    if openings == Err(Fault::TooFew) {
        let each = meter.coordinator(|| with_tags(&rest));
        ask(meter, made, &rest, each, &|p, m| p.open(g, m), &mut shares);
        openings = meter.coordinator(|| made.key.open(g, &mut at, &shares, &own(2)));
    }
    made.shunned.extend(&at.named);
    let openings = openings?;

    let third = |i: usize, want: bool| {
        let held = !shares[i].is_empty();
        [&head[..], &[want as u8], &openings, if held { &[][..] } else { &tags[i] }].concat()
    };
    let mut responses = vec![Vec::new(); n];
    let each = meter.coordinator(|| live.iter().map(|&i| third(i, first.contains(&i))).collect());
    ask(meter, made, &live, each, &|p, m| p.answer(g, m), &mut responses);
    let mut outcome = meter.coordinator(|| made.key.combine(g, &at, &responses, &own(1)));
    if outcome == Err(Fault::TooFew) {
        let each = meter.coordinator(|| rest.iter().map(|&i| third(i, true)).collect());
        ask(meter, made, &rest, each, &|p, m| p.answer(g, m), &mut responses);
        outcome = meter.coordinator(|| made.key.combine(g, &at, &responses, &own(3)));
    }
    let held: Vec<usize> = (0..n).filter(|&i| made.signers[i].is_some()).collect();
    meter.local(&held, &mut made.signers, |_, p| p.as_mut().unwrap().forget(v));
    outcome
}

/// Attempts until the message is signed. It gives the signature and the parties named on the way.
pub fn sign(
    meter: &mut Meter,
    c: &Committee,
    made: &mut Made,
    message: &[u8],
) -> Result<(Vec<u8>, Vec<u8>), Fault> {
    meter.begin(Phase::Online);
    let (mut named, known) = (Vec::new(), made.shunned.len());
    loop {
        match attempt(meter, c, made, message) {
            Ok(Outcome::Signed(signature, liars)) => {
                meter.attempts(1, 1);
                harness::stock::assert_verifies(made.key.public_key(), b"", message, &signature);
                meter.signed();
                made.shunned.extend(liars);
                named.extend(&made.shunned[known..]);
                return Ok((signature, named));
            }
            Ok(Outcome::Missed) => meter.attempts(1, 0),
            Err(Fault::BadLot(dealer)) => {
                meter.attempts(1, 0);
                named.push(dealer);
            }
            Err(fault) => return Err(fault),
        }
    }
}
