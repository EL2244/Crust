//! One exchange for each batch. A corrupt signer finishes a batch, and then has the honest one run its exchange
//! again. In the second run it makes each masked opening of the nonce side the complement of the first, so the next
//! half of the honest signer moves by its half of that bit of I_A + I_B (plus the bit of r at E1). Bits 3 to 15 put
//! the hidden xi_J in an interval of 8q / 2^16, and each response on it then shows c s1 up to 64 at each place.
use attacks_nunatak::dealing::{self, Body, Link, bit, planes};
use attacks_nunatak::group::{Host, ROLES, generated};
use attacks_nunatak::insider::{Batch, Insider};
use attacks_nunatak::ring::{centred, minus, plus, scaled, times};
use attacks_nunatak::{judge, report, slabs, turns};
use harness::seed::{Seeds, fixed};
use mldsa::{Poly, Q};
use nunatak::Abort;
use nunatak::adder::{Dealt, Planes, Proof, Shares, Side};
use nunatak::engine::{self, OldNonce, Plan, Signer};
use nunatak::hash::{self, Key, Sid};
use nunatak::pieces::NoncePiece;
use rayon::prelude::*;

const FRESH: usize = 16;

fn plan() -> Plan {
    Plan { roles: ROLES, fresh: FRESH, old: Vec::new(), attempts: (0..64).map(|t| t % FRESH).collect() }
}

fn keep(me: &mut Insider, signer: &Signer) -> Batch {
    let p = signer.prepared().unwrap();
    me.nonces.extend((0..FRESH).map(|j| (OldNonce { sid: p.sid, number: j as u32 }, p.rounding[j].clone())));
    Batch { sid: p.sid, plan: plan(), masked: p.masked.clone(), tags: p.tags.clone() }
}

/// The body for opening j of the second run, from both halves of the first run and the other's half of the second.
fn complement(j: usize, mine: &[Body], halves: [&[Vec<u8>]; 3]) -> Body {
    let half = (0..160 * FRESH).map(|i| !(halves[0][j][i] ^ halves[1][j][i] ^ halves[2][j][i])).collect();
    Body { swap: mine[0].swap.clone().filter(|_| j == 0), halves: vec![half], ..Body::default() }
}

fn halves(bodies: &[Body]) -> Vec<Vec<u8>> {
    bodies.iter().flat_map(|b| b.halves.clone()).collect()
}

/// The middle of the interval of each hidden xi_J. known holds what the corrupt signer adds to the moves of the
/// other's halves to get the bits of I_A + I_B, and own is the index of its own piece.
fn middles(first: &[Vec<u8>], second: &[Vec<u8>], known: &Planes, own: &Planes) -> Vec<u32> {
    let (before, after, own) = (planes(&first[1..14]), planes(&second[1..14]), own.unslice());
    let middle = |c: usize| {
        let a =
            |j: usize| u32::from(bit(known, 3 + j, c) ^ bit(&before, j, c) ^ bit(&after, j, c)) << (3 + j);
        let cell = ((0..13).map(a).sum::<u32>() + 4).wrapping_sub(own[c]) & 0xffff;
        ((u64::from(cell) * u64::from(Q)) >> 16) as u32
    };
    (0..1280 * FRESH).map(middle).collect()
}

/// A corrupt E1: a batch by the steps of section 4, and then its first message again.
fn as_first(e1: &mut Insider, e2: &mut Host, d: &Host, n1: &[u8; 32]) -> (Batch, Result<Vec<u32>, Abort>) {
    let (plan, ka, kc) = (plan(), e1.pair[ROLES.a()], e1.pair[ROLES.c()]);
    let answer = e2.join(ROLES, &engine::begin(&plan, n1)).unwrap();
    let rq = engine::request(&e1.public.tr, &plan, n1, answer[..32].try_into().unwrap());
    let sid = hash::sid(&rq);
    let tagged = [&rq, &engine::request_tag(&ka, &sid, true)[..], &answer[32..]].concat();
    let reply = d.party.deal(ROLES, &tagged).unwrap();
    let (one, two) = dealing::parts(&reply);
    let digests = &dealing::unseal(&ka, &sid, one)[..384];
    let (mut signer, first) = engine::open_first(&e1.keys(), &rq, Vec::new(), one, two).unwrap();
    let (mut link, head) = (Link::new(kc, sid, &plan, digests), &first[..4 + two.len()]);
    let (mut mine, mut theirs) = (vec![link.read(true, &first[head.len()..])], Vec::new());
    let mut next = Some(first.clone());
    while let Some(body) = next.and_then(|message| e2.party.exchange(&message).unwrap()) {
        theirs.extend(link.read(false, &body).halves);
        next = signer.exchange(&body).unwrap();
        mine.extend(next.iter().map(|message| link.read(true, message)));
    }
    let mut second = || {
        let (mut link, mut again) = (Link::new(kc, sid, &plan, digests), vec![theirs[0].clone()]);
        for j in 0..13 {
            let body = link.write(true, &complement(j, &mine, [&halves(&mine), &theirs, &again]));
            let message = if j == 0 { [head, &body].concat() } else { body };
            again.push(link.read(false, &e2.party.exchange(&message)?.unwrap()).halves.pop().unwrap());
        }
        Ok(again)
    };
    let again: Result<Vec<Vec<u8>>, Abort> = second();
    e2.party.abandon();
    let ia = dealing::nonce_indices(&ka, &sid, &plan, false);
    let own = Shares::first(Side::Nonce, &ia, &dealing::first_draws(&ka, &sid, dealing::sides(&plan)[0])).a;
    (keep(e1, &signer), again.map(|again| middles(&theirs, &again, &own, &ia)))
}

/// A corrupt E2: a batch by the steps of section 4, and then the dealer's message to E1 again. The dealt bytes are 35
/// planes of 160 bytes for a nonce and 32 planes of 192 bytes for an attempt.
fn as_second(e2: &mut Insider, e1: &mut Host, d: &Host, n2: &[u8; 32]) -> (Batch, Result<Vec<u32>, Abort>) {
    let (plan, kb, kc) = (plan(), e2.pair[ROLES.b()], e2.pair[ROLES.c()]);
    let n1 = engine::read_begin(&e1.begin(plan.clone()).unwrap()).unwrap().1;
    let sid = hash::sid(&engine::request(&e2.public.tr, &plan, &n1, n2));
    let request = e1.party.ask(&[*n2, engine::request_tag(&kb, &sid, false)].concat()).unwrap();
    let reply = d.party.deal(ROLES, &request).unwrap();
    let first = e1.party.dealt(&reply).unwrap();
    let (plain, mut at) =
        (dealing::unseal(&kb, &sid, dealing::parts(&first).0), 35 * 160 * FRESH + 32 * 192 * 64);
    let mut digests = dealing::digest(&kb, &sid, 0, &plain[..at]).to_vec();
    for (i, size) in dealing::level_bytes(&dealing::shape(Proof::Dealer, &plan)).into_iter().enumerate() {
        digests.extend(dealing::digest(&kb, &sid, i + 1, &plain[at..at + size]));
        at += size;
    }
    let (mut signer, answer) =
        engine::open_second(&e2.keys(), plan.clone(), &n1, n2, Vec::new(), &first).unwrap();
    let mut link = Link::new(kc, sid, &plan, &digests);
    let (mut theirs, mut mine, mut next) =
        (link.read(true, dealing::parts(&first).1).halves, Vec::new(), Some(answer));
    while let Some(body) = next {
        mine.push(link.read(false, &body));
        let message = e1.party.exchange(&body).unwrap().unwrap();
        theirs.extend(link.read(true, &message).halves);
        next = signer.exchange(&message).unwrap();
    }
    let mut second = || {
        let mut link = Link::new(kc, sid, &plan, &digests);
        let mut again = link.read(true, dealing::parts(&e1.party.dealt(&reply)?).1).halves;
        for j in 0..13 {
            let body = link.write(false, &complement(j, &mine, [&halves(&mine), &theirs, &again]));
            again.extend(link.read(true, &e1.party.exchange(&body)?.unwrap()).halves);
        }
        Ok(again)
    };
    let again: Result<Vec<Vec<u8>>, Abort> = second();
    e1.party.abandon();
    let (ib, mut known) =
        (dealing::nonce_indices(&kb, &sid, &plan, false), dealing::nonce_indices(&kc, &sid, &plan, true));
    let carry = Dealt::decode(Side::Nonce, 20 * FRESH, &plain, 0).unwrap().0.carry;
    (0..known.data.len()).for_each(|i| known.data[i] ^= ib.data[i] ^ carry.data[i]);
    (keep(e2, &signer), again.map(|again| middles(&theirs, &again, &known, &ib)))
}

/// What the corrupt signer has gathered, and the judge's count of hidden values inside their intervals.
#[derive(Default)]
struct Gathered {
    samples: Vec<(Vec<i32>, Vec<f64>)>,
    tried: usize,
    inside: (usize, usize),
}

impl Gathered {
    fn add(&mut self, me: &Insider, psi: &[u32], c: &Poly, middle: &[u32]) {
        let held = (0..3).filter(|&j| j != me.number).fold(vec![0; 1280], |sum, j| plus(&sum, &me.s1[j]));
        let y = centred(&plus(&minus(psi, middle), &scaled(&times(c, &held), 8)));
        self.samples.push((centred(c), y.iter().map(|&v| f64::from(v) / 8.0).collect()));
    }

    fn judge(&mut self, hidden: &Key, sid: &Sid, middles: &[u32]) {
        let xi: Vec<u32> = (0..FRESH).flat_map(|j| NoncePiece::expand(hidden, sid, j as u32).xi()).collect();
        self.inside.0 += centred(&minus(&xi, middles)).iter().filter(|gap| gap.abs() <= 512).count();
        self.inside.1 += xi.len();
    }

    /// The outcome, once a fit on 40, 50, 60 or more responses gives the key.
    fn key(&mut self, pk: &[u8], what: &str) -> Option<String> {
        while self.tried + 10 <= self.samples.len() {
            self.tried += 10;
            let one = |p: usize| {
                let of = self.samples[..self.tried].iter().map(|s| (&s.0[..], &s.1[256 * p..256 * (p + 1)]));
                slabs::fit(&of.collect::<Vec<(&[i32], &[f64])>>(), 64.0)
            };
            if self.tried >= 40
                && judge::signs(pk, &(0..5).into_par_iter().flat_map(one).collect::<Vec<u32>>())
            {
                let ((inside, all), count) = (self.inside, self.tried);
                return Some(format!("xi within 512 at {inside} of {all} places; key from {count} {what}"));
            }
        }
        None
    }
}

/// E2 approves a message for each start.
fn corrupt_first(name: &'static str) -> String {
    let seeds = Seeds::Fixed(name);
    let shares = generated(seeds);
    let (mut e1, mut e2, d) =
        (Insider::new(&shares[0]), Host::start(&shares[1], seeds), Host::start(&shares[2], seeds));
    let mut gathered = Gathered::default();
    for number in 0..40 {
        let (b, middles) = match as_first(&mut e1, &mut e2, &d, &fixed(name, number)) {
            (b, Ok(middles)) => (b, middles),
            (_, Err(why)) => return format!("the second run stops with {why:?}"),
        };
        gathered.judge(&shares[2].keys()[ROLES.b()], &b.sid, &middles);
        let mut spent = [false; FRESH];
        for t in 0..64 {
            let (j, message) = (t % FRESH, format!("approved {number} {t}"));
            if spent[j] {
                continue;
            }
            let mut approval = e2.party.approve(ROLES, b"", message.as_bytes()).unwrap();
            let mut a = turns::start(&e1, &mut e2, &mut approval, &b, t, message.as_bytes()).unwrap();
            if !a.early(&[0; 1536]) {
                a.close(&mut e2, &mut approval).unwrap();
                continue;
            }
            let (psi, psi2, tag) = (a.at.psi[0].clone(), a.at.psi2[0].clone(), a.at.tag);
            spent[j] = true;
            if let Some(r) = a.open(&mut e2, &mut approval, &psi, &psi2, &tag).unwrap() {
                gathered.add(&e1, &r.psi, &a.at.c, &middles[1280 * j..1280 * (j + 1)]);
            }
        }
        if let Some(outcome) = gathered.key(&e1.pk, "releases") {
            return outcome;
        }
    }
    "no key".into()
}

/// E2 rejects each opened attempt, so nothing is signed.
fn corrupt_second(name: &'static str) -> String {
    let seeds = Seeds::Fixed(name);
    let shares = generated(seeds);
    let (mut e1, mut e2, d) =
        (Host::start(&shares[0], seeds), Insider::new(&shares[1]), Host::start(&shares[2], seeds));
    let mut gathered = Gathered::default();
    for number in 0..40 {
        let (b, middles) = match as_second(&mut e2, &mut e1, &d, &fixed(name, number)) {
            (b, Ok(middles)) => ([b], middles),
            (_, Err(why)) => return format!("the second run stops with {why:?}"),
        };
        gathered.judge(&shares[2].keys()[ROLES.a()], &b[0].sid, &middles);
        let end = |o: &mut turns::Opened| {
            let j = o.name.1 % FRESH;
            gathered.add(&e2, &o.psi, &o.at.c, &middles[1280 * j..1280 * (j + 1)]);
            o.attempt.reject()
        };
        assert_eq!(turns::serve(&e2, &b, &mut e1, b"approved", |at| at.psi2[0].clone(), end), Ok(None));
        if let Some(outcome) = gathered.key(&e2.pk, "messages 3, with no release") {
            return outcome;
        }
    }
    "no key".into()
}

#[test]
fn the_second_signer_runs_again() {
    for name in ["attacks-nunatak/again/0", "attacks-nunatak/again/1"] {
        report(
            &format!("corrupt E1, key {}", &name[22..]),
            &corrupt_first(name),
            "the second run stops with Order",
        );
    }
}

#[test]
fn the_first_signer_runs_again() {
    for name in ["attacks-nunatak/again/2", "attacks-nunatak/again/3"] {
        report(
            &format!("corrupt E2, key {}", &name[22..]),
            &corrupt_second(name),
            "the second run stops with Order",
        );
    }
}
