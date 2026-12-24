//! Copies in a set-up store a second value of a seed under the old name. In the sealed form each set-up and each draw
//! here is the first one of a new process.
use crate::again::{Again, name};
use crate::algebra::key_from_residues;
use crate::kit::common::keys::BUILD;
use crate::kit::common::replay::{minus, plus, scaled, started};
use crate::kit::{Made, SetUp, begun, report, signs};
use harness::seed::Seeds;
use mldsa::ring;
use seed_engine::hash::{self, Digest, Key};
use seed_engine::keys::{Keys, sets};
use seed_engine::program::members;
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::sealed::{Process, load};
use seed_engine::setup::{self, makers};
use seed_engine::{Abort, Set, fq, rule, wire};
use std::collections::BTreeMap;
use yedoma::ideal::open;
use yedoma::keygen::{Host, Layout};
use yedoma::profile::Profile;
use yedoma::sealed::Seals;

const CIPHERTEXT: usize = 1568;

/// The pair keys and seeds of one holder, as the adversary writes them.
#[derive(Clone)]
pub struct Held {
    pub me: usize,
    pub pairs: Vec<Key>,
    pub seeds: BTreeMap<Set, Key>,
}

impl Held {
    /// Those of a cheater.
    pub fn of(keys: &Keys) -> Held {
        let (n, me) = (keys.terms.n, keys.me);
        let seeds = sets(n, keys.terms.f, 1 << me).into_iter().map(|u| (u, keys.seed(u).unwrap())).collect();
        Held { me, pairs: (0..n).map(|l| keys.pair_key(l)).collect(), seeds }
    }

    /// The digest of the echo toward l.
    fn both(&self, name: &Digest, l: usize) -> Digest {
        let one =
            |(u, seed): (&Set, &Key)| hash::digest("seed-engine/setup-seed", &[seed, name, &u.to_le_bytes()]);
        let all: Vec<_> = self.seeds.iter().filter(|x| x.0 >> l & 1 == 0).map(one).collect();
        hash::digest("seed-engine/setup-both", &[all.as_flattened()])
    }

    /// A store with these keys, on the terms and name of a cheater's store, and if that is sealed with these marks.
    pub fn store(&self, like: &Keys, marks: &dyn Fn(usize) -> Digest) -> Keys {
        let (mut b, others) = (like.encode()[..132].to_vec(), (0..like.terms.n).filter(|&l| l != self.me));
        b[67] = self.me as u8;
        others.clone().for_each(|l| b.extend(self.pairs[l]));
        self.seeds.values().for_each(|x| b.extend(x));
        b.extend([&like.origin().encode()[..], &[0; 128]].concat());
        let plain = Keys::forged(&b);
        if !like.sealed() {
            return plain;
        }
        let (mut b, key, marks): (_, _, Vec<_>) =
            (plain.encode().to_vec(), [1; 32], others.map(marks).collect());
        let (end, mark) =
            (b.len() - 64, hash::short(&key, "seed-engine/print-mark", &[&[self.me as u8], &like.name]));
        let last = hash::digest("seed-engine/sealed-form", &[&b[end..], &mark, marks.as_flattened()]);
        b[end..].iter_mut().for_each(|x| *x = !*x);
        load(&[&b[..], &key, marks.as_flattened(), &last].concat(), &mut Process::new(&BUILD)).unwrap()
    }
}

/// The end of a second run of a set-up: the stores of the copies, and the keys of the cheaters before and after.
struct Second {
    stores: Vec<Keys>,
    old: Vec<Held>,
    new: Vec<Held>,
}

fn ends(a: usize, b: usize) -> [u8; 2] {
    [a.min(b) as u8, a.max(b) as u8]
}

/// Copies of the hit holders run the set-up again on the old bytes. The other honest holders repeat their recorded
/// messages. The cheaters give the seed of u another value: by a new ciphertext if a hit holder derives it with one of
/// them, and else by the choice of its maker. The copies leave out these rules.
fn second(up: &SetUp, cheaters: Set, hit: Set, u: Set, without: u64) -> Result<Second, Abort> {
    let (n, name, sealed, mut sent) = (up.terms.n, up.keys[0].name, up.keys[0].sealed(), up.sent.clone());
    let old: Vec<_> = members(cheaters).into_iter().map(|c| Held::of(&up.keys[c])).collect();
    let (mut new, (maker, next), is) = (old.clone(), makers(n, u), |j: usize| cheaters >> j & 1 == 1);
    let span = |from: usize, to: usize, len: usize| {
        let at = len * (to - (to > from) as usize);
        at..at + len
    };
    let texts = |sent: &[Vec<u8>], a: usize, b: usize| {
        let one =
            |from, to| hash::digest("seed-engine/ciphertext", &[&sent[from][span(from, to, CIPHERTEXT)]]);
        [one(a.min(b), a.max(b)), one(a.max(b), a.min(b))].concat()
    };
    let stream = |sent: &[Vec<u8>], x: &Held, l: usize, label: &str, parts: &[&[u8]]| {
        let mark = hash::digest("seed-engine/ciphertexts", &[&texts(sent, x.me, l)]);
        let head = [&name[..], &ends(x.me, l), &mark[..64 * sealed as usize]].concat();
        hash::prf(&x.pairs[l], label, &[&head, &parts.concat()])
    };
    let mut changed = vec![(u, [7; 32])];
    if hit & (1 << maker | 1 << next) != 0 {
        assert!(is(maker) || is(next), "an honest pair makes one value");
        let (c, h) = if is(maker) { (maker, next) } else { (next, maker) };
        let got =
            kem::decapsulate(kem::Set::MlKem1024, &up.own[c], &sent[1][h][span(h, c, CIPHERTEXT)]).unwrap();
        let (text, made) = kem::encapsulate(kem::Set::MlKem1024, &up.kems[h], &[7; 32]).unwrap();
        sent[1][c][span(c, h, CIPHERTEXT)].copy_from_slice(&text);
        let secrets = if c < h { [&made[..], &got[..]].concat() } else { [&got[..], &made[..]].concat() };
        let x = new.iter_mut().find(|x| x.me == c).unwrap();
        if sealed {
            hash::oracle("seed-engine/sealed-pair", &[&name, &ends(c, h), &texts(&sent[1], c, h), &secrets])
        } else {
            hash::oracle("seed-engine/setup-pair", &[&name, &ends(c, h), &secrets])
        }
        .squeeze(&mut x.pairs[h]);
        let derived = |&v: &Set| {
            let mut seed = [0; 32];
            stream(&sent[1], x, h, "seed-engine/setup-key", &[&v.to_le_bytes()]).squeeze(&mut seed);
            (v, seed)
        };
        changed = x
            .seeds
            .keys()
            .filter(|&&v| ends(makers(n, v).0, makers(n, v).1) == ends(c, h))
            .map(derived)
            .collect();
    }
    for x in &mut new {
        for (v, seed) in &changed {
            x.seeds.entry(*v).and_modify(|old| *old = *seed);
        }
        let (mut third, mut fourth) = (Vec::new(), vec![0; 32 * (n - 1)]);
        for v in (0..n).filter(|&v| v != x.me) {
            let (to, both) = ([x.me as u8, v as u8], x.both(&name, v));
            let mut pads = stream(&sent[1], x, v, "seed-engine/setup-send", &[&to]);
            for (&set, seed) in &x.seeds {
                if makers(n, set).0 == x.me && makers(n, set).1 != v && set >> v & 1 == 0 {
                    let mut pad = [0; 32];
                    pads.squeeze(&mut pad);
                    third.extend(pad.iter().zip(seed).map(|(a, b)| a ^ b));
                }
            }
            let mut mac = stream(&sent[1], x, v, "seed-engine/setup-echo", &[&to, &both]);
            mac.squeeze(&mut fourth[span(x.me, v, 32)]);
        }
        (sent[2][x.me], sent[3][x.me]) = (third, fourth);
    }
    let mut copies: Vec<_> =
        members(hit).into_iter().map(|j| (j, up.start(j).unwrap().0.without(without))).collect();
    for round in 1..setup::ROUNDS {
        let (replies, mut after) = (setup::relay(&up.terms, round, &sent[round - 1])?, Vec::new());
        for (j, state) in copies {
            let (state, out) = state.step(&replies[j])?;
            sent[round][j] = out;
            after.push((j, state));
        }
        copies = after;
    }
    let replies = setup::relay(&up.terms, setup::ROUNDS, &sent[setup::ROUNDS - 1])?;
    let stores = copies.into_iter().map(|(j, state)| Ok(started(&state.finish(&replies[j])?)));
    Ok(Second { stores: stores.collect::<Result<_, _>>()?, old, new })
}

impl Second {
    /// The stores of the cheaters toward these holders on second stores, and all other holders on first ones.
    fn cheaters(&self, up: &SetUp, on_second: Set) -> Vec<Keys> {
        let moved = on_second | self.new.iter().map(|x| 1 << x.me).sum::<Set>();
        let one = |(old, new): (&Held, &Held)| {
            let pick = |l: usize| if moved >> l & 1 == 1 { new } else { old };
            let pairs = (0..up.terms.n).map(|l| pick(l).pairs[l]).collect();
            Held { pairs, ..new.clone() }.store(&up.keys[new.me], &|l| pick(l).both(&up.keys[0].name, l))
        };
        self.old.iter().zip(&self.new).map(one).collect()
    }
}

/// All choices of f cheaters and one hit holder.
fn choices(p: &Profile) -> Vec<(Set, usize)> {
    sets(p.n, p.f, 0)
        .into_iter()
        .flat_map(|c| members(!c & ((1 << p.n) - 1)).into_iter().map(move |j| (c, j)))
        .collect()
}

/// For each choice the seed of each set of f other honest holders, if a cheater makes it or is next to the hit holder
/// that makes it. It gives the cases in which the copy stores another value under the old name, and all cases.
fn second_values(p: &Profile, without: u64) -> (usize, usize) {
    let (up, mut won, mut tried) = (SetUp::new(p, Seeds::Run(4)), 0, 0);
    for (cheaters, j) in choices(p) {
        for u in sets(p.n, p.f, cheaters | 1 << j) {
            let (maker, next) = makers(p.n, u);
            if cheaters >> maker & 1 == 1 || (maker == j && cheaters >> next & 1 == 1) {
                let judge = |x: Second| {
                    x.stores[0].name == up.keys[j].name && x.stores[0].seed(u) != up.keys[j].seed(u)
                };
                won += second(&up, cheaters, 1 << j, u, without).is_ok_and(judge) as usize;
                tried += 1;
            }
        }
    }
    (won, tried)
}

/// One more holder, so that a further honest holder has each seed.
fn wider(f: usize) -> Profile {
    Profile { n: 2 * f + 2, m: 2 * f + 2, t: 2 * f + 2, ..Profile::least(f) }
}

/// The move fails where the pair key of the copy and a cheater also makes a seed of a good holder.
#[test]
fn a_copy_in_a_set_up_stores_a_second_value() {
    for (f, stored, wide) in [(1, (6, 6), 12), (2, (22, 30), 120), (3, (80, 140), 840)] {
        let p = Profile::least(f);
        report(&format!("N = {}, second value stored, of all choices", p.n), second_values(&p, 0), stored);
        report(&format!("N = {}, sealed, the same", p.n), second_values(&p.under(Seals::All), 0), stored);
        let both = [0, rule::SETUP_ECHO].map(|without| second_values(&wider(f), without));
        let text = format!("control, N = {}, f = {f}, as built and with no test of the echo", p.n + 1);
        report(&text, both, [(0, wide), (wide, wide)]);
    }
}

/// Holder j has made the key on its first store. On the second one it draws the old bytes, joins the recorded request
/// and sends round 1 on the true view. The kept squares of this message and of the recorded one give its points.
fn two_stores(up: &SetUp, m: &Made, cheaters: Set, j: usize, mut other: Second) -> Result<bool, Abort> {
    let ((plan, l), all) = (m.host.layout(), (1 << m.p.n) - 1);
    let (u, (a, squares, _)) = (all & !cheaters & !(1 << j), l.slots[0].trits);
    let (place, count) = (plan.place_of(squares), plan.count(a));
    let mask = plan.parts_of(place).0.unwrap();
    // The sum of the messages of j and the cheaters, less the terms of the cheaters, and the points of the cheaters.
    let first = |mut who: Again, again: bool| {
        let replies = Relay::new(plan.clone(), &name(m)).round(&who.joins)?;
        let (mut sum, mut points) = (vec![0; count], Vec::new());
        for x in members(cheaters | 1 << j) {
            let mut read = |_, _: &_, run: &mut Run| {
                points.push((run.residues(a).to_vec(), run.residues(mask).to_vec()));
            };
            let message =
                if x != j || again { who.step(x, &replies[x], &mut read)? } else { m.rec.sent[1][j].clone() };
            sum = plus(&sum, &wire::take_values(&message[plan.sent_at(place, x)], count, 23)?);
        }
        for (x, (a, mask)) in members(cheaters).into_iter().zip(&points) {
            let squares: Vec<_> = a.iter().map(|&a| ring::mul(a, a)).collect();
            sum = minus(&sum, &scaled(&minus(&squares, mask), fq::lagrange(all, x)));
        }
        Ok((sum, points))
    };
    let mut stores = other.cheaters(up, 1 << j);
    stores.push(other.stores.remove(0));
    let (one, two) =
        (first(Again::new(m, cheaters, 0), false)?, first(Again::on(m, stores, cheaters)?, true)?);
    // The points of j move by the move at a cheater, times a known factor.
    let c = members(cheaters)[0];
    let factor = ring::mul(fq::phi_at(u, j, 0), fq::inverse(fq::phi_at(u, c, 0)));
    let moves =
        [minus(&two.1[0].0, &one.1[0].0), minus(&two.1[0].1, &one.1[0].1)].map(|x| scaled(&x, factor));
    let gap = plus(&scaled(&minus(&two.0, &one.0), fq::inverse(fq::lagrange(all, j))), &moves[1]);
    let point =
        |(&gap, &d): (&u32, &u32)| ring::mul(ring::sub(gap, ring::mul(d, d)), fq::inverse(ring::add(d, d)));
    let own: Vec<u32> = gap.iter().zip(&moves[0]).map(point).collect();
    let mut points: Vec<&[u32]> = one.1.iter().map(|x| &x.0[..]).collect();
    points.insert((cheaters & ((1 << j) - 1)).count_ones() as usize, &own);
    Ok(signs(&m.group, &key_from_residues(m, &open(cheaters | 1 << j, 0, &points))))
}

/// All choices, those with a second store, each step-th of these, the keys that sign there, and the refusals of the old
/// request.
fn both_stores(p: Profile, step: usize) -> [usize; 5] {
    let ((up, m), all) = (Made::new(&p, 5), choices(&p));
    let stored = |&(c, j): &(Set, usize)| {
        Some((c, j, second(&up, c, 1 << j, ((1 << p.n) - 1) & !c & !(1 << j), 0).ok()?))
    };
    let stored: Vec<_> = all.iter().filter_map(stored).collect();
    let mut out = [all.len(), stored.len(), 0, 0, 0];
    for (cheaters, j, other) in stored.into_iter().step_by(step) {
        let end = two_stores(&up, &m, cheaters, j, other);
        let now = [true, end == Ok(true), end == Err(Abort::Order)];
        (0..3).for_each(|i| out[2 + i] += now[i] as usize);
    }
    out
}

const SIZES: [(usize, usize, [usize; 3]); 3] =
    [(1, 1, [6, 6, 6]), (2, 1, [30, 22, 22]), (3, 10, [140, 80, 8])];
const COUNTS: &str = "choices, with a second store, played, keys, refusals";

#[test]
fn two_stores_and_one_salt_give_the_key() {
    for (f, step, [all, stored, played]) in SIZES {
        let text = format!("two stores under one salt, N = {}, plain: {COUNTS}", 2 * f + 1);
        report(&text, both_stores(Profile::least(f), step), [all, stored, played, played, 0]);
    }
}

#[test]
fn the_print_keeps_two_stores_apart() {
    for (f, step, [all, stored, played]) in SIZES {
        let text = format!("control, two stores under one salt, N = {}, sealed: {COUNTS}", 2 * f + 1);
        report(
            &text,
            both_stores(Profile::least(f).under(Seals::All), step),
            [all, stored, played, 0, played],
        );
    }
}

/// Holders j and o are both copied in the set-up, and both copies store another value of a seed. Then j starts on its
/// first store and o on its second one, and all join a key generation on new bytes. It gives the honest holders that
/// pass Join, and the share in percent of the first residues at which their points lie on a polynomial of degree f.
/// With mixed false o starts on its first store too.
fn mixed_stores(p: &Profile, mixed: bool) -> (usize, Option<usize>) {
    let (up, all): (_, Set) = (SetUp::new(p, Seeds::Run(6)), (1 << p.n) - 1);
    let both = |&u: &Set| {
        let pick = |&c: &Set| {
            let hit = all & !u & !c;
            (c & u == 0 && c >> makers(p.n, u).0 & 1 == 1)
                .then(|| second(&up, c, hit, u, 0).ok())?
                .map(|x| (c, hit, x))
        };
        sets(p.n, p.f, 0).iter().find_map(pick)
    };
    let (cheaters, hit, mut other) = sets(p.n, p.f, 0).iter().find_map(both).unwrap();
    let (mut keys, o): (Vec<_>, _) = (up.keys.iter().map(started).collect(), members(hit)[1]);
    if mixed {
        for x in other.cheaters(&up, 1 << o).into_iter().chain([other.stores.remove(1)]) {
            let at = x.me;
            keys[at] = x;
        }
    }
    let (mut host, honest) = (Host::new(p, &up.terms, &keys[0].name).unwrap(), members(all & !cheaters));
    let (mut parties, salts): (Vec<_>, Vec<_>) =
        keys.iter_mut().map(|k| begun(p, k, &[8; 64]).unwrap()).unzip();
    let request = host.round(&salts).unwrap();
    let joins: Vec<_> = (0..p.n).map(|j| parties[j].step(&keys[j], &request[j]).unwrap()).collect();
    let replies = host.round(&joins).unwrap();
    // The judge reads the points after Join.
    let point = |&j: &usize| {
        let mut out = Vec::new();
        let mut read = |l: &Layout, run: &mut Run| out = run.residues(l.slots[0].trits.0).to_vec();
        parties[j].step_with(&keys[j], &replies[j], &mut read).ok().map(|_| out)
    };
    let points: Vec<_> = honest.iter().filter_map(point).collect();
    let at_zero = |from: usize| {
        let who = honest[from..from + p.f + 1].iter().map(|j| 1 << j).sum();
        open(who, 0, &points[from..from + p.f + 1].iter().map(|x| &x[..]).collect::<Vec<_>>())
    };
    let fit = || 100 * at_zero(0).iter().zip(at_zero(1)).filter(|x| *x.0 == x.1).count() / points[0].len();
    (points.len(), (points.len() == honest.len()).then(fit))
}

fn joins(seals: Seals, mixed: impl Fn(usize) -> (usize, Option<usize>)) {
    for f in [1, 2] {
        let (p, form) = (wider(f).under(seals), if seals == Seals::None { "plain" } else { "sealed" });
        let text = format!("N = {}, f = {f}, {form}: honest holders past Join, % of points that fit", p.n);
        report(&format!("two values of one seed, {text}"), mixed_stores(&p, true), mixed(f));
        report(&format!("control, one value, {text}"), mixed_stores(&p, false), (f + 2, Some(100)));
    }
}

#[test]
fn two_holders_join_on_two_values() {
    joins(Seals::None, |f| (f + 2, Some(0)));
}

#[test]
fn join_reads_the_echo() {
    joins(Seals::All, |f| (f, None));
}
