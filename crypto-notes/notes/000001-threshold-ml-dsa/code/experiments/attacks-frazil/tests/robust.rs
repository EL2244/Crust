//! Robust Frazil among four holders: moves that blame honest holders, and faults in a sketch.
#[path = "../../../frazil-robust/tests/common/mod.rs"]
mod common;

use attacks_frazil::{forges, outcome, quotient};
use common::play::{Play, stock};
use common::{Lie, World, last};
use frazil::coordinator::response;
use frazil::sources::{self, Want};
use frazil::view::{self, Name};
use frazil_robust::letter::{self, PAIR, SEAL, SHOW, SKETCH, join};
use frazil_robust::story::{self, Quarrel, TAG};
use frazil_robust::{Abort, certificate, rule};
use harness::{Meter, seed::Seeds};
use mldsa::ring;
use seed_engine::firm::claims::Tag;
use seed_engine::firm::{crew, sketch, spot::Signed};
use seed_engine::k::K;
use seed_engine::keys::{Keys, Long};
use seed_engine::large::Six;
use seed_engine::program::members;

fn names(end: Result<u32, Abort>) -> String {
    end.map_or_else(|e| format!("is refused ({e:?})"), |x| format!("names {:?}", members(x)))
}

/// The coordinator lies, and holder 0 signs a false sketch, so the key of its pair with the honest holder 1 opens. The
/// list has one step. A preface that starts at the digest after this step gives the same signed digest and other pads.
#[test]
#[ignore = "run by variants/robust-preface.toml, whose judge takes d_1 from the preface"]
fn a_certificate_with_a_cut_preface() {
    let mut w = World::dealt(1, Seeds::Run(9), true).small(12);
    (w.short, w.coins) = (true, 10);
    let mut items = stock(&mut w);
    let positions = [(items[0].pop().unwrap(), items[1].pop().unwrap())];
    let mut x = Play::new(&w, 0b111, b"m", items[2].pop().unwrap(), &positions);
    x.round(&mut w).unwrap();
    x.go(&mut w, 1).unwrap();
    let values = w.parties[1].take(None, &x.dispute(0, 1, 1)).unwrap()[..32].to_vec();
    let signature = w.parties[1].take(None, &x.part(SKETCH, &[&[0, 0]])).unwrap();
    let (group, q) = (w.parties[0].group().clone(), Quarrel { d: x.d, height: 0, dl: [1; 64] });
    let (on, honest) = (q.digest(&group.kid, (0, 1), 0, 2), Signed { by: 1, values, signature });
    let signature = w.parties[0].inside().0.signer.sign(&group.kid, Tag::Sketch, &on, &[7; 32]);
    let liar = Signed { by: 0, values: vec![7; 32], signature };
    let mut ask = [&[SEAL, 2, 0, 1, 0], &q.d[..], &[0], &q.dl, &[2, 0]].concat();
    [&liar, &honest].iter().for_each(|c| c.put(&mut ask));
    let point = |by: usize| {
        let a = w.parties[by].take(None, &ask).unwrap();
        Signed { by, values: a[..64].to_vec(), signature: a[64..].to_vec() }
    };
    let points: Vec<_> = (0..3).map(point).collect();
    let (head, mut listed, mut step) =
        ([&[0, 0], &q.dl[..]].concat(), [&[7, 0, 0, 0], &x.mu[..]].concat(), vec![1]);
    x.coin.put(64, &mut listed);
    listed.extend([&[1], &w.coordinator.kept(&positions[0].0).unwrap().d[..]].concat());
    positions[0].1.put(64, &mut listed);
    frazil::view::challenge(&x.picks[0].as_ref().unwrap().pick, &mut step);
    step.extend(&x.shown);
    let (holders, terms) = common::terms(1, Long::Aes, w.seeds);
    let judge = |parts: [&[u8]; 2], claim| {
        let form =
            join(&[[&head, parts[0], parts[1]].concat(), sketch::certificate(0b11, &on, claim, &points)]);
        names(certificate::judge(&group, &terms, &holders, &[&[2], &form[..]].concat()))
    };
    let forms: [(&str, [&[u8]; 2]); 4] = [
        ("all that d_1 hashes and the step", [&listed, &step]),
        ("all that d_1 hashes and no step", [&listed, &[]]),
        ("d_1 and the step", [&x.first, &step]),
        ("d_2 in the place of d_1 and no step", [&x.d, &[]]),
    ];
    let line = |(name, parts)| {
        format!(
            "preface with {name}: the false sketch of 0 {}, the true one of 1 {}",
            judge(parts, &liar),
            judge(parts, &honest)
        )
    };
    outcome("robust-preface", &forms.map(line));
}

/// Nobody cheats. The caller of each holder but the first sets a timer at the Join of a batch, on the count of batches that it reads then. The batch ends,
/// and the timer runs out after the answer to this kind of letter of the next batch.
fn timer(kind: u8) -> String {
    let (mut w, mut m) = (World::dealt(1, Seeds::Run(9), false).small(3), Meter::new(4));
    w.short = true;
    w.batch(&mut m);
    let (marks, before): (Vec<_>, _) =
        (w.parties.iter().map(|p| p.used().batches).collect(), w.coordinator.free());
    let ends: Lie = Box::new(move |j, p, b, _| {
        if j > 0 && last(b).0 == kind {
            p.abandon(marks[j]);
        }
    });
    w.lie = Some(ends);
    w.batch(&mut m);
    let (named, late) = (w.coordinator.named(), 0b1111 & !w.coordinator.active() & !w.coordinator.named());
    let free = [before[0], w.coordinator.free()[0]];
    format!(
        "named {:?}, late {:?}, free attempts from {} to {}",
        members(named),
        members(late),
        free[0],
        free[1]
    )
}

#[test]
#[ignore = "run by variants/robust-timer-salt.toml and robust-timer-mark.toml"]
fn the_timer_of_an_older_batch() {
    let at = [("Salt", letter::SALT), ("Join", letter::JOIN)];
    outcome("robust-timer", &at.map(|(name, kind)| format!("the timer ends after {name}: {}", timer(kind))));
}

/// Where one bit at holder 1 is off during a list and its dispute.
#[derive(Clone, Copy, PartialEq)]
enum Fault {
    /// In its layer key with holder 2.
    Layer,
    /// In its seed of the set {3}.
    Seed,
    /// In the sketch, between its last test and the signature. Leaving out OWN_SKETCH flips one bit there.
    Signed,
}

/// Returns the layer key of holders 1 and 2, if both sign their sketches and the holders open the key of the pair.
fn fault(w: &mut World, place: Fault, positions: &[(Name, Name)], coin: Name) -> Option<[u8; 32]> {
    let mut x = Play::new(w, 0b111, b"m", coin, positions);
    let flip = |w: &mut World| {
        let h = w.parties[1].inside().0;
        let (mut stored, seed) = (h.keys.encode(), h.keys.seed(0b1000).unwrap());
        let at = stored.windows(32).position(|y| y == seed).unwrap();
        stored[at] ^= (place == Fault::Seed) as u8;
        h.keys = Keys::forged(&stored);
        h.layer[2][0] ^= (place == Fault::Layer) as u8;
    };
    flip(w);
    x.round(w).unwrap();
    let signed = |j: usize| {
        let values = w.parties[j].take(None, &x.dispute(0, j, 1)).unwrap()[32..64].to_vec();
        let signature = w.parties[j].take(None, &x.part(SKETCH, &[&[3 - j as u8, 0]])).ok()?;
        Some(Signed { by: j, values, signature })
    };
    let [Some(first), Some(second)] = [1, 2].map(signed) else { return None };
    flip(w);
    // The cheater tries the sketch as it was sent and with each bit changed, until its own holder takes the signature.
    let with = |bit: usize| {
        let mut values = first.values.clone();
        values[bit / 8 % 32] ^= ((bit < 256) as u8) << (bit % 8);
        let mut ask = [&[PAIR, 1, 2, 0], &x.d[..], &[0], &[1; 64], &[2, 0]].concat();
        [&Signed { by: 1, values, signature: first.signature.clone() }, &second]
            .iter()
            .for_each(|c| c.put(&mut ask));
        ask
    };
    let ask = (0..=256).rev().map(with).find(|ask| w.parties[0].take(None, ask).is_ok())?;
    let (e, mut key) = (w.parties[0].inside().0.keys.terms.small(), K::ZERO);
    for j in 0..2 {
        let point = K::decode(&w.parties[j].take(None, &ask).ok()?[..32]);
        key = key.plus(&point.times(&K::embed(e, e.lagrange(0b11, j))));
    }
    let mut bytes = Vec::new();
    key.encode(&mut bytes);
    Some(crew::layer(&w.parties[0].group().kid, 0b110, &bytes.try_into().unwrap()))
}

/// The accept keys and the response at a position.
type Opened = (Vec<[u8; 32]>, Vec<u32>);

/// All positions of a list on true replies. The cheater 0 takes the pads off the terms of the bodies of 1 and 2, and
/// reads both seeds of each signer.
fn opened(w: &mut World, x: &Play, pair: &[u8; 32], numbers: &[u64]) -> Option<Vec<Opened>> {
    let (p, answers): (_, Vec<_>) = (w.p, x.answers.iter().flatten().collect());
    let (mut chains, mut out, (h, held)) = (x.opened[0].chains.clone(), Vec::new(), w.parties[0].inside());
    let (e, kid, each) = (h.keys.terms.small(), h.share.group().kid, 2 * TAG + view::body_bytes(&p));
    for (i, (attempt, kit)) in x.positions.iter().enumerate() {
        let mut parts: Vec<_> =
            answers.iter().map(|a| a[96 + 2 * Six::BYTES + TAG + each * i..][..each].to_vec()).collect();
        (0..3).for_each(|j| view::wrap(&x.d, i, &chains[j], &mut parts[j][2 * TAG..]));
        let (own, batch) = held.kit(kit).unwrap();
        let (slot, bit) = (batch.source.slot(kit.index), K::embed(e, own.0.bits[p.first_cell(numbers[i])]));
        let want = |k: usize| Want {
            block: sources::seed(kit.index, k / 2) + 2 * (k % 2),
            slot,
            owner: 1 << (k / 2),
        };
        let drawn = sources::expand(&h.keys, &batch.source.rid, &(0..6).map(want).collect::<Vec<_>>(), &[]);
        // A point at holder j is the value in the slot times the first weight plus the point of 0 times the second.
        let at = h.keys.terms.slot(slot);
        let by = |j: usize| {
            [(j as u8 + 1) ^ 1, (j as u8 + 1) ^ at].map(|y| K::embed(e, e.mul(y, e.inverse(at ^ 1))))
        };
        let bare = |j: usize| {
            let mut pads = [(&h.layer[j], 0), (pair, 3 - j)]
                .map(|(k, l)| story::pads(k, &kid, (&x.d, story::BODY, i), j, l));
            let over = K::embed(e, e.inverse(e.lagrange_at(0b111, j, at)));
            let term = |l: usize| K::decode(&parts[j][2 * TAG + 32 * l..][..32]);
            (0..3)
                .map(|l| pads.iter_mut().fold(term(l), |y, s| y.plus(&K::draw(s))).times(&over))
                .collect::<Vec<_>>()
        };
        let (terms, bytes) = ([bare(1), bare(2)], |y: K| {
            let mut out = Vec::new();
            y.encode(&mut out);
            <[u8; 32]>::try_from(out).unwrap()
        });
        let seeds = |l: usize, b: &K| {
            let row = |j: usize| {
                let ([u, v], known) = (by(j), [drawn.k[2 * l], drawn.k[2 * l + 1]]);
                let b = b.times(&u).plus(&bit.times(&v));
                let rest = terms[j - 1][l].plus(&known[0].times(&v)).plus(&b.times(&known[1]).times(&v));
                (b, rest.times(&u.inverse()))
            };
            let ((b1, y1), (b2, y2)) = (row(1), row(2));
            let delta = y1.plus(&y2).times(&b1.plus(&b2).inverse());
            let sigma = y1.plus(&b1.times(&delta));
            [bytes(sigma), bytes(sigma.plus(&delta))]
        };
        let fits = |b: &K| {
            let mine = [bytes(drawn.own_k[0]), bytes(drawn.own_k[0].plus(&drawn.own_k[1]))];
            let all = [mine, seeds(1, b), seeds(2, b)];
            (0..3).all(|l| story::tag(&x.d, i, l, 0, &all[l][0]) == parts[l][..TAG]).then_some(all)
        };
        let keys = [K::ZERO, K::embed(e, 1)].iter().find_map(fits)?;
        let mut points: Vec<_> = parts.iter().map(|y| y[2 * TAG + 96..].to_vec()).collect();
        for j in 0..3 {
            view::lock(&x.d, i, j, &keys[j][1], &mut points[j]);
            chains[j] = view::rejected(&chains[j], &keys[j][0]);
        }
        let z = response(&p, 0b111, &points, &w.coordinator.kept(attempt).unwrap().e)?;
        out.push((keys.iter().map(|k| k[1]).collect(), z));
    }
    Some(out)
}

/// A list with its masked numbers.
fn listed(w: &mut World, message: &[u8], coin: Name, positions: &[(Name, Name)]) -> Option<(Play, Vec<u64>)> {
    let mut x = Play::new(w, 0b111, message, coin, positions);
    x.round(w).and_then(|_| x.go(w, positions.len())).ok()?;
    let numbers = seed_engine::large::take(&x.reply, positions.len()).unwrap();
    x.go(w, 0).ok().map(|_| (x, numbers))
}

/// After the fault the cheater opens both positions of a list, shows the accept keys of the first, and lists the second
/// attempt again. It tells whether the key of the pair has opened, and whether the signing key follows.
fn sketch_fault(seed: u64, rules: u64, place: Fault) -> [bool; 2] {
    let mut w = World::dealt(1, Seeds::Run(seed), true).small(12);
    (w.short, w.coins) = (true, 10);
    w.parties[1].leave_out((rules | if place == Fault::Signed { rule::OWN_SKETCH } else { 0 }, 0));
    let [mut attempts, mut kits, mut coins] = stock(&mut w);
    let mut position = || (attempts.pop().unwrap(), kits.pop().unwrap());
    let (first, both, kit) = ([position()], [position(), position()], position().1);
    let Some(pair) = fault(&mut w, place, &first, coins.pop().unwrap()) else { return [false; 2] };
    let mut play = || {
        let (x, numbers) = listed(&mut w, b"one", coins.pop().unwrap(), &both)?;
        let old = opened(&mut w, &x, &pair, &numbers)?;
        (0..3)
            .try_for_each(|j| w.parties[j].take(None, &x.part(SHOW, &[&[0], &old[0].0[j]])).ok().map(drop))?;
        let (y, numbers) = listed(&mut w, b"two", coins.pop().unwrap(), &[(both[1].0, kit)])?;
        let new = opened(&mut w, &y, &pair, &numbers)?;
        let poly = |c: &[i64]| core::array::from_fn(|i| ring::reduce_signed(c[i]));
        let (s, group) =
            (quotient(&old[1].1, &new[0].1, &poly(x.c(1)), &poly(y.c(0)))?, w.parties[0].group());
        Some(forges(group.pk(), group.t(), &s))
    };
    [true, play().unwrap_or(false)]
}

#[test]
fn a_fault_in_an_honest_sketch() {
    let line = |(rules, place, what)| {
        let ends = [1, 2, 3].map(|seed| sketch_fault(seed, rules, place));
        let [pair, key] = [0, 1].map(|i| ends.iter().filter(|x| x[i]).count());
        format!("{what}: of 3 runs the key of the pair opens in {pair}, and the signing key follows in {key}")
    };
    let all = [
        (rule::FROM_SEEDS, Fault::Layer, "a fault in the layer key, which is not formed again"),
        (0, Fault::Layer, "a fault in the layer key, under all rules"),
        (0, Fault::Seed, "a fault in a seed, under all rules"),
        (0, Fault::Signed, "a fault between the last test and the signature, under all other rules"),
    ];
    outcome("robust-fault", &all.map(line));
}

/// One bit of the key for pads that holder 1 keeps with holder 2 is off during one batch, which an honest coordinator
/// runs and searches. Holder 0 reads the points of the key dispute. Returns the layer key of the pair if they open it.
fn pad_fault(w: &mut World, (flips, tests): (bool, bool)) -> Option<[u8; 32]> {
    let seen = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
    let (into, dealt) = (seen.clone(), w.ideal.take());
    w.lie = Some(Box::new(move |j, _, b, x| {
        let kinds: Vec<_> = letter::open(b).unwrap().into_iter().filter(|y| letter::answered(y.0)).collect();
        let at = kinds.iter().position(|y| y.0 == letter::KEY && y.1[64] == 0b110);
        if let (Some(at), Some(x)) = (at, x) {
            into.borrow_mut().push((j, letter::split(x, kinds.len()).unwrap().remove(at)));
        }
    }));
    let size = core::mem::replace(&mut w.size, 3);
    // Three prepare, so that places take pads. The keys of the first such batch stay for the second.
    w.choose(|c| c.preparers = 0b111);
    w.batch(&mut Meter::new(4));
    let flip = |w: &mut World| {
        let crew = &mut w.parties[1].inside().0.crew;
        flips.then(|| if tests { crew.flip(1, 1) } else { crew.spoil(1, 1) })
    };
    flip(w);
    w.batch(&mut Meter::new(4));
    flip(w);
    (w.lie, w.ideal, w.size) = (None, dealt, size);
    let (e, mut key, points) = (w.parties[0].inside().0.keys.terms.small(), K::ZERO, seen.take());
    for j in [0, 3] {
        let point = K::decode(&points.iter().find(|y| y.0 == j)?.1[..32]);
        key = key.plus(&point.times(&K::embed(e, e.lagrange(0b1001, j))));
    }
    let mut bytes = Vec::new();
    key.encode(&mut bytes);
    Some(crew::layer(&w.parties[0].group().kid, 0b110, &bytes.try_into().unwrap()))
}

fn batch_fault(seed: u64, flips: (bool, bool)) -> ([bool; 2], String) {
    let mut w = World::dealt(1, Seeds::Run(seed), true).small(12);
    (w.short, w.coins) = (true, 10);
    let [mut attempts, mut kits, mut coins] = stock(&mut w);
    let mut position = || (attempts.pop().unwrap(), kits.pop().unwrap());
    let (both, kit) = ([position(), position()], position().1);
    let pair = pad_fault(&mut w, flips);
    let books = format!("named {:#b}, active {:#b}", w.coordinator.named(), w.coordinator.active());
    let Some(pair) = pair else { return ([false; 2], books) };
    assert_eq!(pair, w.parties[2].inside().0.layer[1]);
    let mut play = || {
        let (x, numbers) = listed(&mut w, b"one", coins.pop().unwrap(), &both)?;
        let old = opened(&mut w, &x, &pair, &numbers)?;
        (0..3)
            .try_for_each(|j| w.parties[j].take(None, &x.part(SHOW, &[&[0], &old[0].0[j]])).ok().map(drop))?;
        let (y, numbers) = listed(&mut w, b"two", coins.pop().unwrap(), &[(both[1].0, kit)])?;
        let new = opened(&mut w, &y, &pair, &numbers)?;
        let poly = |c: &[i64]| core::array::from_fn(|i| ring::reduce_signed(c[i]));
        let (s, group) =
            (quotient(&old[1].1, &new[0].1, &poly(x.c(1)), &poly(y.c(0)))?, w.parties[0].group());
        Some(forges(group.pk(), group.t(), &s))
    };
    ([true, play().unwrap_or(false)], books)
}

#[test]
fn a_fault_in_a_key_for_pads() {
    let line = |(flips, what)| {
        let ends = [1, 2, 3].map(|seed| batch_fault(seed, flips));
        let [pair, key] = [0, 1].map(|i| ends.iter().filter(|x| x.0[i]).count());
        format!(
            "{what}: of 3 runs the key of the pair opens in {pair}, and the signing key follows in {key} ({})",
            ends[0].1
        )
    };
    let all = [
        ((true, false), "a fault in a key for pads, which is not formed again"),
        ((true, true), "a fault in a key for pads, under all rules"),
        ((false, true), "no fault"),
    ];
    outcome("robust-pad-fault", &all.map(line));
}
