//! Frazil for large groups on real runs, under all rules and outside the model: the source of some honest holders is
//! known. A note also reads the pair keys of its holder, so each move ends in a refusal. Without this rule
//! (variants/large-known-notes.toml) the coordinator foresees their notes. It answers the other honest holders first, learns the weights of the
//! check, and cancels its lies in the slices that are still to go out. The last places of these batches give single
//! wires, so a change vanishes at f holders at most. It must vanish at the holders with a hidden source, and at the honest
//! ones among the f that get no slice in some piece of such a place. Here cheaters run the honest code, so it vanishes at
//! all f, and in batches they may as well be honest holders with a known source. In key generation one picks its note.
#[path = "../../../frazil-large/tests/common/mod.rs"]
mod common;
#[path = "large/plans.rs"]
mod plans;
#[path = "large/rows.rs"]
mod rows;

use attacks_frazil::outcome;
use common::World;
use frazil_large::batch;
use frazil_large::coordinator::Turn;
use frazil_large::items::Order;
use frazil_large::keygen::{Host, Keygen};
use frazil_large::profile::Profile;
use frazil_large::view::{self, Name};
use frazil_large::{Abort, Approval, dealer};
use harness::{Meter, seed::Seeds};
use large_engine::base::{Base, Data, Ring, Small, Wide, mask, odd_inverse};
use large_engine::hash::{self, Digest};
use large_engine::keys::Request;
use large_engine::points::{self, Element};
use large_engine::program::Plan;
use large_engine::relay::Relay;
use plans::{at, signs};
use rows::{L, Shape, Weights, plus};
use seed_engine::wire;
use std::collections::HashMap;

const SEEDS: Seeds = Seeds::Fixed("large notes");
type Messages = Vec<Vec<u8>>;
/// A value, a lane and what is added there.
type Raise = (usize, usize, u64);
/// Wires with what is added to their values.
type Changes = Vec<(usize, Element)>;

/// A case: the known sources, the most holders that go first, and how far the first of them stands before the piece.
type Case = (usize, usize, usize);

/// The holders stand in a circle: first those with a hidden source, then those with a known one, and last f cheaters. The
/// early ones are answered first, and the coordinator guesses the bytes of other hidden ones.
struct Roles {
    start: usize,
    early: Vec<usize>,
    late: Vec<usize>,
    guessed: Vec<usize>,
    /// The holders at which a change vanishes.
    still: Vec<usize>,
    /// The digest of the keys that a note reads, for the cheaters.
    kept: Vec<Vec<u8>>,
}

impl Roles {
    /// For the piece whose f holders with no slice begin at start.
    fn new((whole, p): (&Profile, &Profile), start: usize, (known, early, back): Case) -> Roles {
        let (n, hidden) = (p.terms.n, p.terms.n - p.terms.f - known);
        let arc = |from: usize, to: usize| (from..to).map(|i| (start + n - back + i) % n).collect::<Vec<_>>();
        let (first, still) = (hidden.min(early), arc(0, hidden.min(early).max(p.terms.f)));
        let (keys, cheaters) =
            (common::set_up(&mut Meter::new(whole.terms.n), whole, SEEDS), arc(n - p.terms.f, n));
        let kept = |j: usize| {
            let (k, t) = (keys[j].among(&p.terms).unwrap(), p.terms.encode());
            let pairs: Vec<u8> =
                (0..n).flat_map(|l| keys[j].encode()[132 + 32 * l..][..32].to_vec()).collect();
            hash::digest("large-engine/stored", &[&t, &[j as u8], &k.name(), &pairs]).to_vec()
        };
        let kept = (0..n).map(|j| if cheaters.contains(&j) { kept(j) } else { Vec::new() }).collect();
        Roles { start, early: arc(0, first), late: arc(first, n), guessed: arc(first, hidden), still, kept }
    }

    /// The bytes of a holder for the call that takes the reply to a round. The last cheater picks its own.
    fn bytes<const N: usize>(&self, j: usize, (run, round, pick): (u64, usize, u64)) -> [u8; N] {
        let own = pick * (Some(&j) == self.late.last()) as u64;
        let long: [u8; 64] = SEEDS.get("step", j, own << 32 | run << 16 | round as u64);
        long[..N].try_into().unwrap()
    }
}

/// The steps of all holders: who, the round and the pick of the cheater, and the replies.
type Steps<'a> = &'a mut dyn FnMut(&[usize], (usize, u64), &Messages) -> Result<Vec<(usize, Vec<u8>)>, Abort>;
/// For a late round: the weighted error, from the weights and the true messages.
type Errors<'a> = &'a dyn Fn(usize, &Weights, &Messages) -> L;

/// Runs a batch from the messages of round 1. From the round of the first place in late on, the early holders go ahead.
/// After this round they do so on zeros for the messages of the others. It gives the last messages, the changes of wires
/// in the first place and the pick of the cheater.
fn run(
    (shape, rid, roles, number): (&Shape, Digest, &Roles, u64),
    relay: &mut dyn FnMut(&Messages) -> Option<Messages>,
    step: Steps,
    (late, errors): (&[usize], Errors),
    mut sent: Messages,
) -> Result<(Messages, Changes, u64), Abort> {
    let (n, from, mut held) = (shape.terms.n, shape.steps[late[0]].round, Vec::new());
    let (all, put): (Vec<_>, _) = ((0..n).collect(), |to: &mut Messages, x: Vec<(usize, Vec<u8>)>| {
        x.into_iter().for_each(|(j, m)| to[j] = m)
    });
    for round in 1..from {
        let replies = relay(&sent).unwrap();
        put(&mut sent, step(&all, (round, 0), &replies)?);
    }
    for round in from..=shape.last {
        held.push(relay(&sent).unwrap());
        put(&mut sent, step(&roles.early, (round, 0), &held[round - from])?);
        roles.late.iter().for_each(|&j| sent[j] = vec![0; sent[roles.early[0]].len()]);
    }
    let chain = |g: Digest, r: usize, x: &[u8]| {
        hash::digest("large-engine/chain", &[&(r as u16).to_le_bytes(), &g, x])
    };
    let view = (1..=shape.last).fold(rid, |g, r| chain(g, r, &[]));
    let weights = |pick: u64| {
        let note = |j: usize| {
            let known = || {
                if roles.guessed.contains(&j) { [0; 32] } else { roles.bytes(j, (number, shape.last, pick)) }
            };
            let formed =
                || hash::short(&known(), "large-engine/note", &[&view, &[j as u8], &roles.kept[j]]).to_vec();
            if roles.early.contains(&j) { sent[j].clone() } else { formed() }
        };
        let g = chain(view, shape.last + 1, &(0..n).flat_map(note).collect::<Vec<_>>());
        let all: Vec<_> = late.iter().map(|&i| shape.weights(&g, shape.steps[i].ring)).collect();
        late.iter()
            .zip(&all)
            .all(|(&i, w)| shape.cancel(w, i, roles.start, &[0; 256]).is_some())
            .then_some((pick, all))
    };
    let ((pick, weights), mut changes) = ((0..).find_map(weights).unwrap(), Vec::new());
    for (k, mut replies) in held.into_iter().enumerate() {
        let change = shape.cancel(&weights[k], late[k], roles.start, &errors(k, &weights[k], &sent)).unwrap();
        for &j in &roles.late {
            let by = shape.vanishing(&roles.still, j);
            for (wire, x) in &change {
                shape.add(shape.place(late[k]), *wire, j, &points::mul::<Wide>(&by, x), &mut replies[j]);
            }
        }
        put(&mut sent, step(&roles.late, (from + k, pick), &replies)?);
        changes.push(change);
    }
    for round in shape.last + 1.. {
        let Some(replies) = relay(&sent) else { break };
        put(&mut sent, step(&all, (round, 0), &replies)?);
    }
    Ok((sent, changes.remove(0), pick))
}

/// A relay that returns zeros for iota in these lifts, so that each lifted value is zero, and raises the values of a gate.
fn lying(plan: Plan, request: &[u8], lifts: &[usize], gate: Option<(usize, Vec<Raise>)>) -> Relay {
    let shape = Shape::of(&plan);
    let (lifts, gate): (Vec<_>, _) =
        (lifts.iter().map(|&i| shape.place(i)).collect(), gate.map(|x| (shape.place(x.0), x.1)));
    let mut out = Relay::new(plan, &Request::decode(request, shape.terms.n).unwrap()).unwrap();
    fn change<B: Base>(x: &mut large_engine::base::Planes<B>, lift: bool, by: &[Raise]) {
        for (v, i) in (0..x.planes * lift as usize)
            .flat_map(|v| (x.count / 2..x.count).map(move |i| (v, i)))
            .collect::<Vec<_>>()
        {
            let old = B::get(x.plane(v), i);
            B::put(x.plane_mut(v), i, B::neg(old));
        }
        by.iter().for_each(|&(v, i, a)| B::put(x.plane_mut(v), i, a));
    }
    out.lie = Some(Box::new(move |round, class, x: &mut Data| {
        let (lift, by) = (lifts.contains(&(round, class)), gate.iter().find(|g| g.0 == (round, class)));
        match x {
            Data::Small(x) => change::<Small>(x, lift, by.map_or(&[], |g| &g.1)),
            Data::Wide(x) => change::<Wide>(x, lift, by.map_or(&[], |g| &g.1)),
            _ => {}
        }
    }));
    out
}

/// The steps of this kind and ring.
fn find(shape: &Shape, kind: &str, ring: Ring) -> Vec<usize> {
    (0..shape.steps.len())
        .filter(|&i| shape.steps[i].kind == kind && shape.steps[i].ring == ring as usize)
        .collect()
}

/// The weighted rows of the lifts with no iota, and of the raised gate.
fn lied(shape: &Shape, w: &Weights, lifts: &[usize], gate: Option<(usize, &[Raise])>) -> L {
    let mut out = [0; 256];
    lifts.iter().for_each(|&i| plus(&mut out, &shape.no_iota(w, i), 1));
    if let Some((step, by)) = gate {
        let by: HashMap<_, _> = by.iter().map(|x| ((x.0, x.1), x.2)).collect();
        plus(&mut out, &shape.raised(w, step, &|v, t| by.get(&(v, t)).copied().unwrap_or(0)), 1);
    }
    out
}

/// The coordinator sets each coefficient of the key in the first batch, and cancels the error on wires of Gamma.
fn key_generation(p: &Profile, case: Case) -> Result<String, Abort> {
    let ((keys, holders), n, plan) =
        (common::recorded(&mut Meter::new(p.terms.n), p, SEEDS), p.terms.n, plans::first(p));
    let draw = |k| (0..2816).map(|i| SEEDS.get::<1>("pick", i, k)[0] as i64 % 9 - 4).collect::<Vec<_>>();
    let key = (0..).map(draw).find(|s| dealer::meets(&dealer::correlation(s))).unwrap();
    let shape = Shape::of(&plan);
    let (gate, gamma) = (find(&shape, "Gate", Ring::Wide)[0], find(&shape, "Same", Ring::Wide)[1]);
    let (lifts, count) = (&find(&shape, "Lift", Ring::Wide)[..4], shape.steps[gate].count);
    let by: Vec<_> = (0..2816).map(|i| (i / count, i % count, (key[i] + 4) as u64)).collect();
    let roles = Roles::new((p, p), shape.pieces(shape.place(gamma))[1].2, case);
    let new = |j: usize| Keygen::new(p, &holders, &keys[j], &SEEDS.get("keygen", j, 0)).unwrap();
    let ((mut parties, salts), mut host): ((Vec<_>, Vec<_>), _) =
        ((0..n).map(new).unzip(), Host::new(p, &keys[0].name())?);
    let (request, all): (_, Vec<_>) = (host.round(&salts)?, (0..n).collect());
    let mut step = |who: &[usize], (round, pick), replies: &Messages| {
        at(&mut parties, who, |j, x| x.step(&keys[j], &replies[j], &roles.bytes(j, (0, round, pick))))
    };
    let sent = step(&all, (0, 0), &request)?.into_iter().map(|x| x.1).collect();
    let (rid, mut relay) = (
        Request::decode(&request[0], n)?.name(&plan),
        lying(plan, &request[0], lifts, Some((gate, by.clone()))),
    );
    // The honest code of the coordinator reads the same messages, and goes on after this batch.
    let mut both = |x: &Messages| (!relay.ended()).then(|| (host.round(x), relay.round(x).unwrap()).1);
    let errors = |_, w: &Weights, _: &Messages| lied(&shape, w, lifts, Some((gate, &by)));
    let mut sent = run((&shape, rid, &roles, 0), &mut both, &mut step, (&[gamma], &errors), sent)?.0;
    for round in 100.. {
        let replies = host.round(&sent)?;
        if let Some(group) = host.group() {
            for (j, x) in parties.into_iter().enumerate() {
                assert!(x.finish(&keys[j], &[], &replies[j], &[j as u8; 32])?.group().pk() == group.pk());
            }
            let end = if signs(group, &key[..1280]) {
                "all store the key that the coordinator chose"
            } else {
                "no key"
            };
            return Ok(end.into());
        }
        sent = step(&all, (round, 0), &replies)?.into_iter().map(|x| x.1).collect();
    }
    unreachable!()
}

/// A batch in which all lifted values are zero. For attempts the coordinator raises place 0 of each polynomial of x_1. It
/// gives the last digest, the commitments and the changes of wires.
fn false_batch(w: &mut World, order: Order, roles: &Roles) -> Result<(Digest, Vec<u8>, Changes), Abort> {
    let (p, number, asks) = (w.here, 2 + order.kits as u64, w.coordinator.ask());
    let (plan, all, n) = (batch::plan(&p, &order)?, w.all.clone(), p.terms.n);
    let salts = at(&mut w.parties, &all, |j, x| x.salt(&SEEDS.get("salt", j, number), &asks[j]))?;
    let request = w.coordinator.request(&order, &salts.into_iter().map(|x| x.1).collect::<Vec<_>>())?;
    let (shape, ring) = (Shape::of(&plan), if order.kits { Ring::Wide } else { Ring::Small });
    let (lifts, places) = (find(&shape, "Lift", ring), p.values() * order.sets(&p) * 5);
    let raise =
        |i: usize| (i % p.values(), i / p.values() * 256, scale() * 9u64.pow((i / p.values() % 5) as u32));
    let gate =
        (!order.kits).then(|| (find(&shape, "Gate", ring)[0], (0..places).map(raise).collect::<Vec<_>>()));
    let late = if order.kits {
        [find(&shape, "Slots", ring), find(&shape, "Plain", Ring::Bit)].concat()
    } else {
        find(&shape, "Rows", ring)
    };
    let errors = |k: usize, weights: &Weights, sent: &Messages| {
        if k == 0 {
            return lied(&shape, weights, &lifts, gate.as_ref().map(|x| (x.0, &x.1[..])));
        }
        // The early holders took verdict bits that lack the terms of the late ones.
        let (count, bit) =
            (shape.steps[late[1]].count, |j: usize, i: usize| (sent[j][i / 8] >> (i % 8)) as u64 & 1);
        shape.raised(weights, late[1], &|v, t| roles.late.iter().fold(0, |s, &j| s ^ bit(j, v * count + t)))
    };
    let sent = at(&mut w.parties, &all, |j, x| x.join(&SEEDS.get("join", j, number), &request))?;
    let (rid, mut relay) =
        (Request::decode(&request, n)?.name(&plan), lying(plan, &request, &lifts, gate.clone()));
    let mut step = |who: &[usize], (round, pick), replies: &Messages| {
        at(&mut w.parties, who, |j, x| x.step(&roles.bytes(j, (number, round, pick)), &replies[j]))
    };
    let mut answer = |x: &Messages| (!relay.ended()).then(|| relay.round(x).unwrap());
    let first = sent.into_iter().map(|x| x.1).collect();
    let (sent, changes, pick) =
        run((&shape, rid, roles, number), &mut answer, &mut step, (&late, &errors), first)?;
    assert_eq!(pick, 0);
    let shown = w.coordinator.hold(&relay.digest(), &order, &sent)?;
    w.parties[..n].iter_mut().filter(|_| !order.kits).try_for_each(|x| x.take(&shown))?;
    Ok((relay.digest(), shown, changes))
}

/// The inverse of 129 modulo 2^17. The step 516 turns small multiples of it into centres under 2^21. So responses open,
/// and the coordinator can free later attempts. None is a signature.
fn scale() -> u64 {
    odd_inverse(129) & mask(17)
}

/// On a dealt key: one batch of kits whose masks are known, one of attempts with x_1 = (1, 9, 81, 729, 6561) times
/// a unit, and chains of 16. Each number then shows the product of c with one sum of all polynomials of s_1. With absent
/// holders the first T load the key and prepare on one slot.
fn batches(whole: &Profile, case: Case) -> Result<String, Abort> {
    let mut w = World::dealt(&mut Meter::new(whole.terms.n), whole, SEEDS);
    if whole.absent {
        w.seat(&w.signers(0));
        w.load(&mut Meter::new(whole.terms.n)).unwrap();
    }
    let p = &w.here.clone();
    let (v, signers, group) = (p.values(), w.signers(0), w.parties[0].group().clone());
    let order = |kits, count: usize| Order { kits, count: count.next_multiple_of(v).min(576), short: !kits };
    let shape = Shape::of(&batch::plan(p, &order(true, 570))?);
    let roles =
        Roles::new((whole, p), shape.pieces(shape.place(find(&shape, "Slots", Ring::Wide)[0]))[0].2, case);
    let (kits, sets) = (false_batch(&mut w, order(true, 570), &roles)?, order(true, 570).sets(p));
    let (digest, shown, moved) = false_batch(&mut w, order(false, 56), &roles)?;
    // What the changes of wires add to the mask of kit y and to coefficient k of u in attempt a.
    let lane = |all: &[(usize, Element)], wire: usize, b: usize| {
        let x = all.iter().find(|x| x.0 == wire).map_or([0; 8], |x| x.1);
        (0..8).fold(0u64, |s, c| s.wrapping_add(points::lane_out::<Wide>(b)[c].wrapping_mul(x[c])))
    };
    let known = |(a, y): (usize, usize), c: &[i64; 256]| {
        let first = 64 * (order(false, 56).sets(p) * (a % v) + a / v);
        let term = |k: usize| lane(&moved, first + k / 4, k % 4).wrapping_mul(c[k] as u64) << 47;
        (0..256).map(term).fold(lane(&kits.2, y % v / 4 * sets + y / v, y % 4), u64::wrapping_add)
    };
    let (table, set, mut rows, mut lists) = (view::offsets(&group), p.put_set(&signers), Vec::new(), 0);
    let digits = |k: i64| core::array::from_fn::<i64, 5, _>(|l| k / 9i64.pow(l as u32) % 9 - 4);
    w.coordinator.reschedule(16, 16)?;
    for message in 0u8.. {
        let (mu, mut turn) = (
            mldsa::hash::mu(group.tr(), b"", &[message]).unwrap(),
            w.coordinator.begin(&signers, b"", &[message])?,
        );
        let (mut first, mut named, mut picks) = ([0; 64], Vec::new(), Vec::new());
        while let Turn::List(entries) | Turn::Step(entries) = &turn {
            let mut entry = &entries[p.t - 1][..];
            while entry[0] > view::NEXT {
                entry = &entry[if entry[0] == view::SHOW { 44 } else { 11 }..];
            }
            let index = |at: usize| u16::from_le_bytes([entry[at + 8], entry[at + 9]]) as usize;
            let commitment = |a: usize| &shown[8 + 2688 * a..][..2688];
            if entry[0] == view::LIST {
                named = (0..(entry.len() - 11 - set.len()) / 20)
                    .map(|i| (index(11 + 20 * i), index(21 + 20 * i)))
                    .collect();
                let item = |&(a, y): &(usize, usize)| {
                    (
                        view::attempt(&Name { batch: digest, index: a }, commitment(a)),
                        Name { batch: kits.0, index: y },
                    )
                };
                first = view::list(
                    &group,
                    &set,
                    &mu,
                    &Name { batch: digest, index: index(1) },
                    &named.iter().map(item).collect::<Vec<_>>(),
                );
                lists += 1;
            } else if entry[0] == view::NUMBER {
                let wide = |a| {
                    wire::take_values(commitment(a), 1536, 14)
                        .unwrap()
                        .iter()
                        .map(|x| *x as u16)
                        .collect::<Vec<_>>()
                };
                let pick = |(i, x): (usize, &(usize, usize))| {
                    view::picked((&group, &table), (&mu, &entry[11..], &first), i, &wide(x.0)).unwrap().pick.c
                };
                picks = named.iter().enumerate().map(pick).collect();
            } else if entry[0] == view::RELEASE {
                let number = |i: usize| match p.absent {
                    true => view::trace(&view::take_point(&entry[44 + 64 * (p.terms.f + 1) * i..])),
                    false => u64::from_le_bytes(entry[12 + 8 * i..][..8].try_into().unwrap()),
                };
                for (i, c) in picks.iter().enumerate() {
                    // The term on Gamma is g' times a small number, which the low 47 bits fix.
                    let (g, bare) = (2_132_919_163u64, number(i).wrapping_sub(known(named[i], c)));
                    let small = ((bare.wrapping_mul(odd_inverse(g)) << 17) as i64 >> 17) as u64;
                    rows.push(
                        c.iter()
                            .map(|x| *x as u64)
                            .chain([bare.wrapping_sub(g.wrapping_mul(small)) >> 47])
                            .collect::<Vec<_>>(),
                    );
                }
                if let Some(u) = rows::solve(rows.clone(), 17, 256) {
                    let sum = |k: i64| digits(k).iter().rev().fold(0, |s, x| 9 * s + x) as u64;
                    let back: HashMap<_, _> =
                        (0..59049).map(|k| (sum(k).wrapping_mul(scale()) & mask(17), digits(k))).collect();
                    let value = |i: usize| if i == 0 { u[0] } else { u[256 - i].wrapping_neg() & mask(17) };
                    let s: Vec<_> =
                        (0..1280).map(|i| back.get(&value(i % 256)).map_or(0, |x| x[i / 256])).collect();
                    let key = if signs(&group, &s) { "the key" } else { "no key" };
                    return Ok(format!(
                        "{key} after {lists} approved chains of up to 16 positions, and {} numbers",
                        rows.len()
                    ));
                }
            }
            let approval =
                || Approval::new(&group, &signers, b"", &[message]).filter(|_| entry[0] == view::LIST);
            let answers = at(&mut w.parties, &signers, |j, x| x.sign(approval(), &entries[j]))?;
            turn = w.coordinator.round(&answers.into_iter().map(|x| x.1).collect::<Vec<_>>())?;
        }
        if let Turn::Empty(_) = turn {
            break;
        }
    }
    Ok("too few numbers".into())
}

/// The first cases among M preparers: M - 2f known sources, one less, M - 2f at other places, M - f - f' and M - 2f + 1.
fn plays(
    cells: &[(usize, usize, usize)],
    (absent, count): (bool, usize),
    play: fn(&Profile, Case) -> Result<String, Abort>,
) -> Vec<String> {
    let mut out = Vec::new();
    for &(t, n, f) in cells {
        let p = Profile::row(t, n, f).unwrap().chained();
        let (p, m, d) = if absent { (p.with_absent(), t, f) } else { (p, n, p.terms.degree()) };
        let cases = [
            ((m - 2 * f, f, 0), ""),
            ((m - 2 * f - 1, f, 0), ""),
            ((m - 2 * f, f, 1), ", one with no slice on this piece, and cheaters on the honest code"),
            ((m - f - d, d, 0), ", with a change of degree f' on single wires"),
            ((m - 2 * f + 1, f, 0), ", one with no slice on this piece"),
        ];
        for (case, how) in &cases[..count] {
            let end = play(&p, *case).unwrap_or_else(|why| format!("refused ({why:?})"));
            out.push(format!("{t} of {n}, f = {f}, {m} prepare, known sources {}{how}: {end}", case.0));
        }
    }
    out
}

#[test]
fn the_coordinator_chooses_the_key() {
    outcome("large-known-keygen", &plays(&[(5, 7, 2)], (false, 5), key_generation));
}

#[test]
#[ignore = "over a minute of processor time"]
fn false_kits_and_nonces_give_the_key() {
    outcome("large-known-batches", &plays(&[(5, 7, 2)], (false, 4), batches));
}

#[test]
#[ignore = "about four minutes on four cores"]
fn the_same_among_more_holders() {
    let lines = [
        plays(&[(9, 13, 4), (17, 25, 8)], (false, 4), key_generation),
        plays(&[(9, 13, 4)], (false, 4), batches),
    ];
    outcome("large-known-more", &lines.concat());
}

#[test]
#[ignore = "about two minutes on four cores"]
fn batches_among_25() {
    outcome("large-known-25", &plays(&[(17, 25, 8)], (false, 4), batches));
}

#[test]
#[ignore = "about three minutes on four cores"]
fn batches_with_absent_holders() {
    outcome("large-known-absent", &plays(&[(5, 7, 2), (9, 13, 4)], (true, 2), batches));
}

#[test]
#[ignore = "about two minutes on four cores"]
fn key_generation_among_50() {
    outcome("large-known-50", &plays(&[(34, 50, 16)], (false, 2), key_generation));
}
