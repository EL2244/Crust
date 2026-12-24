//! The engine for large groups and Frazil on it, under all rules and outside the model: notes that the coordinator
//! foresees, a known flipped bit in a stored point, and a known own key.
#[path = "../../../frazil-large/tests/common/mod.rs"]
mod common;
#[path = "../../../large-engine/tests/common/mod.rs"]
mod engine;
#[path = "large/hand.rs"]
mod hand;

use attacks_frazil::{each, outcome, quotient};
use frazil_large::Approval;
use frazil_large::coordinator::{entry, polynomial, xor};
use frazil_large::profile::Profile;
use frazil_large::view::{self, LIST, NUMBER, RELEASE};
use hand::Hand;
use harness::{Meter, seed::Seeds};
use large_engine::base::{Base, Data, Q, Ring, Small};
use large_engine::hash;
use large_engine::keys::{self, Keys, Request, Salt};
use large_engine::points::{self, Terms};
use large_engine::program::{Form, Program, Shape, To};
use large_engine::relay::Relay;
use large_engine::run::Run;
use mldsa::{Poly, ring};
use seed_engine::{fq::F, wire};

/// One gate on 22 residues among the first m of n holders. The coordinator answers f' honest holders first and takes their
/// notes. It forms the notes of the f cheaters, foresees those of some other holders and guesses the rest. Then it moves
/// the gate by an error that vanishes at the first holders and under the weights. To foresee a note takes the fresh
/// bytes and the pair keys of its holder. With known set it has the fresh bytes of all holders, and no such keys.
fn notes(&(n, f, m, slots, foreseen): &(usize, usize, usize, usize, usize), known: bool) -> String {
    let whole = Terms::most(n, f);
    let t = whole.among(&(0..m).collect::<Vec<_>>(), slots);
    let mut p = Program::new(&t);
    if slots == 1 {
        p.by_values();
    }
    let x = p.source(Ring::Q, Shape::Lanes, 22);
    let y = p.keep(Form { products: vec![(x, x)], ..Form::default() });
    let (plan, bytes) = (p.finish().unwrap(), Seeds::Fixed("notes"));
    let keys: Vec<Keys> = keys::deal(&whole, &[5; 64])[..m].iter().map(|k| k.among(&t).unwrap()).collect();
    let salts: Vec<_> = keys.iter().map(|k| Salt::draw(k, &[1; 64], &bytes.get("salt", k.me(), 0))).collect();
    let request = Request {
        kid: [1; 64],
        setup: keys[0].name(),
        body: vec![],
        salts: salts.iter().map(Salt::bytes).collect(),
    };
    let start = |(k, salt): (&Keys, Salt)| {
        Run::start(k, plan.clone(), &request, salt, (vec![], vec![]), &bytes.get("own", k.me(), 0)).unwrap()
    };
    let (mut runs, dealt): (Vec<_>, Vec<_>) = keys.iter().zip(salts).map(start).unzip();
    let mut step = |j: usize, reply: &[u8]| runs[j].step(&keys[j], reply, &bytes.get("note", j, 0));
    // A relay after the first round, which adds by[s] times error[i] to slot s of gate i.
    let relay = |by: Vec<u64>, error: Vec<u32>| {
        let mut out = Relay::new(plan.clone(), &request).unwrap();
        let first = out.round(&dealt).unwrap();
        out.lie = Some(Box::new(move |round, _, v: &mut Data| {
            if let (2, Data::Q(v)) = (round, v) {
                let all = (0..by.len()).flat_map(|s| (0..22).map(move |i| (s, i)));
                all.for_each(|(s, i)| Q::put(v.plane_mut(s), i, Q::mul(by[s], error[i] as u64)));
            }
        }));
        (out, first)
    };
    let (mut honest, first) = relay(vec![], vec![]);
    let sent: Vec<_> = (0..m).map(|j| step(j, &first[j]).unwrap().unwrap()).collect();
    let (truth, probe) = (honest.round(&sent).unwrap(), relay(vec![1], vec![1; 22]).0.round(&sent).unwrap());
    let mut order: Vec<_> = (0..m).collect();
    order.sort_by_key(|&j| truth[j] != probe[j]);
    let (early, late) = order.split_at(t.degree());
    let chain =
        |g: [u8; 64], r: u16, x: &[u8]| hash::digest("large-engine/chain", &[&r.to_le_bytes(), &g, x]);
    let (view, mut told) = (chain(chain(request.name(&plan), 1, &[]), 2, &[]), vec![Vec::new(); m]);
    early.iter().for_each(|&j| told[j] = step(j, &truth[j]).unwrap().unwrap());
    for (rank, &j) in late.iter().enumerate() {
        let fresh = if known || rank < f + foreseen { bytes.get("note", j, 0) } else { [0; 32] };
        let kept = if rank < f + foreseen { kept(&keys[j]) } else { Vec::new() };
        told[j] = hash::short(&fresh, "large-engine/note", &[&view, &[j as u8], &kept]).to_vec();
    }
    let mut s = hash::oracle("large-engine/weights", &[&chain(view, 3, &told.concat()), &[3]]);
    let weights: Vec<_> = (0..slots + 2).map(|_| F::draw(&mut s)).collect();
    let error = [weights[slots + 1].0, F::ZERO.minus(&weights[slots]).0].concat();
    let zero = |s: usize| {
        early.iter().fold(1, |z, &j| Q::mul(z, points::sub::<Q>(&t.slot::<Q>(s), &t.point::<Q>(j))[0]))
    };
    let mut lying = relay((0..slots).map(zero).collect(), error).0;
    let lie = lying.round(&sent).unwrap();
    assert!(early.iter().all(|&j| lie[j] == truth[j]));
    late.iter().for_each(|&j| told[j] = step(j, &lie[j]).unwrap().unwrap());
    let mut good = true;
    while good && !lying.ended() {
        let replies = lying.round(&told).unwrap();
        let next: Result<Vec<_>, _> = (0..m).map(|j| step(j, &replies[j])).collect();
        good = next.map(|x| told = x.into_iter().map(Option::unwrap_or_default).collect()).is_ok();
    }
    let end = good.then(|| {
        let [x, y] = [x, y].map(|w| engine::values::<Q>(&t, &runs, w, false).concat());
        format!(
            "all pass, with {} of {} values false",
            x.iter().zip(&y).filter(|v| Q::mul(*v.0, *v.0) != *v.1).count(),
            x.len()
        )
    });
    let end = end.unwrap_or("refused".into());
    let what = if known { "all fresh bytes known".into() } else { format!("foreseen notes {foreseen}") };
    format!("{m} of {n} prepare, f = {f}, slots {slots}, {what}: {end}")
}

/// The digest of its keys that a note reads.
fn kept(k: &Keys) -> Vec<u8> {
    let (t, stored) = (k.terms().encode(), k.encode());
    let pairs = &stored[t.len() + 129..][..32 * k.terms().n];
    hash::digest("large-engine/stored", &[&t, &[k.me() as u8], &k.name(), pairs]).to_vec()
}

#[test]
fn foreseen_notes() {
    let all = [(7, 2, 7, 2, 2), (25, 8, 25, 5, 5), (100, 33, 100, 17, 18)];
    let parts =
        [(7, 2, 5, 1, 1), (25, 8, 17, 1, 1), (50, 16, 34, 1, 2), (100, 33, 67, 1, 1), (200, 66, 134, 1, 2)];
    let both = all.iter().chain(&parts).flat_map(|&(n, f, m, s, k)| [(n, f, m, s, k), (n, f, m, s, k - 1)]);
    outcome("large-notes", &each(&both.collect::<Vec<_>>(), |x| notes(x, false)));
}

#[test]
fn a_known_source() {
    let all = [(7, 2, 7, 2, 0), (25, 8, 25, 5, 0), (7, 2, 5, 1, 0), (25, 8, 17, 1, 0), (100, 33, 67, 1, 0)];
    outcome("large-known-source", &each(&all, |x| notes(x, true)));
}

/// A load of 32 stored values. One bit of the point of the first honest preparer has flipped. Cheaters who know its place
/// and direction move their points onto the polynomial through all honest points.
fn flip(&(n, f, m, slots, known): &(usize, usize, usize, usize, bool)) -> String {
    let (whole, members): (_, Vec<_>) = (Terms::most(n, f), (0..m).collect());
    let (t, stored): (_, Vec<Vec<u64>>) =
        (whole.among(&members, slots), (0..4).map(|b| (0..8).map(|i| (8 * b + i) % 9).collect()).collect());
    let mut x = engine::share::<Small>(&whole.among(&members, 1), &stored, 1);
    let at = |r: std::ops::Range<usize>| r.map(|j| t.point::<Small>(j)).collect::<Vec<_>>();
    let by = points::lagrange::<Small>(&at(f..m), &at(0..f));
    let Data::Small(point) = &mut x[f] else { panic!() };
    point.data[0] ^= 4;
    let error = if point.data[0] & 4 == 0 { 4u64.wrapping_neg() } else { 4 };
    for c in 0..f * known as usize {
        let Data::Small(point) = &mut x[c] else { panic!() };
        (0..8).for_each(|k| Small::put(point.plane_mut(k), 0, by[c * (m - f)][k].wrapping_mul(error)));
    }
    let mut p = Program::new(&t);
    if slots == 1 {
        p.by_values();
    }
    let given = p.given(Ring::Small, Shape::OneLanes, 8);
    let loaded = p.keep_values(Form { linear: Some(given), ..Form::default() }, To::Load);
    let keys: Vec<_> = keys::deal(&whole, &[1; 64])[..m].iter().map(|k| k.among(&t).unwrap()).collect();
    let inputs = x.into_iter().map(|d| (vec![d], vec![])).collect();
    let ends = engine::batch(
        &mut Meter::new(m),
        &keys,
        &p.finish().unwrap(),
        inputs,
        Seeds::Run(2),
        Default::default(),
    );
    let end =
        ends.and_then(|x| x.into_iter().collect::<Result<Vec<_>, _>>()).map_or("refused".into(), |runs| {
            let got = engine::values::<Small>(&t, &runs, loaded, false).remove(0);
            format!(
                "all pass, with {} of 32 values false",
                got.iter().zip(stored.concat()).filter(|v| *v.0 != v.1).count()
            )
        });
    let what = if known { "known" } else { "unknown" };
    format!("{m} of {n} prepare, f = {f}, slots {slots}, the flip {what}: {end}")
}

#[test]
fn a_flipped_bit_at_a_load() {
    let known = [
        (7, 2, 5, 1),
        (7, 2, 7, 1),
        (7, 2, 7, 2),
        (25, 8, 17, 1),
        (25, 8, 25, 1),
        (25, 8, 19, 2),
        (25, 8, 25, 5),
    ];
    let all = known
        .iter()
        .map(|&(n, f, m, s)| (n, f, m, s, true))
        .chain([(7, 2, 5, 1, false), (25, 8, 17, 1, false)]);
    outcome("large-flip", &each(&all.collect::<Vec<_>>(), flip));
}

/// T + 1 holders prepare on one slot, and the first T release. The last one has not signed. Its caller approves
/// another message, and it gets a list on the same items. Its own key gives the key of Number, its point and the lock.
fn own_key(&((t, n, f), known): &((usize, usize, usize), bool)) -> String {
    let p = Profile::row(t, n, f).unwrap().with_absent();
    let mut h = Hand::new(&p, 0, &(0..f).collect::<Vec<_>>(), 3);
    h.w.seat(&(0..=t).collect::<Vec<_>>());
    h.p = p.on(1);
    let (x, run, z) = loop {
        let x = h.draw();
        let Some((run, ..)) = h.start(&[&x], &|_| b"") else { continue };
        let values = polynomial(&p, &h.signers, &run.points[0]);
        let answers = h.send(&|j| entry(RELEASE, &run.name, &[&run.keys[32 * j..][..32], &values])).unwrap();
        if let Some(z) = h.unlock(&view::release(&run.d, 1, &values), 0, &answers, &xor(&answers, 0, 32 * t))
        {
            break (x, run, z);
        }
    };
    let (group, other): (_, Vec<_>) = (h.w.parties[0].group().clone(), (1..=t).collect());
    let (set, mu, own) =
        (p.put_set(&other), h.mu(b"next"), if known { h.w.parties[t].own() } else { [7; 32] });
    let list = entry(LIST, &run.name, &[&x.names[1].bytes(8), &set]);
    h.w.parties[t].sign(Approval::new(&group, &other, b"next", b"message"), &list).unwrap();
    let first = view::list(&group, &set, &mu, &run.name, &[(x.kept.d, x.names[1])]);
    let picked = view::picked((&group, &h.table), (&mu, &[1; 32], &first), 0, &x.kept.w).unwrap();
    let (c, d) = (picked.pick.c, view::number(&first, &[1; 32], &[picked]));
    let key = |d: &[u8; 64], what: u8| {
        hash::short(&own, "frazil-large/key", &[group.kid(), d, &[what, 0, t as u8]])
    };
    let mut point =
        h.w.parties[t].sign(None, &entry(NUMBER, &run.name, &[&[1; 32]])).unwrap().split_off(32 * t);
    view::wrap(&d, t, &key(&d, NUMBER), &mut point);
    let values = point.repeat(f + 1);
    let end = h.w.parties[t].sign(None, &entry(RELEASE, &run.name, &[&key(&d, NUMBER), &values])).map(
        |mut body| {
            let (d, poly) =
                (view::release(&d, 1, &values), |c: &[i64; 256]| -> Poly { c.map(ring::reduce_signed) });
            view::lock(&d, 0, t, &key(&d, RELEASE), &mut body[32 * t..]);
            let (last, old) =
                (wire::take_residues(&body[32 * t..], 1280).unwrap(), poly(&run.picks[0].pick.c));
            let there =
                h.bundles(&h.signers[..=f], &z[..=f].iter().collect::<Vec<_>>(), &[p.terms.point::<Q>(t)]);
            // The points of s_1 on the load: those of the cheaters from their masks, and that of the last holder.
            let mut s: Vec<_> =
                (0..f).map(|j| quotient(&z[j], &x.own[j].0.mu, &old, &[0; 256]).unwrap()).collect();
            s.push(quotient(&there[0], &last, &old, &poly(&c)).unwrap());
            let holders: Vec<_> = (0..f).chain([t]).collect();
            h.signs(&h.bundles(&holders, &s.iter().collect::<Vec<_>>(), &[[0; 8]])[0])
        },
    );
    let end = end.map_or("the holder refuses", |x| {
        if x { "the key after one release and one approval" } else { "no key" }
    });
    format!("{t} of {n}, the own key {}: {end}", if known { "known" } else { "unknown" })
}

#[test]
fn a_known_own_key_with_absent_holders() {
    let all = [(5, 7, 2), (17, 25, 8), (67, 100, 33)].map(|c| [(c, true), (c, false)]);
    outcome("large-own-key", &each(all.as_flattened(), own_key));
}
