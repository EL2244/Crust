//! Frazil for large groups, under all rules and outside the model: a process that is cloned after List while it holds
//! a salt. Key and earlier batches are dealt, and the batch of the play is a real run.
#[path = "../../../frazil-large/tests/common/mod.rs"]
mod common;

use attacks_frazil::{forges, outcome, solve};
use common::World;
use frazil_large::coordinator::entry;
use frazil_large::items::Order;
use frazil_large::profile::Profile;
use frazil_large::view::{self, CLOSE, LIST};
use frazil_large::{Approval, Party};
use harness::{Meter, seed::Seeds};
use large_engine::base::Small;
use large_engine::points::{self, Element};
use mldsa::{Poly, ring};
use seed_engine::wire;

const MINUS: u64 = (1 << 17) - 1;
const STUCK: u8 = 0xff;

fn salts(w: &mut World) -> Vec<Vec<u8>> {
    let seeds = w.seeds;
    w.parties.iter_mut().enumerate().map(|(j, x)| x.salt(&seeds.get("late", j, 0), &[]).unwrap()).collect()
}

/// Two batches, a call for the next salts if the coordinator asks early, and a List. Then all close the list and
/// withdraw. A second run on one seed gives a clone of each process.
fn prefix(p: &Profile, seed: u64, early: bool) -> (World, Option<Vec<Vec<u8>>>) {
    let mut w = World::ideal(p, Seeds::Run(seed), (0, 0)).small(2, 2);
    for kits in [false, true] {
        w.batch(&mut Meter::new(p.terms.n), kits).unwrap();
    }
    let drawn = early.then(|| salts(&mut w));
    let (attempt, _, kit) = w.coordinator.draw();
    let (s, group) = (w.signers(0), w.parties[0].group().clone());
    let list = entry(LIST, &attempt, &[&kit.bytes(8), &p.put_set(&s)]);
    for &j in &s {
        w.parties[j].sign(Approval::new(&group, &s, b"", b"message"), &list).unwrap();
    }
    for x in &mut w.parties {
        x.sign(None, &entry(CLOSE, &attempt, &[])).unwrap();
        x.withdraw();
    }
    w.coordinator.discard();
    (w, drawn)
}

/// What one holder sent and received.
struct Record {
    request: Vec<u8>,
    sent: Vec<Vec<u8>>,
    replies: Vec<Vec<u8>>,
}

impl Record {
    /// The sign of the change when this bit of the last reply flips.
    fn sign(&self, bit: usize) -> u64 {
        if self.replies.last().unwrap()[bit / 8] >> (bit % 8) & 1 == 0 { 1 } else { MINUS }
    }

    /// A message for the star less the recorded one, value by value.
    fn gap(&self, other: &[u8], values: usize) -> Vec<u64> {
        let field = |b: &[u8], k: usize| {
            (0..17).fold(0u64, |s, i| s | ((b[(17 * k + i) / 8] >> ((17 * k + i) % 8) & 1) as u64) << i)
        };
        let first = self.sent.last().unwrap();
        (0..values * 256).map(|k| field(other, k).wrapping_sub(field(first, k)) & MINUS).collect()
    }
}

fn all(w: &mut World, act: impl Fn(usize, &mut Party) -> Vec<u8> + Sync) -> Vec<Vec<u8>> {
    let act = &act;
    std::thread::scope(|s| {
        let runs: Vec<_> =
            w.parties.iter_mut().enumerate().map(|(i, x)| s.spawn(move || act(i, x))).collect();
        runs.into_iter().map(|x| x.join().unwrap()).collect()
    })
}

/// An honest batch of attempts up to the round of the star, as holder j sees it.
fn record(w: &mut World, salts: &[Vec<u8>], j: usize) -> Record {
    recorded(w, salts, j, false).unwrap()
}

/// The same, where the source of holder j may be stuck. None if this holder refuses the request.
fn recorded(w: &mut World, salts: &[Vec<u8>], j: usize, stuck: bool) -> Option<Record> {
    let (p, seeds, stuck) = (w.p, w.seeds, |i| stuck && i == j);
    let request =
        w.coordinator.request(&Order { kits: false, count: p.values(), short: true }, salts).unwrap();
    let bytes = |i| if stuck(i) { [STUCK; 32] } else { seeds.get("join", i, 9) };
    let mut sent = all(w, |i, x| x.join(&bytes(i), &request).unwrap_or_default());
    if sent[j].is_empty() {
        return None;
    }
    let mut out = Record { request, sent: vec![sent[j].clone()], replies: Vec::new() };
    for round in 0.. {
        let (replies, _) = w.coordinator.batch(&sent).unwrap();
        let before = sent[j].len();
        let bytes = |i| if stuck(i) { [STUCK; 48] } else { seeds.get("step", i, 9 << 16 | round) };
        sent = all(w, |i, x| x.step(&bytes(i), &replies[i]).unwrap());
        out.replies.push(replies[j].clone());
        out.sent.push(sent[j].clone());
        if before == 1536 * 17 && sent[j].len() == p.values() * 256 * 17 / 8 {
            break;
        }
    }
    Some(out)
}

/// The clone joins on fresh bytes of its own and takes the recorded replies, the last one with some bits flipped. None
/// if it refuses the request.
fn resume(mut x: Party, j: usize, old: &Record, flips: &[usize]) -> Option<Vec<u8>> {
    let other = Seeds::Fixed("bytes of the clone");
    let mut last = x.join(&other.get("join", j, 0), &old.request).ok()?;
    for (r, reply) in old.replies.iter().enumerate() {
        assert_eq!(last, old.sent[r]);
        let mut reply = reply.clone();
        if r + 1 == old.replies.len() {
            flips.iter().for_each(|&b| reply[b / 8] ^= 1 << (b % 8));
        }
        last = x.step(&other.get("step", j, r as u64), &reply).unwrap();
    }
    Some(last)
}

/// For each value of a wire, the map from y to its lane of the weight of j times z^c times y, as eight factors.
fn readers(p: &Profile, j: usize, c: usize) -> Vec<[u64; 8]> {
    let weights = view::weights::<Small>(p, &(0..p.terms.n).collect::<Vec<_>>(), j, p.terms.slots);
    let unit = |k: usize| -> Element { core::array::from_fn(|i| (i == k) as u64) };
    let reader = |v: usize| {
        let a = points::mul::<Small>(&weights[v / 4], &unit(c));
        core::array::from_fn(|k| dot(&points::OUT[v % 4], &points::mul::<Small>(&a, &unit(k))))
    };
    (0..p.values()).map(reader).collect()
}

fn dot(a: &[u64; 8], y: &Element) -> u64 {
    (0..8).fold(0u64, |s, i| s.wrapping_add(a[i].wrapping_mul(y[i]))) & MINUS
}

/// The point of a holder on coefficient i of the key modulo 2^17.
fn point(x: &Party, i: usize) -> Element {
    core::array::from_fn(|c| x.secrets().0.points().ring.plane(c)[i] as u64)
}

/// The coefficient of the key that a wire meets in lane t of the star, and its sign.
fn meets(wire: usize, t: usize) -> (usize, u64) {
    let m = wire % 256;
    (wire - m + (m + 256 - t) % 256, if m < t { MINUS } else { 1 })
}

/// Five bits of the last reply, each with its wire and coordinate, on five polynomials of the second part. The layout
/// is public, and the play reads it on a key of its own.
fn layout(p: &Profile, j: usize, by: &[Vec<[u64; 8]>]) -> Vec<(usize, usize, usize)> {
    let (mut own, drawn) = prefix(p, 100, true);
    let old = record(&mut own, &drawn.unwrap(), j);
    let (fields, mut found) =
        (old.replies.last().unwrap().len() * 8 / 17, Vec::<(usize, usize, usize)>::new());
    for step in 0..61 {
        let bit = 17 * (fields * (2 * (step * 23 % 61) + 1) / 122);
        let clone = prefix(p, 100, true).0.parties.remove(j);
        let gap = old.gap(&resume(clone, j, &old, &[bit]).unwrap(), p.values());
        let fits = |&(wire, c): &(usize, usize)| {
            (0..6).all(|t| {
                let (i, sign) = meets(wire, t);
                let (y, sign) = (point(&own.parties[j], i), sign.wrapping_mul(old.sign(bit)));
                (0..p.values()).all(|v| dot(&by[c][v], &y).wrapping_mul(sign) & MINUS == gap[256 * v + t])
            })
        };
        let place = (1280 * 8..2816 * 8).map(|x| (x / 8, x % 8)).find(fits);
        let new = |&(wire, c): &(usize, usize)| found.iter().all(|x| x.1 / 256 != wire / 256 && x.2 != c);
        if let Some((wire, c)) = place.filter(new) {
            found.push((bit, wire, c));
        }
        if found.len() == 5 {
            break;
        }
    }
    found
}

/// The s_1 that meets t on five rows whose s_2 is known.
fn from_rows(pk: &[u8], t: &[Poly; 6], rows: &[(usize, Poly)]) -> Option<Vec<u32>> {
    let rho: [u8; 32] = pk[..32].try_into().unwrap();
    let row = |(r, s): &(usize, Poly)| {
        let mut right = t[*r];
        ring::sub_assign(&mut right, s);
        ring::ntt(&mut right);
        ((0..5).map(|c| mldsa::sample::expand_a_entry(&rho, *r, c)).collect::<Vec<_>>(), right)
    };
    let (rows, mut out): (Vec<_>, _) = (rows.iter().map(row).collect(), [[0; 256]; 5]);
    for k in 0..256 {
        let left = rows.iter().map(|x| x.0.iter().map(|a| a[k]).collect()).collect();
        let x = solve(left, rows.iter().map(|x| x.1[k]).collect())?;
        (0..5).for_each(|c| out[c][k] = x[c]);
    }
    out.iter_mut().for_each(ring::intt);
    Some(out.concat())
}

/// Holder j is cloned once, beside f cheaters. Slots and the points of the cheaters fix its point of each coefficient,
/// so each lane of the gap is a sum of five coefficients with known factors.
fn play(
    p: &Profile,
    j: usize,
    by: &[Vec<[u64; 8]>],
    found: &[(usize, usize, usize)],
    early: bool,
) -> &'static str {
    let ((mut w, drawn), clone) = (prefix(p, 1, early), prefix(p, 1, early).0.parties.remove(j));
    let drawn = drawn.unwrap_or_else(|| salts(&mut w));
    let old = record(&mut w, &drawn, j);
    read(&w, (j, clone), &old, by, found)
}

/// Holder j has a source that gives one byte in all calls. It refuses its second salt, and its operator starts it again
/// from its store.
fn stuck(p: &Profile, j: usize, by: &[Vec<[u64; 8]>], found: &[(usize, usize, usize)]) -> &'static str {
    let start = || World::ideal(p, Seeds::Run(1), (0, 0));
    let (mut w, mut again) = (start(), start().parties.remove(j));
    let mut drawn = salts(&mut w);
    drawn[j] = w.parties[j].salt(&[STUCK; 64], &[]).unwrap();
    let Some(old) = recorded(&mut w, &drawn, j, true) else { return "the holder refuses its first request" };
    assert!(
        w.parties[j].salt(&[STUCK; 64], &[]).is_err() && again.salt(&[STUCK; 64], &[]).unwrap() == drawn[j]
    );
    read(&w, (j, again), &old, by, found)
}

fn read(
    w: &World,
    (j, clone): (usize, Party),
    old: &Record,
    by: &[Vec<[u64; 8]>],
    found: &[(usize, usize, usize)],
) -> &'static str {
    let p = &w.p;
    let Some(last) = resume(clone, j, old, &found.iter().map(|x| x.0).collect::<Vec<_>>()) else {
        return "the clone refuses the request";
    };
    let cheaters: Vec<_> = (0..p.terms.n).filter(|&x| x != j).take(p.terms.f).collect();
    let mut nodes: Vec<Element> = (0..p.terms.slots).map(|s| p.terms.slot::<Small>(s)).collect();
    nodes.extend(view::nodes::<Small>(p, &cheaters));
    let weights = points::lagrange::<Small>(&nodes, &view::nodes::<Small>(p, &[j]));
    let add =
        |a: Element, b: Element| -> Element { core::array::from_fn(|i| a[i].wrapping_add(b[i]) & MINUS) };
    let (slots, others) = weights.split_at(p.terms.slots);
    let on_slots = slots.iter().fold([0; 8], |s, x| add(s, *x));
    let known = |i: usize| {
        let term = |(by, &c): (&Element, &usize)| points::mul::<Small>(by, &point(&w.parties[c], i));
        others.iter().zip(&cheaters).map(term).fold([0; 8], add)
    };
    let (mut gap, mut rows): (_, Vec<_>) =
        (old.gap(&last, p.values()), found.iter().map(|x| (x.1 / 256 - 5, [0; 256])).collect());
    for t in 0..256 {
        let mut factors = vec![vec![0u64; p.values()]; 5];
        for (n, &(bit, wire, c)) in found.iter().enumerate() {
            let (i, sign) = meets(wire, t);
            let (part, sign) = (known(i), sign.wrapping_mul(old.sign(bit)));
            for v in 0..p.values() {
                gap[256 * v + t] =
                    gap[256 * v + t].wrapping_sub(dot(&by[c][v], &part).wrapping_mul(sign)) & MINUS;
                factors[n][v] = dot(&by[c][v], &on_slots).wrapping_mul(sign);
            }
        }
        let digit = |k: usize, n: usize| (k / 9usize.pow(n as u32) % 9) as i64 - 4;
        let sum = |k: usize, v: usize| {
            (0..5).fold(0u64, |s, n| s.wrapping_add(factors[n][v].wrapping_mul(digit(k, n) as u64))) & MINUS
        };
        let fit = (0..9usize.pow(5)).find(|&k| (0..p.values()).all(|v| sum(k, v) == gap[256 * v + t]));
        let Some(k) = fit else { return "no key" };
        for (n, x) in found.iter().enumerate() {
            rows[n].1[meets(x.1, t).0 % 256] = ring::reduce_signed(digit(k, n));
        }
    }
    let group = w.parties[0].group();
    let t = wire::take_residues(&group.encode()[165..], 1536).unwrap();
    let t: [Poly; 6] = t.as_chunks().0.try_into().unwrap();
    let key = from_rows(group.pk(), &t, &rows).is_some_and(|s| forges(group.pk(), &t, &s));
    if key { "the key after one resumption" } else { "no key" }
}

fn both((t, n, f): (usize, usize, usize), j: usize) -> Vec<String> {
    let p = Profile::row(t, n, f).unwrap();
    let by: Vec<_> = (0..8).map(|c| readers(&p, j, c)).collect();
    let found = layout(&p, j, &by);
    let line = |early: bool| {
        let holds = if early { "a salt" } else { "no salt" };
        let end = play(&p, j, &by, &found, early);
        format!("{t} of {n}, one clone after List with {holds}, beside {f} cheaters: {end}")
    };
    vec![line(true), line(false)]
}

#[test]
fn a_clone_that_holds_a_salt() {
    outcome("large-salt-clone", &both((5, 7, 2), 3));
}

#[test]
fn a_stuck_source_and_a_restart() {
    let p = Profile::row(5, 7, 2).unwrap();
    let by: Vec<_> = (0..8).map(|c| readers(&p, 3, c)).collect();
    let end = stuck(&p, 3, &by, &layout(&p, 3, &by));
    outcome("large-stuck", &[format!("5 of 7, a stuck source and a restart, beside 2 cheaters: {end}")]);
}

#[test]
#[ignore = "about a minute of processor time"]
fn a_clone_that_holds_a_salt_among_50() {
    outcome("large-salt-clone-50", &both((34, 50, 16), 20));
}
