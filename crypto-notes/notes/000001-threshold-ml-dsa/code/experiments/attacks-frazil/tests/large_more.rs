//! Frazil for large groups under all rules: stores and strings that are read, repeated bytes in a batch, a flipped bit in
//! Gamma or in a load, a known own key, and what one cheater spoils.
#[path = "../../../frazil-large/tests/common/mod.rs"]
mod common;
#[path = "large/hand.rs"]
mod hand;
#[path = "large/plans.rs"]
mod plans;
#[path = "large/rows.rs"]
mod rows;

use attacks_frazil::{each, outcome, quotient};
use common::World;
use frazil_large::coordinator::{Turn, entry, polynomial, xor};
use frazil_large::items::Order;
use frazil_large::key::{GROUP_BYTES, Share};
use frazil_large::profile::Profile;
use frazil_large::view::{self, RELEASE};
use frazil_large::{Abort, Approval, Party, batch, commit, dealer, ideal, rule};
use hand::{Hand, Items, Run};
use harness::{Meter, seed::Seeds};
use large_engine::base::{Planes, Q, Small, Wide, mask};
use large_engine::hash;
use large_engine::keys::{self, Keys};
use large_engine::points::{self, Element};
use mldsa::{Poly, ring};
use plans::{at, signs};
use rows::Shape;
use seed_engine::keys::sets;
use seed_engine::{program::members, wire};

const SEEDS: Seeds = Seeds::Fixed("large more");
type Messages = Vec<Vec<u8>>;
/// The stored forms of a share and of its keys.
type Store = (Vec<u8>, Vec<u8>);

fn row((t, n, f): (usize, usize, usize)) -> Profile {
    Profile::row(t, n, f).unwrap()
}

fn point(x: &Planes<Small>, i: usize) -> Element {
    core::array::from_fn(|c| x.plane(c)[i] as u64)
}

/// On wires with equal slots the point of j is lambda times the value plus the weighted points of these holders.
fn split(p: &Profile, holders: &[usize], j: usize) -> (Element, Vec<Element>) {
    let slots = (0..p.terms.slots).map(|s| p.terms.slot::<Wide>(s));
    let nodes: Vec<_> = slots.chain(view::nodes::<Wide>(p, holders)).collect();
    let mut by = points::lagrange::<Wide>(&nodes, &[p.terms.point::<Wide>(j)]);
    let rest = by.split_off(p.terms.slots);
    (view::combine(&by, &vec![points::constant(1); by.len()]), rest)
}

/// s_1 from the points of these holders modulo 2^17.
fn read(p: &Profile, holders: &[usize], x: &[&Planes<Small>]) -> Vec<i64> {
    let (last, low) = (holders.len() - 1, |x: Element| x.map(|y| y & mask(17)));
    let (lambda, by) = split(p, &holders[..last], holders[last]);
    let value = |i: usize| {
        let known = view::combine(&by, &x[..last].iter().map(|y| point(y, i)).collect::<Vec<_>>());
        let gap = low(points::sub::<Wide>(&point(x[last], i), &known));
        (-4..5).find(|&s: &i64| low(lambda.map(|y| y.wrapping_mul(s as u64))) == gap).unwrap_or(0)
    };
    (0..1280).map(value).collect()
}

/// The shares of a generated key, and the strings of a dealer as they show to whoever opens their links. Links are not
/// played. A string holds the points that its holder stores, so one string serves beside f stores.
#[test]
fn stores_and_strings() {
    let play = |&(cell, dealt): &((usize, usize, usize), bool)| {
        let (p, step) = (row(cell), 1 + 20 * (cell.1 / 13));
        let (keys, holders) = common::recorded(&mut Meter::new(cell.1), &p, SEEDS);
        let deal = |run| dealer::deal(&p, &p.terms, &keys[0].name(), &SEEDS.get("deal", 0, run)).ok();
        let shares = if dealt {
            common::dealt(&p, &holders, &keys, SEEDS)
        } else {
            common::made(&mut Meter::new(cell.1), &p, SEEDS).0
        };
        let ring = |b: &[u8]| Planes::decode(&b[GROUP_BYTES + 1..][..47_872], 8, 2816, 17).unwrap();
        let strings: Vec<_> = (0..).find_map(deal).unwrap().iter().map(|b| ring(b)).collect();
        let count = |size, opened: usize| {
            let some: Vec<_> = sets(cell.1, size, 0).into_iter().map(members).step_by(step).collect();
            let from =
                |(i, &j): (usize, &usize)| if i < opened { &strings[j] } else { &shares[j].points().ring };
            let good = |s: &&Vec<usize>| {
                signs(shares[0].group(), &read(&p, s, &s.iter().enumerate().map(from).collect::<Vec<_>>()))
            };
            format!("{} of {} sets", some.iter().filter(good).count(), some.len())
        };
        let (f, head) =
            (cell.2, format!("{} of {}{}", cell.0, cell.1, if step > 1 { ", each 21st set" } else { "" }));
        if dealt {
            format!(
                "{head}: f + 1 strings give the key in {}, one beside f stores in {}, f strings in {}",
                count(f + 1, f + 1),
                count(f + 1, 1),
                count(f, f)
            )
        } else {
            format!(
                "{head}: f + 1 stored shares of a generated key give it in {}, f shares in {}",
                count(f + 1, 0),
                count(f, 0)
            )
        }
    };
    outcome("large-stores", &each(&[((5, 7, 2), false), ((5, 7, 2), true), ((9, 13, 4), true)], play));
}

/// A dealt key on a run of pair keys, with the stored forms.
fn stored(p: &Profile) -> (World, Vec<Store>) {
    let (keys, holders) = common::recorded(&mut Meter::new(p.terms.n), p, SEEDS);
    let shares = common::dealt(p, &holders, &keys, SEEDS);
    let forms = shares.iter().zip(&keys).map(|x| (x.0.encode().to_vec(), x.1.encode().to_vec())).collect();
    (World::of(shares, keys, SEEDS, (0, 0)), forms)
}

/// What the coordinator records of a batch: the request, and the messages and replies of each round.
struct Record {
    request: Vec<u8>,
    sent: Vec<Messages>,
    replies: Vec<Messages>,
}

fn bytes(j: usize, number: u64, round: usize) -> [u8; 48] {
    SEEDS.get("step", j, number << 16 | round as u64)
}

/// A batch on the bytes of this number. Holder 0 takes those of another number for its steps. Errors are those of holders.
fn recorded(w: &mut World, order: &Order, (number, first): (u64, u64)) -> Result<Record, Abort> {
    let (all, asks, bare) =
        (w.all.clone(), w.coordinator.ask(), |x: Vec<(usize, Vec<u8>)>| x.into_iter().map(|y| y.1).collect());
    let salts: Messages =
        bare(at(&mut w.parties, &all, |j, x| x.salt(&SEEDS.get("salt", j, number), &asks[j]))?);
    let request = w.coordinator.request(order, &salts).unwrap();
    let sent = vec![bare(at(&mut w.parties, &all, |j, x| x.join(&SEEDS.get("join", j, number), &request))?)];
    let mut out = Record { request, sent, replies: Vec::new() };
    for round in 1.. {
        let (replies, last) = w.coordinator.batch(&out.sent[round - 1]).unwrap();
        let own = |j| bytes(j, if j == 0 { first } else { number }, round);
        out.sent.push(bare(at(&mut w.parties, &all, |j, x| x.step(&own(j), &replies[j]))?));
        out.replies.push(replies);
        if last {
            let shown = w.coordinator.committed(&out.sent[round]).unwrap();
            w.parties.iter_mut().filter(|_| !order.kits).try_for_each(|x| x.take(&shown))?;
            return Ok(out);
        }
    }
    unreachable!()
}

/// A new process on the store of holder j meets the old bytes and these replies. Its last call takes the bytes of last.
fn resumed(
    form: &Store,
    j: usize,
    request: &[u8],
    replies: &[Vec<u8>],
    (salt, last): (u64, u64),
) -> Result<Vec<u8>, Abort> {
    let mut x = Party::new(Share::decode(&form.0)?, Keys::decode(&form.1)?)?;
    x.salt(&SEEDS.get("salt", j, salt), &[])?;
    let mut out = x.join(&SEEDS.get("join", j, 1), request)?;
    for (r, reply) in replies.iter().enumerate() {
        out = x.step(&bytes(j, if r + 1 == replies.len() { last } else { 1 }, r + 1), reply)?;
    }
    Ok(out)
}

/// A restart of holder j on its old bytes takes other slices for one wire of each polynomial of x_1. Its terms for u keep their masks and
/// pads, so they move by these changes times its points of s_1. Base 9 holds all five polynomials.
fn one_copy(
    (p, parties): (&Profile, &[Party]),
    form: &Store,
    (r, shape): (&Record, &Shape),
    j: usize,
    cheaters: &[usize],
) -> bool {
    let all: Vec<_> = (0..p.terms.n).collect();
    let gate = shape.place(shape.steps.iter().position(|x| x.kind == "Gate" && x.ring == 1).unwrap());
    let (weight, (lambda, by)) = (view::weights::<Wide>(p, &all, j, 1)[0], split(p, cheaters, j));
    let undo = points::mul::<Wide>(
        &points::lane_in::<Wide>(0),
        &points::inverse::<Wide>(&points::mul::<Wide>(&weight, &lambda)),
    );
    let mut replies: Vec<_> = r.replies[..shape.last - 1].iter().map(|x| x[j].clone()).collect();
    let step = |l: usize| undo.map(|x| x.wrapping_mul(9u64.pow(l as u32)));
    let mut set = |l| {
        (0..2).find(|i| shape.add(gate, 1280 * i + 256 * l, j, &step(l), &mut replies[gate.0 - 1])).unwrap()
    };
    let sets: Vec<_> = (0..5).map(&mut set).collect();
    let terms = |b: &[u8]| wire::take_values(&b[..17 * 64], 512, 17).unwrap();
    let (old, new, mut s) = (
        terms(&r.sent[shape.last - 1][j]),
        terms(&resumed(form, j, &r.request, &replies, (1, 1)).unwrap()),
        vec![0; 1280],
    );
    for (i, t) in (0..2).flat_map(|i| (0..256).map(move |t| (i, t))) {
        let (place, mut sum) = ((256 - t) % 256, new[256 * i + t].wrapping_sub(old[256 * i + t]) as u64);
        sum = if t == 0 { sum } else { sum.wrapping_neg() };
        for l in (0..5).filter(|&l| sets[l] == i) {
            let own: Vec<_> = cheaters
                .iter()
                .map(|&c| point(&parties[c].secrets().0.points().ring, 256 * l + place))
                .collect();
            let part =
                points::mul::<Wide>(&points::mul::<Wide>(&weight, &step(l)), &view::combine(&by, &own));
            let out = (0..8)
                .fold(0u64, |y, c| y.wrapping_add(points::lane_out::<Wide>(0)[c].wrapping_mul(part[c])));
            sum = sum.wrapping_sub(out).wrapping_add(4 * 9u64.pow(l as u32));
        }
        let digit = |l: usize| ((sum & mask(17)) / 9u64.pow(l as u32) % 9) as i64 - 4;
        (0..5).filter(|&l| sets[l] == i).for_each(|l| s[256 * l + place] = digit(l));
    }
    signs(parties[0].group(), &s)
}

fn copies(cell: (usize, usize, usize)) -> Vec<String> {
    let (p, f) = (row(cell), cell.2);
    let ((mut w, forms), order) = (stored(&p), Order { kits: false, count: 2 * p.values(), short: true });
    let (r, shape) =
        (recorded(&mut w, &order, (1, 1)).unwrap(), Shape::of(&batch::plan(&p, &order).unwrap()));
    let (honest, parties): (Vec<_>, _) = ((f..cell.1).collect(), &w.parties);
    let count = |cheaters: usize| {
        let ends = each(&honest, |&j| {
            one_copy((&p, parties), &forms[j], (&r, &shape), j, &(0..cheaters).collect::<Vec<_>>())
        });
        format!("{} of {}", ends.iter().filter(|x| **x).count(), honest.len())
    };
    // On all true replies it sends Commit again, on new bytes.
    let replies: Vec<_> = r.replies.iter().map(|x| x[f].clone()).collect();
    let spread = |a: &[u8], b: &[u8]| {
        let [a, b] = [a, b].map(|x| wire::take_residues(&x[..23 * 64], 512).unwrap());
        let sum: f64 = a.iter().zip(&b).map(|x| (ring::centre(ring::sub(*x.0, *x.1)) as f64).powi(2)).sum();
        (sum / 512.0).sqrt().log2().round()
    };
    let (first, again) =
        (&r.sent.last().unwrap()[f], resumed(&forms[f], f, &r.request, &replies, (1, 2)).unwrap());
    vec![
        format!(
            "{} of {}, one restart of a holder on its old bytes, in a recorded batch of attempts, with no approval",
            cell.0, cell.1
        ),
        format!(
            "  beside {f} cheaters: the key at {} holders; beside {}: at {}",
            count(f),
            f - 1,
            count(f - 1)
        ),
        format!(
            "  on new bytes for its salt it refuses the request: {:?}",
            resumed(&forms[f], f, &r.request, &[], (2, 1)).unwrap_err()
        ),
        format!(
            "  Commit on new bytes differs by about 2^{}, and the next attempt by 2^{}",
            spread(first, &again),
            spread(first, &first[commit::sent_bytes(&p, 0, f)..])
        ),
    ]
}

#[test]
fn a_copy_in_a_batch() {
    outcome("large-copy", &copies((5, 7, 2)));
}

#[test]
#[ignore = "about two minutes on four cores"]
fn a_copy_in_a_batch_among_more() {
    outcome("large-copy-more", &[copies((9, 13, 4)), copies((17, 25, 8))].concat());
}

/// Release on this polynomial. None if a signer refuses, and else the points under the locks if they are residues.
fn release(h: &mut Hand, run: &Run, shown: &[Element], value: &Element) -> Option<Option<Vec<Vec<u32>>>> {
    let (p, keys) = (h.p, &run.keys);
    let told =
        if p.absent { polynomial(&p, &h.signers, shown) } else { view::trace(value).to_le_bytes().to_vec() };
    let tail = |g| if g <= p.terms.f { h.tail(run, g, &[shown.to_vec()], &h.signers) } else { Vec::new() };
    let tails: Vec<_> = (0..p.t).map(|g| if p.absent { told.clone() } else { tail(g) }).collect();
    let answers = h.send(&|j| {
        entry(RELEASE, &run.name, &[if p.absent { &keys[32 * j..][..32] } else { &told }, &tails[j]])
    })?;
    Some(h.unlock(&view::release(&run.d, 1, &told), 0, &answers, &xor(&answers, 0, 32 * p.t)))
}

/// The bytes of all honest holders repeat in a later batch, with no restart. Cheater 0 draws another note, so the same
/// items get another digest. Two lists then read one mask. A holder refuses a salt that repeats at once.
#[test]
fn repeated_bytes_and_one_new_note() {
    let p = row((5, 7, 2));
    let play = |&(again, note, between): &(u64, u64, bool)| {
        let (mut w, order) = (stored(&p).0, Order { kits: false, count: 4, short: true });
        recorded(&mut w, &order, (1, 1)).unwrap();
        if between {
            recorded(&mut w, &Order { kits: true, count: 16, short: false }, (2, 2)).unwrap();
        }
        if let Err(why) = recorded(&mut w, &order, (again, note)) {
            return format!("the holders end the second batch of attempts with {why:?}");
        }
        let table = view::offsets(w.parties[0].group());
        let mut h = Hand {
            w,
            p,
            rules: 0,
            signers: (0..5).collect(),
            cheaters: vec![0],
            honest: (1..5).collect(),
            table,
        };
        let items: Vec<_> = (0..8).map(|_| h.draw()).collect();
        let mut list = |x: &Items| {
            let run = h.start(&[x], &|_| b"")?.0;
            let (shown, value) = h.through(&[0, 1, 2], &run.points[0][..3]);
            let z = release(&mut h, &run, &shown, &value)??;
            let slots = h.bundles(
                &[0, 1, 2, 3],
                &z[..4].iter().collect::<Vec<_>>(),
                &[p.terms.slot::<Q>(0), p.terms.slot::<Q>(1)],
            );
            let c: Poly = run.picks[0].pick.c.map(ring::reduce_signed);
            Some(((0..1280).map(|i| slots[i % 2][i / 2]).collect::<Vec<_>>(), c))
        };
        let ends: Vec<_> = items.iter().map(&mut list).collect();
        let key = |i: usize| {
            let both = ends[i].as_ref().zip(ends[i + 4].as_ref());
            both.and_then(|(a, b)| quotient(&a.0, &b.0, &a.1, &b.1)).is_some_and(|s| h.signs(&s))
        };
        format!(
            "eight approved lists give the key on {} of four pairs of attempts",
            (0..4).filter(|&i| key(i)).count()
        )
    };
    let ends = each(&[(1, 3, true), (1, 1, true), (3, 3, true), (1, 3, false)], play);
    let names = [
        "the bytes of all honest holders repeat after a batch of kits, and a cheater draws another note",
        "all bytes repeat after a batch of kits",
        "new bytes",
        "the bytes of all honest holders repeat at once, and a cheater draws another note",
    ];
    outcome("large-new-note", &[0, 1, 2, 3].map(|i| format!("5 of 7, {}: {}", names[i], ends[i])));
}

/// One bit of the point of Gamma_0 at an honest signer has flipped in memory. At T = 2f + 1 the cheaters move their points
/// onto the polynomial through the f + 1 honest ones. Key, batches and pair keys are dealt. It counts, in 40 lists, false
/// numbers that all signers take, refused responses, and those of them that open.
fn flipped(p: Profile, bit: Option<usize>) -> [usize; 3] {
    let (f, keys) = (p.terms.f, keys::deal(&p.terms, &[1; 64]));
    let (mut shares, secret) = ideal::keys(&p, &keys, &[2; 64]);
    let mut b = shares[f + 1].encode().to_vec();
    bit.iter().for_each(|i| b[GROUP_BYTES + 97 + 17 * shares[0].points().ring.count + i / 8] ^= 1 << (i % 8));
    shares[f + 1] = Share::decode(&b).unwrap();
    // A nonzero second number starts each party with no test of its store, and leaves no rule out.
    let mut w = World { secret: Some(secret), ..World::of(shares, keys, SEEDS, (0, 1)) };
    (0..f).for_each(|j| w.parties[j].leave_out((rule::TRUE, 0)));
    let (table, signers): (_, Vec<_>) = (view::offsets(w.parties[0].group()), (0..p.t).collect());
    let mut h = Hand {
        w,
        p,
        rules: 0,
        cheaters: signers[..f].to_vec(),
        honest: signers[f..].to_vec(),
        signers,
        table,
    };
    if p.absent {
        h.w.seat(&h.signers);
        h.p = p.on(1);
    }
    let mut counts = [0; 3];
    for _ in 0..40 {
        let x = h.draw();
        let run = h.start(&[&x], &|_| b"").unwrap().0;
        let (shown, value) = h.through(&h.honest[..=f], &run.points[0][f..=2 * f]);
        let (truth, refused) = h.judge_number(&x, &run.picks[0]);
        let z = release(&mut h, &run, &shown, &value);
        let taken = z.is_some() && view::trace(&value) != truth;
        let opened = z.flatten().is_some_and(|z| h.judge_beside(&x, &run.picks[0].pick.c, &z, &z[..f]));
        let add = [taken, refused, refused && opened];
        (0..3).for_each(|i| counts[i] += add[i] as usize);
    }
    counts
}

/// The bit and the signers fix how far the number moves, and so which responses open. At 34 of 50 one honest point is spare.
fn flips(cell: (usize, usize, usize)) -> Vec<String> {
    let play = |absent: bool| {
        let bits = [None, Some(0), Some(8), Some(16), Some(24), Some(32)];
        let ends = each(&bits, |&bit| flipped(if absent { row(cell).with_absent() } else { row(cell) }, bit));
        let column = |i: usize| ends.iter().map(|x| x[i].to_string()).collect::<Vec<_>>().join(", ");
        let form = if absent { "absent form" } else { "all prepare" };
        format!(
            "{form}: false numbers taken {}; refused responses {}; those that opened {}",
            column(0),
            column(1),
            column(2)
        )
    };
    let head = format!(
        "{} of {}, beside f cheaters, 40 lists each with no fault, and with bit 0, 8, 16, 24 or 32 flipped",
        cell.0, cell.1
    );
    vec![head, play(false), play(true)]
}

#[test]
fn a_flipped_bit_in_gamma() {
    outcome("large-gamma", &flips((5, 7, 2)));
}

#[test]
#[ignore = "about three minutes on four cores"]
fn a_flipped_bit_in_gamma_among_more() {
    outcome("large-gamma-more", &[flips((17, 25, 8)), flips((34, 50, 16))].concat());
}

/// After a flipped bit has passed a load on one slot, four coefficients of the loaded key modulo 2^17 are off by multiples
/// of the bit. Here dealt attempts take u from such a key, and nobody alters a number in the lists. The count of releases
/// that gives the key from here is not played.
#[test]
fn a_false_key_in_a_load() {
    let play = |&off: &u64| {
        let p = row((5, 7, 2)).with_absent();
        let mut h = Hand::new(&p, 0, &[0, 1], 4);
        h.w.seat(&h.signers);
        (h.p, h.w.sizes) = (p.on(1), [60; 2]);
        h.w.load(&mut Meter::new(7)).unwrap();
        let key = h.w.secret.clone().unwrap();
        // The flip at holder 2 moves slot 0 by its weight among the honest holders 2, 3 and 4.
        let by = view::weights::<Wide>(&p, &[2, 3, 4], 2, 1)[0];
        let lane =
            |b| (0..8).fold(0u64, |s, c| s.wrapping_add(points::lane_out::<Wide>(b)[c].wrapping_mul(by[c])));
        (0..4).for_each(|i| h.w.secret.as_mut().unwrap()[i] += (off.wrapping_mul(lane(i)) & mask(17)) as i64);
        [false, true].iter().for_each(|kits| h.w.batch(&mut Meter::new(7), *kits).unwrap());
        h.w.clear[0].u = h.w.clear[0].x.iter().map(|x| ideal::star(x, &key)).collect();
        h.w.secret = Some(key);
        let mut counts = [0; 2];
        for _ in 0..60 {
            let x = h.draw();
            let run = h.start(&[&x], &|_| b"").unwrap().0;
            let (shown, value) = h.through(&[0, 1, 2], &run.points[0][..3]);
            let z = release(&mut h, &run, &shown, &value).flatten();
            let refused = h.judge_number(&x, &run.picks[0]).1;
            let opened = z.is_some_and(|z| h.judge_beside(&x, &run.picks[0].pick.c, &z, &z[..2]));
            counts = [counts[0] + refused as usize, counts[1] + (refused && opened) as usize];
        }
        format!("{} of the {} responses that the true test refuses open", counts[1], counts[0])
    };
    let ends = each(&[4, 0], play);
    outcome(
        "large-false-load",
        &[
            format!(
                "5 of 7, absent form on one slot, 60 lists on dealt items after a flip of bit 2: {}",
                ends[0]
            ),
            format!("on the true key: {}", ends[1]),
        ],
    );
}

/// The first T holders release, and holder T has not signed. Its caller approves another message, and it gets a list on the
/// same items, with a false coin. It is no keeper, so it tests nothing, and its own key gives the key of its lock. Key,
/// batches and pair keys are dealt.
fn own_key(&((t, n, f), known): &((usize, usize, usize), bool)) -> String {
    let (p, other): (_, Vec<_>) = (row((t, n, f)), (1..=t).collect());
    let mut h = Hand::new(&p, 0, &(0..f).collect::<Vec<_>>(), 3);
    let (group, set, mu) = (h.w.parties[0].group().clone(), p.put_set(&other), h.mu(b"next"));
    // The bytes from which this holder formed its own key, hashed with no points.
    let mut bare = [0; 32];
    hash::oracle("frazil-large/own", &[&[t as u8; 32], group.kid(), &[t as u8], &[0; 59_744]])
        .squeeze(&mut bare);
    let (own, mut m, mut releases, mut lists) =
        (if known { h.w.parties[t].own() } else { bare }, Default::default(), 0, 0);
    while releases < p.turns() + 1 {
        let x = h.draw();
        let run = h.start(&[&x], &|_| b"").unwrap().0;
        let (shown, value) = h.through(&h.signers[..=f], &run.points[0][..=f]);
        let z = release(&mut h, &run, &shown, &value).flatten();
        lists += 1;
        let Some(z) = z.filter(|z| z[..f] == h.own_response(&x, &run.picks[0].pick.c)) else { continue };
        releases += 1;
        let last = &mut h.w.parties[t];
        let approval = Approval::new(&group, &other, b"next", b"message");
        last.sign(approval, &entry(view::LIST, &run.name, &[&x.names[1].bytes(8), &set])).unwrap();
        last.sign(None, &entry(view::NUMBER, &run.name, &[&[1; 32]])).unwrap();
        let mut body = last.sign(None, &entry(RELEASE, &run.name, &[&[0; 8]])).unwrap().split_off(32 * t);
        let first = view::list(&group, &set, &mu, &run.name, &[(x.kept.d, x.names[1])]);
        let picked = view::picked((&group, &h.table), (&mu, &[1; 32], &first), 0, &x.kept.w).unwrap();
        let (c, d) = (picked.pick.c, view::release(&view::number(&first, &[1; 32], &[picked]), 1, &[0; 8]));
        view::lock(
            &d,
            0,
            t,
            &hash::short(&own, "frazil-large/key", &[group.kid(), &d, &[RELEASE, 0, t as u8]]),
            &mut body,
        );
        let count = f + p.turns();
        let there =
            h.bundles(&h.signers[..count], &z[..count].iter().collect::<Vec<_>>(), &[p.terms.point::<Q>(t)]);
        let point = wire::take_values(&body, p.bundles(), 23).unwrap();
        let gap: Vec<_> = point.iter().zip(&there[0]).map(|(a, b)| ring::sub(a % mldsa::Q, *b)).collect();
        h.equations(t, &core::array::from_fn(|i| c[i] - run.picks[0].pick.c[i]), &gap, &mut m);
        if h.forges(&m) {
            break;
        }
    }
    let (what, end) = (
        if known { "its own key" } else { "only the bytes behind it" },
        if h.forges(&m) { "the key" } else { "no key" },
    );
    format!(
        "{t} of {n}, {f} cheaters know {what}: {end} after {releases} opened responses in {lists} lists, and {releases} approvals at this holder"
    )
}

#[test]
fn a_known_own_key() {
    let all = [(5, 7, 2), (17, 25, 8)].map(|c| [(c, true), (c, false)]);
    outcome("large-own-key-all", &each(all.as_flattened(), own_key));
}

#[test]
#[ignore = "about two minutes on four cores"]
fn a_known_own_key_among_more() {
    let all = [(34, 50, 16), (67, 100, 33)].map(|c| [(c, true), (c, false)]);
    outcome("large-own-key-more", &each(all.as_flattened(), own_key));
}

/// Cheater 0 changes one bit of a message in a batch, or some of its terms in Commit, or stops in lists. The key is dealt,
/// and so are the batches behind Commit and lists. No error names a holder.
#[test]
fn one_cheater_stops_progress() {
    let (p, signers) = (row((5, 7, 2)), [0, 1, 2, 3, 4]);
    let changed = |bit: u8| {
        let (mut w, order) = (stored(&p).0, Order { kits: true, count: 8, short: false });
        let salts: Messages = (0..7).map(|j| w.parties[j].salt(&[1; 64], &[]).unwrap()).collect();
        let request = w.coordinator.request(&order, &salts).unwrap();
        let mut sent: Messages = (0..7).map(|j| w.parties[j].join(&[2; 32], &request).unwrap()).collect();
        for round in 1.. {
            sent[0][0] ^= bit * (round == 12) as u8;
            let (replies, last) = w.coordinator.batch(&sent).unwrap();
            let next: Vec<_> = (0..7).map(|j| w.parties[j].step(&bytes(j, 1, round), &replies[j])).collect();
            let refused = next.iter().filter(|x| **x == Err(Abort::Test)).count();
            if last || refused > 0 {
                return format!("{refused} of 7 end with Test");
            }
            sent = next.into_iter().flatten().collect();
        }
        unreachable!()
    };
    let spoiled = |spoil: u8| {
        let (mut w, order) =
            (World::ideal(&p, SEEDS, (0, 0)).small(20, 20), Order { kits: false, count: 20, short: false });
        let made = ideal::batch(&p, w.secret.as_ref().unwrap(), order, &[9; 64]).0;
        let mut sent: Messages = w.parties.iter_mut().zip(made).map(|(x, m)| x.hold(m, &[3; 48])).collect();
        let (mut at, part) = (0, |a| commit::sent_bytes(&p, a, 0));
        for a in 0..20 {
            at += part(a);
            sent[0][at - 40..at - 8].iter_mut().for_each(|x| *x ^= spoil);
        }
        let shown = w.coordinator.hold(&[9; 64], &order, &sent).unwrap();
        w.parties.iter_mut().for_each(|x| x.take(&shown).unwrap());
        w.last = 0;
        let signed = (0..).take_while(|&i| w.sign(&mut Meter::new(7), &signers, b"", &[i]).is_ok()).count();
        format!("{signed} signatures from {} passes", w.coordinator.counts.passed)
    };
    // Approved lists on one message, from eight attempts. The cheater stops at a step of each, and the others time out.
    let stopped = |at: usize| {
        let mut w = World::ideal(&p, SEEDS, (0, 0)).small(8, 8);
        [false, true].iter().for_each(|kits| w.batch(&mut Meter::new(7), *kits).unwrap());
        let (group, mut step, mut signed) = (w.parties[0].group().clone(), 0, Vec::new());
        let mut turn = w.coordinator.begin(&signers, b"", b"m");
        loop {
            let entries = match turn {
                Ok(Turn::List(x)) => (x, step = 0).0,
                Ok(Turn::Step(x)) => (x, step += 1).0,
                Ok(Turn::Empty(_)) => break,
                end => {
                    signed.extend(if let Ok(Turn::Signed(x)) = end { Some(x) } else { None });
                    w.parties.iter_mut().for_each(Party::withdraw);
                    turn = w.coordinator.begin(&signers, b"", b"m");
                    continue;
                }
            };
            let answer = |j: usize| {
                w.parties[j].sign(Approval::new(&group, &signers, b"", b"m"), &entries[j]).unwrap()
            };
            let answers: Messages = ((step == at) as usize..5).map(answer).collect();
            turn = w.coordinator.round(&answers);
        }
        signed.dedup();
        format!("{} signatures, {} attempts left", signed.len(), w.parties[1].held()[0])
    };
    let lines = [
        format!("5 of 7, one changed bit in a batch of kits: {}; with none: {}", changed(1), changed(0)),
        format!(
            "20 attempts with 32 changed bytes each in Commit: {}; with none: {}",
            spoiled(255),
            spoiled(0)
        ),
        format!(
            "eight attempts at an honest signer, and the cheater stops at List: {}; at Number: {}; at Release: {}",
            stopped(0),
            stopped(1),
            stopped(2)
        ),
        format!("nobody stops, and the signers approve this message again after each list: {}", stopped(3)),
    ];
    outcome("large-progress", &lines);
}
