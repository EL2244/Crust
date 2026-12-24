//! Copies in batches and in key generation of Serac, and a dealer whose bytes are known.
mod serac_rig;

use attacks_frazil::{each, forges, outcome, solve};
use harness::Meter;
use harness::seed::{Seeds, fixed};
use mldsa::{Poly, Set::MlDsa65, ring};
use seed_engine::keys::Long;
use seed_engine::name::{Request, Salt};
use seed_engine::prime::{self, P};
use seed_engine::program::{Plan, Public, members};
use seed_engine::relay::Relay;
use seed_engine::rule::ROUND_VIEW;
use seed_engine::run::Run;
use seed_engine::{Set, fq, gr, wire};
use serac::keygen::{Host, Keygen};
use serac::order::{Order, Task};
use serac::view::Limits;
use serac::{Party, dealer, kits, nonces};
use serac_rig::common::{World, clear, copies, hand, keys};
use serac_rig::{Cell, columns, factors, generated, least, name, row};

type Messages = Vec<Vec<u8>>;

fn even_root(y: u64, bits: usize) -> u64 {
    (1..bits).fold(0u64, |x, b| x | (x.wrapping_mul(x).wrapping_add(x) ^ y) & 1 << b)
}

fn inverse(a: u64) -> u64 {
    (0..6).fold(a, |x, _| x.wrapping_mul(2u64.wrapping_sub(a.wrapping_mul(x))))
}

fn put(reply: &mut [u8], plan: &Plan, (x, j): (Public, usize), values: &[u64], bits: usize) {
    let mut b = Vec::new();
    wire::put_wide(&mut b, values, bits);
    reply[plan.reply_at(plan.place_of_public(x), j)].copy_from_slice(&b);
}

/// A request on a generated key, which each new process joins on the same bytes.
struct Batch {
    w: World,
    /// The number of the first bytes for salts.
    bytes: u64,
    request: Request,
}

impl Batch {
    fn new(cell: Cell, task: Task) -> Batch {
        Batch::on(cell, task, 0)
    }

    fn on(cell: Cell, task: Task, bytes: u64) -> Batch {
        let w = generated(&row(cell, 2), "batch");
        let salt =
            |j| copies::copy(&w, j).salt(&fixed("salt", bytes + j as u64), &[]).unwrap().try_into().unwrap();
        let (body, salts) =
            (Order { signers: hand::set(&w.signers), task }.encode(), (0..cell.1).map(salt).collect());
        let (kid, preparers) = (w.parties[0].group().kid, hand::set(&w.all));
        let request = Request { kid, setup: w.setup, preparers, outsiders: 0, body, salts };
        Batch { w, bytes, request }
    }

    fn start(&self, who: impl Iterator<Item = usize>) -> (Vec<Party>, Messages) {
        let one = |j: usize| {
            let mut x = copies::copy(&self.w, j);
            x.salt(&fixed("salt", self.bytes + j as u64), &[]).unwrap();
            let sent = x.join(&[0; 48], &self.request.encode()).unwrap();
            (x, sent)
        };
        who.map(one).unzip()
    }

    fn relay(&self, plan: &Plan) -> Relay {
        Relay::new(plan.clone(), &self.request.name(&[]))
    }

    /// Whether these five polynomials, each read backwards and with either sign, are s_1.
    fn key(&self, found: &[Vec<i64>]) -> bool {
        let g = self.w.parties[0].group();
        (0..32).any(|signs: i64| {
            let at = |y: usize, i: usize| if i == 0 { found[y][0] } else { -found[y][256 - i] };
            let value =
                |k: usize| ring::reduce_signed(at(k / 256, k % 256) * (1 - 2 * (signs >> (k / 256) & 1)));
            forges(g.pk(), g.t(), &(0..1280).map(value).collect::<Vec<_>>())
        })
    }
}

fn steps(all: &mut [Party], replies: impl Fn(usize) -> Vec<u8>) -> Messages {
    all.iter_mut().enumerate().map(|(j, x)| x.step(&replies(j)).unwrap()).collect()
}

fn centred(a: u64, b: u64) -> i64 {
    (a.wrapping_sub(b) as i64) << 47 >> 47
}

/// A pool of 256 kits passes, and some holders run again on false squares up to the place e. Either these fill its panel,
/// or they are one copy in the panel and f cheaters outside it, whose points of e complete the two messages of the
/// copy. It gives the panel, and counts the kits whose mask shows modulo P / 4, up to 2^14.
fn masks(cell: Cell, fill: bool, rules: u64) -> (Set, usize) {
    let (count, low) = (256, |i: usize| gr::mask(41 - i));
    let x = Batch::new(cell, Task::Kits(count));
    let (g, s, e) = (x.w.parties[0].group(), hand::set(&x.w.signers), x.w.terms.small());
    let (layout, plan) = kits::Layout::new(&g.profile, &x.w.terms, s, x.request.preparers, count).unwrap();
    let stores: Vec<_> = (0..cell.1).map(|j| copies::store(&x.w, j)).collect();
    let start = |j: usize| {
        let salt = Salt::draw(&stores[j].1, &g.kid, &fixed("salt", j as u64));
        kits::Batch::start_without(&stores[j].0, &stores[j].1, salt, &x.request, (s, count), rules).unwrap()
    };
    let ((mut all, mut now), mut relay, l): ((Vec<_>, Messages), _, _) =
        ((0..cell.1).map(start).unzip(), x.relay(&plan), &layout.slots[0]);
    let mut replies = vec![relay.round(&now).unwrap()];
    while !relay.ended() {
        let step = |(j, y): (usize, &mut kits::Batch)| {
            y.step(&stores[j].0, &stores[j].1, &replies.last().unwrap()[j])
        };
        now = all.iter_mut().enumerate().map(step).map(Result::unwrap).collect();
        replies.push(relay.round(&now).unwrap());
    }
    let end = |(j, y): (usize, kits::Batch)| y.finish(&stores[j].0, &replies.last().unwrap()[j]).unwrap().1;
    let made: Vec<_> = all.into_iter().enumerate().map(end).collect();
    let roots = |i: usize| relay.public_wide(l.lifted[i].1).iter().map(|&y| even_root(y, 41 - i)).collect();
    let (roots, place): (Vec<Vec<u64>>, _) =
        ((0..41).map(roots).collect(), plan.place_of_public(l.covered.1));
    let bent = |i: usize, v: u64| (v + 2).wrapping_mul(v + 3) & low(i);
    // The term and the points of e at holder j, on the true squares or on the false ones.
    let again = |j: usize, lie: bool| {
        let (mut copy, mut reply, mut points) = (start(j).0, replies[1][j].clone(), Vec::new());
        copy.step(&stores[j].0, &stores[j].1, &replies[0][j]).unwrap();
        for i in (0..41).filter(|_| lie) {
            let squares: Vec<_> = roots[i].iter().map(|&v| bent(i, v)).collect();
            put(&mut reply, &plan, (l.lifted[i].1, j), &squares, 41 - i);
        }
        let mut read = |_: &kits::Layout, run: &mut Run| points = run.wide(l.covered.0).to_vec();
        let m = copy.step_with(&stores[j].0, &stores[j].1, &reply, &mut read).unwrap();
        (
            wire::take_wide(
                &m[plan.sent_at(place, j)],
                count * (!plan.sent_at(place, j).is_empty()) as usize,
                41,
            )
            .unwrap(),
            points,
        )
    };
    let panel = (0..cell.1).filter(|&j| !plan.sent_at(place, j).is_empty()).fold(0, |y: Set, j| y | 1 << j);
    let mut second = vec![0u64; count];
    if fill {
        members(panel)
            .into_iter()
            .for_each(|j| second.iter_mut().zip(again(j, true).0).for_each(|(y, v)| *y += v));
    } else {
        let cheaters = &members(x.request.preparers & !panel)[..cell.2];
        let weight = |j: usize| {
            let known = hand::set(cheaters) | 1 << j;
            gr::mul(e, &gr::lagrange(e, panel, j, 0), &gr::inverse(e, &gr::lagrange(e, known, j, 0)))
        };
        let j = members(panel).into_iter().find(|&j| weight(j)[0] & 1 == 1).unwrap();
        let gap =
            |a: Vec<u64>, b: Vec<u64>| a.iter().zip(b).map(|(y, z)| y.wrapping_sub(z)).collect::<Vec<_>>();
        let mut moved = gap(again(j, true).0, again(j, false).0);
        for &c in cheaters {
            let by = gr::mul(e, &weight(j), &gr::lagrange(e, hand::set(cheaters) | 1 << j, c, 0));
            let part = gr::first(e, &gap(again(c, true).1, again(c, false).1), &by);
            moved.iter_mut().zip(part).for_each(|(y, v)| *y = y.wrapping_add(v));
        }
        let moved = moved.iter().map(|y| y.wrapping_mul(inverse(weight(j)[0])));
        second = relay.public_wide(l.covered.1).iter().zip(moved).map(|(y, v)| y.wrapping_add(v)).collect();
    }
    let (first, quarter) = (relay.public_wide(l.covered.1), P as i128 / 4);
    let shows = |&y: &usize| {
        // The two values differ by the sum of 2^i times the lift of bit i at the false root, less this bit.
        let lift = |i: usize, bit: u64| {
            let (root, other) = (roots[i][y], even_root(bent(i, roots[i][y]), 41 - i));
            let drawn = if bit == 0 { root } else { !root };
            drawn.wrapping_sub(other).wrapping_mul(inverse((2 * other + 1).wrapping_neg())).wrapping_sub(bit)
                << i
        };
        let mut rest = (0..41).fold(first[y].wrapping_sub(second[y]), |s, i| s.wrapping_sub(lift(i, 0)));
        let mut number = first[y];
        for i in 0..39 {
            if rest >> (i + 2) & 1 == 1 {
                (rest, number) =
                    (rest.wrapping_sub(lift(i, 1).wrapping_sub(lift(i, 0))), number.wrapping_add(1 << i));
            }
        }
        let guess = (((number & gr::mask(39)) as u128 * P as u128) >> 41) as i128;
        let part = |&j: &usize| prime::mul(made[j][y].mask, prime::lagrange(s, j));
        let gap = (x.w.signers.iter().map(part).fold(0, prime::add) as i128 - guess).rem_euclid(quarter);
        gap.min(quarter - gap) < 1 << 14
    };
    (panel, (0..count).filter(shows).count())
}

#[test]
fn a_copy_shows_the_masks_of_a_pool() {
    let play = |&cell: &Cell| {
        let ((panel, shown), kept, bare) =
            (masks(cell, true, 0), masks(cell, false, 0).1, masks(cell, false, ROUND_VIEW).1);
        let outside = (hand::set(&(cell.1 - cell.0..cell.1).collect::<Vec<_>>()) & !panel).count_ones();
        format!(
            "{}, the panel {:?} corrupt or copied, {outside} good signers outside it, one resumption: the mask modulo \
             P/4 of {shown} of 256 kits; one copy among good members, with the cheaters outside: {kept}, and {bare} if \
             pads read no view",
            name(cell),
            members(panel)
        )
    };
    outcome("serac-masks", &each(&[(2, 3, 1), (3, 5, 2), (5, 5, 2), (5, 9, 4)], play));
}

/// A batch of five nonces on one slot. All preparers run again, on salts from the old bytes or from new ones, and on one
/// flipped reply for each nonce.
fn star(cell: Cell, bytes: u64) -> bool {
    let [x, y] = [0, bytes].map(|i| Batch::on(cell, Task::Nonces(5, None), i));
    let (limits, s) = (Limits::new(&x.w.parties[0].group().profile), hand::set(&x.w.signers));
    let (layout, plan) = nonces::Layout::new(&limits, &x.w.terms, s, x.request.preparers, 5).unwrap();
    let (l, [(mut all, mut now), (mut twins, mut again)]) =
        (&layout.slots[0], [&x, &y].map(|z| z.start(0..cell.1)));
    let (last, mut relay, mut other) =
        (plan.round(plan.place_of_public(l.shown)), x.relay(&plan), y.relay(&plan));
    for r in 0..last {
        let (replies, mut bent) = (relay.round(&now).unwrap(), other.round(&again).unwrap());
        for (j, k) in (0..cell.1).flat_map(|j| (0..5).map(move |k| (j, k))).filter(|_| r + 1 == last) {
            bent[j][plan.reply_at(plan.place_of_public(l.kept[0]), j).start + 192 * k] ^= 1;
        }
        (now, again) = (steps(&mut all, |j| replies[j].clone()), steps(&mut twins, |j| bent[j].clone()));
    }
    [(&mut relay, now), (&mut other, again)].into_iter().for_each(|z| drop(z.0.round(&z.1).unwrap()));
    let both = relay.public_wide(l.shown).iter().zip(other.public_wide(l.shown));
    let gaps: Vec<_> = both.map(|(a, b)| centred(*a, *b)).collect();
    x.key(&gaps.chunks(256).map(<[i64]>::to_vec).collect::<Vec<_>>())
}

#[test]
fn five_flipped_replies_open_the_star_twice() {
    let play = |&cell: &Cell| {
        let (key, control) = (star(cell, 0), star(cell, 100));
        format!(
            "{}, all preparers corrupt or copied, one resumption, no message: the key {key}; on new salts {control}",
            name(cell)
        )
    };
    outcome("serac-star", &each(&[(3, 3, 1), (5, 5, 2)], play));
}

/// One batch of one nonce on slots. The cheaters run on the true view and on a false one, and so does one more holder if
/// it is copied. The next f good holders see the true view, and the other f the false one, with five false squares.
fn split(cell: Cell, from: usize, copied: bool) -> bool {
    let (x, n, f) = (Batch::new(cell, Task::Nonces(1, None)), cell.1, cell.2);
    let (limits, s, terms) =
        (Limits::new(&x.w.parties[0].group().profile), hand::set(&x.w.signers), x.w.terms);
    let (layout, plan) = nonces::Layout::new(&limits, &terms, s, x.request.preparers, 1).unwrap();
    let (l, last, e) = (&layout.slots[0], plan.rounds(), terms.small());
    // The value at a point of the messages of 2f + 1 holders. One slot is in use, so they fix all bundles.
    let value = |round: usize, who: &[(usize, &Vec<u8>)], at: u8| {
        let (panel, rings) = (who.iter().fold(0, |y, z| y | 1 << z.0), plan.ring_bundles(round));
        let weight = |j: usize| {
            (1..terms.slots).fold(gr::lagrange(e, panel, j, at), |y, slot| {
                let gap = |z: u8| gr::sub(&gr::lift(z), &gr::lift(terms.slot(slot)));
                gr::mul(e, &y, &gr::mul(e, &gap(at), &gr::inverse(e, &gap(j as u8 + 1))))
            })
        };
        let mut first = who[0].1.len() - rings.iter().map(|y| wire::bytes(e.m * y.1, y.0)).sum::<usize>();
        let (mut out, each) = (vec![0; first], first / e.m);
        for (j, m) in who {
            let by = gr::columns(e, &weight(*j));
            for (c, d) in (0..e.m * e.m).map(|i| (i / e.m, i % e.m)).filter(|y| by[y.1][y.0] & 1 == 1) {
                (0..each).for_each(|i| out[c * each + i] ^= m[d * each + i]);
            }
        }
        for (bits, points) in rings {
            let (mut sum, len) = (vec![0; e.m * points], wire::bytes(e.m * points, bits));
            for (j, m) in who {
                let values = wire::take_wide(&m[first..first + len], e.m * points, bits).unwrap();
                gr::add_scaled(e, &mut sum, &values, &weight(*j), bits);
            }
            sum.iter_mut().for_each(|y| *y &= gr::mask(bits));
            wire::put_wide(&mut out, &sum, bits);
            first += len;
        }
        out
    };
    // Holders by role: f cheaters, the one that may be copied, f good ones on each view.
    let by: Vec<_> = (0..n).map(|k| (from + k) % n).collect();
    let astray = |j: usize| by[2 * f + 1..].contains(&j);
    let ((mut all, mut now), (mut twins, mut again)) = (x.start(0..n), x.start(by[..=f].iter().copied()));
    let mut relay = x.relay(&plan);
    for round in 0..last {
        let (mut given, stay) = (now.clone(), by[..=2 * f].iter().map(|&j| (j, &now[j])).collect::<Vec<_>>());
        for j in (0..n).filter(|&j| astray(j) && round >= 2) {
            given[j] = value(round, &stay, j as u8 + 1);
        }
        let replies = relay.round(&given).unwrap();
        let mut bent = replies.clone();
        if round == 1 {
            let mut squares = relay.public_wide(l.lifted[0].1).to_vec();
            for y in 0..5 {
                let (root, c) = (even_root(squares[256 * y], 17), 2 * 9u64.pow(y as u32));
                let other = root.wrapping_add(c).wrapping_mul(inverse(1u64.wrapping_sub(2 * c)));
                squares[256 * y] = other.wrapping_mul(other.wrapping_add(1)) & gr::mask(17);
            }
            (0..n).for_each(|j| put(&mut bent[j], &plan, (l.lifted[0].1, j), &squares, 17));
        }
        now = steps(&mut all, |j| if astray(j) { &bent[j] } else { &replies[j] }.clone());
        again = steps(&mut twins, |k| bent[by[k]].clone());
    }
    let read = |who: Vec<_>| wire::take_wide(&value(last, &who, 0)[..544], 256, 17).unwrap();
    let first = read(by[..=2 * f].iter().map(|&j| (j, &now[j])).collect());
    let there = |k: usize| (by[k], if k < f || k == f && copied { &again[k] } else { &now[by[k]] });
    let second = read((0..=f).chain(2 * f + 1..n).map(there).collect());
    let (mut rest, mut found) =
        ((0..256).map(|i| centred(first[i], second[i]) / 2).collect::<Vec<_>>(), Vec::new());
    for _ in 0..5 {
        let digit: Vec<_> = rest.iter().map(|y| (y + 4).rem_euclid(9) - 4).collect();
        rest.iter_mut().zip(&digit).for_each(|(y, d)| *y = (*y - d) / 9);
        found.push(digit);
    }
    x.key(&found)
}

fn on_slots(cell: &Cell) -> String {
    let count = |copied| (0..cell.1).filter(|&from| split(*cell, from, copied)).count();
    format!(
        "{0}, f cheaters and one copy beside 2f good holders, one batch of one nonce, no message: the key in {1} of {3} \
         turns of the roles; with no copy in {2}",
        name(*cell),
        count(true),
        count(false),
        cell.1
    )
}

#[test]
fn on_slots_one_copy_joins_two_groups() {
    outcome("serac-slots", &each(&[(3, 4, 1), (5, 7, 2)], on_slots));
}

#[test]
#[ignore = "about a minute of processor time"]
fn on_more_slots_one_copy_joins_two_groups() {
    outcome("serac-slots-more", &each(&[(7, 10, 3), (9, 13, 4)], on_slots));
}

/// Who runs a recorded key generation again.
#[derive(Clone, Copy, PartialEq)]
enum Again {
    /// The panel of the first run of t.
    Panel,
    All,
    /// One member of this panel alone. The shares of f cheaters outside the panel complete its points.
    One,
}

/// A key generation passes. Some holders run it again on their old bytes, each time on a false rho. It gives the least
/// count of replays after which the key signs.
fn replays(cell: Cell, who: Again, most: usize, rules: u64) -> String {
    let (p, seeds, n) = (row(cell, 2), Seeds::Fixed("keygen"), cell.1);
    let (stored, record) = keys::set_up_on_kem(&mut Meter::new(n), &p, Long::Aes, seeds).unwrap();
    let begin = |j: usize, run| {
        let own = record.with(&stored[j]);
        let mut x = Keygen::new(&p, own, &seeds.get("salt", j, run), &seeds.get("own", j, run)).unwrap();
        x.0.leave_out(rules);
        x
    };
    let recorded = |run| {
        let mut host = Host::new(&p, &stored[0].terms, &stored[0].name).unwrap();
        let (mut parties, mut now): (Vec<_>, Messages) = (0..n).map(|j| begin(j, run)).unzip();
        let (mut sent, mut replies) = (Vec::new(), Vec::new());
        loop {
            replies.push(host.round(&now).unwrap());
            sent.push(now);
            if parties[0].waits_for_verdict() {
                let end = |(x, r): (Keygen, &Vec<u8>)| x.finish(r).unwrap();
                let shares: Vec<_> = parties.into_iter().zip(replies.last().unwrap()).map(end).collect();
                return Some((host, sent, replies, run, shares));
            }
            let next = |(j, x): (usize, Keygen)| x.step(&stored[j], &replies.last().unwrap()[j]).ok();
            (parties, now) =
                parties.into_iter().enumerate().map(next).collect::<Option<Vec<_>>>()?.into_iter().unzip();
        }
    };
    let (host, sent, replies, run, shares) = (0..8).find_map(recorded).unwrap();
    let (g, (relay, l)) = (host.group().unwrap(), host.layout());
    let (plan, a) = (relay.plan(), columns(g.matrix()));
    let panel = |k: usize| {
        let sends = |&j: &usize| !plan.sent_at(plan.place_of_public(l.t[k].1), j).is_empty();
        (0..n).filter(sends).fold(0, |y: Set, j| y | 1 << j)
    };
    let (all, copy, rho) = ((1 << n) - 1, members(panel(0))[0], plan.place_of_public(l.rho));
    let (runs, cheaters) = match who {
        Again::Panel => (panel(0), 0),
        Again::All => (all, 0),
        Again::One => (1 << copy, hand::set(&members(all & !panel(0))[..cell.2])),
    };
    let (round, mut m, mut b) = (plan.round(rho) + 1, Vec::new(), Vec::new());
    least(most, |&again| {
        let (seed, before, mut now) =
            (fixed::<32>("rho", again as u64), &sent[round + 1], sent[round + 1].clone());
        for j in members(runs) {
            let mut x = begin(j, run).0;
            for r in 0..=round {
                let mut reply = replies[r][j].clone();
                if r == round {
                    reply[plan.reply_at(rho, j)].copy_from_slice(&seed);
                }
                (x, now[j]) = x.step(&stored[j], &reply).unwrap();
            }
        }
        let other = columns(&mldsa::sample::expand_a(MlDsa65, &seed));
        let gap = |i: usize| -> [Poly; 5] {
            core::array::from_fn(|c| core::array::from_fn(|y| ring::sub(other[c][i][y], a[c][i][y])))
        };
        let gaps: Vec<_> = (0..6).map(gap).collect();
        for k in (0..n).filter(|&k| if who == Again::One { k == 0 } else { panel(k) & !runs == 0 }) {
            let (from, count, place) = (1536 * k / n, plan.count(l.t[k].0), plan.place_of_public(l.t[k].1));
            let mut moved = vec![0; count];
            for j in members(panel(k) & runs) {
                let read = |x: &Messages| wire::take_residues(&x[j][plan.sent_at(place, j)], count).unwrap();
                let by =
                    if who == Again::One { attacks_frazil::inverse(fq::lagrange(panel(k), j)) } else { 1 };
                let both = read(&now).into_iter().zip(read(before));
                moved
                    .iter_mut()
                    .zip(both)
                    .for_each(|(s, (v, w))| *s = ring::add(*s, ring::mul(ring::sub(v, w), by)));
            }
            for (i, v) in (from..).zip(moved) {
                m.push(gaps[i / 256].iter().flat_map(|y| factors(y, i % 256)).collect::<Vec<_>>());
                b.push(v);
            }
        }
        let complete = |mut s: Vec<u32>| {
            s.iter_mut().for_each(|y| *y = ring::mul(*y, fq::lagrange(cheaters | 1 << copy, copy)));
            for c in members(cheaters) {
                let mut points = shares[c].points().0.to_vec();
                ring::vector_intt(&mut points, 5);
                let by = fq::lagrange(cheaters | 1 << copy, c);
                s.iter_mut()
                    .zip(points.as_flattened())
                    .for_each(|(y, v)| *y = ring::add(*y, ring::mul(*v, by)));
            }
            s
        };
        m.len() >= 1280 && solve(m.clone(), b.clone()).is_some_and(|s| forges(g.pk(), g.t(), &complete(s)))
    })
}

fn key_generation(&cell: &Cell) -> String {
    let most = (5 * cell.1).div_ceil(6);
    format!(
        "{}, replays on a false rho for the key: f cheaters and one copy in one panel {}, all holders copied {}; one \
         copy among good members, from this panel alone {}, and {} if pads read no view; 5N/6 rounded up is {most}",
        name(cell),
        replays(cell, Again::Panel, most + 1, 0),
        replays(cell, Again::All, 1, 0),
        replays(cell, Again::One, most, 0),
        replays(cell, Again::One, most, ROUND_VIEW)
    )
}

#[test]
fn replays_of_key_generation_give_the_key() {
    outcome("serac-keygen", &each(&[(2, 3, 1), (3, 3, 1), (3, 4, 1), (3, 5, 2), (5, 7, 2)], key_generation));
}

#[test]
#[ignore = "about a minute of processor time"]
fn replays_of_larger_key_generations_give_the_key() {
    outcome("serac-keygen-more", &each(&[(5, 9, 4), (7, 10, 3), (9, 13, 4)], key_generation));
}

#[test]
fn the_bytes_of_a_dealer_are_the_key() {
    let play = |&cell: &Cell| {
        let p = row(cell, 2);
        let stored = keys::set_up(&p, Long::Aes, Seeds::Fixed("dealer"));
        let (kems, names) = (keys::known(&p).kems, (&stored[0].name, &[9; 64]));
        let deal = |i| dealer::deal(&p, &stored[0].terms, &kems, names, &fixed("bytes", i)).ok();
        let [known, other] = [0, 100].map(|from| (from..).find(|&i| deal(i).is_some()).unwrap());
        let take = |strings: &[zeroize::Zeroizing<Vec<u8>>], stored: &[seed_engine::keys::Keys]| {
            let one =
                |j: usize| dealer::take(&keys::known(&p), &[], &stored[j], &strings[j], &[1; 32]).unwrap();
            (0..cell.1).map(one).collect::<Vec<_>>()
        };
        let strings = deal(known).unwrap();
        let g = take(&strings, &stored)[0].group().clone();
        // Whoever knows the bytes deals again from public terms, and reads the strings on keys of its own.
        let mut own = keys::set_up(&p, Long::Aes, Seeds::Fixed("reader"));
        own.iter_mut().for_each(|k| k.name = stored[0].name);
        let reads = |i| {
            let key = clear::open(&take(&deal(i).unwrap(), &own), (1 << (cell.2 + 1)) - 1).polys();
            forges(g.pk(), g.t(), key[..5].as_flattened())
        };
        format!(
            "{}, the dealer's bytes are known: the key {}; other bytes: {}; a repeat deals the same strings: {}",
            name(cell),
            reads(known),
            reads(other),
            deal(known).unwrap() == strings
        )
    };
    outcome("serac-dealer", &each(&[(2, 3, 1), (3, 4, 1), (5, 7, 2)], play));
}
