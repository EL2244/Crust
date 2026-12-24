//! Frazil for large groups: what a dropped field of a digest, or a dropped part of a keeper's test, gives away. Each
//! move runs with its rule left out and under all rules, on dealt keys and batches.
#[path = "../../../frazil-large/tests/common/mod.rs"]
mod common;
#[path = "large/hand.rs"]
mod hand;

use attacks_frazil::{each, outcome};
use frazil_large::coordinator::{entry, xor};
use frazil_large::profile::{Profile, first_cell};
use frazil_large::rule;
use frazil_large::view::{self, RELEASE};
use hand::{Challenge, Hand, Items, Run};
use large_engine::base::{Base, Q, Wide};
use large_engine::points::{self, Element};
use mldsa::ring;
use moulin_core::fips::{ball, ctilde};
use moulin_core::pick;
use seed_engine::k::K;

fn row((t, n, f): (usize, usize, usize)) -> Profile {
    Profile::row(t, n, f).unwrap()
}

fn first(count: usize) -> Vec<usize> {
    (0..count).collect()
}

/// The cheaters move their points onto the polynomial through the f + 1 honest ones, and the coordinator reports its
/// trace. It gives the points of the response, if the locks open, which the points of the cheaters tell.
fn bend(h: &mut Hand, x: &Items, run: &Run) -> Option<Vec<Vec<u32>>> {
    let honest: Vec<_> = h.honest.iter().map(|&j| run.points[0][j]).collect();
    let (shown, value) = h.through(&h.honest, &honest);
    let (told, f) = (view::trace(&value).to_le_bytes(), h.p.terms.f);
    let tail = h.tail(run, f, &[shown], &h.signers);
    let answers = h.send(&|j| entry(RELEASE, &run.name, &[&told, if j <= f { &tail } else { &[] }]))?;
    let z = h.unlock(&view::release(&run.d, 1, &told), 0, &answers, &xor(&answers, 0, 32 * h.p.t))?;
    (z[..f] == h.own_response(x, &run.picks[0].pick.c)).then_some(z)
}

/// Adds the equations from the signers in odd, which have answered on the challenge c.
fn gaps(h: &Hand, x: &Items, run: &Run, z: &[Vec<u32>], (odd, c): (&[usize], &Challenge), m: &mut Equations) {
    let (turns, common) = (h.p.turns(), &run.picks[0].pick.c);
    let (own, holders) = (h.own_response(x, common), [&h.cheaters[..], &h.honest[..turns]].concat());
    let from: Vec<_> = own.iter().chain(h.honest[..turns].iter().map(|&j| &z[j])).collect();
    for &j in odd {
        let there = h.bundles(&holders, &from, &[h.p.terms.point::<Q>(j)]).remove(0);
        let gap: Vec<_> = z[j].iter().zip(there).map(|(a, b)| ring::sub(*a, b)).collect();
        h.equations(j, &core::array::from_fn(|i| c[i] - common[i]), &gap, m);
    }
}

type Equations = [Vec<(Vec<u32>, u32)>; 5];

fn told(key: bool, releases: usize, lists: usize) -> String {
    format!("{}, releases {releases}, lists {lists}", if key { "the key" } else { "no key" })
}

/// The phases on which Pick has run, from the shift and offset that it gave.
fn shifted(h: &Hand, x: &Items, run: &Run) -> Vec<u16> {
    let (picked, group) = (&run.picks[0], h.w.parties[0].group());
    let less = |(a, b): (&u32, i64)| ring::sub(*a, ring::reduce_signed(b));
    let shift: Vec<_> = picked.shift.iter().zip(picked.pick.offset()).map(less).collect();
    let moved = view::phases(&view::times(group, &shift));
    moved.iter().zip(&x.kept.w).map(|(a, b)| (a + b) & 0x3fff).collect()
}

/// The last signer may run a build with another margin in Pick. The coordinator goes on with the lists on which the two
/// margins pick apart.
fn margins(cell: (usize, usize, usize), rules: u64, most: usize) -> String {
    let mut h = Hand::new(&row(cell), rules, &first(cell.2), 1);
    let (mut m, mut releases, mut apart, mu) = (Equations::default(), 0, 0, h.mu(b""));
    for lists in 1..=most {
        let x = h.draw();
        let Some((run, ..)) = h.start(&[&x], &|_| b"") else { continue };
        let other =
            pick::pick(&h.table, 100, &mu, &shifted(&h, &x, &run)).filter(|y| y.c != run.picks[0].pick.c);
        let Some(other) = other else {
            h.send(&|_| entry(view::CLOSE, &run.name, &[])).unwrap();
            continue;
        };
        apart += 1;
        if let Some(z) = bend(&mut h, &x, &run) {
            releases += 1;
            gaps(&h, &x, &run, &z, (&[cell.0 - 1], &other.c), &mut m);
            if h.forges(&m) {
                return format!("{}, picks apart {apart}", told(true, releases, lists));
            }
        }
    }
    format!("{}, picks apart {apart}", told(false, releases, most))
}

#[test]
#[ignore = "run by variants/large-pick.toml, whose change gives one signer another margin"]
fn one_signer_picks_otherwise() {
    let all =
        [((17, 25, 8), rule::CHALLENGE), ((17, 25, 8), 0), ((5, 7, 2), rule::CHALLENGE), ((5, 7, 2), 0)];
    let play = |&(cell, rules): &((usize, usize, usize), u64)| {
        let what =
            if rules == 0 { "challenge and offset in d_2" } else { "neither challenge nor offset in d_2" };
        format!("{} of {}, {what}: {}", cell.0, cell.1, margins(cell, rules, 200))
    };
    outcome("large-pick", &each(&all, play));
}

/// How often Pick gives another offset on uniform commitments, if ties go to the higher offset or the margin is 121.
#[test]
#[ignore = "some minutes of processor time"]
fn two_picks_part() {
    let h = Hand::new(&row((5, 7, 2)), 0, &[0, 1], 1);
    let (mu, table) = (h.mu(b""), &h.table);
    let play = |&seed: &u16| {
        let mut s = large_engine::hash::oracle("phases", &[&seed.to_le_bytes()]);
        let w: Vec<_> = (0..1536).map(|_| u16::from_le_bytes([s.byte(), s.byte()]) & 0x3fff).collect();
        let (scores, mut order) = (pick::scores(table, 122, &w), first(pick::OFFSETS));
        order.sort_by_key(|&k| (scores[k], pick::OFFSETS - k));
        let passes = |&&k: &&usize| {
            let high: Vec<_> = pick::phases(table, &w, k).iter().map(|&x| pick::bucket(x) as i64).collect();
            pick::passes(&pick::self_product(&ball(&ctilde(&mu, &high))))
        };
        let offset = |margin| pick::pick(table, margin, &mu, &w).map(|x| x.offset);
        [order[..pick::RANKED].iter().find(passes).copied(), offset(121)].map(|x| x != offset(122))
    };
    let all = each(&(0..20_000).collect::<Vec<_>>(), play);
    let count = |i: usize| all.iter().filter(|x| x[i]).count();
    let line = format!(
        "of 20000 picks {} change with the rule for ties, and {} with the margin 121 in place of 122",
        count(0),
        count(1)
    );
    outcome("large-two-picks", &[line]);
}

/// The last honest signers have approved the message under another context.
fn contexts(cell: (usize, usize, usize), rules: u64, most: usize) -> String {
    let mut h = Hand::new(&row(cell), rules, &first(cell.2), 2);
    let odd = h.honest[h.p.turns().max(h.honest.len() - h.p.turns())..].to_vec();
    let (mut m, mut releases, from) = (Equations::default(), 0, odd[0]);
    for lists in 1..=most {
        let x = h.draw();
        let ctx = move |j: usize| -> &'static [u8] { if j < from { b"one" } else { b"two" } };
        let Some((run, first, coin)) = h.start(&[&x], &ctx) else { continue };
        let keys = (h.w.parties[0].group(), &h.table);
        let other = view::picked(keys, (&h.mu(b"two"), &coin, &first), 0, &x.kept.w);
        if let (Some(other), Some(z)) = (other, bend(&mut h, &x, &run)) {
            releases += 1;
            gaps(&h, &x, &run, &z, (&odd, &other.pick.c), &mut m);
            if h.forges(&m) {
                return told(true, releases, lists);
            }
        }
    }
    told(false, releases, most)
}

#[test]
fn two_contexts() {
    let (both, names) =
        (rule::MU | rule::CHALLENGE, ["mu in d_1", "challenge and offset in d_2", "all three", "nothing"]);
    let rules = [rule::MU, rule::CHALLENGE, both, 0].into_iter().zip(names);
    let all: Vec<_> =
        [(5, 7, 2), (17, 25, 8)].iter().flat_map(|&c| rules.clone().map(move |r| (c, r))).collect();
    let play = |&(cell, (rules, name)): &((usize, usize, usize), (u64, &str))| {
        format!("{} of {}, {name} left out: {}", cell.0, cell.1, contexts(cell, rules, 12))
    };
    outcome("large-contexts", &each(&all, play));
}

/// A number whose first cell lies some cells before that of d.
fn before(d: u64, cells: u64) -> u64 {
    d.wrapping_sub(cells << 57)
}

/// Lists, refusals among them by the judge, and refused responses that a move opens.
fn opened(h: &mut Hand, lists: usize, mut play: impl FnMut(&mut Hand) -> Option<(bool, bool)>) -> String {
    let ends: Vec<_> = (0..lists).filter_map(|_| play(h)).collect();
    let (refused, shown) = (ends.iter().filter(|x| x.0).count(), ends.iter().filter(|x| x.0 && x.1).count());
    format!("{shown} of {refused} refused responses opened in {lists} lists")
}

/// The keeper is told the true number. Each other honest signer is told a number 38 to 45 cells before it, where most
/// verdict bits are 1. On the guess that the true bit is 0, the coordinator picks these cells so that the hidden part of
/// each blind drops out of the sums.
fn split(h: &mut Hand) -> Option<(bool, bool)> {
    let x = h.draw();
    let (run, ..) = h.start(&[&x], &|_| b"")?;
    let (f, t) = (h.p.terms.f, h.p.t);
    let d = view::trace(&h.through(&first(f + 1), &run.points[0][..f + 1]).1);
    let by: Vec<_> = (0..t).map(|j| h.over_k(j)).collect();
    let at = |j: usize, value: K, own: &dyn Fn(usize) -> K| {
        (0..f).fold(value.times(&by[j].1[0]), |s, i| s.plus(&own(i).times(&by[j].1[i + 1])))
    };
    let factor = |j: usize, told: u64| {
        let guess = if told == d { K::ZERO } else { K::ONE };
        at(j, guess, &|i| x.own[i].1.bit(first_cell(told))).plus(&K::ONE).times(&by[j].0)
    };
    let hidden = |j: usize, told| factor(j, told).times(&by[j].1[0]);
    let table: Vec<Vec<_>> =
        (f + 1..t).map(|j| (38..46).map(|k| hidden(j, before(d, k))).collect()).collect();
    let mut stream = large_engine::hash::oracle("cells", &[&run.d]);
    let mut draw = || (f + 1..t).map(|_| stream.byte() as usize % 8).collect::<Vec<_>>();
    let fits =
        |k: &Vec<usize>| table.iter().zip(k).fold(hidden(f, d), |s, (row, &i)| s.plus(&row[i])) == K::ZERO;
    let cells = (0..4000).map(|_| draw()).find(fits).unwrap_or(vec![0; t - f - 1]);
    let told = |j: usize| if j <= f { d } else { before(d, 38 + cells[j - f - 1] as u64) };
    let tail = h.tail(&run, f, &run.points, &h.signers);
    let step = |j| entry(RELEASE, &run.name, &[&told(j).to_le_bytes(), if j <= f { &tail } else { &[] }]);
    let (answers, mut keys) = (h.send(&step)?, Vec::new());
    let read = 8 * (h.rules & rule::TOLD == 0) as usize;
    let own = |j| view::release(&run.d, 1, &told(j).to_le_bytes()[..read]);
    // Where an honest signer holds another digest, the cheaters take off their pads with it under both digests.
    let mut pads = vec![K::ZERO; t];
    for (c, j) in (0..f).flat_map(|c| (f..t).map(move |j| (c, j))).filter(|&(c, j)| own(c) != own(j)) {
        let (share, layer) = h.w.parties[c].secrets();
        for view in [own(c), own(j)] {
            let parts: [&[u8]; 3] = [share.group().kid(), &view, &[RELEASE, 0, c as u8, j as u8]];
            let mut s = large_engine::hash::prf(&layer[j], "frazil-large/pad", &parts);
            pads.iter_mut().for_each(|x| *x = x.plus(&K::draw(&mut s)));
        }
    }
    for l in 0..t {
        // A cheater's term is known whole, and of an honest term the part that the points of the cheaters fix.
        let cheat = |i: usize| {
            x.own[i].1.bit(first_cell(d)).plus(&K::ONE).times(&by[i].0).times(&x.own[i].0.blinds[l])
        };
        let known = |j: usize| factor(j, told(j)).times(&at(j, K::ZERO, &|i| x.own[i].0.blinds[l]));
        let sum = K::decode(&xor(&answers, 32 * l, 32)).plus(&pads[l]);
        (0..t).fold(sum, |s, j| s.plus(&if j < f { cheat(j) } else { known(j) })).encode(&mut keys);
    }
    let z = h.unlock_each(&own, 0, &answers, &keys);
    let shown = z.is_some_and(|z| h.judge_response(&x, &run.picks[0].pick.c, &z));
    Some((h.judge_number(&x, &run.picks[0]).1, shown))
}

fn numbers(name: &str, cells: &[((usize, usize, usize), usize)]) {
    let all: Vec<_> = cells.iter().flat_map(|&c| [(c, rule::TOLD), (c, 0)]).collect();
    let play = |&((cell, lists), rules): &(((usize, usize, usize), usize), u64)| {
        let what = if rules == 0 { "the number in d_3" } else { "no number in d_3" };
        let mut h = Hand::new(&row(cell), rules, &first(cell.2), 3);
        format!("{} of {}, {what}: {}", cell.0, cell.1, opened(&mut h, lists, split))
    };
    outcome(name, &each(&all, play));
}

#[test]
#[ignore = "over a minute of processor time"]
fn split_numbers() {
    numbers("large-numbers", &[((17, 25, 8), 200)]);
}

#[test]
#[ignore = "some minutes of processor time"]
fn split_numbers_among_100() {
    numbers("large-numbers-100", &[((67, 100, 33), 24)]);
}

/// A value with a trace that is higher by some amount.
fn moved(value: &Element, by: u64) -> Element {
    let one = view::readers()[4];
    let step = points::constant(Wide::mul(by, Wide::inverse(view::trace(&one))));
    view::combine(&[points::constant(1), step], &[*value, one])
}

/// All keepers are honest, and the last f signers cheat. Each keeper is given points on a polynomial through its own
/// point, with a number 42 cells before the true one. The MACs of honest signers do not fit them.
fn given(h: &mut Hand) -> Option<(bool, bool)> {
    let x = h.draw();
    let (run, ..) = h.start(&[&x], &|_| b"")?;
    let (f, t) = (h.p.terms.f, h.p.t);
    let value = h.through(&first(f + 1), &run.points[0][..f + 1]).1;
    let (told, value) = (before(view::trace(&value), 42), moved(&value, before(0, 42)));
    let tail = |g: usize| {
        let nodes: Vec<_> = [t, g].into_iter().chain(f + 1..2 * f).collect();
        let on: Vec<_> = [value].into_iter().chain(nodes[1..].iter().map(|&j| run.points[0][j])).collect();
        let read = if h.rules & rule::GIVEN_MACS == 0 { &h.signers } else { &h.cheaters };
        h.tail(&run, g, &[h.through(&nodes, &on).0], read)
    };
    let tails: Vec<_> = (0..t).map(|g| if g <= f { tail(g) } else { Vec::new() }).collect();
    let answers = h.send(&|j| entry(RELEASE, &run.name, &[&told.to_le_bytes(), &tails[j]]));
    let d = view::release(&run.d, 1, &told.to_le_bytes());
    let z = answers.and_then(|a| h.unlock(&d, 0, &a, &xor(&a, 0, 32 * t)));
    let shown = z.is_some_and(|z| h.judge_response(&x, &run.picks[0].pick.c, &z));
    Some((h.judge_number(&x, &run.picks[0]).1, shown))
}

/// A chain of two. The second number is reported 42 cells before the true one, beside true points and MACs.
fn second(h: &mut Hand) -> Option<(bool, bool)> {
    let (x, y) = (h.draw(), h.draw());
    let (run, ..) = h.start(&[&x, &y], &|_| b"")?;
    let (f, t, each) = (h.p.terms.f, h.p.t, view::body_bytes(&h.p));
    let number = |i: usize| view::trace(&h.through(&first(f + 1), &run.points[i][..f + 1]).1);
    let told = [number(0).to_le_bytes(), before(number(1), 42).to_le_bytes()].concat();
    let tail = h.tail(&run, f, &run.points, &h.signers);
    let answers = h.send(&|j| entry(RELEASE, &run.name, &[&[2], &told, if j <= f { &tail } else { &[] }]));
    let open = |a: Vec<Vec<u8>>| {
        let d = view::release(&run.d, 2, &told);
        let mut chains: Vec<_> = (0..t).map(|j| view::chain(&run.d, j, &run.keys[32 * j..][..32])).collect();
        let mut bodies = Vec::new();
        for i in 0..2 {
            bodies = a.iter().map(|b| b[each * i..][..each].to_vec()).collect();
            (0..t).for_each(|j| view::hide(&d, i, j, &chains[j], &mut bodies[j]));
            let next = xor(&bodies, 32 * t, 32 * t);
            (0..t).for_each(|j| chains[j] = view::next(&chains[j], &next[32 * j..][..32]));
        }
        h.unlock(&d, 1, &bodies, &xor(&bodies, 0, 32 * t))
    };
    let shown = answers.and_then(open).is_some_and(|z| h.judge_response(&y, &run.picks[1].pick.c, &z));
    // The second position is live if the first one is refused.
    Some((h.judge_number(&x, &run.picks[0]).1 && h.judge_number(&y, &run.picks[1]).1, shown))
}

#[test]
fn the_test_of_a_keeper() {
    let play = |&(chain, drop): &(bool, bool)| {
        let (p, name) = if chain {
            (row((5, 7, 2)).chained(), "the trace at each position of a chain")
        } else {
            (row((5, 7, 2)), "MACs on the given points")
        };
        let rules = drop as u64 * if chain { rule::EACH_TRACE } else { rule::GIVEN_MACS };
        let mut h = Hand::new(&p, rules, if chain { &[0, 1] } else { &[3, 4] }, 4);
        let end = if chain { opened(&mut h, 100, second) } else { opened(&mut h, 100, given) };
        format!("5 of 7, {name}, {}: {end}", if drop { "not tested" } else { "tested" })
    };
    outcome("large-keeper", &each(&[(false, true), (false, false), (true, true), (true, false)], play));
}
