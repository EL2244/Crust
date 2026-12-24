//! Batches of Yedoma beside copies: lists of leaders, panels, kept sums and the first coin of the link.
mod kit;
mod resume;
use kit::common::World;
use kit::common::hand::Ask;
use kit::common::replay::{divide, minus, plus, preimage, put, scaled, solve};
use kit::common::standard::End;
use kit::*;
use mldsa::{Poly, Q, ring};
use resume::*;
use seed_engine::lab::Data;
use seed_engine::name::Request;
use seed_engine::program::{Place, Wire, members};
use seed_engine::{Set, fp, fq};
use yedoma::batch::Watch;
use yedoma::deal::{Lines, Owner, planes};
use yedoma::ideal::open;
use yedoma::items::{Name, New};
use yedoma::layout::{Layout, number};
use yedoma::lines::nonce_constant;
use yedoma::profile::{BETA, GAMMA1, Kind, LOW, Profile};
use yedoma::sealed::Seals;
use yedoma::sign::Stage;

/// Whether -16 A y and a release give the key.
fn key(made: &Made, image: &[u32], rest: &[u32], z: &[u32], c: &Poly) -> bool {
    let y = preimage(&made.group.a, &scaled(image, fq::inverse(Q - 16)));
    y.and_then(|y| divide(&minus(z, &plus(&y, rest)), c)).is_some_and(|s| signs(&made.group, &s))
}

/// The late list of a leader.
fn late(d: &Done, leader: usize) -> &[Wire] {
    let mut all = d.layout.dealing.bins.iter().filter(|b| b.owner == leader && b.inputs.len() == 23);
    &all.find(|b| d.plan.ready(b.inputs[0]) > 1).unwrap().inputs
}

/// The first batch, on the salts with the numbers turn, turn + 16 and so on, in which one of these attempts releases.
/// look reads the parties before the runs.
fn released(
    made: &Made,
    count: usize,
    turn: usize,
    attempts: std::ops::Range<usize>,
    look: &mut dyn FnMut(&World, &Done),
) -> (Done, usize, Vec<u32>, Poly) {
    let mut one = |number: u64| {
        let mut w = made.world(1);
        let d = Done::new(&mut w, &order(count, 3, New { turn, slot: 0 }, 0), turn as u64 + 16 * number);
        look(&w, &d);
        d.release(&mut w, attempts.clone()).map(|(a, z, c)| (d, a, z, c))
    };
    (0..).find_map(&mut one).unwrap()
}

/// What attempt a adds to the lines of its nonce, by the opened tops.
fn shifts(d: &Done, a: usize) -> Vec<u32> {
    let (shown, slot) = (public(d), &d.layout.slots[0].1);
    let (lines, constant) =
        (slot.places(&shown), nonce_constant(&d.layout.profile.code()) + 2 * Q - GAMMA1 + 1);
    let own = lines[0][768 * a..][..768].iter().chain(&lines[1][512 * a..][..512]);
    own.map(|&line| (constant - (number(&shown, &slot.top, line as usize) << 20)) % Q).collect()
}

/// The coordinator makes the hit holder the first leader. All other summands are sums over sets that hold this leader,
/// so their point there is zero, and f more points fix them. It counts the sets of cheaters of this size that get the
/// key, over all hit holders. The next holders in turn run again too, up to this many processes in all.
fn leaders(p: &Profile, size: usize, processes: usize) -> (usize, usize) {
    let made = Made::new(p, 1).1;
    let one = |hit: usize| {
        // The points of all other holders, of which each trial reads those of its cheaters.
        let mut rest = Vec::new();
        let mut points = |w: &World, d: &Done| {
            let of = |j: usize, a| {
                let (_, kept, fresh) = w.parties[j].attempt(&d.attempt(a))?;
                let kept = w.parties[j].part(&kept)?;
                Some([minus(&kept.y, &kept.summands[0]), minus(&fresh.y, &fresh.summands[0])].concat())
            };
            rest =
                (0..8).map(|a| (0..p.n).map(|j| if j == hit { None } else { of(j, a) }).collect()).collect();
        };
        let (d, a, z, c) = released(&made, 8, hit, 0..8, &mut points);
        let (list, mut rest): (_, Vec<Option<Vec<u32>>>) = (late(&d, hit), rest.swap_remove(a));
        rest[hit] = Some(shifts(&d, a));
        let copies = yedoma::profile::panel((1 << p.n) - 1, hit, processes);
        let bare = again(&made, &d, (copies, 0), d.plan.ready(list[0]), &mut no_move, &mut no_tops(&d));
        let (old, mask) =
            (listed(&d.plan, &recorded(&made, &d), list, hit), listed(&d.plan, &bare.sent, list, hit));
        let image: Vec<u32> = (a * LOW..(a + 1) * LOW).map(|l| (old[l] ^ mask[l]) % Q).collect();
        // Under seals a guard that does not run again is a good one, so it is no cheater.
        let fits = |x: &Set| x >> hit & 1 == 0 && x.count_ones() as usize == size;
        let sets = (0..1 << p.n).filter(fits).filter(|x| !p.sealed() || x & !copies == 0);
        let wins = |cheaters: Set| {
            let set = cheaters | 1 << hit;
            let held: Vec<_> = members(set).into_iter().map(|j| &rest[j].as_ref().unwrap()[..]).collect();
            key(&made, &image, &open(set, 0, &held), &z, &c)
        };
        sets.map(wins).collect::<Vec<_>>()
    };
    let all = each(p.n, one).concat();
    (all.iter().filter(|x| **x).count(), all.len())
}

#[test]
fn a_leader_shows_its_summand() {
    for (f, sets) in [(1, 6), (2, 30), (3, 140)] {
        let (p, sealed) = (Profile::least(f), Profile::least(f).under(Seals::All));
        let what = format!(
            "leaders among {}: pairs of a hit holder and a set of cheaters that get the key, of all",
            p.n
        );
        report(&format!("{what}, one resumption and one release"), leaders(&p, f, 1), (sets, sets));
        report(&format!("control, {what}, f - 1 cheaters"), leaders(&p, f - 1, 1), (0, sets * f / (p.n - f)));
        report(
            &format!("control, {what}, sealed, one good guard"),
            leaders(&sealed, f, p.n - 1),
            (0, sets / 2),
        );
        report(&format!("{what}, sealed, no good guard"), leaders(&sealed, f, p.n), (sets, sets));
    }
}

/// Among nine these copies and cheaters are told empty tops, and piece k of D' opens to its bare mask. With 27 attempts
/// a piece holds three whole attempts.
fn panel(p: &Profile, k: usize, sets: &[(Set, Set)]) -> Vec<bool> {
    let made = Made::new(p, 2).1;
    let (d, a, z, c) = released(&made, 27, 0, 3 * k..3 * k + 3, &mut |_, _| {});
    let place = d.plan.place_of_public(d.layout.slots[0].1.rounding.as_ref().unwrap().opened[k].1);
    let (last, at) = (d.plan.round(place), (a - 3 * k) * LOW);
    let senders = members(d.plan.places(last).iter().find(|x| x.0 == place).unwrap().1);
    let part = |sent: &Rounds, j: usize| residues(&sent[last][j][d.plan.sent_at(place, j)], 3 * LOW, true);
    let sum = |sent: &Rounds| senders.iter().fold(vec![0; 3 * LOW], |s, &j| plus(&s, &part(sent, j)));
    let one = |i: usize| {
        let bare = again(&made, &d, sets[i], last, &mut no_move, &mut no_tops(&d));
        let image = minus(&sum(&recorded(&made, &d)), &sum(&bare.sent));
        key(&made, &image[at..at + LOW], &[0; 1280], &z, &c)
    };
    each(sets.len(), one)
}

#[test]
fn a_panel_opens_the_mask_of_the_difference() {
    // Panel 2 holds the parties 2 to 6.
    let (p, filled, apart, all) =
        (Profile::least(4), (1 << 6, 0b1111 << 2), (1 << 7, 0b1111 << 2), 0b111111111);
    let sets = [filled, apart, (all, 0), (all - (1 << 8), 0), (all - (1 << 4), 0)];
    let runs = [(p, 2, &sets[..]), (p, 7, &sets[2..3]), (p.under(Seals::All), 2, &sets[2..4])];
    let got = each(3, |i| panel(&runs[i].0, runs[i].1, runs[i].2));
    let what = "D' among nine, one resumption and one release: key";
    report(&format!("{what}, four cheaters and one copy fill the panel"), got[0][0], true);
    report(&format!("control, {what}, a good party sits on the panel"), got[0][1], false);
    report(
        &format!("{what}, all copied and none corrupt, panels 2 and 7"),
        [got[0][2], got[1][0]],
        [true; 2],
    );
    report(&format!("{what}, one good party, apart or on the panel"), [got[0][3], got[0][4]], [true, false]);
    report(
        &format!("{what}, sealed, no good guard or one apart from the panel"),
        &got[2][..],
        &[true, false],
    );
}

/// The number u of the set of leaders on one lane, from their numbers x and the moves of kept sums. Move i is the sum
/// of digit i of all numbers, at f = 2 plus the second carry into column i. Move 0 is digit 0 of the total, at f > 1
/// plus 1 + t_0 (Algorithm 3 of the specification).
fn of_the_set(x: &[u32], moves: u32) -> u32 {
    let (sum, most) = (x.iter().fold(0, |s, x| s ^ x), |a: u32, b: u32, c: u32| a & b | a & c | b & c);
    let from = |mut u: u32| {
        let (mut first, mut second) = (0, 0);
        for i in 0..23 {
            u |= ((moves ^ sum) >> i & 1 ^ second) << i & !1;
            if let [a, b] = x {
                second = most(first, (sum ^ u) >> i & 1, second);
                first = most(a >> i & 1, b >> i & 1, u >> i & 1);
            }
        }
        u
    };
    let fits = |u: &u32| {
        let total = u + x.iter().sum::<u32>();
        let t0 = total >> 15 & 255 == 255 && (total >> 13 & 3) + (total >> 23) > 3;
        (moves ^ total) & 1 == (x.len() > 1 && !t0) as u32
    };
    [from(0), from(1)].into_iter().find(fits).unwrap_or(0)
}

/// The copies of this set run twice. Empty tops show the numbers of all leaders. Then the first carry of each column of
/// the adder of the rounding gets the other reply, and places that read it open to their old sums plus a wire. It
/// gives the share of right digits of u in percent, and whether a release gives the key.
fn kept_sums(f: usize, copies: Set) -> (usize, bool) {
    let (made, mut own, count) = (Made::new(&Profile::least(f), 3).1, Vec::new(), 8);
    let mut judge = |w: &World, d: &Done| {
        let of = |a| w.parties[0].attempt(&d.attempt(a)).map(|x| (w.parties[0].part(&x.1).unwrap(), x.2));
        own = (0..count).map(|a| of(a).map(|x| [&x.0.own[..], &x.1.own[..]].concat())).collect();
    };
    let (d, a, z, c) = released(&made, count, 1, 0..count, &mut judge);
    let (plan, round) = (&d.plan, d.plan.ready(late(&d, 1)[0]));
    let bare = again(&made, &d, (copies, 0), round, &mut no_move, &mut no_tops(&d));
    let read = |j| [&d.rec.sent, &bare.sent].map(|sent| listed(plan, sent, late(&d, j), j));
    let lists: Vec<_> = (1..=f).map(read).collect();
    let x =
        |n: usize| lists.iter().map(|[old, mask]| old[a * LOW + n] ^ mask[a * LOW + n]).collect::<Vec<_>>();

    // The places of Algorithm 1 on all lanes, i rounds after the lists. At f = 1 column i has one place, in round i + 1.
    // Else the first places of all columns lie in round 1, at f = 3 with the second one of column 0 among them. The
    // second place of column i reads the first carry: in round i + 1 at f = 2, and in round 2 at f = 3, where the third
    // place of column 1 lies among them.
    let wide = |i: usize| -> Vec<Place> {
        let all = plan.places_in(round + i).into_iter();
        all.filter(|p| plan.parts_of(*p).1.is_some_and(|w| plan.count(w) == count * LOW)).collect()
    };
    let flipped = |i: usize| if f == 1 { wide(i + 1)[0] } else { wide(1)[i + (f == 3 && i > 0) as usize] };
    let shows = |i: usize| if f < 3 { wide(i + 1)[0] } else { wide(2)[i - (i == 1) as usize] };
    let (flipped, shows): (Vec<_>, Vec<_>) = ((0..23).map(flipped).collect(), (1..23).map(shows).collect());
    let mut flip = |r: usize, replies: &mut [Vec<u8>]| {
        for &place in flipped.iter().filter(|p| plan.round(**p) == r) {
            put(
                plan,
                replies,
                place,
                &replies[0][plan.reply_at(place, 0)].iter().map(|b| !b).collect::<Vec<_>>(),
            );
        }
    };
    let moved = again(&made, &d, (copies, 0), round + 36, &mut no_move, &mut flip);
    let moves = |place: Place| {
        let (r, at) = (plan.round(place), plan.reply_at(place, 0).start + a * LOW / 8);
        let bit =
            |n: usize| (moved.sums[r][0][at + n / 8] ^ d.rec.replies[r][0][at + n / 8]) as u32 >> (n % 8) & 1;
        (0..LOW).map(bit).collect::<Vec<_>>()
    };
    let upper = shows
        .iter()
        .rev()
        .fold(vec![0; LOW], |s, &p| s.iter().zip(moves(p)).map(|(s, m)| (s | m) << 1).collect());

    // At f = 1 the set adds 8191 to its number.
    let (own, mut truth, gap) = (own[a].as_ref().unwrap(), Vec::new(), 8191 * (f == 1) as u32);
    yedoma::batch::times(&made.group.a, &own[..768], &own[768..], &mut truth);
    // Digit 0 shows in the first product of step 2 of Algorithm 3. Each place 23 to 36 rounds after the lists is tried.
    let tried = |place| {
        let u: Vec<u32> =
            moves(place).iter().enumerate().map(|(n, m)| of_the_set(&x(n), upper[n] | m)).collect();
        let image: Vec<u32> =
            (0..LOW).map(|n| (x(n).iter().sum::<u32>() + u[n] + Q - gap - Q / 2) % Q).collect();
        let wrong: u32 = (0..LOW).map(|n| (u[n] ^ (ring::add(truth[n], Q / 2) + gap)).count_ones()).sum();
        (100 - (wrong as usize * 100).div_ceil(23 * LOW), key(&made, &image, &[0; 1280], &z, &c))
    };
    let all: Vec<_> = (23..=36).flat_map(wide).map(tried).collect();
    *all.iter().find(|x| x.1).unwrap_or(&all[0])
}

#[test]
fn kept_sums_show_wires_if_all_are_copied() {
    for (f, noise) in [(1, 49), (2, 49), (3, 50)] {
        let (n, what) = (2 * f + 1, "two resumptions and one release: right digits in percent, key");
        report(
            &format!("kept sums among {n}, all copied and none corrupt, {what}"),
            kept_sums(f, (1 << n) - 1),
            (100, true),
        );
        report(
            &format!("control, kept sums among {n}, one good party, {what}"),
            kept_sums(f, (1 << n) - 2),
            (noise, false),
        );
    }
}

/// The lanes of some lines under the numbers of a dealer, each with its place in the vector of inputs.
fn lanes(l: &Layout, lines: &Lines, dealer: usize) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for word in &lines.words {
        let mut at = 0;
        for &(entry, from, len) in word {
            if let Owner::Dealer(owner, _, first) = l.dealing.entries[entry].owner
                && owner == dealer
            {
                out.extend((0..len).map(|i| (at + i, first + from + i)));
            }
            at += len;
        }
    }
    out
}

/// Copies of holders that have joined run ahead with the cheaters up to the first coin, on zeros where a sender is
/// missing. In the true batch cheater 0 then moves its masks modulo p by shift, which moves the window of the test, and
/// fits 20 other numbers to the 20 sums. It gives the false ties, the honest passes, the attempts with a response that
/// the standard refuses on part K, and those that were released. True values pick the messages.
fn early_coin(p: &Profile, seed: u64, (copies, cheaters): (Set, Set), shift: u32) -> [usize; 4] {
    let (made, count, gates) = (Made::new(p, seed).1, 24, 8);
    let (mut w, g, o) = (made.world(seed), &made.group, order(count, gates, New { turn: 0, slot: 0 }, 0));
    let fresh: Vec<[u8; 64]> = (0..p.n).map(|j| w.seeds.get("salt", j, 0)).collect();
    let salts = (0..p.n).map(|j| w.parties[j].salt(&fresh[j], &[]).unwrap().try_into().unwrap()).collect();
    let (preparers, body) = ((1 << p.n) - 1, o.encode());
    let request = Request { kid: g.kid, setup: w.setup, preparers, outsiders: 0, body, salts };
    let (layout, plan) = Layout::new(p, &w.terms, preparers, &o, &[], 0).unwrap();
    let (mut watch, rid) = (Watch::new(g, &w.terms, &request, &o, &[]).unwrap(), request.name(&o.held(&[])));
    let joins: Vec<_> = (0..p.n).map(|j| w.parties[j].join(&request.encode()).unwrap()).collect();
    let mut replies = watch.round(&joins).unwrap();

    let (mut who, coin) = (joined(&made, &fresh, (&request, &o), copies, cheaters), plan.coins()[0]);
    let last = plan.round(coin);
    let ahead = resume((g, &plan, &rid), (&replies, None), &mut who, last, &mut no_move, &mut no_change);
    let mut seen = [0; 32];
    for j in members(plan.parties().narrow) {
        seen.iter_mut().zip(&ahead.sent[last][j][plan.sent_at(coin, j)]).for_each(|(a, b)| *a ^= b);
    }
    let all = numbers(&layout, &plan);
    let own = all.iter().find(|x| x.owner == 0 && !x.long).unwrap();
    let (weights, slot) = (&weights(&plan, &all, &rid, &seen)[own.tie], &layout.slots[0].1);
    let (masks, spare) = (lanes(&layout, &slot.masks, 0), &lanes(&layout, &slot.digits, 0)[..20]);
    let mut gap = vec![0; plan.count(own.digits[0])];
    masks.iter().for_each(|x| gap[x.1] = shift);
    let row = |w: &Vec<u32>| {
        let sum = w.iter().zip(&gap).fold(0, |s, (&a, &b)| fp::add(s, fp::mul(a, b)));
        spare.iter().map(|x| w[x.1]).chain([fp::sub(0, sum)]).collect()
    };
    let fit = solve(weights.iter().map(row).collect(), 20, 1021).unwrap();
    spare.iter().zip(fit).for_each(|(x, fit)| gap[x.1] = fit);
    let ties = gap.iter().filter(|x| **x != 0).count();

    let (mut cheat, keys) = cheater(&made, 0, &fresh[0], &request, &o);
    while !cheat.waits_for_verdict() {
        let first = cheat.step_with(g, &keys, &replies[0], &mut |_, run| {
            if run.done() == 0 {
                let moved: Vec<_> =
                    known(run, &own.digits).iter().zip(&gap).map(|(&x, &d)| fp::add(x, d)).collect();
                own.digits
                    .iter()
                    .zip(planes(&moved, 10))
                    .for_each(|(&w, x)| *run.values_mut(w) = Data::Words(x));
            }
        });
        let others = (1..p.n).map(|j| w.parties[j].step(&replies[j]).unwrap());
        replies = watch.round(&[first.unwrap()].into_iter().chain(others).collect::<Vec<_>>()).unwrap();
    }
    let passed: Set = (1..p.n).map(|j| (w.parties[j].verdict(&replies[j]).is_ok() as Set) << j).sum();
    let passes = (passed & !cheaters).count_ones() as usize;
    let (Ok(out), true) = (cheat.finish(&replies[0]), passed == preparers - 1) else {
        return [ties, passes, 0, 0];
    };
    let batch = out.digest;
    w.parties[0] = made.party(0);
    w.parties[0].salt(&fresh[0], &[]).unwrap();
    w.parties[0].join_ideal(&request.encode()).unwrap();
    w.parties[0].pass_ideal(out).unwrap();

    // Attempts whose 17 masks on K are all moved. The 20 fitted numbers serve attempt 0.
    let moved = |a| (0..17).all(|j| masks.iter().any(|x| x.0 == slot.mask_of[j * count + a] as usize));
    let (secret, (online, approvers), mut end) = (made.secret(), w.coordinator.sets(), [ties, passes, 0, 0]);
    for a in (1..count).filter(|&a| moved(a)) {
        let attempt = Name { batch, index: o.index(Kind::Low, a) };
        let mut free = (0..gates).map(|g| Name { batch, index: o.gate(g) });
        let (Some(gate), Some(_)) =
            (free.find(|x| w.parties[1].gate(x).is_some()), w.parties[1].attempt(&attempt))
        else {
            continue;
        };
        let points = |x: &yedoma::Party| {
            let (_, kept, fresh) = x.attempt(&attempt).unwrap();
            [&x.part(&kept).unwrap().y[..], &fresh.y[..]].concat()
        };
        let points: Vec<_> = w.parties.iter().map(points).collect();
        w.clear
            .nonces
            .push((attempt, open(preparers, 0, &points.iter().map(|x| &x[..]).collect::<Vec<_>>())));
        let with = |i: u32| Ask {
            online,
            approvers,
            message: i.to_le_bytes().to_vec(),
            attempts: vec![attempt],
            gates: vec![gate],
            approved: None,
            approve: Set::MAX,
            absent: 0,
            late: (0, 0),
            rounds: usize::MAX,
        };
        let refused = |x: &Ask| {
            let x = pass(&w, &secret, x);
            (x.end == End::Z && ring::vector_norm(&x.z[3..], 2) < GAMMA1 - BETA).then_some(x.z)
        };
        let Some((ask, z)) = (0..40).map(with).find_map(|x| refused(&x).map(|z| (x, z))) else { continue };
        let seen = w.run(&ask, ALL, &mut honest);
        w.parties.iter_mut().for_each(|x| x.withdraw());
        end[2] += 1;
        end[3] += (seen.first(Stage::Release) == Some(z.as_flattened())) as usize;
    }
    end
}

#[test]
fn a_copy_that_runs_ahead_opens_the_first_coin() {
    let sum = |p: Profile, sets, shift| {
        let all = each(4, |seed| early_coin(&p, seed as u64, sets, shift));
        [0, 1, 2, 3].map(|i| all.iter().map(|x| x[i]).sum::<usize>())
    };
    // The panel of coins holds the parties 0 to f, or all guards.
    for (f, end, sealed_end) in
        [(1, [1936, 8, 15, 13], [1936, 8, 10, 9]), (2, [2308, 12, 3, 3], [2308, 12, 6, 5])]
    {
        let (p, cheaters, failed) = (Profile::least(f), (1 << f) - 1, [end[0], 0, 0, 0]);
        let (sealed, others) = (p.under(Seals::All), (1 << p.n) - 1 - cheaters);
        let what = "false ties, honest passes, refused responses tried and released";
        let what = format!("the first coin among {}, four batches: {what}", p.n);
        report(&format!("{what}, the copy fills the panel"), sum(p, (1 << f, cheaters), 500), end);
        report(
            &format!("control, {what}, no false tie"),
            sum(p, (1 << f, cheaters), 0),
            [0, end[1], end[2], 0],
        );
        report(
            &format!("control, {what}, a good party on the panel"),
            sum(p, (2 << f, cheaters), 500),
            failed,
        );
        report(
            &format!("control, {what}, sealed, one good guard, who sends the coin too"),
            sum(sealed, (others - (1 << (p.n - 1)), cheaters), 500),
            failed,
        );
        report(&format!("{what}, sealed, no good guard"), sum(sealed, (others, cheaters), 500), sealed_end);
    }
}
