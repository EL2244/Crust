//! The plays of proofs/resets-gyre.md, section 6: copied processes against the variant, and against the tags of the
//! specification. Parties 1 to c are corrupt, the next e are copied, and the last g are good parties that move to the other side.
use attacks_gyre::algebra::{divide, inverse, key_by_test, key_from_two, minus, signs};
use attacks_gyre::outcome::{line, under};
use attacks_gyre::switch::Switch::{self, *};
use attacks_gyre::variant::check::{CHECK_VALUES, END_VALUES};
use attacks_gyre::variant::circuit::{SLOTS, layout};
use attacks_gyre::variant::deal::extract;
use attacks_gyre::variant::desk::{Batch, Side, at, in_clear};
use attacks_gyre::variant::field::{HALF, Shares, inverses, is_non_residue, pow, roots};
use attacks_gyre::variant::finish::{self, RESPONSE_VALUES};
use attacks_gyre::variant::hash::{self, Seed, digest};
use attacks_gyre::variant::links::{Request, Topic, seal_name, token_name};
use attacks_gyre::variant::message::*;
use attacks_gyre::variant::wire::{numbers, packed, place, put_parties, unpack};
use attacks_gyre::variant::world::{Process, Record, World, frame};
use attacks_gyre::variant::{Form, Kind, Sharing, Task};
use mldsa::Q;
use mldsa::ring::{add, mul, sub};

#[derive(Clone, Copy)]
struct Cast {
    m: usize,
    t: usize,
    f: usize,
    c: usize,
    e: usize,
    g: usize,
}

impl Cast {
    fn start(&self) -> (World, Record, Sharing, Task, Vec<Process>) {
        let (mut world, record, sharing) = World::keyed(self.t, self.m, self.f, &numbers(self.c), "copies");
        let task = record.task(Kind::Sign, Some(&sharing), 1, 1);
        let processes = world.join_all(&record, &task);
        (world, record, sharing, task, processes)
    }

    /// Copies of the first c + e processes, and the last g processes, which leave the list.
    fn others(&self, world: &mut World, processes: &mut Vec<Process>) -> Vec<Process> {
        let mut others: Vec<_> = processes[..self.c + self.e].iter().map(|p| world.copy(p)).collect();
        others.extend(processes.drain(self.m - self.g..));
        others
    }
}

/// The parts of a member, with the seal taken off that these tokens give.
fn unsealed(side: &Side, party: u32, reply: &[u8], token: impl Fn(u32) -> Seed) -> Vec<u32> {
    let (set, m) = (&side.batch.seal, side.members.len());
    let end = reply.len() - if set.contains(&party) { 32 * (m - 1) } else { 0 };
    let mut parts = unpack(reply, 1, (end - 1) * 8 / 23).unwrap();
    let mut key = [0; 32];
    for token in set.iter().filter(|&&j| j != party).map(|&j| token(j)) {
        (0..32).for_each(|i| key[i] ^= token[i]);
    }
    let request = Request { active: side.group.clone(), blocks: numbers(m), seal: Vec::new() };
    for b in numbers(m).into_iter().filter(|_| !set.is_empty()) {
        let block = request.block(b, m, side.batch.shape.f, parts.len());
        let (name, len) = (seal_name(&side.view, set, &block.group), block.end - block.start);
        let seal = hash::seal(&key, &side.batch.shape.session, party, &name, b, len);
        (0..len).for_each(|v| parts[block.start + v] = sub(parts[block.start + v], seal.0[v]));
    }
    parts
}

/// The token of a member of the seal set in the last replies, or zeros if it sent none.
fn sent_token(side: &Side, from: u32, to: u32) -> Seed {
    let reply: Vec<_> = side.replies_of(PARTS).into_iter().filter(|reply| reply.0 == from).collect();
    side.tags(&reply, to).get(2..34).map_or([0; 32], |token| token.try_into().unwrap())
}

/// The first n of these parties, filled up with others of the list.
fn filled(here: &[u32], n: usize, m: usize) -> Vec<u32> {
    let absent = numbers(m).into_iter().filter(|party| !here.contains(party));
    let mut out: Vec<_> = here.iter().copied().chain(absent).take(n).collect();
    out.sort();
    out
}

/// Copies after the dealing. One side gets true sums, locks and signs. The other gets false squares, and opens each
/// slot's two products under the same masks. The seal sets have h members, or none. With five groups the seals of four
/// honest members cancel, if they do not read the group.
fn split(cast: Cast, h: usize, five: bool) -> String {
    let Cast { m, f, c, .. } = cast;
    let (mut world, _, sharing, task, mut processes) = cast.start();
    let mut batch = Batch::start(&mut world, &task, &mut processes).unwrap();
    batch.read = |side, party, reply| unsealed(side, party, reply, |j| sent_token(side, j, party));
    let others = cast.others(&mut world, &mut processes);
    let (all, here) = (numbers(m), others.iter().map(|p| p.party).collect::<Vec<_>>());
    batch.seal = all[..h].to_vec();
    let mut side = Side::test(&mut world, &batch, &all, &all[..2 * f + 1], processes);
    if side.lock(&mut world) == 0 {
        return world.outcome("no lock");
    }
    let shown = side.sign(&mut world, b"", b"approved").unwrap();

    let (bits, n) = (layout(Form::Short).trit_at, side.sums[1].len());
    let root: Vec<_> = (1..=bits as u32).map(|i| pow(7, i)).map(|r| r.min(Q - r)).collect();
    let mut lie = side.sums[0].clone();
    (0..bits).for_each(|i| lie[i] = mul(root[i], root[i]));
    batch.seal = filled(&here, h, m);
    let mut other = Side::test(&mut world, &batch, &all, &filled(&here, 2 * f + 1, m), others);
    other.sums(&mut world, &lie);
    let mut asks = vec![(other.group.clone(), 1)];
    if five {
        asks = here[c..].iter().map(|x| (here.iter().copied().filter(|p| p != x).collect(), 1)).collect();
        asks.push((here[1..].to_vec(), Q - 3));
    }
    let mut total = vec![0; n];
    for (group, weight) in asks {
        other.again(&mut world, &group);
        for (party, reply) in other.replies_of(PARTS).into_iter().filter(|reply| group.contains(&reply.0)) {
            // A corrupt member knows its pad keys, and so all tokens to it.
            let corrupt = party as usize <= c;
            let pads = corrupt.then(|| world.inside(other.process(party)).links.pad.clone());
            let name = token_name(&other.view, &batch.seal);
            let token = |j| match &pads {
                Some(pads) => hash::token(&pads[place(&all, j)], &batch.shape.session, j, party, &name),
                None => sent_token(&other, j, party),
            };
            let part = if five && !corrupt {
                unpack(&reply, 1, n).unwrap()
            } else {
                unsealed(&other, party, &reply, token)
            };
            (0..n).for_each(|v| total[v] = add(total[v], mul(weight, part[v])));
        }
    }

    // A true bit b = (1 + a/s)/2 is (1 + (2b - 1) s/r)/2 on the false root r.
    assert!(side.sums[0][..bits].iter().all(|&g| g != 0));
    let ratio: Vec<_> =
        roots(&side.sums[0], bits).iter().zip(inverses(&root)).map(|(&s, r)| mul(s, r)).collect();
    let kept: Vec<_> = (0..SLOTS).filter(|&s| is_non_residue(side.sums[2][s])).collect();
    let gap = minus(&side.sums[1], &total);
    let fits = |j: usize, xi: u32| {
        let (slot, bit) = (kept[j], |i: usize| xi >> i & 1);
        let moved = |i: usize| {
            let r = ratio[23 * slot + i];
            sub(bit(i), mul(add(1, if bit(i) == 1 { r } else { Q - r }), HALF))
        };
        let (low, top) = ((0..13).map(bit).sum::<u32>(), (13..23).map(bit).sum::<u32>());
        let (moved_low, moved_top) = ((0..13).map(moved).fold(0, add), (13..23).map(moved).fold(0, add));
        // A.3: the slot's two products are a (296 + S) and a (941781 + S + 13 - S'), for the sums S of bits 13 to 22 and S' below.
        let scale = mul(gap[2 * slot], inverse(moved_top));
        mul(scale, sub(moved_top, moved_low)) == gap[2 * slot + 1]
            && mul(mul(scale, scale), mul(296 + top, 941794 + top - low)) == side.sums[2][slot]
    };
    match key_by_test(&shown.responses, &shown.challenges[0].c, fits) {
        Some(s1) => world.judge(&sharing.key, &s1),
        None => world.outcome(&format!("no key, with {} members on the false view", here.len())),
    }
}

/// Copies after the lock, and another message for the other side.
fn two_messages(cast: Cast) -> String {
    let (mut world, _, sharing, task, processes) = cast.start();
    let mut side = Side::open(&mut world, &task, processes).unwrap();
    assert_eq!(side.lock(&mut world), cast.m);
    let others = cast.others(&mut world, &mut side.processes);
    let mut other = side.fork(others, &[]);
    match (side.sign(&mut world, b"", b"first"), other.sign(&mut world, b"", b"second")) {
        (Some(one), Some(two)) => {
            let s1 = key_from_two(&one.responses, &one.challenges[0].c, &two.responses, &two.challenges[0].c);
            world.judge(&sharing.key, &s1)
        }
        (None, None) => world.outcome("no response"),
        _ => world.outcome("one response"),
    }
}

/// All show their ends. Then the other side votes, and the first side locks. It gives the seeds that are known.
fn votes(cast: Cast, world: &mut World, task: &Task, processes: Vec<Process>) -> (Side, Vec<(u32, Seed)>) {
    let mut side = Side::open(world, task, processes).unwrap();
    side.multiply(world, |_, _| {});
    assert_eq!(side.echo(world), cast.m);
    let others = cast.others(world, &mut side.processes);
    let mut other = side.fork(others, &[]);
    let mut seeds: Vec<_> =
        numbers(cast.c).into_iter().map(|j| (j, *world.inside(other.process(j)).seed)).collect();
    let cast_votes = other.vote(world);
    seeds.extend(other.disclose(world, &cast_votes).into_iter().filter(|seed| seed.0 as usize > cast.c));
    side.relay(world, END_VALUES).unwrap();
    (side, seeds)
}

/// One twin discloses beside all others. Its seed gives the keys of the tags that the locked twin expects, if they
/// come from the batch, and all seeds give its point of the nonce.
fn twin_discloses(cast: Cast) -> String {
    let Cast { m, f, c, .. } = cast;
    let (mut world, record, sharing, task, processes) = cast.start();
    let (mut side, seeds) = votes(cast, &mut world, &task, processes);
    assert!(seeds.len() == m && side.replies_of(DONE).len() == c + 1, "all seeds show, and the twin locks");
    let (all, twin, session) = (numbers(m), c as u32 + 1, side.batch.shape.session);
    let ready = |j: u32| {
        let points: Vec<_> = seeds.iter().map(|(i, seed)| Shares(side.batch.dealt(*i, seed, j))).collect();
        in_clear(&task, &extract(&all, &points, f, side.batch.shape.len).0[CHECK_VALUES..], &side.sums)
    };
    let (digits, xi) =
        (all.iter().map(|&j| (j, finish::digits(&ready(j)).0.clone())).collect::<Vec<_>>(), ready(twin).xi);
    let mut key = |j: u32| match j < twin {
        true => world.inside(side.process(j)).links.sending[place(&all, twin)],
        false => hash::tag_key(&hash::dealt_key(&seeds[c].1, &session, twin, j), &session, twin, j),
    };
    let keys: Vec<_> = all.iter().filter(|&&j| j != twin).map(|&j| (j, key(j))).collect();
    let tags = |kind, view, body: &dyn Fn(u32) -> [u8; 64]| {
        let mut out = Vec::new();
        put_parties(&mut out, &keys.iter().map(|key| key.0).collect::<Vec<_>>());
        let tag = |(j, key): &(u32, Seed)| {
            hash::tag(key, &session, *j, twin, &Topic { kind, session, view }.on(&body(*j)))
        };
        out.extend(keys.iter().flat_map(tag));
        out
    };
    side.ask_to_sign(&mut world, b"", b"approved");
    let echo = tags(ON_USE, side.view, &|_| [0; 64]);
    let number = side.process(twin).next;
    if world.send(side.process(twin), ECHOED, &echo).is_none() {
        assert_eq!(world.step(side.process(twin), &frame(number, ECHOED, &echo)).unwrap()[0], LACK);
        return world.outcome("the echo of the use does not close");
    }
    let base: Vec<_> = digits.iter().filter(|v| v.0 != twin).take(f).cloned().collect();
    let mut opening = side.opening(&base, &Vec::new(), twin);
    opening.pop();
    let view = hash::view(&side.view, ECHOED, &[]);
    opening.extend(tags(ON_FIRST, view, &|j| digest(OF_BODY, &packed(&digits[j as usize - 1].1))));
    let reply = world.send(side.process(twin), OPENED, &opening).unwrap();
    let challenge = finish::challenge(&side.mu, &side.d[0], &at(0, &digits[..f + 1]));
    let psi = unpack(&reply, 1, RESPONSE_VALUES).unwrap();
    let share = divide(&minus(&psi[..1280], &xi.0), &challenge.c, 8);
    if c < f {
        return world.outcome(if world.is_share(&record, twin, &share) { "share" } else { "no share" });
    }
    let own = |j| (j, world.own(&record, j).0.share.as_ref().unwrap().s1.0.clone());
    let shares: Vec<_> = numbers(c).into_iter().map(own).chain([(twin, share)]).collect();
    world.judge(&sharing.key, &at(0, &shares))
}

/// The disclosed dealings leave few dealers unknown, so the values of a row meet relations, and their opened squares
/// leave one choice of signs.
fn votes_beside_a_use(cast: Cast) -> String {
    let (mut world, _, sharing, task, processes) = cast.start();
    let (mut side, seeds) = votes(cast, &mut world, &task, processes);
    let Some(shown) = side.sign(&mut world, b"", b"approved") else { return world.outcome("no response") };
    let (width, bits) = (cast.m - cast.f, 23 * SLOTS);
    let hidden: Vec<_> =
        numbers(cast.m).into_iter().filter(|&j| seeds.iter().all(|seed| seed.0 != j)).collect();
    if hidden.len() >= width {
        return world.outcome("no disclosure");
    }
    let (from, points): (Vec<_>, Vec<_>) =
        seeds.iter().map(|(i, seed)| (*i, Shares(side.batch.dealt(*i, seed, 0)))).unzip();
    let known = |t: usize, g: usize| {
        (0..from.len()).fold(0, |s, k| add(s, mul(pow(from[k], g as u32), points[k].0[t])))
    };
    // The coefficients of X^k times the product of X - j over the hidden dealers j remove their terms.
    let mut vanishing = vec![1];
    for &j in &hidden {
        vanishing = minus(
            &[&[0], &vanishing[..]].concat(),
            &vanishing.iter().map(|&v| mul(j, v)).chain([0]).collect::<Vec<_>>(),
        );
    }
    let shifted = |k: usize| [vec![0; k], vanishing.clone(), vec![0; width - k - vanishing.len()]].concat();
    let (root, mut bit) = (roots(&side.sums[0], bits + width), vec![None; bits + width]);
    assert!(root[..bits + width].iter().all(|&s| s != 0));
    for t in CHECK_VALUES.div_ceil(width)..(CHECK_VALUES + bits).div_ceil(width) {
        let relation = |k| {
            let mut row = shifted(k);
            row.push((0..width).fold(0, |sum, g| add(sum, mul(row[g], known(t, g)))));
            row
        };
        let first = t * width - CHECK_VALUES;
        let relations: Vec<_> = (0..width - hidden.len()).map(relation).collect();
        if let [choice] = signs(&root[first..first + width], &relations)[..] {
            (0..width).for_each(|g| bit[first + g] = Some(choice >> g & 1));
        }
    }
    let kept: Vec<_> = (0..SLOTS).filter(|&s| is_non_residue(side.sums[2][s])).collect();
    let fits = |j: usize, xi: u32| (0..23).all(|i| bit[23 * kept[j] + i].is_none_or(|b| b == xi >> i & 1));
    match key_by_test(&shown.responses, &shown.challenges[0].c, fits) {
        Some(s1) => world.judge(&sharing.key, &s1),
        None => world.outcome("no key"),
    }
}

/// Runs a play with quorums for the lock, a use and votes, under these further switches.
fn row(
    name: &str,
    cast: Cast,
    h: [usize; 3],
    on: &[Switch],
    wins: bool,
    play: impl Fn(Cast) -> String + Sync,
) {
    let mut setting = vec![(LockQuorum, h[0]), (UseQuorum, h[1]), (VoteQuorum, h[2])];
    setting.extend(on.iter().map(|&switch| (switch, 1)));
    let outcome = under(&setting, || play(cast));
    let Cast { m, t, f, c, e, g } = cast;
    line("copies", &format!("{name}; m {m}, T {t}, f {f}; quorums {h:?}; c {c}, e {e}, moved {g}"), &outcome);
    assert_eq!(outcome.starts_with("forgery") || outcome.starts_with("share"), wins);
}

fn seven(c: usize, e: usize, g: usize) -> Cast {
    Cast { m: 7, t: 5, f: 2, c, e, g }
}

#[test]
fn a_twin_discloses() {
    let (three, five) =
        (Cast { m: 3, t: 3, f: 1, c: 1, e: 1, g: 1 }, Cast { m: 5, t: 5, f: 2, c: 0, e: 1, g: 4 });
    for (cast, h) in [(three, 3), (five, 5), (seven(0, 1, 6), 5), (seven(2, 1, 4), 6), (seven(2, 1, 4), 7)] {
        row("twin, tags of the specification", cast, [h; 3], &[], true, twin_discloses);
        row("twin, link tags", cast, [h; 3], &[LinkTags], false, twin_discloses);
    }
}

#[test]
fn split_views() {
    let four = |c, e| Cast { m: 4, t: 3, f: 1, c, e, g: 1 };
    for (cast, h, wins) in [
        (four(1, 1), [3; 3], true),
        (four(0, 2), [3; 3], true),
        (four(0, 1), [3; 3], false),
        (Cast { g: 2, ..four(0, 1) }, [3; 3], false),
        (four(1, 1), [4; 3], false),
        (seven(2, 2, 1), [6; 3], true),
        (seven(2, 3, 0), [7, 6, 6], true),
        (seven(2, 2, 1), [7, 6, 6], false),
        (seven(2, 2, 0), [7, 6, 6], false),
    ] {
        row("split", cast, h, &[LinkTags], wins, |cast| split(cast, 0, false));
    }
}

#[test]
fn split_views_under_seals() {
    for (cast, h, wins) in [
        (seven(2, 3, 1), 6, true),
        (seven(2, 2, 1), 6, false),
        (seven(2, 3, 0), 7, false),
        (seven(2, 4, 0), 7, false),
    ] {
        row("split, sealed", cast, [h; 3], &[LinkTags, Sealed], wins, |cast| split(cast, h, false));
    }
    let play = |cast| split(cast, 7, true);
    row(
        "five groups, seal with no group",
        seven(2, 4, 0),
        [7; 3],
        &[LinkTags, Sealed, SealGroup],
        true,
        play,
    );
    row("five groups, sealed", seven(2, 4, 0), [7; 3], &[LinkTags, Sealed], false, play);
}

#[test]
fn two_messages_on_one_nonce() {
    for (cast, h, wins) in [
        (seven(2, 1, 2), 5, true),
        (seven(0, 3, 2), 5, true),
        (seven(2, 3, 1), 6, true),
        (seven(2, 1, 2), 6, false),
        (seven(2, 2, 1), 6, false),
    ] {
        row("two messages", cast, [7, h, 6], &[LinkTags], wins, two_messages);
    }
}

#[test]
fn votes_and_a_use() {
    row("votes beside a use", seven(2, 2, 1), [7, 6, 5], &[LinkTags], true, votes_beside_a_use);
    row("votes beside a use", seven(2, 2, 1), [7, 6, 6], &[LinkTags], false, votes_beside_a_use);
}
