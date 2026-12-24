//! The index first: signing, a twin for each rule, refusals and changed messages.
mod common;
#[path = "common/hand.rs"]
#[allow(dead_code)]
mod hand;

use common::{Fail, World};
use frazil::Abort::{self, Malformed, Order, Test, Used};
use frazil::coordinator::{Turn, entry};
use frazil::items::Order as Body;
use frazil::levers::INDEX;
use frazil::profile::Form::{self, Three, Two};
use frazil::profile::Profile;
use frazil::sources::{self, Want};
use frazil::view::{self, CLOSE, INDEX_LIST, LIST, RESPOND, SHOW, SPEND};
use frazil::{Announcement, Approval, rule};
use hand::{FIRST, Hand, Run, solve, weight};
use harness::meter::Phase::Online;
use harness::{Meter, seed::Seeds};
use mldsa::ring;
use seed_engine::hash::Digest;
use seed_engine::k::K;
use seed_engine::keys::Long;
use seed_engine::program::members;
use seed_engine::{Set, fq, wire};

/// The signers with the holder that was absent at first.
const LATER: Set = 0b1011;

fn row(form: Form, (t, n, f): (usize, usize, usize)) -> Profile {
    Profile::row(form, t, n, f).unwrap().with_levers(INDEX)
}

/// Attempts, rounds and bytes of the busiest signer after the message, for a signature.
fn signs(mut w: World, count: usize, index: &dyn Fn(usize) -> bool) -> [f64; 3] {
    let mut m = Meter::new(w.p.n);
    w.last = 12;
    for i in 0..count {
        w.coordinator.index_first(index(i)).unwrap();
        w.sign(&mut m, w.signers(i), b"ctx", &[i as u8]).unwrap();
    }
    let (online, spent) = (m.of(Online), w.coordinator.counts.spent[0]);
    [spent, online.rounds, *online.sent.iter().max().unwrap()].map(|x| x as f64 / count as f64)
}

#[test]
fn lists_of_both_forms_sign() {
    for (form, ahead) in [(Three, 0), (Three, 1), (Two, 0)] {
        let world = || {
            let mut w = World::ideal(&row(form, (3, 4, 1)), Seeds::Run(1), 0);
            w.pace(1 + (form == Two) as usize, ahead);
            w
        };
        let (first, whole) = (signs(world(), 60, &|_| true), signs(world(), 60, &|_| false));
        println!("{form:?} {ahead}: {first:?} {whole:?}");
        assert!(first[0] < 2.6 && first[1] > whole[1] + 0.5 && first[2] < whole[2] - 500.0);
        signs(world(), 12, &|i| i % 2 == 0);
        for (cell, long) in [((3, 3, 1), Long::Aes), ((5, 7, 2), Long::Keccak)] {
            let mut w = World::dealt(&row(form, cell), long, Seeds::Run(2)).small(4);
            w.short = true;
            w.pace(2, 2 * ahead);
            signs(w, 4, &|i| i != 2);
        }
    }
}

fn twins(rule: u64, what: usize, play: impl Fn(u64) -> usize) {
    assert_eq!((play(0), play(rule)), (0, what));
}

fn among_four(form: Form, rules: u64, seed: u8) -> Hand {
    let mut h = Hand::new(row(form, (3, 4, 1)), rules, seed).unwrap();
    h.index = Some(1);
    h
}

/// Opens the first parts of the next position, and gives whether the zero bytes show, with the chains that covered them.
fn open(h: &Hand, run: &mut Run) -> (bool, Vec<Digest>) {
    let (i, all) = (run.opened.len(), members(run.signers));
    for (&g, key) in all.iter().zip(run.bodies[i].keepers.clone()) {
        run.chains[g] = view::kept(&run.chains[g], &key);
    }
    run.opened.push(h.unwrap(run, i));
    let ([reject, accept], before) = (h.offered(run, i).unwrap(), run.chains.clone());
    let zero = |(b, &j): (&Vec<u8>, &usize)| {
        let mut x = b[b.len() - 8..].to_vec();
        view::lock(&run.bodies[i].d.unwrap(), i, j, &accept[j], &mut x);
        x == [0; 8]
    };
    let passed = run.opened[i].iter().zip(&run.who).all(zero);
    for j in all {
        let len = if h.rules & rule::REJECT_KEY == 0 { reject[j].len() } else { 0 };
        run.chains[j] = view::rejected(&run.chains[j], &reject[j][..len]);
    }
    run.keys.push(if passed { accept } else { reject });
    run.z.push(None);
    (passed, before)
}

fn respond(h: &mut Hand, run: &Run, (i, j): (usize, usize), key: &[u8]) -> Result<Vec<u8>, Abort> {
    let message = h.entry(RESPOND, run, &[&[i as u8], key].concat());
    h.parties[j].sign(None, &message)
}

/// The point in a rest, under this chain or none.
fn point(
    h: &Hand,
    run: &Run,
    (i, j): (usize, usize),
    chain: Option<&Digest>,
    rest: &[u8],
    key: &[u8],
) -> Option<Vec<u32>> {
    let (d, mut whole) = (run.bodies[i].d.unwrap(), [&vec![0; h.each()], rest].concat());
    chain.inspect(|x| view::wrap(&d, i, x, &mut whole));
    view::lock(&d, i, j, key, &mut whole[h.each() - 8..]);
    wire::take_residues(&whole[h.each()..], h.p.bundles()).ok()
}

/// A list on these positions with all bodies sent and the first one opened.
fn played(
    h: &mut Hand,
    signers: Set,
    message: &[u8],
    positions: &[hand::Position],
) -> (Run, bool, Vec<Digest>) {
    let mut run = h.start(signers, message, positions).unwrap();
    h.finish(&mut run, 0).unwrap();
    let (passed, chains) = open(h, &mut run);
    (run, passed, chains)
}

/// Fresh lists of n positions until the first one has this outcome.
fn until(h: &mut Hand, want: bool, n: usize) -> (Run, Vec<Digest>) {
    for _ in 0..40 {
        let positions = h.prepare(n);
        let (run, passed, chains) = played(h, FIRST, b"first", &positions);
        if passed == want {
            return (run, chains);
        }
        h.close(&run);
    }
    panic!("no such list")
}

/// Respond at all signers, and the point of the released response at holder j.
fn released(h: &mut Hand, run: &Run, chains: &[Digest], j: usize) -> Vec<u32> {
    let mut out = vec![0; h.p.bundles()];
    for l in members(run.signers) {
        let (rest, chain) =
            (respond(h, run, (0, l), &run.keys[0][l]).unwrap(), h.rules & rule::REST_CHAIN == 0);
        let own = point(h, run, (0, l), chain.then_some(&chains[l]), &rest, &run.keys[0][l]).unwrap();
        let by = weight(run.signers, l, j as u32 + 1);
        out.iter_mut().zip(own).for_each(|(x, y)| *x = ring::add(*x, ring::mul(by, y)));
    }
    out
}

/// What two points of holder j on one attempt show of s_1, beside the points of the cheater.
fn equations(h: &Hand, j: usize, new: (&[u32], [i64; 256]), old: (&[u32], [i64; 256])) -> Vec<Vec<u32>> {
    let gap: [u32; 256] = core::array::from_fn(|i| ring::from_signed((new.1[i] - old.1[i]) as i32));
    let (own, mut part) = (h.parties[0].secrets().0.points().0, vec![vec![0; 261]; 128]);
    for (t, l) in (0..640).map(|t| (t % 128, t / 128)) {
        part[t][256 + l] = ring::sub(new.0[128 * l + t], old.0[128 * l + t]);
    }
    for lane in 0..2 {
        // The points of a lane have degree 1, the key at -(lane + 1) and the cheater's point at 1.
        let by = ring::mul(view::lane_weight(&h.p, lane, j), fq::inverse(lane as u32 + 2));
        let (key, known) = (ring::sub(0, ring::mul(by, j as u32)), ring::mul(by, (j + 2 + lane) as u32));
        for (t, k) in (0..128 * 256).map(|i| (i / 256, i % 256)) {
            let i = 2 * t + lane;
            let turned = if i >= k { gap[i - k] } else { ring::sub(0, gap[256 + i - k]) };
            part[t][k] = ring::add(part[t][k], ring::mul(key, turned));
            for l in 0..5 {
                let term = ring::mul(known, ring::mul(turned, own[lane][256 * l + k]));
                part[t][256 + l] = ring::sub(part[t][256 + l], term);
            }
        }
    }
    part
}

/// The coefficients of s_1 that two sets of equations give, read with a chain or with none.
fn found(h: &Hand, rows: [Vec<Vec<u32>>; 2]) -> usize {
    let one = |rows: Vec<Vec<u32>>| {
        let x = if rows.len() == 256 { solve(rows) } else { vec![vec![1 << 22; 261]; 256] };
        (0..1280).filter(|i| ring::centre(x[i % 256][256 + i / 256]) == h.s[*i]).count()
    };
    rows.map(one).into_iter().max().unwrap()
}

/// An answered attempt is listed at the absent holder on a false coin, which is shown the key that the bundles gave.
#[test]
fn the_rest_of_an_absent_holder_stays_shut() {
    twins(rule::REST_CHAIN, 1280, |rules| {
        let (mut h, mut rows) = (among_four(Two, rules, 1), [Vec::new(), Vec::new()]);
        for _ in 0..2 {
            let (run, chains) = until(&mut h, true, 1);
            let (old, coin, key) = (released(&mut h, &run, &chains, 3), h.coin(), &run.keys[0][3]);
            let mut late = h.start_at(LATER, 0b1000, b"second", coin, &run.positions).unwrap();
            assert!(h.step(&mut late, 1, None));
            let rest = respond(&mut h, &late, (0, 3), key).unwrap();
            let (c, d) = (h.pick(&late, 0).unwrap().pick.c, h.pick(&run, 0).unwrap().pick.c);
            for (k, chain) in [None, Some(&late.chains[3])].into_iter().enumerate() {
                let new = point(&h, &late, (0, 3), chain, &rest, key);
                rows[k].extend(new.map_or(Vec::new(), |x| equations(&h, 3, (&x, c), (&old, d))));
            }
        }
        found(&h, rows)
    });
}

/// On true coins the first position passes, one signer frees the second attempt, and it passes in another list. The
/// signer that was never shown its key then responds at the dead position.
#[test]
fn the_rest_at_a_dead_position_stays_shut() {
    for rule in [rule::REST_CHAIN, rule::REJECT_KEY] {
        twins(rule, 1280, |rules| {
            let (mut h, mut rows, mut done) = (among_four(Two, rules, 2), [Vec::new(), Vec::new()], 0);
            while done < 2 && h.held.len() < 200 {
                let (dead, _) = until(&mut h, true, 2);
                respond(&mut h, &dead, (0, 1), &dead.keys[0][1]).unwrap();
                let (other, passed, chains) = played(&mut h, LATER, b"second", &dead.positions[1..]);
                if passed {
                    let (old, key) = (released(&mut h, &other, &chains, 2), &other.keys[0][2]);
                    let rest = respond(&mut h, &dead, (1, 2), key).unwrap();
                    let (c, d) = (h.pick(&dead, 1).unwrap().pick.c, h.pick(&other, 0).unwrap().pick.c);
                    for (k, chain) in [None, Some(&dead.chains[2])].into_iter().enumerate() {
                        let new = point(&h, &dead, (1, 2), chain, &rest, key);
                        rows[k].extend(new.map_or(Vec::new(), |x| equations(&h, 2, (&x, c), (&old, d))));
                    }
                    done += 1;
                }
                h.close(&dead);
                h.close(&other);
            }
            found(&h, rows)
        });
    }
}

#[test]
fn a_list_in_two_forms_opens_no_coin() {
    for form in [Three, Two] {
        twins(rule::FORM, 1, |rules| {
            let mut h = among_four(form, rules, 3);
            let (positions, coin, e) = (h.prepare(1), h.coin(), h.p.small());
            let (rid, mut sum, mut truth) =
                (h.parties[0].attempt(&positions[0].0).unwrap().0, K::ZERO, K::ZERO);
            for j in 0..3 {
                let want = Want { block: sources::coin(coin.index), slot: 0, owner: 0 };
                let own = sources::expand(h.parties[j].secrets().1, &rid, &[want], &[]).k[0];
                truth = truth.plus(&own.times(&K::embed(e, e.lagrange_at(FIRST, j, 0))));
                h.index = Some((j != 1) as u8);
                let run = h.start_at(FIRST, 1 << j, b"first", coin, &positions).unwrap();
                sum = sum.plus(&K::decode(&run.kappa[..32]));
            }
            (sum == truth) as usize
        });
    }
}

#[test]
fn the_zero_bytes_tell_the_verdict() {
    for form in [Three, Two] {
        let spent = |rules| {
            let (mut w, mut m) =
                (World::ideal(&row(form, (3, 4, 1)), Seeds::Run(4), rules).index_first(), Meter::new(4));
            let mut refused = 0;
            w.last = 40;
            for i in 0..20 {
                while let Err(why) = w.sign(&mut m, w.signers(i), b"", &[i as u8]) {
                    assert!(matches!(why, Fail::Party(..)) && refused < 99);
                    refused += 1;
                }
            }
            (refused, w.coordinator.counts.spent[0] / 20)
        };
        let (all, none) = (spent(0), spent(rule::ZEROS));
        assert!(all.0 == 0 && all.1 < 3 && none.0 > 4 && none.1 >= 3, "{all:?} {none:?}");
    }
}

#[test]
fn a_list_responds_once() {
    twins(rule::FORGET, 1280, |rules| {
        let mut h = among_four(Two, rules, 5);
        while h.held.len() < 200 {
            h.index = Some(1);
            let (run, chains) = until(&mut h, true, 2);
            released(&mut h, &run, &chains, 0);
            h.index = Some(0);
            let (second, out) = h.play(FIRST, b"other", &run.positions[1..], 1).unwrap();
            if out == [Some(true)] {
                for j in 1..3 {
                    let want = if rules == 0 { Err(Used) } else { Ok(Vec::new()) };
                    assert_eq!(respond(&mut h, &run, (0, j), &run.keys[0][j]), want);
                }
                return h.again(&second, 0);
            }
        }
        1
    });
}

#[test]
fn a_key_without_the_lever_knows_neither_entry() {
    for (form, levers) in [(Three, 0), (Two, 0), (Three, INDEX), (Two, INDEX)] {
        let mut h = Hand::new(row(form, (3, 4, 1)).with_levers(levers), 0, 6).unwrap();
        h.index = (levers != 0).then_some(0);
        let (run, positions, coin) = (h.until(&[true], 1), h.prepare(1), h.coin());
        let (before, mut list) = (h.parties[1].held(), h.list(FIRST, &coin, &positions));
        list[0] = INDEX_LIST;
        let started = h.parties[1].sign(Approval::new(&h.group, FIRST, b"", b"m"), &list).map(|x| x.len());
        assert_eq!(started, if levers == 0 { Err(Malformed) } else { Ok(64) });
        assert_eq!(h.parties[1].held() == before, levers == 0);
        // A list that sent whole bodies has no rest. Under the lever the entry closes it and frees nothing.
        assert_eq!(respond(&mut h, &run, (0, 2), &run.keys[0][2]), Err(Malformed));
        assert_eq!(h.parties[2].held()[3], (levers == 0) as usize);
        let mut w = World::ideal(&h.p, Seeds::Run(1), 0);
        assert_eq!(w.coordinator.index_first(true), if levers == 0 { Err(Order) } else { Ok(()) });
    }
}

#[test]
fn the_list_keeps_the_rules_of_a_list() {
    for form in [Three, Two] {
        let mut h = among_four(form, 0, 7);
        let (positions, coin, group) = (h.prepare(3), h.coin(), h.group.clone());
        let (list, ok) = (h.list(FIRST, &coin, &positions[..2]), || Approval::new(&group, FIRST, b"", b"m"));
        let (before, told) = (h.parties[1].held(), Announcement::new(&group, FIRST, b"", b"m").unwrap());
        assert_eq!(h.parties[1].sign(None, &list), Err(Order));
        assert_eq!(h.parties[1].announce(told, &list), Err(Order));
        assert_eq!(h.parties[1].sign(Approval::new(&group, LATER, b"", b"m"), &list), Err(Order));
        assert_eq!(h.parties[1].sign(ok(), &list[..list.len() - 1]), Err(Malformed));
        assert_eq!(h.parties[1].salt(&[1; 64], &list), Err(Malformed));
        assert_eq!(h.parties[1].held(), before);
        // A second List on the coin closes the first, in either form and with or with no approval.
        for (j, kind, approved) in [(1, INDEX_LIST, true), (2, LIST, true), (3, INDEX_LIST, false)] {
            let signers = if j == 3 { LATER } else { FIRST };
            let (ok, mut again) =
                (|| Approval::new(&group, signers, b"", b"m"), h.list(signers, &coin, &positions[2..]));
            let list = h.list(signers, &coin, &positions[..2]);
            assert!(h.parties[j].sign(ok(), &list).is_ok());
            again[0] = kind;
            let refused = h.parties[j].sign(ok().filter(|_| approved), &again);
            assert_eq!(refused, Err(if approved { Used } else { Order }));
            assert_eq!((h.parties[j].held()[0], h.parties[j].held()[3]), (before[0] - 2, 0));
        }
    }
}

#[test]
fn only_the_own_accept_key_brings_the_rest() {
    for form in [Three, Two] {
        let len = wire::bytes(640, 23);
        // Each case: the entry for holder 1, the answer, and the attempts and lists that it holds after it.
        for case in 0..11 {
            let mut h = among_four(form, 0, 8);
            let (run, _) = until(&mut h, case != 5, 3);
            let (key, held) = (run.keys[0][1].clone(), h.parties[1].held());
            let with = |i: u8, key: &[u8]| entry(RESPOND, &run.coin, &[&[i], key]);
            let (good, mut other) = (with(0, &key), key.clone());
            *other.last_mut().unwrap() ^= 1;
            let spend = entry(SPEND, &run.positions[2].0, &[&[0]]);
            let (message, end, freed, open) = match case {
                0 => (good.clone(), Ok(len), 2, 0),
                1 => (good[..10].to_vec(), Err(Malformed), 3, 1),
                2 => (good[..good.len() - 1].to_vec(), Err(Malformed), 0, 0),
                3 => ([&good[..], &h.entry(CLOSE, &run, &[])].concat(), Err(Malformed), 0, 0),
                4 => (with(0, &other), Err(Test), 0, 0),
                5 => (good.clone(), Err(Test), 0, 0),
                6 => (with(1, &key), Err(Test), 0, 0),
                7 => (with(3, &key), Err(Test), 0, 0),
                8 => (with(0, &run.keys[0][2]), Err(Test), 0, 0),
                9 => ([&spend[..], &good].concat(), Err(Used), 0, 0),
                _ => (h.entry(SHOW, &run, &[&[0], &key[..]].concat()), Ok(0), 2, 0),
            };
            assert_eq!(h.parties[1].sign(None, &message).map(|x| x.len()), end, "{case}");
            let now = h.parties[1].held();
            assert_eq!((now[0], now[3]), (held[0] - 3 + freed, open), "{case}");
            let again = h.parties[1].sign(None, &good).map(|x| x.len());
            assert_eq!(again, if open == 1 { Ok(len) } else { Err(Used) }, "{case}");
            assert_eq!(h.parties[2].salt(&[1; 64], &with(0, &run.keys[0][2])), Err(Malformed));
        }
    }
}

/// Runs a list up to Respond, with a change to the answers of each round, and gives the turn that follows, or Respond
/// itself if it is lost.
fn up_to(w: &mut World, lost: bool, mut change: impl FnMut(&[u8], &mut [Vec<u8>])) -> Result<Turn, Abort> {
    let (group, mut turn) = (w.parties[0].group().clone(), w.coordinator.begin(FIRST, b"", b"m")?);
    loop {
        let (Turn::List(out) | Turn::Step(out)) = &turn else { return Ok(turn) };
        if lost && out[0][0] == RESPOND {
            return Ok(turn);
        }
        let answer = |j: usize| w.parties[j].sign(Approval::new(&group, FIRST, b"", b"m"), &out[j]).unwrap();
        let (mut answers, last): (Vec<_>, _) = ((0..3).map(answer).collect(), out[0].clone());
        change(&last, &mut answers);
        turn = w.coordinator.round(&answers)?;
        if last[0] == RESPOND {
            return Ok(turn);
        }
    }
}

#[test]
fn the_coordinator_reads_each_place() {
    for (form, j) in [Three, Two].into_iter().flat_map(|x| (0..3).map(move |j| (x, j))) {
        let world = || {
            let mut w = World::ideal(&row(form, (3, 4, 1)), Seeds::Run(9), 0).index_first().small(9);
            w.pace(1, 0);
            let order =
                Body { attempts: 9, kits: 18 * (form == Three) as usize, coins: 3, short: false, turn: 0 };
            w.batch(&mut Meter::new(4), &order).unwrap();
            w
        };
        let (mut w, head) = (world(), view::head_bytes(&row(form, (3, 4, 1)), 8));
        assert!(matches!(up_to(&mut w, false, |_, _| {}), Ok(Turn::Signed(_))));
        let (passed, free) = (w.coordinator.counts.tested, w.coordinator.free()[0]);
        assert!(free == 9 - passed as usize && w.coordinator.ask()[j].is_empty());
        assert!(w.coordinator.counts.passed == 1 && w.coordinator.resume().err() == Some(Order));
        // A term for the key of a keeper lies out of range.
        let high = |_: &[u8], x: &mut [Vec<u8>]| x[j].iter_mut().skip(96).take(37).for_each(|b| *b = 255);
        assert!(form == Two || up_to(&mut world(), false, high).err() == Some(Malformed));
        // One changed zero byte hides the pass.
        for at in [1, 8] {
            let (mut w, mut asked) = (world(), false);
            let mut change = |last: &[u8], x: &mut [Vec<u8>]| {
                let len = x[j].len();
                asked |= last[0] == RESPOND;
                if len >= head {
                    x[j][len - at] ^= 1;
                }
            };
            let end = up_to(&mut w, false, &mut change);
            assert!(!asked && !matches!(end, Ok(Turn::Signed(_))) && w.coordinator.counts.passed == 0);
        }
        // After a rest of another length or a lost Respond the keys are shown, so both sides free the same attempts.
        for lost in [false, true] {
            let mut w = world();
            let end =
                up_to(&mut w, lost, |last, x| x[j].truncate(x[j].len() - (last[0] == RESPOND) as usize));
            assert_eq!(end.err(), (!lost).then_some(Malformed));
            w.coordinator.abandon();
            assert_eq!((w.coordinator.free()[0], w.batches), (free, 1));
            assert!(w.sign(&mut Meter::new(4), FIRST, b"", b"next").is_ok() && w.batches == 1);
        }
        // A false point costs the attempt, and a new list follows.
        let mut w = world();
        let end = up_to(&mut w, false, |last, x| x[j][2] ^= 16 * (last[0] == RESPOND) as u8);
        let Ok(Turn::List(next)) = end else { panic!("a list") };
        assert!(next[j][0] == INDEX_LIST && next[j][14] as usize == free);
    }
}

/// A signer that was absent for long takes List, Step and Respond, each behind a part of its debt.
#[test]
fn respond_follows_a_part_of_a_long_debt() {
    for form in [Three, Two] {
        let mut w = World::ideal(&row(form, (3, 4, 1)), Seeds::Run(5), 0).small(1).index_first();
        let order = Body { attempts: 1, kits: (form == Three) as usize, coins: 1, short: false, turn: 0 };
        let made = frazil::ideal::batch(w.ideal.as_ref().unwrap(), &w.secret, order, &[1; 64], &[2; 64]).0;
        let sent: Vec<_> = w.parties.iter_mut().zip(made).map(|(p, x)| p.hold(x, &[3; 48])).collect();
        for i in 0..12_000u64 {
            w.coordinator
                .hold(&seed_engine::hash::digest("batch", &[&i.to_le_bytes()]), &order, &sent)
                .unwrap();
            w.coordinator.begin(FIRST, b"", b"m").unwrap();
            w.coordinator.abandon();
        }
        w.size = 9;
        w.sign(&mut Meter::new(4), LATER, b"", b"m").unwrap();
        assert_eq!(w.coordinator.ask()[(LATER & !FIRST).trailing_zeros() as usize].len(), 12 * 1024);
    }
}
