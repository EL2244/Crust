//! The MAC on each body of the exchange, and the pad that reads the run so far. The dealer is corrupt and runs the
//! network. It cannot read the bodies, but it knows their layout, and it sees how far an exchange runs. r is the
//! index of piece C plus one, which it lacks. A place is a bit of an index, and a coordinate is one of the 1280
//! values of a nonce.
use attacks_nunatak::dealing::{self, Coins, Dealer, Dealing, bit};
use attacks_nunatak::group::{Host, ROLES, batch, generated};
use attacks_nunatak::insider::Insider;
use attacks_nunatak::report;
use harness::seed::Seeds;
use nunatak::adder::{Proof, Shares};
use nunatak::engine::{self, Plan};
use nunatak::field::{Field, Gf256};
use nunatak::hash;
use nunatak::proof::Shape;
use rayon::prelude::*;
use std::collections::BTreeMap;

/// The opening at place 10, whose half leads the fifth body of E1.
const OPENING: usize = 7;

/// By how much the pair of V2 moves if one factor flips, or one linear part.
fn moved(shape: &Shape, coins: &Coins, slot: Option<usize>, relation: Option<usize>) -> (Gf256, Gf256) {
    let levels: Vec<Vec<u8>> = dealing::level_bytes(shape).into_iter().map(|n| vec![0; n]).collect();
    let pair = |slot: Option<usize>, relation: Option<usize>| {
        let (mut v, mut l2) = (vec![0; 16 * shape.slots()], vec![0; 16 * shape.relations()]);
        slot.into_iter().for_each(|s| v[s] = 1);
        relation.into_iter().for_each(|j| l2[j] = 1);
        dealing::second_pair(shape, (&v, &l2), coins, &levels, hash::stream(&[0; 32], &[0; 64], b"any", 0))
    };
    let (with, without) = (pair(slot, relation), pair(None, None));
    (with.0.sub(without.0), with.1.sub(without.1))
}

/// The runs by whether the guess was right, as the judge finds it, and by the number of messages before the stop.
fn table(stops: impl Iterator<Item = (bool, usize)>) -> String {
    let mut counts = BTreeMap::new();
    stops.for_each(|(right, sent)| {
        *counts.entry((if right { "right" } else { "wrong" }, sent)).or_insert(0) += 1
    });
    let line = |((guess, sent), runs)| format!("{runs} {guess} guesses stop after {sent} messages");
    counts.into_iter().map(line).collect::<Vec<String>>().join(", ")
}

/// The exchange between the honest signers, with one message changed on its way. It gives the messages delivered.
fn delivered(hosts: &mut [Host], message: &[u8], at: usize, change: impl Fn(&mut Vec<u8>)) -> usize {
    let (mut next, mut sent) = (hosts[0].party.dealt(message).map(Some), 0);
    while let Ok(Some(mut body)) = next {
        if sent == at {
            change(&mut body);
        }
        next = hosts[1 - sent % 2].party.exchange(&body);
        sent += 1;
    }
    hosts.iter_mut().for_each(|h| h.party.abandon());
    assert!(next.is_err() && hosts[0].party.ready(ROLES) + hosts[1].party.ready(ROLES) == 0);
    sent
}

/// The dealer flips one bit of the half that E1 sends at place 10. It has moved its final pairs so that the proof of
/// E2 passes, and the proof of E1 passes if r_10 has the value that it guesses. A coordinate has 40 factors and 16
/// relations in these proofs, and the first relation has 7 factors.
#[test]
fn one_flipped_bit_and_a_guess() {
    let seeds = Seeds::Fixed("attacks-nunatak/bodies");
    let shares = generated(seeds);
    let (mut hosts, d) = (Host::all(&shares, seeds), Insider::new(&shares[2]));
    let plan = Plan { roles: ROLES, fresh: 1, old: Vec::new(), attempts: vec![0] };
    let (shape, mut stops) = (dealing::shape(Proof::First, &plan), Vec::new());
    for run in 0..64 {
        let (at, guess) = (19 * run, run % 2);
        let begin = hosts[0].begin(plan.clone()).unwrap();
        let answer = hosts[1].join(ROLES, &begin).unwrap();
        let tagged = hosts[0].party.ask(&answer).unwrap();
        let (sid, keys) = (hash::sid(&tagged[..tagged.len() - 64]), [d.pair[ROLES.a()], d.pair[ROLES.b()]]);
        let (deal, (one, two)) =
            (Dealer::new(keys, &d.public.a, sid, &plan), engine::dealer(&d.keys(), &tagged).unwrap());
        let slot = at % 16 * shape.slots() + at / 16 * 40 + 7 + 2 * OPENING;
        let relation = at % 16 * shape.relations() + at / 16 * 16 + OPENING;
        let mut pairs = [deal.pair(true), deal.pair(false)];
        for (pair, first) in pairs.iter_mut().zip([true, false]) {
            pair.1 = pair.1.add(pair.0.mul(moved(&shape, &deal.coins(first), Some(slot), None).0));
        }
        for j in relation..=relation + guess {
            pairs[0].1 = pairs[0].1.sub(moved(&shape, &deal.coins(true), None, Some(j)).1);
        }
        let honest = [dealing::unseal(&keys[0], &sid, &one), dealing::unseal(&keys[1], &sid, &two)];
        let (digests, levels) = deal.prove();
        let message = deal.write([&honest[0], &honest[1]], &digests, &levels, pairs);
        let sent = delivered(&mut hosts, &message, OPENING + 1, |body| body[2 + at / 8] ^= 1 << (at % 8));
        let r = dealing::nonce_indices(&shares[0].keys()[ROLES.c()], &sid, &plan, true);
        stops.push((usize::from(bit(&r, 3 + OPENING, at)) == guess, sent));
    }
    report(
        "flipped bit",
        &table(stops.into_iter()),
        "21 right guesses stop after 9 messages, 43 wrong guesses stop after 9 messages",
    );
}

/// The half of E2 of the top bit at place 18 and coordinate c, given r_15 and the carry of a + r into place 15.
fn last_half(s: &Dealing, two: &Shares, c: usize, r: u8, carry: u8) -> u8 {
    let a = |i: usize| bit(&s.ia, i, c) ^ bit(&s.draw.carry, i, c) ^ bit(&two.a, i, c);
    let opened = carry ^ bit(&s.draw.mask, 15, c) ^ bit(&s.mask2, 15, c);
    let own = (r ^ opened) & bit(&two.a, 15, c) ^ r & bit(&s.mask2, 15, c) ^ bit(&two.masked, 15, c);
    let next = a(15) & r | carry & (a(15) | r);
    bit(&two.a, 18, c) ^ u8::from(a(16) == next && a(17) == next) & own
}

/// A coordinate c below 24, a value of r_15 and 24 bits, such that the halves at the first 24 coordinates equal these
/// bits nearly exactly when r_15 at c has this value. The carry is 1 with chance (a mod 2^15) / 2^15.
fn test_of_one_bit(s: &Dealing) -> Option<(usize, u8, [u8; 3])> {
    let (two, mut bits, mut sure, mut open) = (s.shares(false), [0; 3], 1.0, None);
    for c in 0..24 {
        let low =
            (0..15).map(|i| u32::from(bit(&s.ia, i, c) ^ bit(&s.draw.carry, i, c) ^ bit(&two.a, i, c)) << i);
        let p = f64::from(low.sum::<u32>()) / 32768.0;
        let one = |r| {
            f64::from(last_half(s, &two, c, r, 1)) * p + f64::from(last_half(s, &two, c, r, 0)) * (1.0 - p)
        };
        let (zero, unit) = (one(0), one(1));
        if open.is_none() && (zero - unit).abs() > 0.85 {
            (open, sure) = (Some((c, u8::from(unit < zero))), sure * (zero - unit).abs());
        } else {
            bits[c / 8] |= u8::from(zero + unit > 1.0) << (c % 8);
            sure *= 0.5 + (zero + unit - 1.0).abs() / 2.0;
        }
    }
    open.filter(|_| sure > 0.85).map(|(c, r)| (c, r, bits))
}

/// Message 15 is the body of E2 with its halves at places 17 and 18. The dealer changes the count of halves from 2 to
/// 1, adds its 24 bits to the start of the second half and cuts the body there, so E1 reads these three bytes as the
/// three last flags, and goes on only if they are zero. It sends the plan of E1 to E2 until the batch has such bits.
#[test]
fn a_cut_body_and_a_guess() {
    let runs = |name: &&'static str| {
        let seeds = Seeds::Fixed(name);
        let shares = generated(seeds);
        let (mut hosts, d) = (Host::all(&shares, seeds), Insider::new(&shares[2]));
        let plan = Plan { roles: ROLES, fresh: 1, old: Vec::new(), attempts: vec![0] };
        let (keys, mut plans, mut stops) = ([d.pair[ROLES.a()], d.pair[ROLES.b()]], 0, Vec::new());
        for _ in 0..16 {
            let begin = hosts[0].begin(plan.clone()).unwrap();
            let n1 = engine::read_begin(&begin).unwrap().1;
            let (answer, sid, (c, guess, bits)) = loop {
                let answer = hosts[1].join(ROLES, &begin).unwrap();
                let sid =
                    hash::sid(&engine::request(&d.public.tr, &plan, &n1, answer[..32].try_into().unwrap()));
                let nonce_side = Plan { attempts: Vec::new(), ..plan.clone() };
                plans += 1;
                if let Some(test) =
                    test_of_one_bit(&Dealer::new(keys, &d.public.a, sid, &nonce_side).sides[0])
                {
                    break (answer, sid, test);
                }
            };
            let (one, two) = engine::dealer(&d.keys(), &hosts[0].party.ask(&answer).unwrap()).unwrap();
            let sent = delivered(&mut hosts, &dealing::message(&one, &two), 15, |body| {
                body[1] ^= 3;
                (0..3).for_each(|i| body[2 + 160 + i] ^= bits[i]);
                body.truncate(2 + 160 + 3 + 32);
            });
            let r = dealing::nonce_indices(&shares[0].keys()[ROLES.c()], &sid, &plan, true);
            stops.push((bit(&r, 15, c) == guess, sent));
        }
        (plans, stops)
    };
    let names =
        ["attacks-nunatak/cut/0", "attacks-nunatak/cut/1", "attacks-nunatak/cut/2", "attacks-nunatak/cut/3"];
    let all: Vec<(usize, Vec<(bool, usize)>)> = names.par_iter().map(runs).collect();
    let plans: usize = all.iter().map(|a| a.0).sum();
    let outcome = format!("{plans} plans answered; {}", table(all.into_iter().flat_map(|a| a.1)));
    report(
        "cut body, 64 batches",
        &outcome,
        "119578 plans answered; 31 right guesses stop after 16 messages, 33 wrong guesses stop after 16 messages",
    );
}

/// E1 is copied at the start of a batch, and E2 runs once. The dealer feeds the copy the recorded bodies of E2 with
/// the half at place 9 flipped at each coordinate. The next half of E1 then moves by a_9 + r_9, where the dealer
/// knows the half a_9 of E1. It also feeds a second copy other digests, and compares the first halves as sent. This
/// half does not read the digests, so equal bytes show that a pad repeats, and nothing that the dealer lacks.
#[test]
fn a_copy_that_is_fed_other_bits() {
    let seeds = Seeds::Fixed("attacks-nunatak/bodies/copy");
    let shares = generated(seeds);
    let (mut hosts, d) = (Host::all(&shares, seeds), Insider::new(&shares[2]));
    let plan = Plan { roles: ROLES, fresh: 1, old: Vec::new(), attempts: vec![0] };
    let sent = batch(&mut hosts, plan.clone()).unwrap();
    let (sid, keys) = (hash::sid(&sent[2][..sent[2].len() - 64]), [d.pair[ROLES.a()], d.pair[ROLES.b()]]);
    let copy = |message: &[u8]| {
        let mut copy = Host::start(&shares[0], seeds);
        assert!(copy.begin(plan.clone()).unwrap() == sent[0] && copy.party.ask(&sent[1]).unwrap() == sent[2]);
        let first = copy.party.dealt(message).unwrap();
        (copy, first)
    };
    let gap = |a: &[u8], b: &[u8]| dealing::planes(&[(0..160).map(|i| a[i] ^ b[i]).collect()]);

    let mut fed = copy(&sent[3]).0;
    (0..3).for_each(|k| assert_eq!(fed.party.exchange(&sent[5 + 2 * k]), Ok(Some(sent[6 + 2 * k].clone()))));
    let mut body = sent[11].clone();
    body[2..162].iter_mut().for_each(|b| *b = !*b);
    let outcome = match fed.party.exchange(&body) {
        Err(why) => format!("the copy stops with {why:?}"),
        Ok(reply) => {
            let own = Dealer::new(keys, &d.public.a, sid, &plan).sides[0].shares(true).a;
            let moved = gap(&reply.unwrap()[2..], &sent[12][2..]);
            let r = dealing::nonce_indices(&shares[0].keys()[ROLES.c()], &sid, &plan, true);
            let right = (0..1280).filter(|&c| bit(&moved, 0, c) ^ bit(&own, 9, c) == bit(&r, 9, c)).count();
            format!("r_9 read right at {right} of 1280 coordinates")
        }
    };
    report("flipped halves", &outcome, "the copy stops with Mac");

    let (one, two) = dealing::parts(&sent[3]);
    let mut plain = dealing::unseal(&keys[0], &sid, one);
    plain[0] ^= 1;
    let first = copy(&dealing::message(&dealing::seal(&keys[0], &sid, &plain), two)).1;
    let moved = gap(&first[4 + two.len() + 98..], &sent[4][4 + two.len() + 98..]);
    let count: u32 = moved.data.iter().map(|w| w.count_ones()).sum();
    let outcome = format!("the first halves as sent differ in {count} of 1280 bits");
    report("other digests", &outcome, "the first halves as sent differ in 669 of 1280 bits");
}
