//! A corrupt dealer that runs the network deals false bits, and tries to pass its proof at two honest signers.
use attacks_nunatak::dealing::{self, Dealer, basis, bytes, chain, dot, first_pair, flip, point, shape};
use attacks_nunatak::group::{Host, ROLES, generated};
use attacks_nunatak::insider::Insider;
use attacks_nunatak::report;
use harness::seed::Seeds;
use nunatak::adder::{Planes, Proof};
use nunatak::engine::{self, Plan, Prepared};
use nunatak::field::{Field, Gf256};
use nunatak::hash::{self, Sid};
use nunatak::keygen::Share;
use nunatak::params::LANES;
use nunatak::proof;
use rayon::prelude::*;

fn plan() -> Plan {
    Plan { roles: ROLES, fresh: 1, old: Vec::new(), attempts: vec![0] }
}

/// The dealer's view of a tagged request, and the plain parts of its honest message.
fn dealing(d: &Insider, tagged: &[u8]) -> (Dealer, [Vec<u8>; 2]) {
    let (sid, keys) = (hash::sid(&tagged[..tagged.len() - 64]), [d.pair[ROLES.a()], d.pair[ROLES.b()]]);
    let (one, two) = engine::dealer(&d.keys(), tagged).unwrap();
    let plain = [dealing::unseal(&keys[0], &sid, &one), dealing::unseal(&keys[1], &sid, &two)];
    (Dealer::new(keys, &d.public.a, sid, &plan()), plain)
}

/// The judge: g and the masked w1 that E1 keeps after a message of the dealer.
fn kept(shares: &[Share], tagged: &[u8], message: &[u8]) -> Prepared {
    let (e1, e2, rq) = (Insider::new(&shares[0]), Insider::new(&shares[1]), &tagged[..tagged.len() - 64]);
    let ((plan, n1, n2), (one, two)) =
        (engine::read_request(&e1.public.tr, rq).unwrap(), dealing::parts(message));
    let (mut first, sent) = engine::open_first(&e1.keys(), rq, Vec::new(), one, two).unwrap();
    let (mut second, reply) = engine::open_second(&e2.keys(), plan, &n1, &n2, Vec::new(), &sent).unwrap();
    let mut next = first.exchange(&reply).unwrap();
    while let Some(body) = next {
        next = second.exchange(&body).unwrap().and_then(|reply| first.exchange(&reply).unwrap());
    }
    first.prepared().unwrap()
}

/// The exchange between the honest signers on a message of the dealer, and what they keep beside the honest batch.
fn outcome(hosts: &mut [Host], shares: &[Share], tagged: &[u8], message: &[u8]) -> String {
    let (mut next, mut at) = (hosts[0].party.dealt(message).map(Some), 0);
    while let Ok(Some(body)) = next {
        at = 1 - at;
        next = hosts[at].party.exchange(&body);
    }
    if let Err(why) = next {
        return format!("E{} stops with {why:?}", at + 1);
    }
    assert!(hosts[0].party.ready(ROLES) == 1 && hosts[1].party.ready(ROLES) == 1);
    let honest = hosts[2].party.deal(ROLES, tagged).unwrap();
    let (got, truth) = (kept(shares, tagged, message), kept(shares, tagged, &honest));
    let apart = |a: &[u8], b: &[u8]| (0..a.len()).filter(|&i| a[i] != b[i]).collect::<Vec<usize>>();
    let (g, w1) = (apart(&got.rounding[0], &truth.rounding[0]), apart(&got.masked[0], &truth.masked[0]));
    let first = w1.first().map_or(String::new(), |i| format!(", from coordinate {i} on"));
    format!("both keep the batch, with {} false values of g and {} of w1{first}", g.len(), w1.len())
}

/// For the dealing under which all linear parts of E2 are zero, the sum of E2's factors in each of the 16 lanes.
fn lane_sums(d: &Insider, sid: &Sid) -> u64 {
    let (kb, plan, mut sum) = (&d.pair[ROLES.b()], plan(), 0);
    let indices = [
        dealing::nonce_indices(kb, sid, &plan, false),
        dealing::commit_indices(kb, sid, &d.public.a, &plan, None),
    ];
    for (b, side) in indices.iter().zip(dealing::sides(&plan)) {
        let masks = dealing::second_masks(kb, sid, side);
        for w in 0..b.words {
            sum ^= b.get(2, w) ^ (b.get(0, w) & b.get(1, w));
            sum = (3..side.0.precision()).fold(sum, |s, i| s ^ b.get(i, w) ^ masks.get(i, w));
        }
    }
    (sum ^ sum >> 16 ^ sum >> 32 ^ sum >> 48) & 0xffff
}

/// The dealer gives E1 digests of its choice, so it knows the final pair (u, g1) of E1 before it writes a level. It
/// deals halves under which each linear part of E2 is zero, and makes the share of E2 at each level the polynomial u
/// times the sum of E2's factors, less g1 for each element left. At level 1 this polynomial must be zero. So one of
/// the block counts of levels 2 to 5 must be even, as in this plan, and the sum of factors must be zero in each lane.
/// For this the dealer sends the plan of E1 to E2 again until the name of the batch gives such sums.
fn false_digests(seeds: Seeds) -> String {
    let shares = generated(seeds);
    let (mut hosts, d) = (Host::all(&shares, seeds), Insider::new(&shares[2]));
    let begin = hosts[0].begin(plan()).unwrap();
    let (n1, mut answered) = (engine::read_begin(&begin).unwrap().1, 0);
    let answer = loop {
        let answer = hosts[1].join(ROLES, &begin).unwrap();
        let rq = engine::request(&d.public.tr, &plan(), &n1, answer[..32].try_into().unwrap());
        answered += 1;
        if lane_sums(&d, &hash::sid(&rq)) == 0 {
            break answer;
        }
    };
    let tagged = hosts[0].party.ask(&answer).unwrap();
    let (mut deal, honest) = dealing(&d, &tagged);
    for s in &mut deal.sides {
        let (b, masks) = (&s.ib, &s.mask2);
        s.dealt.carry = Planes::zero(b.count(), b.words);
        for w in 0..b.words {
            let [b0, b1, b2] = [0, 1, 2].map(|i| b.get(i, w));
            for (p, value) in [b0 & b1, b0 & b2, b1 & b2, b0 & b1 & b2].into_iter().enumerate() {
                s.dealt.product.set(p, w, value);
            }
            (3..masks.count()).for_each(|i| s.dealt.masked.set(i, w, masks.get(i, w) & b.get(i, w)));
        }
    }
    let (shape, for_first, (u, l1)) = (shape(Proof::Dealer, &plan()), [7; 384], deal.view(true));
    let (u, g1) = first_pair(&shape, (&u, &l1), &chain(&deal.sid, &for_first), deal.stream(true));
    let (blocks, slots, v) = (proof::plan(shape.slots()), shape.slots(), deal.view(false).0);
    let times = |from: usize| if blocks[from..].iter().all(|l| l % 2 == 1) { g1 } else { Gf256::zero() };
    assert!(times(0).is_zero());
    let mut levels = vec![bytes(&[Gf256::zero(); LANES - 1])];
    let mut digests = [deal.digest(0, &deal.dealt()), deal.digest(1, &levels[0])].concat();
    let lanes = basis(1, LANES as u32, point(chain(&deal.sid, &digests)[1]));
    let at = |s: usize| (0..LANES).fold(Gf256::zero(), |sum, x| sum.add(lanes[x].scale(v[x * slots + s])));
    let mut vector: Vec<Gf256> = (0..slots).map(at).collect();
    for (i, &l) in blocks.iter().enumerate() {
        let (size, last) = (vector.len().div_ceil(l), i == 3);
        vector.resize(l * size, Gf256::zero());
        let sum = |block: &[Gf256]| block.iter().fold(Gf256::zero(), |s, x| s.add(*x));
        let pv = last.then(|| Gf256::draw(&mut deal.stream(false)));
        let sums: Vec<Gf256> = pv.into_iter().chain(vector.chunks(size).map(sum)).collect();
        let (low, l) = (u32::from(!last), l as u32);
        let value = |n: u32| u.mul(dot(&basis(low, l, Gf256::node(n)), &sums)).sub(times(i + 1));
        levels.push(bytes(&(low..=2 * l - low).filter(|&n| n != l).map(value).collect::<Vec<Gf256>>()));
        digests.extend(deal.digest(i + 2, &levels[i + 1]));
        let fold = basis(1, l, point(chain(&deal.sid, &digests)[i + 2]));
        let column = |e: usize| vector.iter().skip(e).step_by(size).copied().collect::<Vec<Gf256>>();
        vector = (0..size).map(|e| dot(&fold, &column(e))).collect();
    }
    let pairs = [deal.pair(true), deal.pair(false)];
    let message = deal.write([&honest[0], &honest[1]], &for_first, &levels.concat(), pairs);
    format!("{answered} plans answered; {}", outcome(&mut hosts, &shares, &tagged, &message))
}

#[test]
fn false_digests_for_the_first_verifier() {
    let names = ["attacks-nunatak/digests/0", "attacks-nunatak/digests/1", "attacks-nunatak/digests/2"];
    let outcomes: Vec<String> = names.par_iter().map(|name| false_digests(Seeds::Fixed(name))).collect();
    for (key, answered) in [176651, 8548, 8113].iter().enumerate() {
        let as_built = format!("{answered} plans answered; E2 stops with Mac");
        report(&format!("false digests, key {key}"), &outcomes[key], &as_built);
    }
}

/// The dealer flips the masked product of the last step at chosen coordinates, which moves g or w1 there, and
/// proves by the steps of section 5. Once it holds all coins, it computes by how much the last test misses. It then
/// flips some of 288 masked products of the first step on the side of w1, each of which moves the share g1 of E1 by a
/// known amount, so that the test holds. It flips them in the halves of E1 where its message carries these. Else it
/// flips them in the halves of E2, and proves again.
#[test]
fn bits_chosen_after_the_coins() {
    for (side, last, first, errors) in [(1, 13, 700, 1), (1, 13, 0, 200), (0, 15, 0, 200)] {
        let seeds = Seeds::Fixed("attacks-nunatak/dealt");
        let shares = generated(seeds);
        let (mut hosts, d) = (Host::all(&shares, seeds), Insider::new(&shares[2]));
        let begin = hosts[0].begin(plan()).unwrap();
        let answer = hosts[1].join(ROLES, &begin).unwrap();
        let tagged = hosts[0].party.ask(&answer).unwrap();
        let (mut deal, mut honest) = dealing(&d, &tagged);
        (0..errors).for_each(|k| flip(&mut deal.sides[side].dealt.masked, last, first + 5 * k));
        let (shape, (digests, levels)) = (shape(Proof::Dealer, &plan()), deal.prove());
        let (coins, (u, l1), (v, l2), mut rest) =
            (chain(&deal.sid, &digests), deal.view(true), deal.view(false), &levels[..]);
        let split = |n: usize| rest.split_off(..n).unwrap().to_vec();
        let split: Vec<Vec<u8>> = dealing::level_bytes(&shape).into_iter().map(split).collect();
        let one = first_pair(&shape, (&u, &l1), &coins, deal.stream(true));
        let two = dealing::second_pair(&shape, (&v, &l2), &coins, &split, deal.stream(false));
        // A lane holds 80 coordinates of g with 35 relations, and then those of w1 with 32. There relation 21, counted
        // from 0, is the masked product at place 3, the first of 11 steps.
        let moved = |c: usize| {
            let mut l1 = l1.clone();
            l1[c % LANES * shape.relations() + 80 * 35 + c / LANES * 32 + 21] ^= 1;
            first_pair(&shape, (&u, &l1), &coins, deal.stream(true)).1.sub(one.1).0.to_vec()
        };
        let columns: Vec<Vec<u64>> = (1200..1488).into_par_iter().map(moved).collect();
        let chosen = dealing::subset(&columns, &one.0.mul(two.0).sub(one.1).sub(two.1).0).unwrap().0;
        // The part of E1 holds six digests, a pair and five tags on coins, and ends with 6998 bytes of signing tags.
        let at = 384 + 64 + 160;
        let (carried, w1) = (honest[0].len() > at + 6998, &mut deal.sides[1]);
        for c in (1200..1488).filter(|c| chosen[c - 1200]) {
            flip(if carried { &mut w1.draw.masked } else { &mut w1.dealt.masked }, 3, c);
        }
        let mut halves = Vec::new();
        w1.draw.masked.put(3, if carried { 11 } else { 0 }, &mut halves);
        honest[0][at..at + halves.len()].copy_from_slice(&halves);
        let (digests, levels) = if carried { (digests, levels) } else { deal.prove() };
        let message =
            deal.write([&honest[0], &honest[1]], &digests, &levels, [deal.pair(true), deal.pair(false)]);
        let flips = chosen.iter().filter(|&&c| c).count();
        let play = format!("{errors} false bits for {}, {flips} of 288 flipped", ["g", "w1"][side]);
        report(&play, &outcome(&mut hosts, &shares, &tagged, &message), "E2 stops with Proof");
    }
}

/// The dealer's steps as the plays form them give the crate's own message.
#[test]
fn the_honest_dealing_is_the_crates() {
    let seeds = Seeds::Fixed("attacks-nunatak/dealt");
    let shares = generated(seeds);
    let (mut hosts, d) = (Host::all(&shares, seeds), Insider::new(&shares[2]));
    let begin = hosts[0].begin(plan()).unwrap();
    let answer = hosts[1].join(ROLES, &begin).unwrap();
    let tagged = hosts[0].party.ask(&answer).unwrap();
    let (deal, honest) = dealing(&d, &tagged);
    let ((digests, levels), pairs) = (deal.prove(), [deal.pair(true), deal.pair(false)]);
    let message = deal.write([&honest[0], &honest[1]], &digests, &levels, pairs);
    assert_eq!(message, hosts[2].party.deal(ROLES, &tagged).unwrap());
}
