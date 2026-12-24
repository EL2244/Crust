//! Rules that tie honest parties to one list, one grid and rotations of their own. As built each move is refused or
//! shows nothing. The files variants/test-off-*.toml drop the rules.
use attacks_glaze::honest::{Dealt, copy_coins};
use attacks_glaze::plain::{self, World, each, fp};
use attacks_glaze::report;
use attacks_glaze::test_off::*;
use glaze::draw::Draw;
use glaze::link;
use glaze::params::{P, UNITS_PER_LN2};
use glaze::rotation::Rotation;
use glaze::session::{Coin, in_window};
use glaze::tables::COMB;
use glaze_proof::{Fp, Pre, Statement};
use harness::seed::Seeds;

fn world(t: usize) -> World {
    World::dealt(t, Seeds::Fixed("attacks-glaze/test-off-lists"))
}

/// A pool of eight honest parties. The coordinator shows party 0 seven members of its own making, and shows the others
/// one in the place of party 0. The made-up shares of E add up to twice the middle of the window. So the two sums are
/// that middle plus and less a uniform value, and both lie in the window at about one attempt in eight.
fn split(w: &World, number: u64) -> Result<Option<Shown>, String> {
    let (g, blocks) = (&w.group, 8);
    let (id, dealt) = w.coins(number, blocks);
    let (mut s, count) = (w.processes(&id, &dealt), blocks * g.per_block());
    let share = |p: usize| if p == 0 { middle(g) + middle(g) } else { Fp::ZERO };
    let made = apart(&w.set, |&p| {
        Cheater::new(g, &id, p, drawn(&id, p, &[0; 256], &made_up(&id, p, share(p), count)))
    });
    let side = |i: usize| i.min(1);
    // The list that side v sees, from the true replies and the made-up ones.
    let lists = |real: &[Vec<u8>], own: &dyn Fn(&Cheater) -> Vec<u8>| {
        [0, 1].map(|v| {
            (0..8).map(|l| if side(l) == v { real[l].clone() } else { own(&made[l]) }).collect::<Vec<_>>()
        })
    };
    let start = plain::start(&id, &w.set, blocks);
    let first = each(&mut s, |i, x| x.pool_start(&start, &w.bytes("pool", i, number))).unwrap();
    let first = lists(&first, &|c| c.first());
    let secrets =
        lists(&each(&mut s, |i, x| x.pool_echo(&first[side(i)].concat())).unwrap(), &|c| c.secret("toss"));
    let toss = [0, 1].map(|v| w.toss(&id, &first[v], &secrets[v]));
    let shares = each(&mut s, |i, x| x.pool_toss(&secrets[side(i)].concat())).unwrap();
    let far = |c: &Cheater| {
        (0..count).map(|n| c.link(n, &lambda(&id, &toss[1 - side(c.party)]))).collect::<Vec<_>>()
    };
    let links = lists(&shares, &|c| links_message(&far(c))).map(|list| plain::sum_links(&list));
    let checks = lists(&each(&mut s, |i, x| x.pool_link(&links[side(i)])).unwrap(), &|c| c.secret("check"));
    let commits =
        each(&mut s, |i, x| x.pool_check(&checks[side(i)].concat(), &w.bytes("check", i, number))).unwrap();
    let commits = lists(&commits, &|c| c.settle([Fp::ZERO; 3]).0);
    let openings = each(&mut s, |i, x| x.pool_settle(&commits[side(i)].concat())).unwrap();
    let openings = lists(&openings, &|c| c.settle([Fp::ZERO; 3]).1);
    each(&mut s, |i, x| x.pool_ready(&openings[side(i)].concat())).map_err(refused("Pool7"))?;
    for b in 0..blocks {
        let draw = |_| (number << 16) + b as u64;
        let block = w.scored(&mut s, &id, b, APPROVED, draw, draw).unwrap();
        for k in 0..g.per_block() {
            let sent: Vec<Fp> = block.scores.iter().map(|r| fp(&r[6 * k..])).collect();
            let v = sent.iter().fold(Fp::ZERO, |v, o| v + *o).centered();
            if v >= 0 || nats((sent[0] - middle(g)).centered()).abs() > 2.5 {
                continue;
            }
            let pick = w.pick(&block, k).unwrap();
            let public =
                apart(&made, |c| Public::new(g, &id, &toss[1 - side(c.party)], c.party, b, k, &pick.c));
            let claims: Vec<Claim> = made.iter().zip(&public).map(|(c, p)| c.truth(g, p)).collect();
            let listed: [Vec<Fp>; 2] =
                [0, 1].map(|v| (0..8).map(|l| if side(l) == v { sent[l] } else { claims[l].sent }).collect());
            if !listed.iter().all(|list| in_window(g, list)) {
                continue;
            }
            let proofs = each(&mut s, |i, x| x.prove(&plain::prove(&id, b, k, &listed[side(i)]))).unwrap();
            let own = apart(&w.set, |&p| {
                let prover = |st: &Statement| argue(g, st, &claims[p], &made[p].seed, vec![]);
                made[p].reply(g, &public[p], &proofs[1 - side(p)][..64], claims[p].sent, prover)
            });
            let proofs = lists(&proofs, &|c| own[c.party].clone());
            let responses =
                each(&mut s, |i, x| x.answer(&plain::answer(&plain::head(&id, b), &proofs[side(i)], i)));
            let z = shown(w, &block, k, &pick, &responses.map_err(refused("Answer"))?, &[]);
            let number = b * g.per_block() + k;
            let theta = (0..8).map(|i| sent[i] - dealt.shares[i][number].e);
            return Ok(Some(Shown {
                v: theta.fold(dealt.values[number], |v, x| v + x).centered(),
                c: pick.c,
                z,
            }));
        }
    }
    Ok(None)
}

#[test]
fn two_lists_with_no_corrupt_party() {
    let w = world(8);
    let end = (0..16).find_map(|number| split(&w, number).transpose()).unwrap();
    let end = end.map_or_else(|why| why, |shown| shown.line(&w.group));
    report("two lists, no corrupt party", &end, "refused at Pool7 (Nobody)");
}

/// The pads of the pair of parties 0 and 1 on the 23 values of each coin.
fn pad(w: &World, id: &[u8; 32], dealt: &mut Dealt) {
    let mut d = Draw::new("glaze/pads", &[&w.stores[0].pairs[1], id, &[0; 64], &[0, 0], &[1, 0]]);
    fn values(c: &mut Coin) -> impl Iterator<Item = &mut Fp> {
        [&mut c.e].into_iter().chain(&mut c.mu).chain(&mut c.key).chain(c.macs.as_flattened_mut())
    }
    let (first, rest) = dealt.shares.split_at_mut(1);
    for (a, b) in first[0].iter_mut().flat_map(values).zip(rest[0].iter_mut().flat_map(values)) {
        let x = Fp::new(d.below(P));
        (*a, *b) = (*a + x, *b - x);
    }
}

/// Parties 0 and 1 are honest. The adversary knows the coins of party 1 as the engine gives them, which the proof
/// grants. Unless padded is set, the pads on coins are left out, so these are the coins that party 1 holds. Party 2
/// shows each honest party another root. With no pads the links at party 0 are true. Those at party 1 lack a share.
fn two_lists(w: &World, padded: bool) -> String {
    let (g, (id, mut dealt)) = (&w.group, w.coins(0, 1));
    let known: Vec<Vec<Coin>> = (1..8).map(|p| copy_coins(&dealt.shares[p])).collect();
    if padded {
        pad(w, &id, &mut dealt);
    }
    let cheater = |p: usize, flip: bool| {
        let mut leaves = drawn(&id, p, &w.stores[p].tested.kappa, &known[p - 1]);
        leaves[0].index ^= flip as u8;
        Cheater::new(g, &id, p, leaves)
    };
    let cheaters = [0, 1].map(|v| (2..8).map(|p| cheater(p, p == 2 && v == 1)).collect::<Vec<_>>());
    let lists = |real: Vec<Vec<u8>>, own: &dyn Fn(&Cheater) -> Vec<u8>| {
        [0, 1].map(|v| real.iter().cloned().chain(cheaters[v].iter().map(own)).collect::<Vec<_>>())
    };
    let mut s: Vec<_> = (0..2).map(|p| w.process(p, &id, &dealt)).collect();
    let start = plain::start(&id, &w.set, 1);
    let first =
        lists(each(&mut s, |i, x| x.pool_start(&start, &w.bytes("pool", i, 0))).unwrap(), &|c| c.first());
    let secrets = lists(each(&mut s, |i, x| x.pool_echo(&first[i].concat())).unwrap(), &|c| c.secret("toss"));
    let toss = [0, 1].map(|v| w.toss(&id, &first[v], &secrets[v]));
    let l = toss.map(|t| lambda(&id, &t));
    let shares = each(&mut s, |i, x| x.pool_toss(&secrets[i].concat())).unwrap();
    let links = [0, 1].map(|v| {
        let mut links = links_of(&shares[v]);
        known[v..].iter().for_each(|coins| add(&mut links, &link::shares(coins, &l[v])));
        links
    });
    let checks =
        lists(each(&mut s, |i, x| x.pool_link(&links_message(&links[i]))).unwrap(), &|c| c.secret("check"));
    let check = [0, 1].map(|v| Check::new(w, &id, &first[v], &toss[v], &checks[v], &links[v]));
    // On true links the share of party 0 is less the known ones. That of party 1 is known. Their pair's pad is left.
    let on = |v: usize, coins: &[Coin]| link::check_share(coins, &l[v], &links[v], &check[v].rho);
    let mut sum =
        known.iter().fold(link::scale(on(1, &known[0]), -Fp::ONE), |sum, c| link::add(sum, on(0, c)));
    for (p, v) in (2..8).flat_map(|p| [(p, 0), (p, 1)]) {
        sum = link::add(sum, link::check_pad(&w.stores[p].pairs, p, &[v, p], &id, &check[v].view));
    }
    let settle = |c: &Cheater| c.settle(if c.party == 2 { sum } else { [Fp::ZERO; 3] });
    let commits = each(&mut s, |i, x| x.pool_check(&checks[i].concat(), &w.bytes("check", i, 0))).unwrap();
    let commits = lists(commits, &|c| settle(c).0);
    let openings = lists(each(&mut s, |i, x| x.pool_settle(&commits[i].concat())).unwrap(), &|c| settle(c).1);
    let ends: Vec<_> = (0..2).map(|i| s[i].pool_ready(&openings[i].concat())).collect();
    assert!(toss[0] != toss[1]);
    format!("on two toss seeds Pool7 gives {:?} and {:?}", ends[0], ends[1])
}

#[test]
fn two_lists_beside_known_coins() {
    let (w, refused) = (world(8), "on two toss seeds Pool7 gives Err(Nobody) and Err(Nobody)");
    report("two lists, no pads on coins", &two_lists(&w, false), refused);
    report("two lists, pads on coins", &two_lists(&w, true), refused);
}

/// The point of the comb that the low 20 bits of a sum name, if they name one.
fn named(v: i64) -> Option<i64> {
    let fits: Vec<i64> = COMB.iter().map(|&c| c as i64).filter(|c| (v - c) % (1 << 20) == 0).collect();
    (fits.len() == 1).then(|| fits[0])
}

#[test]
fn the_low_bits_of_the_sum() {
    let (w, ln2) = (world(8), UNITS_PER_LN2 as i64);
    let (id, dealt) = w.coins(0, 2);
    let mut s = w.processes(&id, &dealt);
    w.pool(&mut s, &id, 2, |_| 0).unwrap();
    let (mut hits, mut released) = (0, 0);
    for b in 0..2 {
        let block = w.scored(&mut s, &id, b, APPROVED, |_| b as u64, |_| b as u64).unwrap();
        let v = |k: usize| block.scores.iter().fold(Fp::ZERO, |v, r| v + fp(&r[6 * k..])).centered();
        hits += (0..12).filter(|&k| named(v(k)) == Some(dealt.values[12 * b + k].centered() % ln2)).count();
        released += w.first_call(&block).is_some_and(|call| plain::release(&mut s, &call.2).is_ok()) as usize;
    }
    let end = format!("J at {hits} of 24 attempts, and {released} of 2 blocks release");
    report("an outsider names", &end, "J at 0 of 24 attempts, and 2 of 2 blocks release");
    // Seven cheaters read v_H. One score spreads by B, far less than ln 2, so the nearest K gives E and the score.
    let list = |id: &[u8; 32], place: usize, coins: &[Coin]| {
        Cheater::new(&w.group, id, place, drawn(id, place, &w.stores[place].tested.kappa, coins))
    };
    let mut run = Run::ready(&w, 1, 2, 1, list, Fp::ZERO).unwrap();
    let seen: Vec<i64> = (0..2).flat_map(|b| run.scored(b).1).collect();
    let e = |v: i64| named(v).map(|point| point + (v - point + ln2 / 2).div_euclid(ln2) * ln2);
    let hits = seen.iter().zip(&w.coins(1, 2).1.values).filter(|(v, x)| e(**v) == Some(x.centered())).count();
    report("seven cheaters name", &format!("E at {hits} of 24 attempts"), "E at 0 of 24 attempts");
}

#[test]
#[ignore = "a minute on eight cores"]
fn one_direction_for_nineteen_cheaters() {
    // At 20 of 20 all cheaters take kappa zero and one direction. Under one rotation their scores are equal but for
    // the radius. Among the attempts with v_H below zero the coordinator names the one with the best total.
    let w = world(20);
    let list = |id: &[u8; 32], place: usize, coins: &[Coin]| {
        let a = std::array::from_fn(|t| if t < 2 { 2899 } else { 0 });
        let leaf = |c: &Coin| Pre { a, kappa: [0; 128], index: 0, index_top: 0, e: c.e, mu: c.mu };
        Cheater::new(&w.group, id, place, coins.iter().map(leaf).collect())
    };
    let best = |&number: &u64| {
        let mut run = Run::ready(&w, number, 1, 1, list, Fp::ZERO).unwrap();
        let (block, seen) = run.scored(0);
        let a: Vec<i128> = run.cheaters[0].leaves[0].a.iter().map(|&x| (x as i128) << 68).collect();
        let score =
            |k: usize| (1..20).map(|p| -Rotation::expand(&run.toss, p, k).apply(&a)[256]).sum::<i128>();
        let (score, k) = (0..seen.len()).filter(|&k| seen[k] < 0).map(|k| (score(k), k)).max().unwrap();
        (score, k, seen[k], block, run)
    };
    let wave = |from: u64| apart(&(from..from + 8).collect::<Vec<_>>(), best).into_iter().max_by_key(|x| x.0);
    let (_, k, seen, block, mut run) = [0, 8].into_iter().filter_map(wave).max_by_key(|x| x.0).unwrap();
    let at = run.attempt(block, k, seen).unwrap();
    let mut claims = run.truths(&at);
    let total = claims.iter().map(|c| (c.sent - c.from.0.e).centered()).sum();
    let lack = run.lack(&at, &claims);
    claims[18].sent += lack;
    let end = run.call_plainly(&at, &claims).map_or_else(|why| why, |shown| shown.line(&w.group));
    let end = format!("in 16 blocks of 296 attempts they prove {:.2} nat; {end}", nats(total));
    let expected = "in 16 blocks of 296 attempts they prove 1.43 nat; refused at Answer (Party(19))";
    report("one direction", &end, expected);
}
