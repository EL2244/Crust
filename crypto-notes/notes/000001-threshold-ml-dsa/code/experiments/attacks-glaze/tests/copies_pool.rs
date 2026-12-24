//! Copies of a process in the steps of a pool, at 8 of 8, with a dealt key and dealt coins.
use attacks_glaze::copies::{APPROVED, Ready, nats, second_toss, sent, try_pool};
use attacks_glaze::honest::{Dealt, copy_coins};
use attacks_glaze::plain::{Pool, World, combine, release, start};
use attacks_glaze::report;
use glaze::link::{self, F3};
use glaze::session::{Coin, Signer, in_window};
use glaze_proof::Fp;
use harness::seed::Seeds;

fn world() -> World {
    World::dealt(8, Seeds::Fixed("attacks-glaze/copies-pool"))
}

/// Nobody but the coordinator is corrupt. Each copy runs alone, so its seven co-signers may be good.
#[test]
fn a_second_toss_shows_the_share_of_each_exponential_and_then_each_score() {
    let w = world();
    let (id, coins) = w.coins(0, 1);
    let (ready, mut s) = Ready::new(&w, id, coins);
    let right = |place: usize, found: &[Fp]| {
        found.iter().zip(&ready.coins.shares[place]).filter(|(x, coin)| **x == coin.e).count()
    };
    let (mut found, mut counts) = (vec![], [0, 0]);
    for place in 0..8 {
        // Draw 1 is a copy that holds the coins and takes new bytes, and draw 0 a copy made after Pool1.
        for draw in [1, 0] {
            let mut x = w.process(place, &id, &ready.coins);
            let first = x.pool_start(&ready.pool.start, &w.bytes("pool", place, draw)).unwrap();
            let shares = second_toss(&ready, &mut x, place, &first).unwrap();
            counts[draw as usize] += right(place, &shares);
            found.push(shares);
        }
    }
    report(
        "copy after the engine, no approval",
        &format!("{} of 96 shares of E", counts[1]),
        "96 of 96 shares of E",
    );
    report(
        "copy after Pool1, no approval",
        &format!("{} of 96 shares of E", counts[0]),
        "96 of 96 shares of E",
    );
    let sum = |k: usize| (0..8).fold(Fp::ZERO, |x, place| x + found[2 * place][k]);
    let whole = (0..12).filter(|&k| sum(k) == ready.coins.values[k]).count();
    report("all eight copied", &format!("{whole} of 12 values of E"), "12 of 12 values of E");

    let block = w.scored(&mut s, &id, 0, APPROVED, |_| 0, |_| 0).unwrap();
    let exact = |place: usize| {
        let scores = ready.scores(place, &block);
        (0..12).filter(|&k| (sent(&block, k)[place] - found[2 * place][k]).centered() == scores[k]).count()
    };
    let exact: usize = (0..8).map(exact).sum();
    report(
        "then a block of the true pool",
        &format!("{exact} of 96 scores exactly"),
        "96 of 96 scores exactly",
    );

    let (other, coins) = w.coins(1, 1);
    let mut x = w.process(0, &other, &coins);
    let first = x.pool_start(&start(&other, &w.set, 1), &w.bytes("pool", 0, 1)).unwrap();
    let moved = Ready { pool: Pool { id: other, ..ready.pool }, ..ready };
    let shares = second_toss(&moved, &mut x, 0, &first).unwrap();
    let count = |coins: &Dealt| shares.iter().zip(&coins.shares[0]).filter(|(x, coin)| **x == coin.e).count();
    let outcome = format!("{} of 12 old and {} of 12 new shares", count(&moved.coins), count(&coins));
    report("control, a pool on new coins", &outcome, "0 of 12 old and 0 of 12 new shares");
}

/// With no copy. variants/copies-second-toss.toml lets Pool2 run again.
#[test]
fn one_process_takes_one_list() {
    let w = world();
    let (id, coins) = w.coins(0, 1);
    let (ready, mut s) = Ready::new(&w, id, coins);
    let outcome = match second_toss(&ready, &mut s[0], 0, &ready.pool.first[0]) {
        Err(why) => format!("refused, {why:?}"),
        Ok(found) => {
            let count = found.iter().zip(&ready.coins.shares[0]).filter(|(x, coin)| **x == coin.e).count();
            format!("{count} of 12 shares of E")
        }
    };
    report("a second list at the same process", &outcome, "refused, Coordinator");
}

/// What place 7 adds to its share of E, so that nearly each attempt falls in the window.
fn lift(w: &World) -> Fp {
    Fp::from_i64(w.group.derived().level) + nats(0.75)
}

/// The coins, with this change of those of place 7.
fn changed(coins: &Dealt, change: impl Fn(usize, &mut Coin)) -> Dealt {
    let mut shares: Vec<_> = coins.shares.iter().map(|own| copy_coins(own)).collect();
    shares[7].iter_mut().enumerate().for_each(|(k, coin)| change(k, coin));
    Dealt { values: coins.values.clone(), shares, name: None, ..*coins }
}

/// Attempt 0 of block b is called if it can be. The judge takes the lift off the sum of the scores.
fn sign(w: &World, s: &mut [Signer], id: &[u8; 32], b: usize) -> (String, usize, usize) {
    let block = w.scored(s, id, b, APPROVED, |_| 0, |_| 0).unwrap();
    let truly = |k| in_window(&w.group, &[sent(&block, k), vec![-lift(w)]].concat());
    let count = |test: &dyn Fn(usize) -> bool| (0..12).filter(|&k| test(k)).count();
    let (passes, true_passes) = (count(&|k| in_window(&w.group, &sent(&block, k))), count(&truly));
    let Some((pick, request)) = w.call(&block, 0) else { return ("not called".into(), passes, true_passes) };
    let sig = combine(&w.group, &pick, &release(s, &request).unwrap().1);
    let valid = sig.is_some_and(|sig| harness::stock::verifies(&w.group.public().pk, b"", APPROVED, &sig));
    (format!("released, signature {valid}, true sum in the window {}", truly(0)), passes, true_passes)
}

/// Place 7 commits to false shares of E in all its leaves. The copy is made after Pool1, so the view returns.
#[test]
fn a_second_try_on_the_same_view_passes_false_links_of_a_whole_pool() {
    let w = world();
    let (id, coins) = w.coins(2, 2);
    let coins = changed(&coins, |_, coin| coin.e += lift(&w));
    let mut s = w.processes(&id, &coins);
    let one = try_pool(&w, &mut s, &id, [0, 0], Fp::ZERO, None);
    let again = s[0].pool_start(&start(&id, &w.set, 2), &w.bytes("pool", 0, 0)).err();
    let outcome = format!("check {:?}, then Pool1 again {again:?}", one.verdict);
    report("control, no copy", &outcome, "check Err(Nobody), then Pool1 again Some(Coordinator)");

    let mut s = w.processes(&id, &coins);
    let two = try_pool(&w, &mut s, &id, [0, 1], Fp::ZERO, Some(&one));
    let (a, b) = (sign(&w, &mut s, &id, 0), sign(&w, &mut s, &id, 1));
    let (passes, true_passes) = (a.1 + b.1, a.2 + b.2);
    let outcome = format!(
        "check {:?}; {passes} of 24 attempts pass, {true_passes} truly; {}; {}",
        two.verdict, a.0, b.0
    );
    let off = "released, signature true, true sum in the window false";
    let expected = format!("check Ok(()); 24 of 24 attempts pass, 1 truly; {off}; {off}");
    report("copy after Pool1", &outcome, &expected);

    let other = try_pool(&w, &mut w.processes(&id, &coins), &id, [1, 1], Fp::ZERO, Some(&one));
    report("control, new bytes at Pool1", &format!("check {:?}", other.verdict), "check Err(Nobody)");
    let (id, coins) = w.coins(3, 2);
    let mut s = w.processes(&id, &changed(&coins, |_, coin| coin.e += lift(&w)));
    let other = try_pool(&w, &mut s, &id, [0, 1], Fp::ZERO, Some(&one));
    report("control, the same move on new coins", &format!("check {:?}", other.verdict), "check Err(Nobody)");
}

/// The copy holds the coins and takes new bytes, so toss and view are new. A failed check on one false value shows the
/// MAC key of its attempt, and place 7 then fits its share of the MAC to a false share of E.
#[test]
fn a_second_try_on_new_bytes_passes_the_false_link_of_one_attempt() {
    let w = world();
    let (id, coins) = w.coins(4, 2);
    let one = try_pool(&w, &mut w.processes(&id, &coins), &id, [0, 0], Fp::ONE, None);
    let column = |j: usize| link::mul(one.rho, std::array::from_fn(|y| Fp::new((y == j) as u64)));
    let times: Vec<Vec<Fp>> = (0..3).map(|y| (0..3).map(|j| column(j)[y]).collect()).collect();
    let over = glaze_proof::pcs::invert(&times).unwrap();
    let key: F3 = std::array::from_fn(|y| -glaze_proof::poly::dot(&over[y], &one.sum, 3));
    let truth = coins.shares.iter().fold([Fp::ZERO; 3], |x, own| link::add(x, own[0].key));
    let fit = |coins: &Dealt| {
        changed(coins, |k, coin| {
            if k == 0 {
                coin.e += lift(&w);
                coin.macs[0] = link::add(coin.macs[0], link::scale(key, lift(&w)));
            }
        })
    };
    let mut s = w.processes(&id, &fit(&coins));
    let two = try_pool(&w, &mut s, &id, [1, 1], Fp::ZERO, None);
    let (first, signed) = (one.verdict, sign(&w, &mut s, &id, 0).0);
    let outcome = format!("check {first:?}, key found {}; check {:?}; {signed}", key == truth, two.verdict);
    let off = "released, signature true, true sum in the window false";
    let expected = format!("check Err(Nobody), key found true; check Ok(()); {off}");
    report("copy after the engine", &outcome, &expected);

    let (id, coins) = w.coins(5, 2);
    let other = try_pool(&w, &mut w.processes(&id, &fit(&coins)), &id, [1, 1], Fp::ZERO, None);
    report("control, the same move on new coins", &format!("check {:?}", other.verdict), "check Err(Nobody)");
}
