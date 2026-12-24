//! The values that the engine makes, read back by adding every signer's shares: each E is K ln 2 + COMB[J] in score
//! units for K below the chain's length, or far + COMB[J] for a chain of ones; K and J follow their distributions;
//! every MAC is the key times its value; and the pads move each share under its pair keys alone. Each test has a
//! control that is seen to fail.
#[allow(dead_code)]
mod common;
use common::{macs_hold, split, sum};
use glaze::params::UNITS_PER_LN2;
use glaze::session::{Coin, Group, Key};
use glaze::tables::COMB;
use glaze_proof::Fp;
use harness::meter::{Meter, Phase};
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Plain;

const SEEDS: Seeds = Seeds::Fixed("glaze-engine/values");

fn run(group: &Group, keys: &[Key], blocks: usize, pool: u64) -> ([u8; 32], Vec<Vec<Coin>>) {
    let request = common::request(group, blocks);
    let mut crs = Crs::new();
    request.expand(&mut crs).expect("within the caps");
    let mut meter = Meter::new(keys.len());
    meter.begin(Phase::Offline);
    let (id, mut made) =
        common::coins::<Plain>(&mut meter, &crs, keys, &request, SEEDS, pool).expect("the engine's coins");
    (id, common::read(&mut made))
}

/// The counts of each K and each J over a pool, whose values and MACs must have their forms.
fn counts(group: &Group, coins: &[Vec<Coin>]) -> (Vec<usize>, Vec<usize>) {
    let (chain, far) = (group.row().chain, glaze::comb::far(group.derived().level, group.derived().window));
    let (mut ks, mut js) = (vec![0usize; chain + 1], vec![0usize; 128]);
    for k in 0..coins[0].len() {
        let e = sum(coins, k, |c| c.e).to_u64();
        let (kk, j) = split(e, chain, far).expect("E has one of its two forms");
        ks[kk] += 1;
        js[j] += 1;
        assert_eq!(macs_hold(coins, k, 0), [true; 15], "attempt {k}");
        // Controls: one unit more has neither form and no MAC.
        assert!(split(e + 1, chain, far).is_none());
        assert_eq!(macs_hold(coins, k, 1), [false; 15], "attempt {k}");
    }
    (ks, js)
}

/// Whether a count lies within 5 deviations of its mean.
fn near(count: usize, of: usize, p: f64) -> bool {
    (count as f64 - of as f64 * p).abs() <= 5.0 * (of as f64 * p * (1.0 - p)).sqrt() + 1.0
}

#[test]
fn e_has_its_form_and_distribution_and_each_mac_holds() {
    let (group, keys) = common::deal(8, SEEDS).expect("a key");
    let (_, coins) = run(&group, &keys, 256, 0);
    let (attempts, (ks, js)) = (coins[0].len(), counts(&group, &coins));
    // K is i with chance 2^-(i + 1), for the first eight.
    for i in 0..8 {
        assert!(near(ks[i], attempts, 0.5f64.powi(i as i32 + 1)), "K = {i}: {} of {attempts}", ks[i]);
    }
    // J is uniform: the chi-square statistic of 127 degrees of freedom stays below 220 (chance above 10^-6).
    let mean = attempts as f64 / 128.0;
    let chi: f64 = js.iter().map(|&c| (c as f64 - mean).powi(2) / mean).sum();
    assert!(chi < 220.0, "chi-square of J: {chi}");
    // Control: a J that skips half the table fails the same bound.
    let mut skewed = js.clone();
    for j in 0..64 {
        skewed[j + 64] += skewed[j];
        skewed[j] = 0;
    }
    let chi: f64 = skewed.iter().map(|&c| (c as f64 - mean).powi(2) / mean).sum();
    assert!(chi >= 220.0, "the control passed: {chi}");
}

#[test]
fn a_chain_of_ones_goes_far() {
    // Short chains are all ones often: with chance 1/8 at three bits, and 1/64 at six.
    for chain in [3, 6] {
        let (group, keys) = common::cut(3, chain, 1, SEEDS).expect("a key");
        let (ks, _) = counts(&group, &run(&group, &keys, 2048, 0).1);
        for i in 0..=chain {
            let p = 0.5f64.powi((i + 1).min(chain) as i32);
            assert!(near(ks[i], 2048, p) && !near(0, 2048, p), "K = {i} of {chain}: {}", ks[i]);
        }
        // Control: the value that a chain of ones would give with no move is refused.
        let far = glaze::comb::far(group.derived().level, group.derived().window);
        assert!(split(chain as u64 * UNITS_PER_LN2 + COMB[5], chain, far).is_none());
    }
}

/// The 23 values of a coin.
fn values(c: &Coin) -> Vec<Fp> {
    [&[c.e][..], &c.mu, &c.key, c.macs.as_flattened()].concat()
}

#[test]
fn pads_move_each_share_under_its_pair_keys_alone() {
    let (group, mut keys) = common::cut(3, 13, 4, SEEDS).expect("a key");
    let (id, before) = run(&group, &keys, 2, 0);
    // Another key for the pair of 0 and 2 leaves the session's values and its id, and moves the shares of these two.
    keys[0].pairs[2][0] ^= 1;
    keys[2].pairs[0][0] ^= 1;
    let (same, after) = run(&group, &keys, 2, 0);
    assert_eq!(id, same);
    for k in 0..8 {
        let [old, new] = [&before, &after].map(|coins| [0, 1, 2].map(|i| values(&coins[i][k])));
        assert_eq!(old[1], new[1]);
        for v in 0..23 {
            assert_ne!(old[0][v], new[0][v], "attempt {k}, value {v}");
            assert_eq!(old[0][v] + old[2][v], new[0][v] + new[2][v], "attempt {k}, value {v}");
        }
    }
}

#[test]
fn pads_are_new_for_each_pool_and_session() {
    let padded = |pool: u8, sid: u8| {
        let zero = Fp::new(0);
        let mut coins = [Coin { e: zero, mu: [zero; 4], key: [zero; 3], macs: [[zero; 3]; 5] }];
        glaze_engine::pads::pad(&mut coins, &[7; 64], 0, &[0, 1], &[pool; 32], &[sid; 64]);
        values(&coins[0])
    };
    assert!(padded(1, 1) == padded(1, 1) && padded(1, 1) != padded(2, 1) && padded(1, 1) != padded(1, 2));
}

#[test]
fn only_fresh_bytes_make_a_session_new() {
    // The limit that the README names: equal bytes at all signers repeat the id and the coins.
    let (group, keys) = common::cut(3, 13, 4, SEEDS).expect("a key");
    let all = |pool| {
        let (id, coins) = run(&group, &keys, 1, pool);
        (id, coins.iter().flatten().flat_map(values).collect::<Vec<_>>())
    };
    let (first, again, other) = (all(0), all(0), all(1));
    assert!(first == again);
    assert!(first.0 != other.0 && first.1.iter().zip(&other.1).all(|(a, b)| a != b));
}
