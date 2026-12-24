//! The engine for the coins: true runs against the definition.
#[allow(dead_code)]
mod engine_support;
use engine_support::*;
use harness::Meter;
use pingo::engine::Layout;
use pingo::params::{self, Row};

/// The last two layouts reach the second byte of a block's number, and further blocks of the stream of its masks.
#[test]
fn all_pass_with_the_coins_of_the_definition() {
    for (t, n, active, blocks, attempts) in [
        (5, 7, 3, 1, 1),
        (5, 7, 3, 7, 3),
        (5, 7, 5, 13, 5),
        (7, 10, 4, 40, 5),
        (9, 13, 7, 9, 8),
        (5, 7, 5, 300, 1),
        (5, 7, 3, 3, 100),
    ] {
        let (row, layout, pid) =
            (params::row(t, n, active).unwrap(), Layout { blocks, attempts }, [t as u8; 64]);
        let out = run(&mut Meter::new(t), &group(&row, 1), &vec![pid; t], layout, 0, &mut |_| {});
        let want: Vec<u16> = plain(&row, 1, &pid, layout).iter().map(|(e, rho)| (e + rho) % 8192).collect();
        let first = out[0].as_ref().expect("passes").digest;
        for coins in out {
            let coins = coins.expect("passes");
            assert_eq!((&coins.masked, coins.digest), (&want, first));
        }
    }
}

/// Rows of other shapes: a short chain, whose last case is common, the longest chain, and a spare signer.
#[test]
fn the_ends_of_the_chain_and_a_spare_signer() {
    let base = params::row(5, 7, 3).unwrap();
    for row in [
        Row { chain: 2, ..base },
        Row { t: 6, active: 6, chain: 21, ..base },
        Row { t: 3, f: 1, active: 2, ..base },
    ] {
        let (layout, pid) = (Layout { blocks: 33, attempts: 2 }, [9; 64]);
        let out = run(&mut Meter::new(row.t), &group(&row, 2), &vec![pid; row.t], layout, 0, &mut |_| {});
        let coins = plain(&row, 2, &pid, layout);
        let want: Vec<u16> = coins.iter().map(|(e, rho)| (e + rho) % 8192).collect();
        assert!(out.iter().all(|c| c.as_ref().is_ok_and(|c| c.masked == want)));
        assert!(row.chain > 2 || coins.iter().filter(|c| c.0 >= params::derive(&row).far).count() > 5);
    }
}

/// The tail of the coin is 2^(-x / 256), and the masked coins are flat. The control reads another rate.
#[test]
fn coins_are_geometric() {
    let (row, n) = (params::row(5, 7, 3).unwrap(), 60_000.0);
    let coins = plain(&row, 3, &[1; 64], Layout { blocks: 1000, attempts: 60 });
    let worst = |rate: f64| {
        let off = |x: u16| {
            let (p, seen) = (2f64.powf(-(x as f64) / rate), coins.iter().filter(|c| c.0 >= x).count() as f64);
            (seen - n * p).abs() / (n * p * (1.0 - p)).sqrt()
        };
        [1, 5, 16, 40, 100, 200, 256, 300, 700, 1500, 2500].map(off).into_iter().fold(0.0, f64::max)
    };
    assert!(worst(256.0) < 4.5 && worst(264.0) > 4.5, "{} {}", worst(256.0), worst(264.0));
    for l in 0..13 {
        let ones = coins.iter().filter(|c| (c.0 + c.1) >> l & 1 == 1).count() as f64;
        assert!((ones - n / 2.0).abs() < 4.5 * (n / 4.0).sqrt(), "bit {l}");
    }
}

#[cfg(feature = "lab")]
#[test]
fn counts_meet_the_proof() {
    use pingo::engine;
    let pool = Layout { blocks: 100, attempts: 10 };
    for (t, n, active, bits, levels) in [(5, 5, 3, 169, 6), (7, 10, 4, 183, 7), (17, 25, 17, 326, 7)] {
        let row = params::row(t, n, active).unwrap();
        assert_eq!((1..=25).map(|r| engine::message_bits(&row, pool, r)).sum::<usize>(), 1000 * bits);
        assert_eq!((engine::shape(&row).len(), engine::levels(&row, pool).len()), (bits, levels));
    }
    assert_eq!(engine::shape(&params::row(17, 25, 17).unwrap()).iter().sum::<usize>(), 409);
}

/// Over 200 pools of 1,002 attempts: the correlation of a coin's class with that of later coins, in deviations, and the
/// variance of the pools' means over the binomial one.
fn dependence(coins: &[Vec<u16>]) -> (f64, f64) {
    let (mut worst, mut spread) = (0f64, 0f64);
    for (low, high) in [(0, 82), (0, 256), (512, 2048), (100, 130)] {
        let hit: Vec<Vec<f64>> =
            coins.iter().map(|p| p.iter().map(|&e| (low <= e && e < high) as u8 as f64).collect()).collect();
        let chance = 2f64.powf(-(low as f64) / 256.0) - 2f64.powf(-(high as f64) / 256.0);
        let var = chance * (1.0 - chance);
        for lag in [1, 2, 6, 32, 64, 256, 512] {
            let pairs =
                hit.iter().flat_map(|p| p.iter().zip(&p[lag..])).map(|(a, b)| (a - chance) * (b - chance));
            worst = worst.max(pairs.sum::<f64>().abs() / (var * (200.0 * (1002 - lag) as f64).sqrt()));
        }
        let means = hit.iter().map(|p| (p.iter().sum::<f64>() / 1002.0 - chance).powi(2)).sum::<f64>();
        spread = spread.max((means / 200.0 / (var / 1002.0) - 1.0).abs());
    }
    (worst, spread)
}

/// The control gives each tenth attempt the top bits of the coin 64 places before it.
#[test]
fn coins_of_a_pool_are_independent() {
    let (row, layout) = (params::row(7, 10, 4).unwrap(), Layout { blocks: 167, attempts: 6 });
    let pool = |i: u8| plain(&row, 4, &[i; 64], layout);
    let out = run(&mut Meter::new(7), &group(&row, 4), &[[0; 64]; 7], layout, 0, &mut |_| {});
    let want: Vec<u16> = pool(0).iter().map(|(e, rho)| (e + rho) % 8192).collect();
    assert!(out.iter().all(|c| c.as_ref().is_ok_and(|c| c.masked == want)));
    let mut coins: Vec<Vec<u16>> = (0..200).map(|i| pool(i).iter().map(|c| c.0).collect()).collect();
    let (worst, spread) = dependence(&coins);
    assert!(worst < 4.5 && spread < 0.45, "{worst} {spread}");
    for p in coins.iter_mut() {
        (64..1002).step_by(10).for_each(|k| p[k] = p[k] % 256 + p[k - 64] / 256 * 256);
    }
    assert!(dependence(&coins).0 > 10.0);
}

/// Past 2^16 blocks two of them would have one number, and so one stream of masks. The last layout has a product that
/// passes a word and would wrap to 2.
#[test]
fn a_start_takes_one_to_two_to_the_sixteen_attempts() {
    use pingo::Abort::Refused;
    use pingo::engine::Engine;
    let held = group(&params::row(5, 7, 3).unwrap(), 1);
    let start =
        |blocks, attempts| Engine::start_on(&held[0].parts(), &[4; 64], Layout { blocks, attempts }).err();
    let (most, wraps) = (1 << 16, usize::MAX / 2 + 2);
    for (blocks, attempts) in [(0, 1), (1, 0), (256, 257), (most + 1, 1), (1, most + 1), (wraps, 2)] {
        assert_eq!(start(blocks, attempts), Some(Refused), "{blocks} {attempts}");
        #[cfg(feature = "lab")]
        assert!(Engine::start_without(&held[0].parts(), &[4; 64], Layout { blocks, attempts }, 1).is_err());
    }
    assert_eq!([start(1, 1), start(256, 256), start(most, 1), start(1, most)], [None; 4]);
}

/// The relay takes one message from each signer, of its length and with zero fill bits, and nothing after the last round.
#[test]
fn the_relay_counts_messages_and_rounds() {
    use pingo::Abort::{Malformed, Refused};
    use pingo::engine::{Relay, Replies};
    let (row, layout) = (params::row(5, 7, 3).unwrap(), Layout { blocks: 1, attempts: 2 });
    let (held, mut all) = (group(&row, 1), Vec::new());
    run(&mut Meter::new(5), &held, &[[4; 64]; 5], layout, 0, &mut |t| all.push(t.sent.to_vec()));
    let mut relay = Relay::new(&held[0].d, &[4; 64], layout);
    for (r, sent) in all.iter().enumerate() {
        let more = [&sent[..], &sent[..1]].concat();
        assert!(relay.round(&sent[..4]).err() == Some(Refused) && relay.round(&more).err() == Some(Refused));
        for j in [0, 4] {
            let mut other = [sent.clone(), sent.clone(), sent.clone()];
            other[0][j].push(0);
            other[1][j].pop();
            // Round 13 opens one output and carries none, so its messages have two bits.
            other[2][j][0] |= 0x80;
            let count = if r == 12 { 3 } else { 2 };
            assert!(other[..count].iter().all(|x| relay.round(x).err() == Some(Malformed)), "{r} {j}");
        }
        assert_eq!(matches!(relay.round(sent), Ok(Replies::Last(..))), r + 1 == all.len());
    }
    for bytes in [0, 32, 128] {
        assert_eq!(relay.round(&vec![vec![0; bytes]; 5]).err(), Some(Refused));
    }
}
