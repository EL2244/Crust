//! Premises of the ties to Lean (lean/LAWS.md), played against the crate.
use glaze_helped::Layout;
use glaze_helped::dealt::engine::{Engine, Next, Parts, Relay, Replies, levels};
use glaze_helped::dealt::groups::Groups;
use glaze_helped::rows::DEALT_ROWS;
use pingo::params::{Derived, derive};
use rayon::prelude::*;

type Messages = Vec<Vec<u8>>;

/// The numbers of the two rows among 25.
fn rows() -> [Derived; 2] {
    [0, 1].map(|i| derive(&DEALT_ROWS[i].base))
}

/// Numbers that follow from a seed.
fn numbers(seed: usize) -> impl FnMut() -> usize {
    let mut x = pingo::hash::xof("pingo/laws", &[&seed.to_le_bytes()]);
    move || {
        let mut b = [0; 4];
        x.squeeze(&mut b);
        u32::from_le_bytes(b) as usize
    }
}

/// The messages of an honest run, round by round, and what at_last says after each.
fn honest(d: &Derived, a: usize, layout: Layout) -> (Vec<Messages>, Vec<bool>) {
    let keys: Vec<_> = (0..25).into_par_iter().map(|me| Groups::dealt(25, me, a, &[1])).collect();
    let parts = |j: usize| Parts { d, keys: &keys[j] };
    let start = |j| Engine::start(parts(j), &[1; 64], layout);
    let (mut engines, mut sent): (Vec<_>, Messages) = (0..25).into_par_iter().map(start).unzip();
    let (mut relay, mut log, mut last) = (Relay::new(d, a, &[1; 64], layout), Vec::new(), Vec::new());
    while !engines.is_empty() {
        let (Replies::Each(replies) | Replies::Last(replies, _)) = relay.round(&sent).unwrap();
        last.push(engines[0].at_last());
        assert!(engines.iter().all(|e| e.at_last() == engines[0].at_last()));
        log.push(sent);
        let step = |(j, e): (usize, Engine)| match e.step(parts(j), &replies[j], &[j as u8; 32]).unwrap() {
            Next::Send(e, out) => Some((e, out)),
            Next::Pass(_) => None,
        };
        (engines, sent) = engines.into_par_iter().enumerate().filter_map(step).unzip();
    }
    (log, last)
}

/// Refine.PingoHelped.Dealt.MeetsDeals, start: on layouts of 1 to 2^16 attempts, Engine::start returns, with a value
/// that its arguments fix.
#[test]
fn law_meets_deals_start() {
    let mut next = numbers(0);
    let mut cases = vec![(1, 1 << 16, 1), (4, 1, 1 << 16), (3, 256, 256), (2, 257, 255), (6, 100, 100)];
    cases.extend(
        (1..=6).flat_map(|a| [(a, 1, 1), (a, 64, 1), (a, 5, 13), (a, 1 + next() % 90, 1 + next() % 40)]),
    );
    cases.into_par_iter().enumerate().for_each(|(k, (a, blocks, attempts))| {
        let (d, keys, pid) = (&rows()[k % 2], Groups::dealt(25, 7 * k % 25, a, &[2]), [k as u8; 64]);
        let start = || Engine::start(Parts { d, keys: &keys }, &pid, Layout { blocks, attempts });
        let (engine, out) = start();
        assert!(!engine.at_last() && (blocks * attempts > 5000 || out == start().1));
    });
    // The state shows in all later messages.
    let run = || honest(&rows()[1], 2, Layout { blocks: 3, attempts: 5 }).0;
    assert!(run() == run());
}

/// Refine.PingoHelped.Dealt.MeetsDeals, last: Engine::at_last returns in each state, with a value that the state fixes.
#[test]
fn law_meets_deals_last() {
    for (d, a, blocks, attempts) in [(0, 1, 1, 1), (1, 2, 3, 23), (0, 4, 2, 8)] {
        let (log, last) = honest(&rows()[d], a, Layout { blocks, attempts });
        assert!((0..log.len()).all(|r| last[r] == (r + 1 == log.len())));
    }
}

/// Refine.PingoHelped.Dealt.Pools, new and round: Relay::new returns, and Relay::round returns on all messages in each
/// state that it reaches.
#[test]
fn law_pools_new_round() {
    for (d, a, blocks, attempts) in [(0, 1, 1, 1), (1, 3, 5, 13), (0, 6, 2, 32)] {
        let (d, layout) = (&rows()[d], Layout { blocks, attempts });
        let log = honest(d, a, layout).0;
        let refused = (0..12 * log.len()).into_par_iter().filter(|k| {
            let (mut relay, mut next) = (Relay::new(d, a, &[1; 64], layout), numbers(*k));
            let (at, j) = (k % log.len(), next() % 25);
            let mut x = log[at].clone();
            let len = x[j].len();
            match k / log.len() {
                0 => x.clear(),
                1 => drop(x.pop()),
                2 => x.push(Vec::new()),
                3 => x[j].clear(),
                4 => x[j].truncate(next() % len),
                5 => x[j].resize(len + 1 + next() % 99, 1),
                6 => x[j].fill(0xff),
                7 => x.iter_mut().for_each(|m| m.fill(0xff)),
                8 => x[j].iter_mut().for_each(|b| *b = next() as u8),
                9 => x[j][next() % len] ^= 1 << (next() % 8),
                10 => x[j] = log[next() % log.len()][j].clone(),
                _ => x = log[(at + 1) % log.len()].clone(),
            }
            // The true messages follow a refused change, and two calls follow the last round.
            let mut refused = false;
            for (r, round) in log.iter().enumerate() {
                refused |= r == at && relay.round(&x).is_err();
                assert!((r == at && !refused) || relay.round(round).is_ok());
            }
            assert!(relay.round(&x).is_err() && relay.round(&log[log.len() - 1]).is_err());
            refused
        });
        assert!(refused.count() >= 6 * log.len());
    }
    // The largest layouts, on messages of other lengths.
    for (a, blocks, attempts) in [(1, 1 << 16, 1), (6, 1, 1 << 16)] {
        let mut relay = Relay::new(&rows()[1], a, &[1; 64], Layout { blocks, attempts });
        assert!([0, 1, 768, 1 << 16].iter().all(|&len| relay.round(&vec![vec![7; len]; 25]).is_err()));
    }
}

/// A start, and a relay through all rounds on messages of the true lengths that no signer has formed. The terms of a
/// round grow with the count of attempts.
fn relay_on((d, a, blocks, attempts): (usize, usize, usize, usize)) {
    let (d, layout, macs) = (&rows()[d], Layout { blocks, attempts }, 32 * 24);
    let small = honest(d, 1, Layout { blocks: 1, attempts: 8 }).0;
    let keys = Groups::dealt(25, 0, a, &[1]);
    let first = Engine::start(Parts { d, keys: &keys }, &[1; 64], layout).1;
    let mut relay = Relay::new(d, a, &[1; 64], layout);
    assert!(relay.round(&vec![first; 25]).is_ok());
    let tail = |r: usize| [32, macs, 32 + macs].get(r - 1).copied().unwrap_or(0);
    let terms = (1..26).map(|r| ((small[r][0].len() - tail(r)) * layout.count()).div_ceil(8) + tail(r));
    let check = levels(&d.row, layout).into_iter().map(|b| 32 * (2 * b - 2)).chain([macs, 32 * 11 + macs]);
    let ends = terms.chain(check).enumerate().map(|(r, len)| {
        // All but one send zeros, and the bits that hold no value are clear.
        let (mut x, byte) = (vec![vec![0; len]; 25], if layout.count() % 8 == 0 { 0xff } else { 1 });
        x[r % 25].fill(byte);
        matches!(relay.round(&x).unwrap(), Replies::Last(_, coins) if coins.masked.len() == layout.count())
    });
    assert!(ends.last().unwrap());
}

/// The same on large layouts.
#[test]
fn law_pools_round_at_the_largest_layouts() {
    [(1, 6, 1, 1 << 12), (1, 4, 255, 257)].into_par_iter().for_each(relay_on);
}

/// The same for each count of receivers, with most blocks and with most attempts in a block. Record: runs/laws-long.txt.
#[test]
#[ignore = "five minutes of processor time and 12 GB"]
fn long_start_and_relay_at_the_largest_layouts() {
    let all: Vec<_> = (1..=6).flat_map(|a| [(0, a, 1 << 16, 1), (1, a, 1, 1 << 16)]).collect();
    all.chunks(4).for_each(|some| some.par_iter().copied().for_each(relay_on));
}
