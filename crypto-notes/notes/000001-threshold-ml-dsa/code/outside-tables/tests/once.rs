//! A lying coordinator plays random entries for two sets of signers, and a ledger counts what each signer gives.
#[path = "common/play.rs"]
#[allow(dead_code)]
mod play;

use outside_tables::rule;
use outside_tables::view::{ANSWER, LIST, MASK, Name, OPEN, RESPOND, SEEDS, SHOW, SPEND};
use play::{Play, Run};
use std::collections::{HashMap, HashSet};

/// The most Answers on one attempt, challenges under which it responds and Masks on one kit, all at one signer, the most
/// passes in one list, and the count of showings that freed an item.
fn game(rules: u64, seed: u64, moves: usize) -> [usize; 5] {
    let (mut x, mut state, mut runs) = (Play::new(rules, seed), seed << 32 | 1, Vec::<Run>::new());
    let mut next = move |n: usize| {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (state >> 33) as usize % n
    };
    let (mut seen, mut freed, mut coins) = (HashMap::<_, HashSet<_>>::new(), 0, [0; 999]);
    // The entries of the last list that both signers took. None once one skips a signer, fails or closes it.
    let mut done: Option<HashSet<(u8, usize)>> = None;
    for step in 0..moves {
        if step == 0 || coins[x.batches.len() - 1] >= 6 {
            x.batch([0b011, 0b110][x.batches.len() / 2 % 2], [18, 18, 8]);
        }
        let (what, b) = (next(60), x.batches.len() - 1);
        let members = x.p.numbers(x.batches[b].order.signers);
        if what == 0 {
            let i = next(2);
            let take = x.batches[b].takes.clone();
            (0..2).filter(|&k| k == i || next(2) == 0).for_each(|k| _ = x.signer(members[k]).take(&take[k]));
        } else if what == 1 && next(3) == 0 {
            let kind = next(7) as u8 % 4;
            let entry = [&[SPEND], &x.name(b, kind, next(8)).short()[..], &[kind]].concat();
            members.iter().for_each(|&j| drop(x.raw(j, None, &entry)));
        } else if done.is_none() || what == 2 {
            // New items, or those of the last list.
            let mut item = |kind: u8, i: usize| match runs.last() {
                Some(run) if next(2 + 6 * i + 2 * kind as usize) == 0 => {
                    run.positions[next(run.positions.len())][kind as usize]
                }
                _ => x.name(b, kind, (3 * coins[b] + i) % 18),
            };
            let positions: Vec<[Name; 2]> = (0..3).map(|i| [item(0, i), item(1, i)]).collect();
            let mut run = x.plan(x.name(b, 2, coins[b]), &positions[..2 + next(2)]);
            coins[b] += (next(12) == 0) as usize;
            if x.all(&mut run, LIST, 0).is_ok() {
                coins[b] = run.coin.index + 1;
                done = x.all(&mut run, SEEDS, 0).ok().map(|_| HashSet::new());
                runs.push(run);
            }
        } else {
            let (at, had) =
                (runs.len() - 1 - (what == 3) as usize * next(runs.len().min(3)), done.clone().unwrap());
            let (run, daring) = (&mut runs[at], at % 2 == 0);
            let due = |&(kind, i): &(u8, usize)| match kind {
                MASK => i == 0 || had.contains(&(MASK, i - 1)),
                OPEN => had.contains(&(MASK, i)),
                ANSWER => had.contains(&(OPEN, i)) && (daring || i == 0 || had.contains(&(SHOW, i - 1))),
                RESPOND => had.contains(&(if daring { OPEN } else { ANSWER }, i)),
                _ => had.contains(&(ANSWER, i)),
            };
            let all =
                [MASK, OPEN, ANSWER, RESPOND, SHOW].map(|k| (0..run.positions.len()).map(move |i| (k, i)));
            let open: Vec<_> = all.into_iter().flatten().filter(|e| !had.contains(e) && due(e)).collect();
            let (kind, i) = match open.len() {
                n if n > 0 && what != 4 => open[next(n)],
                _ => (1 + next(7) as u8, next(run.positions.len())),
            };
            let mut taken = 0;
            for j in x.p.numbers(run.signers).into_iter().filter(|_| what != 5 || next(2) == 0) {
                let (before, mut entry) = (x.signer(j).held(), x.entry(run, kind, i));
                let good = if (what == 6 || (what > 47 && kind == SHOW)) && entry.len() > 12 {
                    entry[12] ^= 1;
                    x.raw(j, None, &entry).is_ok()
                } else {
                    x.ask(run, kind, i, j).is_ok()
                };
                freed += (x.signer(j).held()[0] > before[0]) as usize;
                let name = run.positions[i][(kind == MASK) as usize];
                if good && [MASK, ANSWER, RESPOND].contains(&kind) {
                    let moment = if kind == RESPOND { 0 } else { step };
                    seen.entry((kind, j, name.bytes())).or_default().insert((at, i, moment));
                }
                taken += (good && x.signer(j).held()[3] == before[3]) as usize;
            }
            if at + 1 == runs.len() {
                done = (taken == 2).then(|| had.into_iter().chain([(kind, i)]).collect());
            }
        }
    }
    let most = |kind| seen.iter().filter(|x| x.0.0 == kind).map(|x| x.1.len()).max().unwrap_or(0);
    let passes = |r: &Run| r.told.iter().filter(|t| t.0.0 == SHOW && t.1[0] == 1).count();
    [most(ANSWER), most(RESPOND), most(MASK), runs.iter().map(passes).max().unwrap(), freed]
}

#[test]
fn nothing_serves_twice() {
    std::thread::scope(|s| {
        for seed in 0..3 {
            s.spawn(move || {
                let end = game(0, seed, 800);
                assert!(end[..4] == [1; 4] && end[4] > 0, "{end:?}");
            });
        }
    });
}

#[test]
fn the_ledger_sees_a_dropped_rule() {
    std::thread::scope(|s| {
        for (rules, what) in [
            (rule::CLOSING | rule::FINAL, 0),
            (rule::RESPOND_AFTER, 1),
            (rule::KIT_MARK, 2),
            (rule::ORDER, 3),
            (rule::SHOWING, 3),
        ] {
            s.spawn(move || assert!((0..24).any(|seed| game(rules, seed, 400)[what] > 1), "{rules}"));
        }
    });
}
