//! Pingo with helpers ahead, on a generated ramp key for 3 of 5 and the real engines, in both forms. The signers at the
//! places 0 and 1 are corrupt and run again on their own bytes. The source of the signer at place 2 repeats, and it
//! approves both messages. The two helpers run once. A signer that is ready twice also proves and opens twice in each
//! series, which these plays do not use.
#[allow(dead_code, unexpected_cfgs)]
#[path = "../../../glaze/helped/tests/common/mod.rs"]
mod common;
use attacks_pingo::{expect, forges, from_signatures, say};
use common::{ahead, keys};
use glaze_helped::ahead::lab::{Cheat, ECHO};
use glaze_helped::ahead::{After, Coordinator, Pool, Shape};
use glaze_helped::key::Key;
use glaze_helped::rows::{Kind, find};
use harness::Meter;
use harness::seed::Seeds;
use std::sync::Arc;

const S: Seeds = Seeds::Fixed("helpers ahead");
type List = Vec<Vec<u8>>;
type Reply = Result<Vec<u8>, glaze_helped::Abort>;

/// The messages of all holders that the coordinator has kept.
#[derive(Default)]
struct Log {
    names: List,
    engines: Vec<List>,
    points: List,
    echoes: List,
}

/// A pool up to Ready. The first count places run, place 2 on the numbered bytes of Name and Roots and the others on
/// their first ones, and the log stands for the others. It gives the step at which place 2 refuses.
fn pool(
    keys: &[Arc<Key>],
    shape: Shape,
    count: usize,
    ([name, roots], off): ([u64; 2], u32),
    log: &mut Log,
) -> Result<(Coordinator, Vec<Pool>), &'static str> {
    let (mut c, request) =
        Coordinator::new(keys[0].group().clone(), keys[0].set(), keys[0].active(), shape).unwrap();
    let bytes = |p: usize, x: u64| if p == 2 { x } else { 0 };
    let most = [shape.series, shape.blocks, shape.attempts];
    let named =
        |p: usize| Pool::name(keys[p].clone(), &request, most, &S.get("name", p, bytes(p, name))).unwrap();
    let (mut pools, names): (Vec<_>, List) = (0..count).map(named).unzip();
    let first = count == 5;
    let fill = |new: List, kept: &mut List| {
        if first {
            *kept = new.clone();
        }
        [&new[..], &kept[count..]].concat()
    };
    (0..3).for_each(|p| pools[p].cheat(Cheat { off: if p == 2 { off } else { ECHO }, ..Cheat::default() }));
    let list = c.named(&fill(names, &mut log.names)).unwrap();
    let (mut sent, mut round): (List, _) = (pools.iter_mut().map(|x| x.start(&list).unwrap()).collect(), 0);
    let last = loop {
        if first {
            log.engines.push(sent.clone());
        }
        round += 1;
        match c.engines(&log.engines[round - 1]).unwrap() {
            After::Engines(m) => {
                sent = pools.iter_mut().zip(&m).map(|(x, m)| x.engines(m).unwrap()).collect()
            }
            After::Roots(m) => break m,
        }
    };
    let mut rooted = vec![Vec::new(); count];
    for p in [2, 0, 1, 3, 4].into_iter().take(count) {
        let sent = pools[p].roots(&last[p], &S.get("roots", p, bytes(p, roots)));
        rooted[p] = sent.map_err(|_| "refuses the last reply of the recorded engines")?;
    }
    let lists = c.rooted(&rooted[..3]).unwrap();
    let points =
        fill(pools.iter_mut().zip(&lists).map(|(x, m)| x.toss(m).unwrap()).collect(), &mut log.points);
    let toss = c.tossed(&points).unwrap();
    let echoes = fill(pools.iter_mut().map(|x| x.echo(&toss).unwrap()).collect(), &mut log.echoes);
    let tags = c.echoed(&echoes).unwrap();
    pools[2].ready(&tags[2]).map_err(|_| "refuses the recorded tags")?;
    (0..2).for_each(|p| pools[p].ready(&tags[p]).unwrap());
    pools.truncate(3);
    Ok((c, pools))
}

/// Block b on a message, from attempt number from on. Place 2 takes the numbered bytes at Commit, and all take new ones
/// at Score. It gives the called attempt and the signature.
fn block(
    keys: &[Arc<Key>],
    (c, pools): &mut (Coordinator, Vec<Pool>),
    coin: bool,
    (b, from): (usize, usize),
    commit: u64,
    message: &[u8],
) -> Option<(usize, Vec<u8>)> {
    let mut each = |step: &dyn Fn(usize, &mut Pool) -> Reply| -> List {
        pools.iter_mut().enumerate().map(|(p, x)| step(p, x).unwrap()).collect()
    };
    let count = |p: usize| b as u64 + if p == 2 { commit } else { 0 };
    let sent = each(&|p, x| x.commit(&c.commit(b), &S.get("commit", p, count(p))));
    let (mut s, m) = c.reveal(c.committed(b, &sent).unwrap(), b"", message).unwrap();
    let sent = each(&|p, x| x.approve(&m, &ahead::approval(&keys[p], keys[p].party(), b"", message)));
    let m = c.revealed(&mut s, &sent).unwrap();
    let sent = each(&|p, x| x.score(&m, &S.get(std::str::from_utf8(message).unwrap(), p, b as u64)));
    let (k, m) = c.scored(&mut s, &sent, from).unwrap()?;
    let mut asks = c.proved(&mut s, &each(&|_, x| x.prove(&m))).unwrap();
    if coin {
        let m = c.coined(&mut s, &each(&|p, x| x.coin(&asks[p]))).unwrap();
        asks = c.folded(&mut s, &each(&|_, x| x.second(&m))).unwrap();
    }
    let m = c.opened(&mut s, &each(&|p, x| x.open(&asks[p]))).unwrap();
    let signature = c.answered(s, &each(&|_, x| x.answer(&m))).unwrap()?;
    harness::stock::assert_verifies(&keys[0].group().public.pk, b"", message, &signature);
    Some((k, signature))
}

#[test]
fn repeated_bytes_at_the_one_honest_signer() {
    let plan = ahead::plan(&find(Kind::Ramp, false, 5, 3).unwrap());
    let (set, signers) = ahead::sets(&plan, 1);
    let keys = keys::keys(&keys::generated(&mut Meter::new(5), &plan, S).stores, &set, &signers);
    let pk = &keys[0].group().public.pk;
    for coin in [false, true] {
        let (shape, mut log) = (Shape { coin, series: 5, blocks: 1, attempts: 6 }, Log::default());
        let mut one = pool(&keys, shape, 5, ([0, 0], 0), &mut log).unwrap();
        let first: Vec<_> = (0..5).map(|b| block(&keys, &mut one, coin, (b, 0), 0, b"one")).collect();
        let form = if coin { "secret coin" } else { "plain form" };
        let cases = [
            (([0, 0], 0), 0, "Name, Roots and Commit repeat"),
            (([0, 0], 0), 100, "Name and Roots repeat"),
            (([0, 1], 0), 100, "Name repeats"),
            (([0, 1], ECHO), 100, "Name repeats, with no test of the echo"),
            (([1, 1], 0), 100, "control, nothing repeats, and the list holds the new hash"),
        ];
        for (bytes, commit, what) in cases {
            let due = bytes.0 == [0, 0] || bytes.1 == ECHO;
            let mut two = match pool(&keys, shape, 3, bytes, &mut log) {
                Ok(ready) => ready,
                Err(why) => {
                    say!("{form}, {what}: the signer {why}");
                    expect(!due);
                    continue;
                }
            };
            let (mut pairs, mut forged) = (0, 0);
            for (b, (k, x)) in first.iter().enumerate().filter_map(|(b, x)| Some((b, x.as_ref()?))) {
                let second = block(&keys, &mut two, coin, (b, *k), commit, b"two");
                let Some((_, y)) = second.filter(|y| y.0 == *k) else { continue };
                pairs += 1;
                forged += usize::from(from_signatures(x, &y).is_some_and(|s1| forges(pk, &s1)));
            }
            say!(
                "{form}, {what}: ready with no helper; {pairs} pairs of signatures on one attempt, {forged} forge"
            );
            expect(due && pairs > 1 && forged == if commit == 0 { pairs } else { 0 });
        }
    }
}
