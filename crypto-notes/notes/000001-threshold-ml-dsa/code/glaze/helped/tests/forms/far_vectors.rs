//! Whole runs in all forms that reach the second byte of the number of a block, of an attempt and of a series.
use crate::common::{self, Source, Task, ahead, dealt, keys};
use glaze_helped::ahead::Shape;
use glaze_helped::key::Store;
use glaze_helped::rows::{Kind, Plan, find};
use glaze_helped::{Abort, Layout};
use harness::Meter;
use harness::seed::Seeds;
use harness::stock::assert_verifies;
use harness::vectors::Vectors;
use rayon::prelude::*;

const SEEDS: Seeds = Seeds::Fixed("far");
const CTX: &[u8] = b"vectors";
const MSG: &[u8] = b"a message";
/// The first block of a long pool that may sign, and the first attempt of a wide pool that the coordinator may call.
const FROM: usize = 258;
/// A tree of one leaf would not read the number of its block or series.
const LONG: Layout = Layout { blocks: 280, attempts: 2 };
const WIDE: Layout = Layout { blocks: 1, attempts: 270 };

type Notes = Vec<(String, Vec<u8>)>;
type Form = (&'static str, fn() -> Notes);

#[test]
fn far_runs_repeat() {
    let head = "Runs as in runs.txt, ahead.txt and dealt.txt among five holders, and seven on dealt masks, on keys from a\n\
                dealer and on the seeds of the label far. A long pool has 280 blocks of two attempts. It signs twice from block\n\
                258 on, the second time with values ahead, and then from block 2 on until it has passed the blocks that lie 256\n\
                below those used. With helpers ahead each of its blocks is a series, of one attempt under the secret coin, and a\n\
                deep pool has one series of 270 blocks of one attempt and signs from block 258 on. A wide pool has one block of\n\
                270 attempts, and the coordinator calls the first that passes from attempt 258 on (259 on dealt masks). A\n\
                transcript is the digest of all messages of its form so far, without the steps on the block of the wide pool.\n\
                All values are given by their digests.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/far.txt"), head);
    let forms: [Form; 4] = [
        ("online", online),
        ("ahead, plain", || early(false)),
        ("ahead, coin", || early(true)),
        ("dealt", masked),
    ];
    let runs: Vec<_> = forms.par_iter().map(|form| form.1()).collect();
    for (form, run) in forms.iter().zip(runs) {
        run.iter().for_each(|(what, value)| v.digest(&format!("{}, {what}", form.0), value));
    }
    v.finish();
}

/// The stores of the first dealt key that serves these sets.
fn stores(plan: &Plan, set: &[usize], active: &[usize]) -> Vec<Store> {
    let serves = |s: &Vec<Store>| set.iter().all(|&i| s[i].key(set, active).is_ok());
    let deal = |i| keys::deal(plan, &SEEDS.get("deal", 0, i)).ok().map(|d| d.0).filter(serves);
    (0..8).find_map(deal).expect("a key passes its check")
}

/// The replies of these parties, each to the request at its place or to the one request.
fn ask<P: Send>(
    who: &[usize],
    pools: &mut [P],
    requests: &[Vec<u8>],
    step: impl Fn(usize, &mut P, &[u8]) -> Result<Vec<u8>, Abort> + Sync,
) -> Vec<Vec<u8>> {
    let (mut meter, one) = (Meter::new(pools.len()), requests.len() == 1);
    let to = if one { harness::To::All(&requests[0]) } else { harness::To::Each(requests) };
    harness::meter::all(meter.round(who, pools, to, step)).expect("replies")
}

fn fresh(what: &str, i: usize) -> [u8; 32] {
    SEEDS.get(what, i, 1 << 16)
}

/// The signatures of a long pool, and the close of its last block. The runs have the same fields and no trait in common.
macro_rules! long {
    ($out:ident, $meter:ident, $run:ident, [$($all:tt)*], $($task:expr),+) => {
        $out.push(("long pool, transcript".into(), $meter.transcript().to_vec()));
        for p in $run.pools.iter_mut()$($all)* {
            (FROM - 256..LONG.blocks - 257).for_each(|b| p.ahead(b).unwrap());
        }
        $run.next = FROM;
        for ahead in [false, true] {
            $run.ahead = ahead;
            let sig = $run.sign(&mut $meter, $($task),+).unwrap();
            $out.push((format!("long pool, signature in block {}", $run.next - 1), sig));
            $out.push((format!("long pool, transcript with block {}", $run.next - 1), $meter.transcript().to_vec()));
        }
        // No step on a block has touched the block 256 below it.
        let used = $run.next;
        ($run.next, $run.ahead) = (FROM - 256, false);
        while $run.next < used - 256 {
            $run.sign(&mut $meter, $($task),+).unwrap();
        }
        $out.push((format!("long pool, transcript with block {}", $run.next - 1), $meter.transcript().to_vec()));
        let (last, below, mut committed) = (LONG.blocks - 1, LONG.blocks - 257, 0);
        assert!(used <= last && $run.next <= below);
        let asks = [$run.coordinator.commit(last), $run.coordinator.commit(below)];
        for p in $run.pools.iter_mut()$($all)* {
            p.ahead(below).unwrap();
            p.close(last);
            assert!(p.ahead(last).is_err() && p.commit(&asks[0], &[1; 32]).is_err());
            assert!(p.ahead(below).is_err(), "the values ahead are still held");
            committed += p.commit(&asks[1], &[1; 32]).is_ok() as usize;
        }
        assert!(committed >= 3);
    };
}

fn online() -> Notes {
    let plan = keys::plan(&find(Kind::Ramp, false, 5, 3).unwrap());
    let (set, named) = keys::sets(&plan, 1);
    let stores = stores(&plan, &set, &named);
    let (own, approvers) = (keys::keys(&stores, &set, &named), 0b10101);
    let (mut meter, mut out) = (Meter::new(5).with_transcript(), Notes::new());
    let mut run = common::pool(&mut meter, &own, LONG, Source::Engine, SEEDS, 0, &|_, _| {}).unwrap();
    long!(out, meter, run, [.flatten()], Task { approvers, stores: &stores, ctx: CTX, msg: MSG });
    let mut run = common::pool(&mut meter, &own, WIDE, Source::Engine, SEEDS, 1, &|_, _| {}).unwrap();
    out.push(("wide pool, transcript".into(), meter.transcript().to_vec()));
    let (c, order, pools, g) = (&run.coordinator, &run.order, &mut run.pools, &run.group);
    let active: Vec<usize> = c.actives(0).iter().map(|&p| order[p]).collect();
    let sent =
        ask(&active, pools, &[c.commit(0)], |i, p, m| p.as_mut().unwrap().commit(m, &fresh("commit", i)));
    let (mut s, each) = c.reveal(c.committed(0, &sent).unwrap(), approvers, CTX, MSG).unwrap();
    let sent = ask(order, pools, &each, |i, p, m| match (p.as_mut().unwrap(), (approvers >> i) & 1) {
        (p, 1) => p.approve(m, &common::approval(g, &set, i, CTX, MSG)),
        (p, _) => p.help(m),
    });
    let mut by_party = vec![Vec::new(); 5];
    order.iter().zip(sent).for_each(|(&i, m)| by_party[i] = m);
    let request = c.revealed(&mut s, &by_party).unwrap();
    let sent = ask(&active, pools, &[request], |i, p, m| p.as_mut().unwrap().score(m, &fresh("score", i)));
    let (k, request) = c.scored_from(&mut s, &sent, FROM).unwrap().expect("an attempt passes");
    let proofs = ask(&active, pools, &[request], |_, p, m| p.as_mut().unwrap().prove(m));
    let each = c.proved(&mut s, &proofs).unwrap();
    let answers = ask(order, pools, &each, |_, p, m| p.as_mut().unwrap().answer(m));
    assert_verifies(&g.public.pk, CTX, MSG, &c.answered(s, &answers).unwrap().expect("a signature"));
    out.push((format!("wide pool, replies to Prove on attempt {k}"), proofs.concat()));
    out.push(("wide pool, replies to Answer".into(), answers.concat()));
    out
}

fn early(coin: bool) -> Notes {
    let plan = ahead::plan(&find(Kind::Ramp, false, 5, 3).unwrap());
    let (set, signers) = ahead::sets(&plan, 1);
    let own = keys::keys(&stores(&plan, &set, &signers), &set, &signers);
    let (mut meter, mut out, number) = (Meter::new(5).with_transcript(), Notes::new(), 2 * coin as u64);
    let long = Shape { coin, series: LONG.blocks, blocks: 1, attempts: LONG.attempts - coin as usize };
    let mut run = ahead::pool(&mut meter, &own, long, Source::Engine, SEEDS, number, &|_, _| {}).unwrap();
    long!(out, meter, run, [.flatten()], CTX, MSG);
    if !coin {
        let deep = Shape { coin, series: 1, blocks: WIDE.attempts, attempts: 1 };
        let mut run = ahead::pool(&mut meter, &own, deep, Source::Engine, SEEDS, 4, &|_, _| {}).unwrap();
        run.next = FROM;
        out.push(("deep pool, signature".into(), run.sign(&mut meter, CTX, MSG).unwrap()));
        out.push(("deep pool, transcript".into(), meter.transcript().to_vec()));
        let ask = run.coordinator.commit(deep.blocks - 1);
        assert!(run.used as usize + FROM < deep.blocks, "the last block was not asked");
        assert!(
            run.pools.iter_mut().flatten().all(|p| p.commit(&ask, &[1; 32]).is_err()),
            "a call spends the series"
        );
    }
    let wide = Shape { coin, series: 1, blocks: 1, attempts: WIDE.attempts };
    let mut run = ahead::pool(&mut meter, &own, wide, Source::Engine, SEEDS, number + 1, &|_, _| {}).unwrap();
    out.push(("wide pool, transcript".into(), meter.transcript().to_vec()));
    let (c, a, pools) = (&run.coordinator, &run.signers, &mut run.pools);
    let sent = ask(a, pools, &[c.commit(0)], |i, p, m| p.as_mut().unwrap().commit(m, &fresh("commit", i)));
    let (mut s, request) = c.reveal(c.committed(0, &sent).unwrap(), CTX, MSG).unwrap();
    let approval = |i| ahead::approval(&own[0], i, CTX, MSG);
    let sent = ask(a, pools, &[request], |i, p, m| p.as_mut().unwrap().approve(m, &approval(i)));
    let request = c.revealed(&mut s, &sent).unwrap();
    let sent = ask(a, pools, &[request], |i, p, m| p.as_mut().unwrap().score(m, &fresh("score", i)));
    let (k, request) = c.scored(&mut s, &sent, FROM).unwrap().expect("an attempt passes");
    let mut replies = ask(a, pools, &[request], |_, p, m| p.as_mut().unwrap().prove(m));
    let mut each = c.proved(&mut s, &replies).unwrap();
    out.push((format!("wide pool, replies to Prove on attempt {k}"), replies.concat()));
    if coin {
        let parts = ask(a, pools, &each, |_, p, m| p.as_mut().unwrap().coin(m));
        let request = c.coined(&mut s, &parts).unwrap();
        replies = ask(a, pools, &[request], |_, p, m| p.as_mut().unwrap().second(m));
        each = c.folded(&mut s, &replies).unwrap();
        out.push((
            "wide pool, parts of the coin and second parts".into(),
            [parts, replies].concat().concat(),
        ));
    }
    let opened = ask(a, pools, &each, |_, p, m| p.as_mut().unwrap().open(m));
    let request = c.opened(&mut s, &opened).unwrap();
    let answers = ask(a, pools, &[request], |_, p, m| p.as_mut().unwrap().answer(m));
    assert_verifies(&run.group.public.pk, CTX, MSG, &c.answered(s, &answers).unwrap().expect("a signature"));
    out.push(("wide pool, replies to Open and Answer".into(), [opened, answers].concat().concat()));
    out
}

fn masked() -> Notes {
    // Among five holders a deal has one reader, so its tree has no node.
    let (own, approvers) = (dealt::dealt(&dealt::plan(7, 10, 2), SEEDS), 0b1010101);
    let (mut meter, mut out) = (Meter::new(7).with_transcript(), Notes::new());
    let mut run = dealt::pool(&mut meter, &own, LONG, Source::Engine, SEEDS, 0, &|_, _| {}).unwrap();
    long!(out, meter, run, [], approvers, CTX, MSG);
    let mut run = dealt::pool(&mut meter, &own, WIDE, Source::Engine, SEEDS, 1, &|_, _| {}).unwrap();
    out.push(("wide pool, transcript".into(), meter.transcript().to_vec()));
    let (c, all, pools, g) = (&run.coordinator, &run.all, &mut run.pools, &run.group);
    let sent = ask(all, pools, &[c.commit(0)], |i, p, m| p.commit(m, &fresh("commit", i)));
    let (mut s, each) = c.reveal(c.committed(0, &sent).unwrap(), approvers, CTX, MSG).unwrap();
    let sent = ask(all, pools, &each, |i, p, m| match (approvers >> i) & 1 {
        1 => p.approve(m, &common::approval(g, all, i, CTX, MSG)),
        _ => p.help(m),
    });
    let request = c.revealed(&mut s, &sent).unwrap();
    let sent = ask(all, pools, &[request], |i, p, m| p.score(m, &fresh("score", i)));
    let passes = |k: &usize| c.scored(&mut s, &sent, *k).unwrap().is_some_and(|called| called.0 == *k);
    let passing: Vec<usize> = (256..WIDE.attempts).filter(passes).collect();
    out.push(("wide pool, attempts past 255 that pass".into(), format!("{passing:?}").into_bytes()));
    // The scores of attempt 258 also pass on the coin of attempt 2.
    let (k, request) = c.scored(&mut s, &sent, FROM + 1).unwrap().expect("an attempt passes");
    let proofs = ask(all, pools, &[request], |i, p, m| p.prove(m, &fresh("prove", i)));
    let each = c.proved(&mut s, &proofs).unwrap();
    let answers = ask(all, pools, &each, |_, p, m| p.answer(m));
    assert_verifies(&g.public.pk, CTX, MSG, &c.answered(s, &answers).unwrap().expect("a signature"));
    out.push((format!("wide pool, replies to Prove on attempt {k}"), proofs.concat()));
    out.push(("wide pool, replies to Answer".into(), answers.concat()));
    out
}
