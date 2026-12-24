#![cfg(feature = "locked")]
//! Freshet: the tries at a session, on the actors of the preparation with no chain. Links take 20 ms, and unless a play
//! says otherwise the patience is 10 s and the wait 300 ms. Cheaters run the actor, and drop, change or hold back what it
//! sends.

#[path = "../../locked/tests/net/mod.rs"]
mod net;
#[path = "shared/freshet_stored.rs"]
mod stored;

use chain_locked::desk::Request;
use chain_locked::prepare::wire::*;
use commonware_p2p::{Recipients, Sender};
use commonware_runtime::{Clock, Runner as _, deterministic::Runner};
use commonware_utils::channel::oneshot;
use net::{Change, EPOCH, Net};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};
use std::sync::{Arc, Mutex};
use std::time::Duration;
use stored::stored;

fn millis(count: u64) -> Duration {
    Duration::from_millis(count)
}

fn only(test: impl Fn(usize, Head) -> bool + Send + Sync + 'static) -> Change {
    Arc::new(move |to, head, _| test(to, head))
}

/// The milliseconds until all these members hold a card for the epoch, or at the end of the time one of them.
async fn carded(net: &Net, who: &[usize], epoch: u64, most: u64, mut each: impl FnMut(u64)) -> Option<u64> {
    let holds = |i: &usize| net.desk(*i).lock().cards.contains_key(&epoch);
    let start = net.context.current();
    let passed = || net.context.current().duration_since(start).unwrap().as_millis() as u64;
    while passed() < most {
        if who.iter().all(holds) {
            return Some(passed());
        }
        each(passed());
        net.context.sleep(millis(5)).await;
    }
    who.iter().any(holds).then_some(most)
}

/// Three of ten members cheat, at places that lie apart. The first of them among the coordinators of an epoch runs on a
/// patience of 120 ms, so it invites to its try early. It tells whether such an invitation left, and
/// whether the honest members take a cheater's card.
fn hasty(epoch: u64) -> [bool; 2] {
    Runner::default().start(|context| async move {
        let (mut net, cheaters) = (Net::new(context, 10).await, [2, 5, 8]);
        let first = (0..4).map(|k| (epoch as usize + k) % 10).find(|i| cheaters.contains(i));
        let (senders, calm) = (Arc::new(Mutex::new(BTreeMap::new())), net.config.clone());
        let early = Arc::new(AtomicBool::new(false));
        for i in 0..10 {
            let hurries = first == Some(i) && epoch as usize % 10 != i;
            (net.config.patience, net.config.wait) =
                if hurries { (millis(120), millis(60)) } else { (calm.patience, calm.wait) };
            let (seen, invited) = (senders.clone(), early.clone());
            let note: Change = Arc::new(move |_, head, bytes| {
                invited.fetch_or(hurries && head.kind == INVITE, SeqCst);
                if head.kind == CARD && Head::read(bytes).unwrap().2 == 0 {
                    seen.lock().unwrap().insert(bytes[HEAD..HEAD + 64].to_vec(), i);
                }
                true
            });
            net.launch(i, note).await;
        }
        (0..10).for_each(|i| net.tell(i, Request::Begin { party: net.parties[i].clone(), epoch }));
        let honest: Vec<_> = (0..10).filter(|i| !cheaters.contains(i)).collect();
        carded(&net, &honest, epoch, 40_000, |_| ()).await.unwrap();
        let card = net.desk(0).lock().cards[&epoch].clone();
        [early.load(SeqCst), cheaters.contains(&senders.lock().unwrap()[&card[..64]])]
    })
}

#[test]
fn a_try_ahead_of_its_turn() {
    let runs: Vec<_> = (10..20).map(hasty).collect();
    let [early, led] = [0, 1].map(|k| runs.iter().filter(|run| run[k]).count());
    stored(
        "early try, N = 10, three cheaters",
        &format!("early invitations in {early} of 10 epochs, {led} led by cheaters"),
    );
}

type Who = [&'static [usize]; 3];

/// The time to a card if some members enter late. Greeters answer invitations and send nothing else.
fn late(n: usize, patience: u64, [off, greeters, late]: Who, delay: u64) -> Option<u64> {
    Runner::default().start(|context| async move {
        let mut net = Net::new(context, n).await;
        net.config.patience = millis(patience);
        for i in (0..n).filter(|i| !off.contains(i)) {
            net.launch(i, only(move |_, head| !greeters.contains(&i) || head.kind == REPLY + INVITE)).await;
        }
        net.up().into_iter().filter(|i| !late.contains(i)).for_each(|i| net.enter(i));
        net.context.sleep(millis(delay)).await;
        late.iter().for_each(|i| net.enter(*i));
        carded(&net, &net.up(), EPOCH, 4 * patience, |_| ()).await
    })
}

/// The least delay, in steps of 100 ms, from which no try gives a card.
fn edge(n: usize, patience: u64, who: Who) -> u64 {
    let (mut good, mut bad) = (0, 128);
    assert!(late(n, patience, who, 0).is_some() && late(n, patience, who, 100 * bad).is_none());
    while bad - good > 1 {
        let middle = (good + bad) / 2;
        *if late(n, patience, who, 100 * middle).is_some() { &mut good } else { &mut bad } = middle;
    }
    100 * bad
}

#[test]
fn members_that_enter_late() {
    let cases: [(_, _, _, Who); 8] = [
        (4, 10_000, "f + 1 late", [&[], &[], &[1, 2]]),
        (4, 10_000, "one late beside f silent", [&[3], &[], &[2]]),
        (4, 10_000, "one late beside f greeters", [&[], &[1], &[2]]),
        (4, 30_000, "one late beside f greeters", [&[], &[1], &[2]]),
        (7, 10_000, "f + 1 late", [&[], &[], &[3, 4, 5]]),
        (7, 10_000, "one late beside f silent", [&[0, 1], &[], &[3]]),
        (7, 10_000, "one late beside f greeters", [&[], &[3, 4], &[5]]),
        (7, 30_000, "one late beside f greeters", [&[], &[3, 4], &[5]]),
    ];
    for (n, patience, what, who) in cases {
        // The silent members lead the first tries.
        let calm = late(n, patience, who, 0).unwrap() % patience;
        let gave = format!("a try takes {calm} ms, no card from {} ms on", edge(n, patience, who));
        stored(&format!("late entry, N = {n}, patience {patience} ms, {what}"), &gave);
    }
}

/// The silent members lead all tries but the first. One member stops 200 ms into this try, and enters again.
fn restart(n: usize, pause: Option<u64>) -> bool {
    Runner::default().start(|context| async move {
        let off: Vec<_> = (1..=(n - 1) / 3).map(|k| (EPOCH as usize + k) % n).collect();
        let mut net = Net::new(context, n).await.begin(&off, &[]).await;
        let one = (EPOCH as usize + n - 1) % n;
        if let Some(pause) = pause {
            net.context.sleep(millis(200)).await;
            net.nodes[one].take().unwrap().handle.abort();
            net.context.sleep(millis(pause)).await;
            net.launch(one, only(|_, _| true)).await;
            net.enter(one);
        }
        carded(&net, &net.up(), EPOCH, 45_000, |_| ()).await.is_some()
    })
}

#[test]
fn one_restart_within_a_try() {
    for n in [4, 7] {
        let cards = [None, Some(0), Some(100), Some(5000)].map(|pause| restart(n, pause));
        let gave = format!("a card with no restart, and after pauses of 0, 100 and 5,000 ms: {cards:?}");
        stored(&format!("restart in a try, N = {n}, f silent"), &gave);
    }
}

/// The cheaters lead all tries but the first, and invite nobody. In the first, each keeps its parcels from f honest
/// members, claims to lack those of f honest dealers, and sends each reply 500 ms late, or later where the coordinator
/// waits for parcels. It draws no showing of spares, so the try can be stretched further. A session has 128 views, and the pace is 400 bytes in a millisecond. It gives the time to the
/// card, the holders, the parcels relayed and the passage of one.
fn stretched(n: usize, cheat: bool, patience: u64) -> Option<[u64; 4]> {
    Runner::default().start(|context| async move {
        let (f, lead) = ((n - 1) / 3, EPOCH as usize % n);
        let place = move |k: usize| (lead + k) % n;
        let mut net = Net::new(context, n).await;
        (net.config.views, net.config.rate, net.config.patience) = (128, 400, millis(patience));
        let (held, counts) =
            (Arc::new(Mutex::new(Vec::new())), Arc::new(Mutex::new(BTreeMap::<u8, (u64, u64)>::new())));
        let mut claims: Vec<u8> = (f + 1..=2 * f).map(|k| place(k) as u8).collect();
        claims.sort();
        for i in 0..n {
            let cheats = cheat && (1..=f).any(|k| place(k) == i);
            let (hold, count, claims) = (held.clone(), counts.clone(), claims.clone());
            let change: Change = Arc::new(move |to, head, bytes| {
                let (_, total, at, _) = Head::read(bytes).unwrap();
                let mut count = count.lock().unwrap();
                let entry = count.entry(head.kind).or_default();
                *entry = (entry.0 + u64::from(at == 0), total as u64);
                if cheats && head.kind == REPLY + LIST {
                    *bytes = [&bytes[..HEAD - 8], &(f as u32).to_be_bytes(), &[0; 4], &claims].concat();
                }
                let replies = (REPLY..PARCEL).contains(&head.kind);
                hold.lock().unwrap().extend((cheats && replies).then(|| (i, head.kind, bytes.clone())));
                let kept = head.kind == PARCEL && (2 * f + 1..=3 * f).any(|k| place(k) == to);
                !(cheats && (replies || kept || head.kind == INVITE))
            });
            net.launch(i, change).await;
        }
        (0..n).for_each(|i| net.enter(i));
        let honest: Vec<_> = (0..n).filter(|i| !cheat || !(1..=f).any(|k| place(k) == *i)).collect();
        let (mut raw, mut waiting) = (net.raw.clone(), Vec::new());
        // The lengths follow from the settings.
        let passage = |kind| counts.lock().unwrap().get(&kind).map_or(0, |seen| seen.1 / 400);
        let (squared, waits) = ((f * f) as u64, 2 * net.config.wait.as_millis() as u64);
        let took = carded(&net, &honest, EPOCH, (f as u64 + 2) * patience, |now| {
            for (i, kind, bytes) in held.lock().unwrap().drain(..) {
                let delay = match kind - REPLY {
                    FETCH => waits + (2 * squared - f as u64) * passage(SUPPLY),
                    CHECK => (squared * passage(PARCEL)).max(waits) + squared * passage(SUPPLY),
                    _ => waits,
                };
                waiting.push((now + delay - 100, i, bytes));
            }
            for (_, i, bytes) in waiting.extract_if(.., |held| held.0 <= now) {
                raw[i].as_mut().unwrap().send(Recipients::One(net.who[lead].clone()), bytes, false);
            }
        });
        let took = took.await?;
        let relayed = counts.lock().unwrap().get(&RELAY).map_or(0, |seen| seen.0);
        Some([took, net.sign().0.len() as u64, relayed, passage(PARCEL)])
    })
}

#[test]
fn cheaters_stretch_a_try() {
    for (n, short) in [(7, 8_000), (10, 13_000)] {
        let [calm, long] = [false, true].map(|cheat| stretched(n, cheat, 60_000).unwrap());
        // Ten waits are stretched by 500 ms each.
        let parcels = (long[0] - calm[0] - 10 * 500) / long[3];
        let gave = format!(
            "{} ms in place of {} ms, {} holders, {} parcels relayed; beyond the waits the passage of {parcels} parcels",
            long[0], calm[0], long[1], long[2]
        );
        stored(&format!("stretched try, N = {n}"), &gave);
        let cards = [false, true].map(|cheat| stretched(n, cheat, short).is_some());
        let gave = format!("a card with no cheater and beside f: {cards:?}");
        stored(&format!("stretched try, N = {n}, patience {short} ms"), &gave);
    }
}

/// The link from the coordinator to one member loses one request.
#[test]
fn a_lost_piece() {
    let holders = |lost: Option<u8>| {
        Runner::default().start(|context| async move {
            let loses = only(move |to, head| (to, Some(head.kind)) != (3, lost));
            let net = Net::new(context, 7).await.begin(&[], &[(0, loses)]).await;
            carded(&net, &net.up(), EPOCH, 9_000, |_| ()).await.unwrap();
            net.sign().0.len()
        })
    };
    let gave = format!(
        "holders with no loss, and with a lost request of round 2, 5 or 9: {:?}",
        [None, Some(JOIN), Some(ECHO), Some(TABLE)].map(holders)
    );
    stored("lost piece, N = 7", &gave);
}

/// A member loads its stored session as at a start, under the true size of the committee or a false one.
#[test]
fn a_load_under_a_false_size() {
    let files = |size: usize| {
        Runner::default().start(|context| async move {
            let net = Net::new(context, 4).await.begin(&[], &[]).await;
            carded(&net, &net.up(), EPOCH, 9_000, |_| ()).await.unwrap();
            let (loaded, done) = oneshot::channel();
            net.tell(1, Request::Load(size, loaded));
            done.await.unwrap();
            net.files(1).await
        })
    };
    stored("false size, N = 4", &format!("files left under sizes 4 and 5: {:?}", [4, 5].map(files)));
}
