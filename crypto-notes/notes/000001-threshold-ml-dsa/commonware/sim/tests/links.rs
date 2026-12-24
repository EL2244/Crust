//! The model of the links beside Commonware's own simulated network.
use chain_sim::wire::{Control, Event, Links, Wire};
use commonware_cryptography::{Signer, ed25519::PrivateKey};
use commonware_p2p::{
    Receiver, Recipients, Sender,
    simulated::{Config, Link, Network},
};
use commonware_runtime::{Clock, Quota, Runner, Spawner, Supervisor, deterministic};
use commonware_utils::{NZU32, NZUsize, probability};
use std::{
    cmp::Reverse,
    collections::BinaryHeap,
    thread,
    time::{Duration, UNIX_EPOCH},
};

const PEERS: usize = 5;
const DELAY: Duration = Duration::from_millis(50);

/// Peer i sends a message of its own size to all others at time zero.
fn size(peer: usize) -> usize {
    [400_000, 60_000, 60_000, 3_400, 200][peer]
}

/// The time in ms at which each peer's message reaches each other peer.
fn ours(megabits: u64) -> Vec<f64> {
    let links = Links { jitter: 0, ..Links::new(DELAY, megabits) };
    let (mut wire, mut events) = (Wire::new(links, PEERS, 0), Vec::new());
    let pairs = (0..PEERS).flat_map(|a| (0..PEERS).map(move |b| (a, b))).filter(|(a, b)| a != b);
    for (from, to) in pairs {
        let pipe = wire.open(from, to);
        wire.write(0, pipe, vec![0; size(from)].into(), &mut events);
    }
    let (mut done, mut now) = (vec![0.0; PEERS * (PEERS - 1)], 0);
    while let Some(next) = wire.advance(now, &mut events) {
        now = next.max(now + 1);
    }
    for event in events {
        if let Event::Bytes(pipe, at, _) = event {
            done[pipe] = at as f64 / 1e6;
        }
    }
    done
}

fn theirs(megabits: u64) -> Vec<f64> {
    let config = deterministic::Config::new().with_cycle(Duration::from_nanos(1));
    deterministic::Runner::new(config).start(|context| async move {
        let keys: Vec<_> = (0..PEERS as u64).map(|seed| PrivateKey::from_seed(seed).public_key()).collect();
        let (max_peers_per_set, tracked_peer_sets) = (NZUsize!(PEERS), NZUsize!(1));
        let config =
            Config { max_size: 1 << 20, max_peers_per_set, disconnect_on_block: true, tracked_peer_sets };
        let (network, oracle) = Network::new_with_peers(context.child("network"), config, keys.clone()).await;
        network.start();
        let link = Link { latency: DELAY, jitter: Duration::ZERO, success_rate: probability!(1.0) };
        // Their links carry no headers, so the rate is cut by the share that headers take.
        let bytes = Some(megabits as usize * 125_000 * 1448 / 1514);
        let (mut senders, mut tasks) = (Vec::new(), Vec::new());
        for key in &keys {
            oracle.limit_bandwidth(key.clone(), bytes, bytes).await.unwrap();
            for other in keys.iter().filter(|other| *other != key) {
                oracle.add_link(key.clone(), other.clone(), link.clone()).await.unwrap();
            }
            let quota = Quota::per_second(NZU32!(10));
            let (sender, mut receiver) = oracle.control(key.clone()).register(0, quota).await.unwrap();
            senders.push(sender);
            tasks.push(context.child("reader").spawn(|context| async move {
                let mut seen = Vec::new();
                for _ in 1..PEERS {
                    seen.push((receiver.recv().await.unwrap().0, context.current()));
                }
                seen
            }));
        }
        context.sleep_until(UNIX_EPOCH + Duration::from_secs(1)).await;
        for (peer, sender) in senders.iter_mut().enumerate() {
            sender.send(Recipients::All, vec![0; size(peer)], false);
        }
        let mut done = vec![0.0; PEERS * (PEERS - 1)];
        for (to, task) in tasks.into_iter().enumerate() {
            for (key, at) in task.await.unwrap() {
                let from = keys.iter().position(|other| *other == key).unwrap();
                let since = at.duration_since(UNIX_EPOCH).unwrap().as_secs_f64() - 1.0;
                done[from * (PEERS - 1) + to - usize::from(to > from)] = since * 1e3;
            }
        }
        done
    })
}

/// The greatest difference, as a share of the time that the longest transfer takes beyond the delay.
fn apart(a: &[f64], b: &[f64]) -> f64 {
    let span = b.iter().fold(0.0f64, |most, at| most.max(*at)) - 50.0;
    a.iter().zip(b).map(|(a, b)| (a - b).abs() / span).fold(0.0, f64::max)
}

#[test]
fn the_two_networks_deliver_at_the_same_times() {
    for megabits in [100, 1000] {
        let (ours, theirs) = (ours(megabits), theirs(megabits));
        assert!(apart(&ours, &theirs) < 0.05, "{ours:?} {theirs:?}");
    }
}

#[test]
fn a_tenth_less_rate_is_noticed() {
    assert!(apart(&ours(90), &theirs(100)) > 0.05);
}

/// The views of tcp.py on the model: their mean time in ms. A write takes the sender 10 µs.
fn views(window: Control, loss: u64, [block, certificate, vote]: [usize; 3]) -> f64 {
    const SECOND: u64 = 1_000_000_000;
    let links = Links { jitter: 0, window, loss, ..Links::new(DELAY, 3000) };
    let (mut wire, mut events) = (Wire::new(links, 2, 1), Vec::new());
    let every: Vec<usize> = (0..150).map(|stream| wire.open(stream / 75, 1 - stream / 75)).collect();
    (0..75).for_each(|stream| wire.join(stream, 75 + stream));
    let (mut wrote, mut read, mut coming) = (vec![0; 150], vec![0; 150], BinaryHeap::new());
    let (mut now, mut view, mut first_timed) = (0, 0, None);
    while now < 300 * SECOND {
        first_timed = first_timed.or((now >= 60 * SECOND).then_some((now, view)));
        view += 1;
        let leads: Vec<usize> = every.iter().copied().filter(|stream| (view + stream) % 25 == 0).collect();
        let chosen = leads[view / 25 % leads.len()];
        let mut send = |wire: &mut Wire, events: &mut _, now: &mut u64, which: &[usize], sizes: &[usize]| {
            for (&stream, &size) in
                which.iter().flat_map(|stream| sizes.iter().map(move |size| (stream, size)))
            {
                *now += 10_000;
                wire.write(*now, stream, vec![0; size].into(), events);
                wrote[stream] += size;
            }
            wrote.clone()
        };
        let first = send(&mut wire, &mut events, &mut now, &every, &[certificate, vote]);
        let blocks = send(&mut wire, &mut events, &mut now, &leads, &[vote, block]);
        let (mut done, mut voted) = (false, None::<Vec<usize>>);
        loop {
            let next = wire.advance(now, &mut events);
            for event in events.drain(..) {
                if let Event::Bytes(stream, at, bytes) = event {
                    coming.push(Reverse((at, stream, bytes.len())));
                }
            }
            while let Some(Reverse((_, stream, size))) =
                coming.peek().copied().filter(|first| first.0.0 <= now)
            {
                read[stream] += size;
                coming.pop();
            }
            let most = |which: &[usize], sent: &[usize]| {
                3 * which.iter().filter(|&&stream| read[stream] >= sent[stream]).count() >= 2 * which.len()
            };
            if !done && most(&every, &first) {
                done = true;
                send(&mut wire, &mut events, &mut now, &every, &[certificate]);
            } else if voted.is_none() && most(&leads, &blocks) {
                voted = Some(send(&mut wire, &mut events, &mut now, &every, &[vote]));
            } else if done
                && voted.as_ref().is_some_and(|sent| most(&every, sent))
                && read[chosen] >= blocks[chosen]
            {
                break;
            } else {
                now = next
                    .into_iter()
                    .chain(coming.peek().map(|first| first.0.0))
                    .min()
                    .expect("a time")
                    .max(now + 1);
            }
        }
    }
    let (from, before) = first_timed.expect("a view");
    (now - from) as f64 / 1e6 / (view - before) as f64
}

/// The mean time of a view lies within 15% of that on Linux's CUBIC, and a model that loses nothing misses each
/// line at 1%. Where windows shrink when idle, blocks of 100 kB beside short messages at 0.1% run in a fast or a
/// slow state by chance, so these lines are left out.
#[test]
fn views_beside_linux() {
    let near = |line: &'static str| {
        let words: Vec<&str> = line.split(' ').collect();
        let window = Control::ALL.into_iter().find(|control| control.name() == words[0])?;
        let [loss, block, certificate, vote] =
            [1, 2, 3, 4].map(|place| words[place].parse().expect("a number"));
        let two_states = window == Control::Linux && (loss, block) == (1000, 100_200) && certificate < 1000;
        let ratio = |loss| {
            views(window, loss as u64, [block, certificate, vote])
                / words[6].parse::<f64>().expect("a number")
        };
        let (ours, control) = (ratio(loss), (loss == 10_000).then(|| ratio(0)));
        println!("{line} | {ours:.2} {control:.2?}");
        Some(two_states || (ours - 1.0).abs() < 0.15 && control.is_none_or(|ratio| ratio < 0.85))
    };
    let lines = include_str!("../tcp.txt").lines().skip(1);
    let runs: Vec<_> = lines.map(|line| thread::spawn(move || near(line))).collect();
    let passed: Vec<bool> = runs.into_iter().filter_map(|run| run.join().expect("a run")).collect();
    assert_eq!(passed, [true; 27]);
}
