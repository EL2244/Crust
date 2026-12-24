//! A second form of the rules, on maps and iterators, runs beside the crate's on random and hostile events.

#[allow(dead_code)]
#[path = "twin/core.rs"]
mod alt;
#[allow(dead_code)]
#[path = "twin/layout.rs"]
mod layout;
#[allow(dead_code)]
#[path = "twin/wire.rs"]
mod wire;

use bytes::Bytes;
use chain_relay::{
    Layout, Lists, Settings, Whole,
    core::{Action, Peer, Relay},
    layout::Shape,
};
use commonware_cryptography::Sha256;
use std::{
    borrow::Cow,
    num::{NonZeroU32, NonZeroU64},
    time::Duration,
};

const PART: usize = 6;
const LISTS: Lists = Lists { before: 1, width: 2, after: 2, part: PART, offset: 1 };

struct Coins(u64);

impl Coins {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let x = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^ (x >> 31)
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn bytes(&mut self, most: usize) -> Vec<u8> {
        (0..self.below(most + 1))
            .map(|_| [0, 1, 0x7f, 0x80, 0xff, self.next() as u8][self.below(6)])
            .collect()
    }

    /// Flips a bit, cuts the end, adds a byte or leaves all as it is.
    fn spoil(&mut self, bytes: &[u8]) -> Vec<u8> {
        let mut out = bytes.to_vec();
        match self.below(4) {
            0 if !out.is_empty() => out[self.below(bytes.len())] ^= 1 << self.below(8),
            1 => out.truncate(self.below(bytes.len() + 1)),
            2 => out.push(self.next() as u8),
            _ => {}
        }
        out
    }
}

/// Lists whose body is turned round, so that the relay holds a second copy.
#[derive(Clone)]
struct Turned;

impl Layout for Turned {
    fn arrange<'a>(&self, _: usize, body: &'a [u8]) -> Option<Cow<'a, [u8]>> {
        let (last, rest) = body.split_last()?;
        Some(Cow::Owned([&[*last], rest].concat()))
    }

    fn restore<'a>(&self, _: usize, arranged: &'a [u8]) -> Option<Cow<'a, [u8]>> {
        let (first, rest) = arranged.split_first()?;
        Some(Cow::Owned([rest, &[*first]].concat()))
    }

    fn frame(&self, n: usize, body: &[u8]) -> Option<Vec<u8>> {
        LISTS.frame(n, body)
    }

    fn shape(&self, n: usize, frame: &[u8]) -> Option<Shape> {
        LISTS.shape(n, frame)
    }

    fn part<'a>(&self, signature: &'a [u8]) -> Option<&'a [u8]> {
        LISTS.part(signature)
    }
}

/// A layout of the crate under the trait of the second form.
#[derive(Clone)]
struct Second<L>(L);

impl<L: Layout> layout::Layout for Second<L> {
    fn arrange<'a>(&self, n: usize, body: &'a [u8]) -> Option<Cow<'a, [u8]>> {
        self.0.arrange(n, body)
    }

    fn restore<'a>(&self, n: usize, arranged: &'a [u8]) -> Option<Cow<'a, [u8]>> {
        self.0.restore(n, arranged)
    }

    fn frame(&self, n: usize, body: &[u8]) -> Option<Vec<u8>> {
        self.0.frame(n, body)
    }

    fn shape(&self, n: usize, frame: &[u8]) -> Option<layout::Shape> {
        let Shape { signers, part, head, tail } = self.0.shape(n, frame)?;
        Some(layout::Shape { signers, part, head, tail })
    }

    fn part<'a>(&self, signature: &'a [u8]) -> Option<&'a [u8]> {
        self.0.part(signature)
    }
}

fn second(s: Settings) -> alt::Settings {
    alt::Settings {
        grace: s.grace,
        hold: s.hold,
        timeout: s.timeout,
        keep: s.keep,
        keep_least: s.keep_least,
        keep_most: s.keep_most,
        share: s.share,
        rate: s.rate,
        votes: s.votes,
        announced: s.announced,
        waiting: s.waiting,
        replay: s.replay,
    }
}

fn subject(kind: u8, view: u64, block: u8) -> Vec<u8> {
    let mut out = vec![kind, 5];
    wire::write_varint(&mut out, view);
    if kind != 1 {
        wire::write_varint(&mut out, view / 2);
        out.extend([block; 4]);
    }
    out
}

fn part(subject: &[u8], signer: usize) -> Vec<u8> {
    vec![subject.iter().fold(signer as u8, |sum, byte| sum.wrapping_mul(31).wrapping_add(*byte)); PART]
}

fn vote(subject: &[u8], signer: usize) -> Vec<u8> {
    [subject, &[signer as u8, 0], &part(subject, signer)].concat()
}

fn list(coins: &mut Coins, n: usize, subject: &[u8], turned: bool) -> Vec<u8> {
    let start = coins.below(3);
    let bits: Vec<bool> = (0..n).map(|i| (i + start) % n < n - (n - 1) / 3).collect();
    let mut body = vec![9, 0, n as u8];
    wire::write_bits(&mut body, &bits);
    (0..n).filter(|i| bits[*i]).for_each(|i| body.extend(part(subject, i)));
    body.extend([7, 7]);
    body.rotate_left(usize::from(turned));
    [subject, &body].concat()
}

struct Pair<L: Layout> {
    lib: Relay<L, Sha256>,
    alt: alt::Relay<Second<L>, Sha256>,
}

/// Runs n validators and two other peers. It gives the first step at which the two forms differ, or else how
/// often each kind of action was seen.
fn run<L: Layout>(
    seed: u64,
    layout: L,
    turned: bool,
    other: impl Fn(&mut alt::Settings),
) -> Result<[u64; 8], usize> {
    let mut coins = Coins(seed);
    let n = [1, 4, 7, 10][coins.below(4)];
    let ms = |coins: &mut Coins, most| Duration::from_millis(coins.below(most) as u64);
    let settings = Settings {
        grace: ms(&mut coins, 30),
        hold: ms(&mut coins, 60),
        timeout: ms(&mut coins, 100),
        keep: ms(&mut coins, 600),
        keep_least: coins.below(4),
        keep_most: coins.below(8),
        share: NonZeroU32::new(coins.below(3) as u32),
        rate: NonZeroU64::new(4000 * coins.below(3) as u64),
        votes: coins.below(9),
        announced: coins.below(4),
        waiting: coins.below(4),
        replay: coins.below(4) > 0,
    };
    let mut twin = second(settings);
    other(&mut twin);
    let pair = |i: usize| {
        let me = (i < n).then_some(i as Peer);
        Pair {
            lib: Relay::new(settings, layout.clone(), 5, n, me, 4, [i as u8; 32]),
            alt: alt::Relay::new(twin, Second(layout.clone()), 5, n, me, 4, [i as u8; 32]),
        }
    };
    let mut nodes: Vec<Pair<L>> = (0..n + 2).map(pair).collect();
    let (mut now, mut top, mut seen) = (Duration::ZERO, 1, [0; 8]);
    let mut flying: Vec<(usize, usize, Bytes)> = Vec::new();
    let mut replayed: Vec<(usize, Peer, Bytes)> = Vec::new();
    for step in 0..1500 {
        now += ms(&mut coins, 6);
        top += u64::from(coins.below(40) == 0);
        let (mut at, from) = (coins.below(n + 2), coins.below(n + 2));
        let subject =
            subject(coins.below(3) as u8, top + 2 - (coins.below(5) as u64).min(top), coins.below(2) as u8);
        let mut taken = (false, false);
        match coins.below(16) {
            0 => {
                let list = list(&mut coins, n, &subject, turned);
                let list = Bytes::from(if coins.below(4) == 0 { coins.spoil(&list) } else { list });
                taken = (nodes[at].lib.broadcast(now, list.clone()), nodes[at].alt.broadcast(now, list));
            }
            1..=3 => {
                let vote = vote(&subject, from);
                let vote = if coins.below(6) == 0 { coins.spoil(&vote) } else { vote };
                nodes[at].lib.vote(now, from as Peer, &vote);
                nodes[at].alt.vote(now, from as Peer, &vote);
            }
            4..=9 if !flying.is_empty() => {
                let pick = if coins.below(3) == 0 { coins.below(flying.len()) } else { 0 };
                let (mut sender, to, mut bytes) =
                    if coins.below(8) == 0 { flying[pick].clone() } else { flying.remove(pick) };
                match coins.below(12) {
                    0 => bytes = coins.spoil(&bytes).into(),
                    1 => sender = from,
                    _ => {}
                }
                at = to;
                nodes[at].lib.receive(now, sender as Peer, bytes.clone());
                nodes[at].alt.receive(now, sender as Peer, bytes);
            }
            10 => {
                let bytes = match coins.below(3) {
                    0 => list(&mut coins, n, &subject, turned),
                    1 => [&[0x80 + coins.below(5) as u8][..], &[coins.below(3) as u8; 32], &coins.bytes(30)]
                        .concat(),
                    _ => {
                        let list = list(&mut coins, n, &subject, false);
                        let frame = layout.frame(n, &list[subject.len()..]).unwrap_or_default();
                        [&[0x80][..], &[coins.below(3) as u8; 32], &subject, &frame].concat()
                    }
                };
                nodes[at].lib.receive(now, from as Peer, bytes.clone().into());
                nodes[at].alt.receive(now, from as Peer, bytes.into());
            }
            11 if coins.below(4) == 0 => {
                let blocked = coins.below(3) == 0;
                nodes[at].lib.block(now, from as Peer, blocked);
                nodes[at].alt.block(now, from as Peer, blocked);
            }
            12 if !replayed.is_empty() => {
                let (node, signer, vote) = replayed.swap_remove(coins.below(replayed.len()));
                at = node;
                nodes[at].lib.unplayed(now, signer, &vote);
                nodes[at].alt.unplayed(now, signer, &vote);
            }
            _ => {
                nodes[at].lib.tick(now);
                nodes[at].alt.tick(now);
            }
        }
        let Pair { lib, alt } = &mut nodes[at];
        let actions = lib.take();
        let show = |x: &dyn std::fmt::Debug| format!("{x:?}");
        if taken.0 != taken.1
            || show(&actions) != show(&alt.take())
            || (lib.wake(), lib.stored()) != (alt.wake(), alt.stored())
            || show(&lib.take_counts()) != show(&alt.take_counts())
        {
            return Err(step);
        }
        for action in actions {
            match action {
                Action::Broadcast(bytes) => {
                    seen[0] += 1;
                    flying.extend((0..n + 2).filter(|to| *to != at).map(|to| (at, to, bytes.clone())));
                }
                Action::Send(to, bytes) => {
                    seen[usize::from(bytes[0] - 0x80)] += 1;
                    flying.push((at, to as usize, bytes));
                }
                Action::Deliver(_, bytes) => {
                    seen[4] += 1;
                    if coins.below(2) == 0 {
                        seen[6] += u64::from(nodes[at].lib.broadcast(now, bytes.clone()));
                        nodes[at].alt.broadcast(now, bytes);
                    }
                }
                Action::Replay(signer, bytes) => {
                    seen[5] += 1;
                    replayed.push((at, signer, bytes));
                }
            }
        }
        seen[7] += 1;
        flying.truncate(400);
    }
    Ok(seen)
}

fn all<L: Layout>(layout: L, turned: bool, least: [u64; 8]) {
    let mut sum = [0; 8];
    for seed in 0..400 {
        let seen = run(seed, layout.clone(), turned, |_| {});
        let seen = seen.unwrap_or_else(|step| panic!("seed {seed} differs at step {step}"));
        (0..8).for_each(|i| sum[i] += seen[i]);
    }
    assert!((0..8).all(|i| sum[i] >= least[i]), "{sum:?}");
}

#[test]
fn the_two_forms_act_alike() {
    all(LISTS, false, [1000; 8]);
    all(Turned, true, [1000; 8]);
    all(Whole { max: 80 }, false, [1000, 1000, 1000, 1000, 1000, 0, 1000, 1000]);
}

#[test]
fn a_twin_with_another_setting_is_seen_to_differ() {
    let changes: [fn(&mut alt::Settings); 8] = [
        |s| s.grace += Duration::from_millis(9),
        |s| s.hold += Duration::from_millis(9),
        |s| s.keep += Duration::from_millis(90),
        |s| s.keep_most += 1,
        |s| s.share = NonZeroU32::new(7),
        |s| s.votes += 1,
        |s| s.announced += 1,
        |s| s.waiting += 1,
    ];
    for change in changes {
        assert!((0..100).any(|seed| run(seed, LISTS, false, change).is_err()));
    }
}

#[test]
fn the_two_forms_read_and_write_alike() {
    use chain_relay::wire as lib;
    use layout::Layout as _;
    let mut coins = Coins(1);
    let show = |x: &dyn std::fmt::Debug| format!("{x:?}");
    let (mut read, mut shaped) = ([0; 4], [[0; 4]; 4]);
    for _ in 0..200_000 {
        let (bytes, k) = (coins.bytes(24), coins.below(40));
        let value = coins.next() >> coins.below(64);
        let bits: Vec<bool> = bytes.iter().map(|byte| byte & 1 == 1).collect();
        let (mut a, mut b) = (bytes.clone(), bytes.clone());
        lib::write_varint(&mut a, value);
        lib::write_bits(&mut a, &bits);
        wire::write_varint(&mut b, value);
        wire::write_bits(&mut b, &bits);
        assert_eq!(a, b);
        assert_eq!(lib::read_varint(&a, k), wire::read_varint(&a, k));
        assert_eq!(lib::read_bits(&bytes, k), wire::read_bits(&bytes, k));
        assert_eq!(show(&lib::read_subject(&bytes, k % 6)), show(&wire::read_subject(&bytes, k % 6)));
        assert_eq!(lib::is_relay(&bytes), wire::is_relay(&bytes));
        let message = Bytes::from([&[0x80 + k as u8 % 5][..], &bytes].concat());
        let decoded = lib::Message::decode(&message, k % 4, 2);
        assert_eq!(show(&decoded), show(&wire::Message::decode(&message, k % 4, 2)));
        assert!(decoded.as_ref().is_none_or(|decoded| decoded.encode() == message));
        let (n, wide) = (if k == 0 { 300 } else { 1 + k % 12 }, coins.below(4));
        let (list, width) = (list(&mut coins, n, &[], false), [1, 2, 3, 8][wide]);
        let body = coins.spoil(&[&list[..1], &(n as u64).to_be_bytes()[8 - width..], &list[3..]].concat());
        let (lib, alt) =
            (Lists { width, ..LISTS }, layout::Lists { before: 1, width, after: 2, part: PART, offset: 1 });
        let frame = lib.frame(n, &body);
        assert_eq!(frame, alt.frame(n, &body));
        let frame = coins.spoil(&frame.unwrap_or_default());
        assert_eq!(show(&lib.shape(n, &frame)), show(&alt.shape(n, &frame)));
        let signature = vec![1; coins.below(300)];
        assert_eq!(lib.part(&signature), alt.part(&signature));
        let (lib_whole, alt_whole) = (Whole { max: 300 }, layout::Whole { max: 300 });
        assert_eq!(lib_whole.frame(n, &bytes), alt_whole.frame(n, &bytes));
        assert_eq!(show(&lib_whole.shape(n, &bytes)), show(&alt_whole.shape(n, &bytes)));
        let found = [
            lib::read_varint(&a, k).is_some(),
            lib::read_bits(&bytes, k).is_some(),
            decoded.is_some(),
            lib_whole.shape(n, &bytes).is_some(),
        ];
        (0..4).for_each(|i| read[i] += usize::from(found[i]));
        shaped[wide][if k == 0 { 3 } else { n % 3 }] += usize::from(lib.shape(n, &frame).is_some());
    }
    assert!(read.iter().all(|count| *count > 20), "{read:?}");
    // Shapes pass at each width, at each size modulo 3, and at a size of two bytes.
    assert!(shaped.as_flattened().iter().all(|count| *count > 50), "{shaped:?}");
}
