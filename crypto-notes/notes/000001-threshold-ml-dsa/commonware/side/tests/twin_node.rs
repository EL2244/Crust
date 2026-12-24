//! The node in plain loops against a second form of it (twin/node): both get the same events and must do the same.

#[path = "twin/node/mod.rs"]
mod alt;
#[path = "twin/node/sides.rs"]
mod sides;

use chain_core::committee::{Committee, Member, faults, quorum};
use chain_core::{Digest, SIGNATURE, hash};
use chain_side::wire::{Form, Message};
use rand::{Rng, RngExt, SeedableRng, rngs::StdRng};
use sides::{Asked, BLAMED, Kind, Mood, Put, Settings, Toy, side, stock, vote};
use std::collections::BTreeMap;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering::SeqCst};

side!(
    second,
    crate::alt,
    fn ask<'a>(&self, request: &'a [u8]) -> Option<Ask<'a>> {
        self.0.ask(request)
    },
    fn ask<'a>(&self, request: &'a [u8]) -> Option<Ask<'a>> {
        match request.first()? {
            0 => opened(request).map(|(signers, at)| Ask::Open { signers, terms: &request[at..] }),
            1 => Some(Ask::Finish),
            2 => Some(Ask::Reveal { message: &request[1..] }),
            3 => Some(Ask::Answer),
            _ => None,
        }
    },
    fn mark(&self) -> &'static std::sync::atomic::AtomicBool {
        self.mark
    },
    fn signers(rule: usize) -> fn(usize) -> usize {
        [api::least_signers, quorum, |_| 0, |_| 1, |_| 2, |_| 3, |_| 4, |_| 5][rule]
    },
    fn work() -> api::Work {
        Box::new(|| Box::new(()))
    },
    fn run(work: api::Work) -> api::Done {
        work()
    }
);

side!(
    first,
    chain_side,
    fn ask(&self, request: &[u8]) -> Option<Ask> {
        self.0.ask(request)
    },
    fn ask(&self, request: &[u8]) -> Option<Ask> {
        match request.first()? {
            0 => opened(request).map(|(signers, at)| Ask::Open { signers, terms: request[at..].to_vec() }),
            1 => Some(Ask::Finish),
            2 => Some(Ask::Reveal { message: request[1..].to_vec() }),
            3 => Some(Ask::Answer),
            _ => None,
        }
    },
    fn mark(&self) -> api::Mark {
        api::Mark::new(self.mark)
    },
    fn signers(rule: usize) -> api::Signers {
        match rule {
            0 => api::Signers::Least,
            1 => api::Signers::Quorum,
            _ => api::Signers::Fixed(rule - 2),
        }
    },
    fn work() -> api::Work {
        api::Work::new(|| ())
    },
    fn run(work: api::Work) -> api::Done {
        work.run()
    }
);

pub enum Event {
    Tick,
    Final(u64, Digest, Digest),
    Deliver(Digest, Vec<u8>),
    Found,
    Done,
    Listed(Option<[u8; 64]>),
    Restart,
}

/// What a machine starts with.
pub struct Boot {
    settings: Settings,
    machine: usize,
    rate: u64,
    voter: Toy,
    id: Digest,
    key: Option<Vec<u8>>,
    opened: u64,
    height: u64,
}

type Counts = BTreeMap<String, u64>;

fn committee(n: usize) -> Committee {
    let member = |i: usize| Member { id: hash::data(&[i as u8]), key: stock(&[100 + i as u8; 32]).1 };
    Committee::new((0..n).map(member).collect()).unwrap()
}

fn header(height: u64) -> Digest {
    hash::data(&height.to_be_bytes())
}

/// Changes bytes: a bit, a byte, a number, the length or the tag.
fn mutate(rng: &mut StdRng, bytes: &mut Vec<u8>) {
    let at = rng.random_range(0..bytes.len().max(1));
    match rng.random_range(0..8) {
        _ if bytes.is_empty() => bytes.push(rng.random_range(0..4)),
        0 => bytes[at] ^= 1 << rng.random_range(0..8),
        1 => bytes[at] = rng.random(),
        2 => bytes.truncate(at),
        3 => bytes.extend((0..[1, 8, 48][at % 3]).map(|_| rng.random::<u8>())),
        4 if bytes.len() > 8 => bytes[8] = rng.random_range(0..26),
        5 if bytes.len() >= 41 => {
            let field = 16 + 8 * rng.random_range(0..4);
            bytes[field] = bytes[field].wrapping_add([1, 2, 255, 254][at % 4]);
        }
        6 if bytes.len() >= 25 => bytes[9 + 8 * (at % 2)..][..8].fill([0, 255][at / 2 % 2]),
        _ => {
            let last = bytes.len() - 1;
            bytes[last] ^= 1;
        }
    }
}

/// A message that a liar makes up from what it has seen.
fn invent(rng: &mut StdRng, w: &Boot, liar: usize, numbers: &[u64], cards: &[Vec<u8>]) -> Message {
    let window = (w.height / w.settings.numbers[7] + rng.random_range(0..4)).saturating_sub(2);
    let (number, order) = (numbers[rng.random_range(0..numbers.len())], 8 * window + rng.random_range(0..8));
    let card = &cards[rng.random_range(0..cards.len())];
    let mut some: Vec<Digest> = cards.iter().map(|card| chain_side::card::digest(card)).collect();
    some.retain(|_| rng.random_bool(0.3));
    let (height, domain, n) = (w.height + rng.random_range(1..4), &w.voter.domain, w.voter.committee.size());
    let enrol = |i: usize| {
        let digest = chain_side::card::enrolment(order, &[i as u8]);
        (vote(domain, i, &chain_side::card::statement(chain_side::card::ENROL, &digest)), vec![i as u8])
    };
    // The liar signs for anyone: the first members of a quorum, or the signers that a card names.
    let list = |who: &[usize], body: &[u8]| {
        let head = chain_core::list::encode_head(n, who).unwrap_or_default();
        [head, who.iter().flat_map(|i| vote(domain, *i, body)).collect()].concat()
    };
    let first: Vec<usize> = (0..quorum(n)).collect();
    let batch = |cards: &[Digest]| {
        let top = chain_side::card::climb(cards, 0).map_or([0; 48], |up| up.0);
        chain_side::card::endorsement(&chain_side::card::on_batch(chain_side::card::depth(cards.len()), &top))
    };
    match rng.random_range(0..21) {
        17 => Message::Sealed { window, list: list(&first, &batch(&some)), cards: some },
        18 => {
            let mut made = chain_side::card::Card::decode(card).unwrap_or(chain_side::card::Card {
                terms: chain_side::card::Terms { domain: *domain, coordinator: liar, generation: 0 },
                members: n,
                signers: first.clone(),
                key: vec![0; 1952],
            });
            made.key[0] = rng.random();
            let card = made.encode().unwrap_or_default();
            let body = chain_side::card::statement(chain_side::card::VOUCH, &chain_side::card::digest(&card));
            Message::Card { form: Form::Vouched, certificate: list(&made.signers, &body), card }
        }
        19 => {
            let cards = [chain_side::card::digest(card)];
            let tail = list(&first, &batch(&cards));
            let certificate = chain_side::card::certificate(&cards, 0, &tail).unwrap_or_default();
            Message::Card { form: Form::Endorsed, card: card.clone(), certificate }
        }
        20 => Message::Endorse { window, signature: vote(domain, liar, &batch(&some)) },
        0 => Message::Invite { serial: number, slot: height / n as u64, keep: numbers.to_vec() },
        1 => {
            let body = [&[2], &chain_side::card::on_header(&header(height - 1))[..]].concat();
            Message::Request { serial: number, round: rng.random::<u64>() >> 1, height: height - 1, body }
        }
        2 => Message::Request {
            serial: number,
            round: u64::MAX - height % 2,
            height,
            body: vec![height as u8 % 5],
        },
        3 => Message::Refuse { serial: number, round: numbers[height as usize % numbers.len()] },
        4 => Message::Opening { coordinator: height % (n as u64 + 1), round: number, body: vec![0; 8] },
        5 => Message::Want { card: chain_side::card::digest(card) },
        6 => Message::Batch { window, cards: some },
        7 => Message::Call { order },
        8 => Message::Prove { window },
        9 => Message::Move { order, enrolments: (0..n - (height % 3 == 0) as usize).map(enrol).collect() },
        10 => Message::Enrol { order, signature: enrol(liar).0, body: vec![liar as u8] },
        11 => Message::RootRequest { window, body: vec![height as u8 % 2] },
        12 => Message::RootReply { window, body: vec![height as u8 % 2] },
        13 => Message::Sealed { window, cards: some, list: vec![0; 3 + SIGNATURE] },
        14 => Message::Card { form: Form::Endorsed, card: card.clone(), certificate: vec![0; 3] },
        15 => {
            let card = chain_side::card::digest(card);
            Message::Signed { height, header: header(height), card, signature: vec![0; SIGNATURE] }
        }
        _ => Message::Reply { serial: number, round: height % 2, vouch: None, body: vec![1; 16] },
    }
}

/// One world: the pairs of nodes on one network.
fn world<A: second::Made, B: first::Made>(seed: u64, heights: u64, counts: &mut Counts) {
    let rng = &mut StdRng::seed_from_u64(seed);
    let n = [4, 4, 4, 7, 5, 2, 1, 3][rng.random_range(0..8)];
    let all = n + rng.random_range(0..3);
    let fixed = rng.random_range(faults(n) + 1..=quorum(n)).min(5) + 2;
    let signers = [0, 0, 1, fixed, fixed, rng.random_range(2..8)][rng.random_range(0..6)];
    let spans = [2..5, 0..3, 1..4, 1..5, 4..10, 60..300, 1500..20000, 2..7, 50..400, 60..400];
    let numbers = spans.map(|span| rng.random_range(span));
    let settings = Settings { signers, numbers, flags: [0.6, 0.5, 0.5, 0.2].map(|p| rng.random_bool(p)) };
    let kind = [Kind::None, Kind::Ideal, Kind::Scripted, Kind::Scripted][seed as usize % 4];
    let (rate, calm) = ([0, 0, 40, 12][rng.random_range(0..4)], rng.random_bool(0.4));
    let (k, domain, opened) = (committee(n), hash::data(&seed.to_be_bytes()), [0, 9][rng.random_range(0..2)]);
    let ids: Vec<Digest> = (0..all).map(|i| hash::data(&[i as u8])).collect();
    let moods = || (0..all).map(|i| Arc::new(AtomicU64::new(seed + i as u64))).collect::<Vec<Mood>>();
    let moods = (moods(), moods());
    let coins = |i: usize| StdRng::seed_from_u64(seed << 8 | i as u64);
    let (alt, lib) =
        (second::parts(kind, n, &ids, seed / 4, &moods.0), first::parts(kind, n, &ids, seed / 4, &moods.1));
    let pair = |(i, (a, b))| (second::Machine::<A>::new(a, coins(i)), first::Machine::<B>::new(b, coins(i)));
    let mut pairs: Vec<_> = alt.into_iter().zip(lib).enumerate().map(pair).collect();
    let boot = |i: usize| Boot {
        settings: settings.clone(),
        machine: i,
        rate,
        voter: Toy {
            committee: k.clone(),
            domain,
            place: (i < n).then_some(i),
            erased: Arc::default(),
            mark: Box::leak(Box::new(AtomicBool::new(false))),
        },
        id: ids[i],
        key: (kind != Kind::None && !(seed + i as u64).is_multiple_of(61))
            .then(|| stock(&[7; 32]).1.to_vec()),
        opened,
        height: opened,
    };
    let mut boots: Vec<Boot> = (0..all).map(boot).collect();
    let liars: Vec<usize> = (0..all).filter(|_| !calm && rng.random_bool(0.25)).collect();
    let (mut queue, mut count) = (BTreeMap::new(), 0);
    let mut push = |queue: &mut BTreeMap<(u64, u64), (usize, Event)>, at: u64, to: usize, event: Event| {
        count += 1;
        queue.insert((at, count), (to, event));
    };
    let block = rng.random_range(40..200);
    for i in 0..all {
        push(&mut queue, 0, i, Event::Restart);
        let (lag, mut last) = (if calm { 0 } else { rng.random_range(0..3 * block) }, 0);
        for h in opened + 1..=opened + heights {
            last = last.max((h - opened) * block + rng.random_range(0..=lag));
            match rng.random_range(0..if calm { 1 } else { 40 }) {
                1 => {}
                2 => push(&mut queue, last, i, Event::Final(h, header(h), [3; 48])),
                3 => push(&mut queue, last, i, Event::Final(h - 1, header(h), domain)),
                _ => push(&mut queue, last, i, Event::Final(h, header(h), domain)),
            }
        }
        for at in (0..heights * block).step_by(97) {
            push(&mut queue, at, i, Event::Tick);
        }
        for _ in 0..rng.random_range(0..3) {
            let rare = [
                Event::Done,
                Event::Found,
                Event::Listed(Some([1; 64])),
                Event::Listed(None),
                Event::Restart,
            ];
            let event = rare.into_iter().nth(rng.random_range(0..5)).unwrap();
            push(&mut queue, rng.random_range(0..heights * block), i, event);
        }
    }
    let (mut seen, mut numbers, mut cards) = (Vec::<Vec<u8>>::new(), vec![0], vec![vec![0]]);
    while let Some(((now, _), (i, event))) = queue.pop_first().filter(|(at, _)| at.0 < heights * block) {
        let (alt, lib) = &mut pairs[i];
        match event {
            Event::Restart => assert_eq!(alt.boot(&boots[i]), lib.boot(&boots[i]), "seed {seed}"),
            Event::Final(height, _, d) if d == domain => boots[i].height = boots[i].height.max(height),
            Event::Tick if !calm && rng.random_range(0..3000) == 0 => {
                boots[i].voter.erased.store(true, SeqCst)
            }
            Event::Tick if !calm && rng.random_range(0..5000) == 0 => boots[i].voter.mark.store(true, SeqCst),
            _ => {}
        }
        let (other, is) = (alt.apply(&event, now), lib.apply(&event, now));
        assert!(other == is, "seed {seed}, time {now}, machine {i}:\n{other:?}\n{is:?}");
        assert!(alt.rng == lib.rng, "seed {seed}, time {now}, machine {i}: coins");
        assert_eq!(moods.0[i].load(SeqCst), moods.1[i].load(SeqCst), "seed {seed}, time {now}: the root");
        if lib.replays() {
            push(&mut queue, now + rng.random_range(1..300), i, Event::Found);
        }
        if let Some(at) = lib.deadline().filter(|at| *at > now && *at < now + 97 && rng.random_bool(0.3)) {
            push(&mut queue, at, i, Event::Tick);
        }
        let lies = liars.contains(&i);
        for put in is.0 {
            let (to, bytes) = match put {
                Put::Send(to, bytes) => (to, bytes),
                Put::Other(name, _) => {
                    *counts.entry(name.into()).or_default() += 1;
                    continue;
                }
            };
            *counts.entry(format!("tag {:02}", bytes[8])).or_default() += 1;
            match Message::decode(&domain, &bytes) {
                Some(Message::Card { card, .. }) if cards.len() < 40 => cards.push(card),
                Some(
                    Message::Invite { serial: a, slot: b, .. } | Message::Request { serial: a, round: b, .. },
                ) => {
                    numbers.extend([a, b, b + 1]);
                    numbers.drain(..numbers.len().saturating_sub(30));
                }
                _ => {}
            }
            for to in to.iter().filter_map(|id| ids.iter().position(|x| x == id)) {
                let mut bytes = bytes.clone();
                if lies && rng.random_bool(0.3) {
                    mutate(rng, &mut bytes);
                }
                let copies =
                    if calm { 1 } else { [0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 4][rng.random_range(0..11)] };
                for _ in 0..copies {
                    let most = if calm || rng.random_bool(0.9) { 30 } else { 600 };
                    let delay = rng.random_range(1..most);
                    push(&mut queue, now + delay, to, Event::Deliver(ids[i], bytes.clone()));
                }
            }
            seen.push(bytes);
        }
        if lies && matches!(event, Event::Tick | Event::Final(..)) {
            for _ in 0..rng.random_range(0..4) {
                let mut bytes = match rng.random_range(0..3) {
                    0 if !seen.is_empty() => {
                        seen[seen.len() - 1 - rng.random_range(0..seen.len().min(60))].clone()
                    }
                    _ => invent(rng, &boots[i], i, &numbers, &cards).encode(&domain),
                };
                if rng.random_bool(0.1) {
                    mutate(rng, &mut bytes);
                }
                let from = if rng.random_bool(0.05) { [9; 48] } else { ids[i] };
                for to in (0..all).filter(|_| rng.random_bool(0.6)).collect::<Vec<_>>() {
                    push(&mut queue, now + 1, to, Event::Deliver(from, bytes.clone()));
                }
            }
        }
    }
    for bytes in seen.iter().step_by(7) {
        let mut bytes = bytes.clone();
        for _ in 0..3 {
            assert_eq!(second::reread(&domain, &bytes), first::reread(&domain, &bytes));
            mutate(rng, &mut bytes);
        }
    }
}

fn worlds(seeds: std::ops::Range<u64>) {
    let mut counts = Counts::new();
    seeds.for_each(|seed| world::<second::Toys, first::Toys>(seed, 60, &mut counts));
    println!("{counts:?}");
    let tags = (0..24).filter(|tag| *tag != 21).map(|tag| format!("tag {tag:02}"));
    let others = ["vouched", "endorsed", "rooted", "signed", "turn", "released"].map(String::from);
    for kind in tags.chain(others) {
        assert!(counts.contains_key(&kind), "{kind} did not occur");
    }
    assert!(BLAMED.get().iter().all(|count| *count > 0), "blame fell on one place alone");
}

#[test]
fn nodes_agree_in_the_first_worlds() {
    worlds(0..60);
}

#[test]
fn nodes_agree_in_the_second_worlds() {
    worlds(60..120);
}

#[test]
fn nodes_agree_in_the_third_worlds() {
    worlds(120..180);
}

#[test]
fn nodes_agree_in_the_fourth_worlds() {
    worlds(180..240);
}

#[test]
fn nodes_agree_on_nilas() {
    let mut counts = Counts::new();
    (0..12).for_each(|seed| world::<second::Rosters, first::Rosters>(seed, 30, &mut counts));
    assert!(counts["signed"] > 20 && counts["vouched"] > 20, "{counts:?}");
}

#[test]
fn messages_agree_on_all_bytes() {
    let rng = &mut StdRng::seed_from_u64(1);
    let (domain, mut read) = ([4; 48], 0);
    for _ in 0..60_000 {
        let rest =
            [0, 8, 16, 48, 96, SIGNATURE, SIGNATURE + 8, SIGNATURE + 48, SIGNATURE + 96, 2 * SIGNATURE + 21];
        let mut bytes = vec![0; 9 + 8 * rng.random_range(0..5) + rest[rng.random_range(0..10)]];
        if rng.random_bool(0.5) {
            rng.fill_bytes(&mut bytes);
        }
        bytes[..8].fill(4);
        bytes[8] = rng.random_range(0..25);
        for _ in 0..rng.random_range(0..3) {
            mutate(rng, &mut bytes);
        }
        let (other, is) = (second::reread(&domain, &bytes), first::reread(&domain, &bytes));
        assert_eq!(other, is);
        read += usize::from(is.is_some());
        let numbers = [0; 6].map(|_| rng.random::<u64>() >> rng.random_range(0..64));
        assert_eq!(second::wide(&domain, numbers), first::wide(&domain, numbers));
    }
    assert!(read > 10_000);
}

/// Each proof starts from true signatures, on a card and a header that fit the check or just miss it.
#[test]
fn cards_agree_on_changed_bytes() {
    use chain_core::{header::Header, list::encode_head, vote::message};
    use chain_scheme::{Backend, Plain};
    use chain_side::card::*;
    let (rng, domain, mut passed) = (&mut StdRng::seed_from_u64(2), [4; 48], [0; 7]);
    let sign = |seed: u8, message: &[u8]| Plain::sign(&stock(&[seed; 32]).0, message).to_vec();
    for round in 0..840 {
        let (kind, n) = (round % 7, [4, 7][round % 2]);
        let (k, usual) = (committee(n), [faults(n) + 1, 0, quorum(n)]);
        let list = |who: &[usize], body: &[u8]| {
            let signed = who.iter().flat_map(|i| sign(100 + *i as u8, &message(&domain, *i, body)));
            [encode_head(n, who).unwrap(), signed.collect()].concat()
        };
        // A set of this size, or of one member less or more.
        let set = |rng: &mut StdRng, size: usize| {
            let (mut set, size) =
                ((0..n).collect::<Vec<_>>(), size + [1, 1, 1, 0, 2][rng.random_range(0..5)]);
            while set.len() + 1 > size.max(1) {
                set.remove(rng.random_range(0..set.len()));
            }
            set
        };
        let near = |rng: &mut StdRng| if rng.random_bool(0.85) { domain } else { [5; 48] };
        let terms = Terms {
            domain: near(rng),
            coordinator: rng.random_range(0..n),
            generation: rng.random_range(0..2),
        };
        let (named, slots) = (set(rng, usual[usize::from(kind == 1)]), rng.random_range(0..4));
        let slot = slots * terms.generation + rng.random_range(0..slots + 1);
        let height = slot * n as u64 + terms.coordinator as u64 + u64::from(rng.random_bool(0.2));
        let next = [rng.random_range(0..2); 48];
        let asked = Asked {
            header: Header { height, parent: [1; 48], domain: near(rng), next, body: [2; 48] },
            signers: named.len() + usize::from(rng.random_bool(0.2)),
            slots,
        };
        let members = n + usize::from(rng.random_bool(0.1));
        let made = Card { terms, members, signers: named.clone(), key: stock(&[1; 32]).1.to_vec() };
        let mut card = made.encode().unwrap();
        let mut batch: Vec<Digest> = (0..rng.random_range(0..5)).map(|i| [i; 48]).collect();
        let index = rng.random_range(0..=batch.len());
        batch.insert(index, digest(&card));
        let top = on_batch(depth(batch.len()), &climb(&batch, index).unwrap().0);
        let mut proof = match kind {
            0 => {
                let who = if rng.random_bool(0.8) { named } else { set(rng, named.len()) };
                list(&who, &chain_side::nilas::vouch_in(&k, asked.signers, &made).unwrap_or_default())
            }
            1 => list(&set(rng, usual[0]), &statement(VOUCH, &digest(&card))),
            2 => certificate(&batch, index, &list(&set(rng, usual[2]), &endorsement(&top))).unwrap(),
            3 => certificate(&batch, index, &sign(7, &top)).unwrap(),
            4 => sign(1, &on_header(&asked.header.digest())),
            5 => sign(7, &on_turn(&asked.header.digest())),
            _ => {
                card = [on_header, on_turn][usize::from(next[0])](&rng.random());
                Vec::new()
            }
        };
        for _ in 0..[0, 0, 1, 2][round / 14 % 4] {
            mutate(rng, if round % 5 < 3 { &mut card } else { &mut proof });
        }
        let x = rng.random::<u64>() >> 1;
        let is = first::judge(&k, &domain, &card, &proof, &asked, x);
        assert_eq!(second::judge(&k, &domain, &card, &proof, &asked, x), is, "round {round}");
        (0..7).for_each(|check| passed[check] += usize::from(is.1[check]));
    }
    assert!(passed.iter().all(|count| *count >= 10), "{passed:?}");
}

#[test]
fn nilas_agrees_on_changed_bytes() {
    let (k, mut signed) = (committee(4), 0);
    for round in 0..105u64 {
        // The fourth string is an opening of 48 bytes with a commitment.
        let spoil = || {
            let (mut rng, mut commitment) = (StdRng::seed_from_u64(round), 0);
            move |at: usize, bytes: &mut Vec<u8>| {
                commitment = if at == 4 { bytes.len().saturating_sub(48) } else { commitment };
                match round / 35 {
                    _ if at as u64 != round % 35 => {}
                    1 if !bytes.is_empty() => bytes[0] = (bytes[0] % 4 + 1 + round as u8 / 2 % 3) % 4,
                    2 => bytes.truncate(bytes.len().saturating_sub(commitment)),
                    _ => mutate(&mut rng, bytes),
                }
            }
        };
        let is = first::session(&k, round as u8, &mut spoil());
        assert_eq!(second::session(&k, round as u8, &mut spoil()), is);
        signed += is.iter().filter(|line| line.starts_with("signed")).count();
    }
    assert!(signed > 20);
}
