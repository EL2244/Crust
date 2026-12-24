//! Duties of the caller and limits in sessions of Rime on a ramp at 7 of 10: sources, approvals, names and heads.
#![allow(clippy::result_large_err)]
extern crate self as rime_wider;
include!("common/ramp_source.rs");
#[path = "common/judge.rs"]
mod judge;
#[path = "common/ramp_sessions.rs"]
mod play;
#[allow(dead_code)]
#[path = "../../../rime-wider/examples/bound.rs"]
mod runs;

use attacks_earned::algebra::from_responses;
use attacks_earned::{report, source};
use harness::seed::Seeds;
use harness::{Meter, stock};
use mldsa::{Poly, Set, Xof, ring};
use play::{
    BOUND, PLAIN, Ran, SET, add, at, combine, honest, honest_bound, honest_on, key_from, keys_in, name,
};
use play::{nonce, ramp, set_in, share, signs, spread};
use runs::demo::{self, ran};

const MESSAGE: &[u8] = b"the one approved message";

fn bytes(purpose: &str, i: Party, draw: u64) -> [u8; 48] {
    source(purpose, i.into(), draw)
}

fn verifies(g: &Group, msg: &[u8], sig: &[u8]) -> bool {
    stock::verifies(g.public_key(), b"", msg, sig)
}

/// The adversary knows the bytes of each Commit, which never repeat, and reads the links. It forms the nonces under
/// the own keys that own gives, and divides a signature less these nonces by its challenge.
#[test]
fn known_bytes_of_commit() {
    let g = &PLAIN.0;
    let sessions = spread(16, |n| honest(&PLAIN, SET, &name("known", n), |i| bytes("known", i, n), MESSAGE));
    let play = |own: &dyn Fn(Party) -> Key| {
        let gives = |(n, x): (u64, &Ran)| {
            let (c, z) = attacks_earned::algebra::parts(Set::MlDsa65, x.signature.as_ref()?)?;
            let picks = x.picks(g, MESSAGE);
            let k = x.asked().into_iter().find(|&k| picks[k].as_ref().unwrap().c == c)?;
            let mut y = steer::offset(picks[k].as_ref()?.offset);
            for i in 1..=7 {
                let one = nonce(g, i, &own(i), &bytes("known", i, n), k);
                add(&mut y, &one[..5].iter().map(ring::lifted).collect::<Vec<_>>());
            }
            Some(signs(g, &from_responses(&z, &c, &y, &[0; 256])?))
        };
        let all: Vec<bool> = (0..).zip(&sessions).filter_map(gives).collect();
        format!("{} of {} signatures give the key", all.iter().filter(|x| **x).count(), all.len())
    };
    report(
        format!("own keys secret: {}", play(&|_| [0; 32])),
        "own keys secret: 0 of 13 signatures give the key",
    );
    report(
        format!("own keys known: {}", play(&|i| *at(&PLAIN.1, i).keys[usize::from(i) - 1].0)),
        "own keys known: 13 of 13 signatures give the key",
    );
}

/// A run of key generation with the replies of the relay, and the finished parties.
struct Recorded {
    description: Vec<u8>,
    replies: Vec<Vec<u8>>,
    parties: Vec<Signer>,
}

fn seed(i: Party) -> [u8; 64] {
    source("runs/seed", i.into(), 0)
}

/// The run of party i on these replies, as far as they go: its next entry, or the party.
fn run(seed: &[u8; 64], i: Party, x: &Recorded) -> Result<Next, Abort> {
    let (k, entry) = KeyGen::start(seed, i, &x.description, &source("runs/bytes", i.into(), 0))?;
    let step = |at: Result<Next, Abort>, reply: &Vec<u8>| match at? {
        Next::Send(k, _) => ran(k.on_reply(reply)),
        done => Ok(done),
    };
    x.replies.iter().fold(Ok(Next::Send(Box::new(k), entry)), step)
}

fn recorded() -> Recorded {
    let description = describe(&ramp(), &(1..=10).map(|i| enrol(&seed(i))).collect::<Vec<_>>()).unwrap();
    let mut relay = Relay::new(&description).unwrap();
    let mut x = Recorded { description, replies: Vec::new(), parties: Vec::new() };
    let mut next: Vec<Next> = (1..=10).map(|i| run(&seed(i), i, &x).unwrap()).collect();
    while x.parties.is_empty() {
        let (mut runs, mut entries) = (Vec::new(), Vec::new());
        for n in next {
            match n {
                Next::Send(k, entry) => (runs.push(k), entries.push(entry)).0,
                Next::Done(p, ..) => x.parties.push(*p),
            }
        }
        x.replies.extend(relay.round(&entries).ok());
        next = runs.into_iter().map(|k| ran(k.on_reply(x.replies.last().unwrap())).unwrap()).collect();
    }
    x
}

/// The adversary knows the bytes of each run and records the relay. With no seed it draws the seeds of all pieces under
/// a seed of zeros. With the seed of a party it plays that party's run again.
#[test]
fn known_bytes_of_runs() {
    let x = recorded();
    let g = x.parties[0].group();
    let (shape, mut sum) = (piece::piece_shape(g.row()), vec![[0i64; 256]; 11]);
    for (m, &holders) in g.holders.iter().enumerate() {
        let dealer = sets::members(holders)[0];
        let secret = hash::run(&[0; 64], g.origin(), &source("runs/bytes", dealer.into(), 0));
        let seed = hash::draw(&secret.0, b"seed", m as u64, 32);
        piece::add_small(&mut sum, &piece::piece(&shape, &seed.0, &g.salt, m).0.0);
    }
    let s1: Vec<Poly> = sum[..5].iter().map(|p| p.map(|v| ring::reduce_signed(v >> 10))).collect();
    report(
        format!("seeds secret: {}", if signs(g, &s1) { "a forgery" } else { "no forgery" }),
        "seeds secret: no forgery",
    );
    let again = |i: u64| match run(&seed(i as Party + 1), i as Party + 1, &x) {
        Ok(Next::Done(p, ..)) => *p,
        _ => panic!("the run ends"),
    };
    let stolen = spread(7, again);
    let equal = stolen.iter().filter(|p| share(p, SET) == share(at(&x.parties, p.party()), SET)).count();
    let forged = signs(g, &key_from(g, &stolen.iter().collect::<Vec<_>>(), SET, vec![[0; 256]; 5]));
    report(
        format!("seeds known: {equal} of 7 shares, {}", if forged { "a forgery" } else { "no forgery" }),
        "seeds known: 7 of 7 shares, a forgery",
    );
}

/// Sixteen times the parties of a dealt key load from their stores and sign a new message. A host forms the bytes of
/// Commit from a seed file and the part that its source adds. In the last play this part is the name in the request,
/// which the coordinator repeats, and the restart has dropped the stored reply.
#[test]
fn a_counter_on_a_restored_disk_or_a_request_repeats_the_bytes() {
    let seeds: Vec<[u8; 64]> = (1..=10).map(|i| source("disk/seed", i, 0)).collect();
    let keys: Vec<Vec<u8>> = seeds.iter().map(enrol).collect();
    let (record, parcels) = deal(&ramp(), &keys, &source("disk/dealer", 0, 0)).unwrap();
    let play = |part: &(dyn Fn(Party, u64, &Name) -> Vec<u8> + Sync), names: &(dyn Fn(u64) -> u64 + Sync)| {
        let load = |i: usize| {
            parts::load_checking(&ramp(), &seeds[i], i as Party + 1, &record, &keys, &parcels[i], &[SET])
        };
        let session = |n: u64| {
            let key = (Group::read(&record).unwrap(), (0..7).map(|i| load(i).unwrap()).collect());
            let (name, file) = (name("disk", names(n)), |i: Party| bytes("disk/file", i, 0));
            let draw = |i: Party| {
                let mut out = [0; 48];
                Xof::shake256().with(&file(i)).with(&part(i, n, &name)).finish().squeeze(&mut out);
                out
            };
            honest(&key, SET, &name, draw, &n.to_le_bytes())
        };
        let found = keys_in(&Group::read(&record).unwrap(), &spread(16, session));
        format!("{found} of 120 pairs of sessions give the key")
    };
    report(
        format!("a counter that each restore sets back: {}", play(&|_, _, _| vec![0], &|n| n)),
        "a counter that each restore sets back: 16 of 120 pairs of sessions give the key",
    );
    let one = |i: Party, n: u64, _: &Name| vec![if i == 7 { n as u8 } else { 0 }];
    report(
        format!("one disk is not restored: {}", play(&one, &|n| n)),
        "one disk is not restored: 0 of 120 pairs of sessions give the key",
    );
    report(
        format!("a fresh source: {}", play(&|i, n, _| bytes("disk/fresh", i, n).to_vec(), &|n| n)),
        "a fresh source: 0 of 120 pairs of sessions give the key",
    );
    report(
        format!("the request of Commit, repeated after a restart: {}", play(&|_, _, x| x.to_vec(), &|_| 0)),
        "the request of Commit, repeated after a restart: 11 of 120 pairs of sessions give the key",
    );
}

/// Parties 1 to 3 are corrupt. Each of parties 4 to 7 approves the message for another set, and the coordinator runs
/// sessions of parties 1 to 7.
#[test]
fn approvals_for_other_sets_serve_one_session() {
    let meant = |i: Party| demo::signer_set(PLAIN.0.row(), usize::from(i) - 1);
    let play = |reads: bool| {
        let calls = |i: Party, request: &[u8]| i <= 3 || !reads || set_in(request) == meant(i);
        let ends =
            spread(8, |n| honest_on(&PLAIN, SET, &name("sets", n), |i| bytes("sets", i, n), MESSAGE, calls));
        let signed = |x: &&Result<Ran, Abort>| {
            x.as_ref().is_ok_and(|x| x.signature.as_ref().is_some_and(|s| verifies(&PLAIN.0, MESSAGE, s)))
        };
        format!("{} of 8 sessions sign", ends.iter().filter(signed).count())
    };
    report(
        format!("hosts that do not read the set: {}", play(false)),
        "hosts that do not read the set: 7 of 8 sessions sign",
    );
    report(format!("hosts that read it: {}", play(true)), "hosts that read it: 0 of 8 sessions sign");
}

/// No application approves anything, and the coordinator asks for the empty message.
#[test]
fn empty_strings_approve_the_empty_message() {
    let play = |silent: Party| {
        let ends = spread(8, |n| {
            honest_on(&PLAIN, SET, &name("empty", n), |i| bytes("empty", i, n), b"", |i, _| i != silent)
        });
        let signed = ends.iter().flatten().filter_map(|x| x.signature.as_ref());
        format!(
            "{} of 8 sessions sign the empty message",
            signed.filter(|s| verifies(&PLAIN.0, b"", s)).count()
        )
    };
    report(
        format!("all hosts call Reveal on empty strings: {}", play(0)),
        "all hosts call Reveal on empty strings: 4 of 8 sessions sign the empty message",
    );
    report(
        format!("one host does not call: {}", play(4)),
        "one host does not call: 0 of 8 sessions sign the empty message",
    );
}

#[test]
fn one_session_gives_two_signatures() {
    let g = &PLAIN.0;
    let count = |n: u64| {
        let x = honest(&PLAIN, SET, &name("two", n), |i| bytes("two", i, n), MESSAGE);
        let sign = |(m, k): (usize, usize)| {
            let mut sum = vec![[0; 256]; 5];
            x.replies[3].iter().for_each(|r| add(&mut sum, &pack::take(&r[LONG_HEAD + 3680 * m..], 23, 5)));
            combine(g, x.picks(g, MESSAGE)[k].as_ref()?, &sum).filter(|s| verifies(g, MESSAGE, s))
        };
        x.asked().into_iter().enumerate().filter_map(sign).collect::<std::collections::BTreeSet<_>>().len()
    };
    let all = spread(40, count);
    let with = |c: usize| all.iter().filter(|x| **x == c).count();
    report(
        format!("of 40 sessions {} give two signatures, {} one and {} none", with(2), with(1), with(0)),
        "of 40 sessions 8 give two signatures, 16 one and 16 none",
    );
}

/// An observer of the link of party 5 sees the requests up to Reveal and the head of the reply, in a session that gives
/// no signature, and tries 1,000 messages.
#[test]
fn heads_test_guesses_of_the_message() {
    let text = |n: u64| format!("pay {n}").into_bytes();
    let found = |g: &Group, head: &[u8], from: u64, ssid: &dyn Fn(&Digest) -> Digest| {
        let fits = |&n: &u64| ssid(&g.mu(b"", &text(n)).unwrap())[..] == head[3..LONG_HEAD];
        (from..from + 1000).filter(fits).collect::<Vec<_>>()
    };
    let plain = |n| honest(&PLAIN, SET, &name("heads", n), |i| bytes("heads", i, n), &text(617));
    let (g, x) = (&PLAIN.0, (0..20).map(plain).find(|x| x.signature.is_none()).unwrap());
    let (digests, sum) = x.requests[1][HEAD + 8..].split_at(64 * 7);
    let ssid = |mu: &Digest| hash::session(g.id(), mu, set_in(&x.requests[1]), digests, sum);
    let ends = [0, 1000].map(|from| found(g, &x.replies[1][4], from, &ssid));
    report(
        format!("plain: the list with the message gives {:?}, a list without it {:?}", ends[0], ends[1]),
        "plain: the list with the message gives [617], a list without it []",
    );
    let draw = |step: u64| move |i| bytes("heads", i, step);
    let gated = |n| honest_bound(SET, &name("heads", n), draw(n), draw(n + 100), &text(617));
    let (g, x) = (&BOUND.0.0, (20..40).map(gated).find(|x| x.signature.is_none()).unwrap());
    let (digests, sum) = x.requests[1][HEAD..].split_at(64 * 7);
    let list = &x.requests[0];
    let ssid =
        |mu: &Digest| labels::bound::session(g.id(), mu, set_in(list), digests, sum, &list[HEAD + 8..]);
    let ends = [0, 1000].map(|from| found(g, &x.replies[1][4], from, &ssid));
    report(
        format!("bound: the list with the message gives {:?}, a list without it {:?}", ends[0], ends[1]),
        "bound: the list with the message gives [617], a list without it []",
    );
}

/// A reply of party 2 to Commit in an earlier session arrives late, in place of its reply in the session at hand. The
/// earlier session ran under the same key, another key of the row, or a key of another row. Under the same key its
/// state is gone. Under another key its host still holds it. A host hands a request to the states that it has filed
/// under the head, or under gid and head.
#[test]
fn a_late_reply_to_commit_under_a_repeated_name() {
    let (g, now) = (&PLAIN.0, name("late", 0));
    let dealt = |row: &Row| {
        demo::keygen_dealt(&mut Meter::new(10), row, Seeds::Fixed("ramp-sessions/late"), 0).unwrap()
    };
    let (other, small) = (dealt(&ramp()), dealt(&Row::find_form(2, 3, 10, 0, false).unwrap()));
    let play = |key: &(Group, Vec<Signer>), earlier: &Name, by_gid: bool| {
        let (old, late) = key.1[1].on_commit(&Session::ask(&key.0, earlier), &bytes("late", 2, 1)).unwrap();
        let commit = |i| at(&PLAIN.1, i).on_commit(&Session::ask(g, &now), &bytes("late", i, 0)).unwrap();
        let (states, mut values): (Vec<_>, Vec<_>) = (1..=7).map(commit).unzip();
        let own = std::mem::replace(&mut values[1], late);
        let mut desk = match Session::committed(g, SET, &now, &values) {
            Ok(desk) => desk,
            Err(why) => {
                values[1] = own;
                let goes = Session::committed(g, SET, &now, &values).is_ok();
                return format!("the late reply is refused with {why:?}, and the own reply is taken: {goes}");
            }
        };
        let request = desk.reveal(g, b"", MESSAGE).unwrap();
        let mut held: Vec<Vec<_>> = PLAIN.1.iter().zip(states).map(|x| vec![x]).collect();
        held[1].extend((key.0.id() != g.id()).then_some((&key.1[1], old)));
        let host = |states: Vec<(&Signer, Committed)>| {
            let filed = |x: &(&Signer, Committed)| !by_gid || x.0.group().id() == g.id();
            let takes = |(p, c): (&Signer, _)| {
                Some((*p.group().id(), ran(p.on_reveal(c, &request, b"", MESSAGE)).ok()?.1))
            };
            states.into_iter().filter(filed).find_map(takes)
        };
        let taken: Vec<_> = held.into_iter().map(host).collect();
        let under = |same: bool| taken.iter().flatten().filter(|x| (x.0 == *g.id()) == same).count();
        let replies: Vec<_> = taken.iter().map(|x| x.clone().map_or(Vec::new(), |x| x.1)).collect();
        let end = desk.revealed(g, &replies).err();
        format!(
            "{} bind a session under this key and {} under another, and it ends with {end:?}",
            under(true),
            under(false)
        )
    };
    report(
        format!("same key: {}", play(&PLAIN, &now, false)),
        "same key: 6 bind a session under this key and 0 under another, and it ends with Some(Nobody)",
    );
    report(
        format!("another key, states filed by gid: {}", play(&other, &now, true)),
        "another key, states filed by gid: 6 bind a session under this key and 0 under another, and it ends with Some(Nobody)",
    );
    report(
        format!("another key, states filed by head alone: {}", play(&other, &now, false)),
        "another key, states filed by head alone: 6 bind a session under this key and 1 under another, and it ends with Some(Nobody)",
    );
    report(
        format!("another row: {}", play(&small, &now, false)),
        "another row: the late reply is refused with Party(2), and the own reply is taken: true",
    );
    for key in [&*PLAIN, &other, &small] {
        report(
            format!("a name of its own: {}", play(key, &name("late", 1), false)),
            "a name of its own: the late reply is refused with Nobody, and the own reply is taken: true",
        );
    }
}

/// Key generation and eight sessions, and the noises that parties 4 and 5 hold for their common groups.
#[test]
fn a_second_noise_on_a_group_passes_all_steps() {
    let sessions = spread(8, |n| honest(&PLAIN, SET, &name("noise", n), |i| bytes("noise", i, n), MESSAGE));
    let signed =
        sessions.iter().filter(|x| x.signature.as_ref().is_some_and(|s| verifies(&PLAIN.0, MESSAGE, s)));
    let of = |i: usize| PLAIN.1[i].noises.iter().filter(|x| x.0 & 0b11000 == 0b11000);
    let two = of(3).zip(of(4)).filter(|(a, b)| a.1.0 != b.1.0).count();
    report(
        format!("{two} of {} groups have two noises, {} of 8 sessions sign", of(3).count(), signed.count()),
        "0 of 8 groups have two noises, 5 of 8 sessions sign",
    );
}
