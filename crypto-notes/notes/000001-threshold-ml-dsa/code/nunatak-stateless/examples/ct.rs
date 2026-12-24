//! A short run for code/ct.sh. The harness marks seeds secret to Valgrind, and ct.sh lists each branch, index and
//! division that depends on them and is not opened by ct::open. The run deals a key and signs one message with one
//! nonce and two attempts a session. On the way a party refuses a false tag, an evaluator takes a fact under a pair
//! of MACs, and a nonce fails (T3). Then parties refuse a false cookie, a false pair of MACs and a false MAC on a
//! link. Key generation with no trusted party runs three times: in calm (two sessions then run under its keys), with
//! a complaint and whole requests, and without party 3, which is then repaired under a new purpose seed beside a
//! party that restarted from its disk.
//! False messages are formed on their way with the sender's keys, so the run needs no test hook.
#[path = "../tests/common/mod.rs"]
mod common;

use common::{
    Approves, CALM, ENDS_NONCE, FAILS, SIGNS, STAMP, World, drive_keygen, first_coordinator, keygen_parties,
    last_step, run_keygen,
};
use harness::Meter;
use harness::seed::Seeds;
use nunatak_stateless::Abort;
use nunatak_stateless::coordinator::Coordinator;
use nunatak_stateless::ext;
use nunatak_stateless::keygen::{self, wire};
use nunatak_stateless::link::{
    Delivery, Fact, Given, Kind, Proof, Reply, Request, Session, decrypt, encrypt, formatted, next_view,
    slot_hash, slot_place,
};
use nunatak_stateless::sign::mu;
use zeroize::Zeroizing;

/// Messages that the search below found, each beside the first bytes of the key's digest under which it fits. An
/// entry must go if the draws change and the digest does not.
const FOUND: [([u8; 4], &str); 2] = [([228, 122, 101, 94], "ct 146"), ([76, 187, 34, 99], "ct 7")];

/// A message on which the first attempt of nonces 0 and 1 fails, and the second passes (T1) and (T2); then nonce 0
/// fails (T3), and nonce 1 signs. The search is slow under Valgrind, so it runs only for a key that is not listed.
fn message(world: &World) -> Vec<u8> {
    for (digest, message) in FOUND {
        if world.kd[..4] == digest {
            return message.as_bytes().to_vec();
        }
    }
    let found = world.message_with("ct", &[(0, 1, ENDS_NONCE), (1, 1, SIGNS), (0, 0, FAILS), (1, 0, FAILS)]);
    println!("not listed: ({:?}, {:?})", &world.kd[..4], String::from_utf8_lossy(&found));
    found
}

fn main() {
    let mut world = World::generate(Seeds::Fixed("nunatak-stateless/ct"));
    let message = message(&world);
    let approved = formatted(b"", &message).expect("a short context");
    sign(&mut world, &message, &approved);
    refuse_facts(&mut world, &approved);
    refuse_link(&mut world, &approved);
    generate();
    repair();
}

/// Key generation in calm, then two sessions under its keys, then key generation with a false item to party 2, which
/// complains, misses one request and then gets whole ones.
fn generate() {
    let mut calm = World::keygen(&mut Meter::new(4), Seeds::Fixed("nunatak-stateless/ct keygen"));
    println!("key generation in calm: {} parties hold keys", calm.stored.len());
    let fresh = calm.fresh.0.get("stamps", 0, 0);
    let mut c = Coordinator::new(&calm.pk, calm.kd, b"", b"named", &fresh, 1, 1, 0, 1, vec![[0, 1, 2]])
        .expect("a coordinator")
        .with_sessions(2)
        .with_passes(1);
    let _ = calm.drive(&mut Meter::new(4), &mut c, b"", b"named");
    assert_eq!((c.counts().sessions, c.refusals()), (2, &[][..]));
    println!("a session for nonces and one for attempts under these keys");
    let seeds = Seeds::Fixed("nunatak-stateless/ct complaint");
    let (purpose, mut parties) = keygen_parties(seeds);
    let secret = ext::identity(&seeds.get("identity", 1, 0)).1;
    let (ids, pi, mut missed) = (purpose.identities.clone(), purpose.digest(), false);
    let mut meter = Meter::new(4);
    meter.tamper(move |hop, m| {
        if hop.from_party
            && hop.party == 1
            && let Ok((named, wire::Reply::Deal(mut d))) = wire::Reply::decode_named(&m)
        {
            let k = d.item_for(2).expect("an item to party 2");
            d.items[k].masked[0] ^= 1;
            d.resign(&secret, &ids, &pi).expect("a signature");
            return Some(wire::Reply::Deal(d).named(&named));
        }
        let commit = !hop.from_party && matches!(last_step(&m), Some(wire::Request::Commit { .. }));
        if commit && hop.party == 2 && !std::mem::replace(&mut missed, true) { None } else { Some(m) }
    });
    let g = run_keygen(&mut meter, &purpose, &mut parties);
    assert!(g.done && g.counts.complaints == 1 && g.named[1] && g.stored[2].is_some());
    assert_eq!(g.refusals, [(2, Abort::Link)], "the request that party 2 missed");
    println!("key generation with a complaint and whole requests");
}

/// A meter that drops each message to and from one party.
fn without(silent: usize) -> Meter {
    let mut meter = Meter::new(4);
    meter.tamper(move |hop, m| if hop.party == silent { None } else { Some(m) });
    meter
}

/// Key generation without party 3, and its repair while a listed dealer is silent, so that holders forward.
fn repair() {
    let seeds = Seeds::Fixed("nunatak-stateless/ct repair");
    let secret = |i: usize| ext::identity(&seeds.get("identity", i, 0)).1;
    let (purpose, mut parties) = keygen_parties(seeds);
    let mut coordinator = first_coordinator(&purpose);
    let mut stored = vec![None; 4];
    let first = drive_keygen(&mut without(3), &mut coordinator, &mut parties, &mut stored);
    assert!(first.done && first.stored[3].is_none(), "a key without party 3");
    let disk = parties[1].disk().encode();
    assert!(keygen::Party::after_loss(1, &purpose, &secret(1), &disk).is_ok());
    parties[1] = keygen::Party::restore(1, &purpose, &secret(1), &disk).expect("a restart from disk");
    let fresh = seeds.get("purpose", 3, 1);
    parties[3] = keygen::Party::redraw(3, &purpose, &secret(3), 1, &fresh).expect("a new draw");
    assert!(coordinator.repair(3));
    let second = drive_keygen(&mut without(0), &mut coordinator, &mut parties, &mut stored);
    assert!(second.stored[3].is_some(), "party 3 is repaired");
    println!("key generation without party 3, then its repair");
}

/// A meter on which the message of party 2 to party 1 in round 7 of the first session on attempts has one bit changed,
/// under a valid MAC of the link.
fn false_value(world: &World, approved: &[u8]) -> Meter {
    let keys = world.parties[2].keys();
    let (pair, kd, mu) = (Zeroizing::new(keys.pair[1]), world.kd, mu(&keys.tr(), approved));
    let (mut view, mut round, mut due) = ([0; 64], 0, true);
    let mut meter = Meter::new(4);
    meter.tamper(move |hop, m| {
        if hop.party != 2 || !due {
            return Some(m);
        }
        if !hop.from_party {
            match Request::decode(&m).expect("a request") {
                Request::Start(s, _) if s.kind == Kind::Attempts => {
                    (view, round) = (s.first_view(&kd, &mu), 0)
                }
                Request::Start(..) | Request::Replay(..) => round = 8,
                Request::Next(_, d) => (view, round) = (next_view(&view, &d.slots), round + 1),
            }
            return Some(m);
        }
        if round != 7 {
            return Some(m);
        }
        due = false;
        let mut reply = Reply::decode(&m).expect("a reply");
        let sent = reply.out[1].take().expect("a message to E1");
        let mut plain = Zeroizing::new(decrypt(&pair, &view, 2, 1, &sent).expect("the view of the round"));
        plain[5] ^= 1;
        reply.out[1] = Some(encrypt(&pair, &view, 2, 1, &plain));
        Some(reply.encode())
    });
    meter
}

/// Party 2, as E2 of the first triple, changes a value of step 6, which E1 refuses by its tag. In the second triple
/// party 0 is E2, and takes the rounding of nonce 0 under the MACs of parties 1 and 2, which found it.
fn sign(world: &mut World, message: &[u8], approved: &[u8]) {
    let mut meter = false_value(world, approved);
    let s = CALM;
    let order = vec![[0, 1, 2], [1, 2, 0]];
    let (fresh, kd) = (world.fresh.0.get("stamps", 0, 0), world.kd);
    let mut c =
        Coordinator::new(&world.pk, kd, b"", message, &fresh, s.plan, s.nonces, s.spare, s.attempts, order)
            .expect("a coordinator")
            .with_passes(1);
    let (signature, counts) = world.drive(&mut meter, &mut c, b"", message).expect("a signature");
    assert_eq!(c.refusals(), &[(1, Abort::Tag)][..]);
    assert_eq!((c.signer(), counts.sessions, counts.nonce_sessions), (Some([1, 2, 0]), 5, 2));
    let found = c.cookies_of(0);
    for fact in [Fact::Low(0, 0), Fact::High(0), Fact::Low(1, 0)] {
        assert!(found.contains(&fact));
    }
    println!("signed: {} bytes in {} sessions", signature.len(), counts.sessions);
}

/// E1 refuses a rounding under a false cookie, and under a false pair of MACs.
fn refuse_facts(world: &mut World, approved: &[u8]) {
    for proof in [Proof::Cookie([1; 32]), Proof::Pair([2; 32], [3; 32])] {
        let session = Session {
            kind: Kind::Attempts,
            plan: 1,
            roles: [0, 1, 2],
            message: approved.to_vec(),
            items: vec![(0, 0)],
        };
        let given = vec![Given { fact: Fact::Rounding(0, vec![0; 1280]), proof }];
        let request = Request::Start(session, given).encode(&STAMP);
        assert_eq!(world.parties[1].answer_on(&request, approved), Err(Abort::Fact));
    }
}

/// E2 takes D's first deal, and refuses it with one bit of its MAC changed.
fn refuse_link(world: &mut World, approved: &[u8]) {
    let session = Session {
        kind: Kind::Nonces,
        plan: 1,
        roles: [0, 1, 2],
        message: approved.to_vec(),
        items: vec![(0, 0)],
    };
    let start = Request::Start(session.clone(), Vec::new()).encode(&STAMP);
    let reply = world.parties[0].answer_on(&start, approved).expect("a deal");
    let deal = Reply::decode(&reply).expect("a reply").out[2].clone().expect("a message to E2");
    for change in [0u8, 1] {
        let mut sent = deal.clone();
        let last = sent.len() - 1;
        sent[last] ^= change;
        let mut slots = [None; 6];
        slots[slot_place(0, 2)] = Some(slot_hash(&world.kd, &sent));
        let delivery = Delivery { inbox: [Some(sent), None, None], slots };
        let replay = Request::Replay(session.clone(), Vec::new(), vec![delivery]).encode(&STAMP);
        let refusal = world.parties[2].answer_on(&replay, approved).err();
        assert_eq!(refusal, if change == 0 { None } else { Some(Abort::Link) });
    }
}
