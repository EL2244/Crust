//! Lengths, counts and states that the rounds of a party seldom or never meet, on the public calls of the modules, each
//! beside a twin that passes.
mod common;

use common::{CALM, STAMP, World};
use harness::Meter;
use harness::seed::Seeds;
use nunatak_stateless::adder::{Adder, Rel, Role, plan_of};
use nunatak_stateless::keygen::Disk;
use nunatak_stateless::keygen::disk::HEAD;
use nunatak_stateless::link::{
    Delivery, FACTS_CAP, Fact, Given, Kind, Proof, Reply, Request, Session, encrypt, read, slot_hash,
    slot_place,
};
use nunatak_stateless::oracle::{View, view};
use nunatak_stateless::{Abort, check, sign};
use std::cell::RefCell;
use std::rc::Rc;

fn session(plan: u8, items: usize) -> Session {
    let items = (0..items as u32).map(|i| (i / 16, i % 16)).collect();
    Session { kind: Kind::Attempts, plan, roles: [0, 1, 2], message: vec![0, 0], items }
}

#[test]
fn a_reader_refuses_a_place_past_the_end() {
    assert_eq!(read(&[1, 2], &mut 2, 0), Ok(&[][..]));
    assert_eq!(read(&[1, 2], &mut 3, 0), Err(Abort::Malformed));
}

#[test]
fn a_session_has_a_known_plan_and_1_to_64_items() {
    assert!(session(1, 1).valid() && !session(2, 1).valid() && !session(1, 0).valid());
    let nonces = |items| Session { kind: Kind::Nonces, items, ..session(1, 0) };
    assert!(nonces(vec![(0, 0)]).valid() && !nonces(Vec::new()).valid());
    assert!(Session::decode(&session(1, 64).encode(), &mut 0).is_ok());
    assert_eq!(Session::decode(&session(1, 65).encode(), &mut 0).err(), Some(Abort::Malformed));
}

#[test]
fn the_roles_of_a_session_are_three_distinct_parties() {
    let valid = |roles| Session { roles, ..session(1, 1) }.valid();
    assert!(valid([3, 2, 1]));
    for roles in [[4, 1, 2], [0, 4, 2], [0, 1, 4], [0, 0, 2], [0, 1, 0], [0, 1, 1]] {
        assert!(!valid(roles), "{roles:?}");
    }
}

#[test]
fn a_request_holds_at_most_5120_facts() {
    let start = |n: usize| {
        let given = (0..n).map(|_| Given { fact: Fact::High(0), proof: Proof::Cookie([1; 32]) }).collect();
        Request::decode(&Request::Start(session(1, 1), given).encode(&STAMP)).err()
    };
    assert_eq!((FACTS_CAP, start(5120), start(5121)), (5120, None, Some(Abort::Malformed)));
}

/// A fact of an unknown kind takes five bytes, after which the rest of the reply has its form.
#[test]
fn a_reply_with_a_fact_of_no_kind_is_refused() {
    let reply = |report: &[u8]| Reply::decode(&[&[0; 67], report, &[0, 0]].concat()).err();
    assert_eq!(reply(&[0; 4]), None);
    assert_eq!(reply(&[1, 0, 0, 0, 3, 0, 0, 0, 0]), Some(Abort::Malformed));
}

/// Relations on 512 coordinates with two factors in all.
fn relations(products: &[u32]) -> Rel {
    Rel {
        products: products.to_vec(),
        factors: vec![vec![5; 8]; 2],
        linear: vec![vec![6; 8]; products.len()],
    }
}

#[test]
fn a_proof_takes_one_shape_and_whole_messages() {
    let (one, two, key, pv) = (relations(&[2]), relations(&[1, 1]), [1; 32], [2; 64]);
    assert_eq!(check::prove(&one, &two, 8, &key, &key, &key, &pv).err(), Some(Abort::Malformed));
    let proof = check::prove(&one, &one, 8, &key, &key, &key, &pv).unwrap();
    let first = |coins: &[u8]| check::first(&one, 8, &key, &pv, coins).err();
    let coins = &proof.coins.0;
    assert_eq!(first(coins), None);
    assert_eq!(first(&coins[..coins.len() - 1]), Some(Abort::Malformed));
    assert_eq!(first(&[coins, &[0][..]].concat()), Some(Abort::Malformed));
    // A point that is a node of the interpolation.
    let mut node = coins.clone();
    node[check::FIRST_COIN_BYTES..check::FIRST_COIN_BYTES + check::COIN_BYTES].fill(0);
    assert_eq!(first(&node), Some(Abort::Malformed));
    let second = |levels: &[u8]| check::second(&one, 8, &key, &key, &pv, levels).err();
    assert_eq!((second(&proof.levels.0), second(&[])), (None, Some(Abort::Malformed)));
    assert!(check::pair_from(&[0; 64]).is_ok());
    assert_eq!(check::pair_from(&[0; 31]).err(), Some(Abort::Malformed));
}

#[test]
fn the_top_of_the_adder_takes_whole_messages_in_order() {
    let plan = plan_of(0);
    let planes = |held: bool| if held { vec![vec![3; 8]; plan.width()] } else { Vec::new() };
    let new = |role, [a, b, r]: [bool; 3]| {
        Adder::new(0, role, 8, [7; 32], [9; 32], planes(a), planes(b), planes(r))
    };
    let mut d = new(Role::Dealer, [true, true, false]);
    let mut e1 = new(Role::First, [true, false, true]);
    let mut e2 = new(Role::Second, [false, true, true]);
    d.deal_round(&[0; 64]);
    e1.deal_round(&[0; 64]);
    e2.receive(d.dealt());
    e2.deal_round(&[0; 64]);
    for e in 1..=plan.exchanges() {
        let sent = [d.open(e, &[1; 64]), e1.open(e, &[1; 64]), e2.open(e, &[1; 64])];
        d.deal_products(e);
        e1.deal_products(e);
        e2.receive(d.dealt());
        e2.deal_products(e);
        assert!(d.hear(e, &[]) && e1.hear(e, &sent[2]) && e2.hear(e, &sent[1]));
    }
    let top = [e1.top(&[9; 64]), e2.top(&[9; 64])];
    let eta = e2.eta_halves();
    assert!(e1.output(&eta).is_none(), "before the top is open");
    assert!(
        !e1.hear_top(&top[1][1..]) && !e1.hear_top(&[&top[1][..], &[0]].concat()) && e1.hear_top(&top[1])
    );
    assert!(e1.output(&eta[1..]).is_none() && e1.output(&[&eta[..], &[0]].concat()).is_none());
    assert!(e1.output(&eta).is_some());
}

#[test]
fn a_response_and_a_signature_take_inputs_of_their_lengths() {
    let response =
        |n: [usize; 4]| sign::response(&vec![0; n[0]], &vec![0; n[1]], &vec![0; n[2]], &vec![0; n[3]]);
    assert!(response([1280, 1280, 5120, 5120]).is_some());
    for k in 0..4 {
        let mut n = [1280, 1280, 5120, 5120];
        n[k] += 1;
        assert!(response(n).is_none(), "input {k}");
    }
    // With c = 0 and z = 0 the verifier finds w1 = 0.
    let world = World::generate(Seeds::Run(1));
    let public = &world.parties[0].keys().public;
    let signature =
        |n: [usize; 3]| sign::signature(public, &vec![0; n[0]], &[0; 256], &vec![0; n[1]], &vec![0; n[2]]);
    assert!(signature([48, 1280, 1536]).is_some());
    for n in [[49, 1280, 1536], [48, 1281, 1536], [48, 1280, 1537]] {
        assert!(signature(n).is_none(), "{n:?}");
    }
}

/// A head and 63 bytes, where the digest at the end begins with the last byte of the head's own.
#[test]
fn a_disk_whose_digests_overlap_is_refused() {
    let disk = common::keygen_parties(Seeds::Fixed("edges")).1[0].disk().encode();
    assert!(Disk::decode(&disk).is_ok());
    let mut bytes = disk[..HEAD].to_vec();
    let overlaps = (0..1u32 << 16).find_map(|k| {
        bytes[HEAD - 68..HEAD - 64].copy_from_slice(&k.to_le_bytes());
        let head = view(b"disk-head", &bytes[..HEAD - 64]);
        bytes[HEAD - 64..].copy_from_slice(&head);
        let all = view(b"disk", &bytes[..HEAD - 1]);
        (all[0] == head[63]).then(|| [&bytes[..HEAD - 1], &all[..]].concat())
    });
    let overlaps = overlaps.expect("one head in 256 fits");
    assert!(Disk::head(&overlaps).is_ok());
    assert_eq!(Disk::decode(&overlaps).err(), Some(Abort::Key));
}

#[test]
fn a_coordinator_of_key_generation_resumes_only_after_a_failure() {
    let mut c = common::first_coordinator(&common::keygen_parties(Seeds::Fixed("edges")).0);
    assert!(!c.resume());
    let mut rounds = 0;
    while !c.resume() {
        for (party, _) in c.requests() {
            c.take(party, Err(Abort::Link));
        }
        rounds += 1;
        assert!(rounds < 400, "a run in which nobody answers fails");
    }
}

#[test]
fn sets_of_key_tags_of_two_lengths_are_not_stored_as_one() {
    let stored = nunatak_stateless::keys::generate(&[5; 32]).unwrap().1;
    let mut keys = nunatak_stateless::keys::Keys::decode(&stored[0]).unwrap();
    assert_eq!(keys.encode().len(), stored[0].len());
    keys.key_tags[1][2].pop();
    assert!(keys.encode().len() > stored[0].len());
}

#[test]
fn a_coordinator_takes_an_order_of_triples_and_cookies_of_four_parties() {
    let world = World::generate(Seeds::Run(1));
    let new = |order| common::coordinator(&world.pk, world.kd, &[0, 0], 1, 1, 0, 2, order);
    assert_eq!(new(Vec::new()).err(), Some(Abort::Order));
    let mut c = new(common::four_triples()).unwrap();
    c.file_cookie(4, Fact::High(0), [1; 32]);
    c.file_cookie(3, Fact::High(1), [1; 32]);
    assert_eq!(c.cookies_of(3), [Fact::High(1)]);
}

/// The first session of a signing as one party saw it: the session, the deliveries and the view before each.
fn seen_by(world: &mut World, party: usize) -> (Session, Vec<Delivery>, Vec<View>) {
    let seen = Rc::new(RefCell::new(Vec::new()));
    let (mut meter, log) = (Meter::new(4), seen.clone());
    meter.tamper(move |hop, m| {
        if !hop.from_party && hop.party == party {
            log.borrow_mut().push(Request::decode(&m).unwrap());
        }
        Some(m)
    });
    world.sign(&mut meter, b"", b"edges", CALM, &[[0, 1, 2]]).unwrap();
    let mut requests = seen.take().into_iter();
    let Some(Request::Start(session, _)) = requests.next() else { panic!("a start") };
    let mu = sign::mu(&world.parties[0].keys().tr(), &session.message);
    let (mut deliveries, mut views) = (Vec::new(), vec![session.first_view(&world.kd, &mu)]);
    while let Some(Request::Next(after, d)) = requests.next() {
        deliveries.push(d);
        views.push(after);
    }
    (session, deliveries, views)
}

fn replay(world: &mut World, party: usize, session: &Session, deliveries: &[Delivery]) -> Option<Abort> {
    let request = Request::Replay(session.clone(), Vec::new(), deliveries.to_vec()).encode(&STAMP);
    world.parties[party].answer(&request, b"", b"edges").err()
}

#[test]
fn a_replay_ends_with_the_last_round_of_the_party() {
    let mut world = World::generate(Seeds::Run(2));
    let (session, mut deliveries, _) = seen_by(&mut world, 0);
    assert_eq!(replay(&mut world, 0, &session, &deliveries), None);
    deliveries.push(Delivery { inbox: [None, None, None], slots: [None; 6] });
    assert_eq!(replay(&mut world, 0, &session, &deliveries), Some(Abort::Order));
}

/// A party that lies keeps a session that it has ended, and still takes no next round of it.
#[cfg(feature = "cheat")]
#[test]
fn a_session_that_has_ended_is_not_followed() {
    let mut world = World::generate(Seeds::Run(2));
    let (session, deliveries, views) = seen_by(&mut world, 0);
    world.parties[0].cheat(nunatak_stateless::party::Lie::FalseRelease);
    assert_eq!(replay(&mut world, 0, &session, &deliveries), None);
    let d = Delivery { inbox: [None, None, None], slots: [None; 6] };
    let after = nunatak_stateless::link::next_view(views.last().unwrap(), &d.slots);
    let next = Request::Next(after, d).encode(&STAMP);
    assert_eq!(world.parties[0].answer(&next, b"", b"edges").err(), Some(Abort::Cache));
}

/// D sends no bytes under a valid MAC, in the deal round or in the first exchange. E2 has then taken all that came.
#[test]
fn an_empty_deal_is_refused_before_the_next_reply() {
    let mut world = World::generate(Seeds::Run(2));
    let (session, deliveries, views) = seen_by(&mut world, 2);
    for round in [0, 1] {
        let mut shown = deliveries[..=round].to_vec();
        assert_eq!(replay(&mut world, 2, &session, &shown), None);
        let empty = encrypt(&world.parties[0].keys().pair[2], &views[round], 0, 2, &[]);
        shown[round].slots[slot_place(0, 2)] = Some(slot_hash(&world.kd, &empty));
        shown[round].inbox[0] = Some(empty);
        assert_eq!(replay(&mut world, 2, &session, &shown), Some(Abort::Malformed), "round {round}");
    }
}

/// D adds one byte to its first deal, or puts its last tag out of range.
#[cfg(feature = "cheat")]
#[test]
fn a_part_of_a_word_and_a_false_last_tag_are_refused() {
    use nunatak_stateless::{party::Lie, tags::TAG_BYTES};
    let at = check::COINS_LEN + 32 + 16 * TAG_BYTES;
    let more = Lie::Append { kind: Kind::Nonces, role: Role::Dealer, round: 0, to: 2, with: vec![0] };
    let tag =
        Lie::Write { kind: Kind::Attempts, role: Role::Dealer, round: 4, to: 1, at, with: vec![255; 3] };
    for (lie, end) in [(None, None), (Some(more), Some(2)), (Some(tag), Some(1))] {
        let mut world = World::generate(Seeds::Run(2));
        world.passes = Some(1);
        lie.into_iter().for_each(|lie| world.parties[0].cheat(lie));
        let signed = world.sign(&mut Meter::new(4), b"", b"edges", CALM, &[[0, 1, 2]]).is_ok();
        let refusals: Vec<(usize, Abort)> = end.into_iter().map(|party| (party, Abort::Malformed)).collect();
        assert_eq!((signed, &world.refusals), (end.is_none(), &refusals));
    }
}
