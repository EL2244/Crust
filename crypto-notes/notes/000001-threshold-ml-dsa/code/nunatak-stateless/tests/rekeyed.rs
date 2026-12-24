//! A new draw in key generation replaces a party's cookie key and pair keys while a coordinator holds facts under the
//! old ones. Coordinator::rekeyed drops these, so that no honest party is given a false cookie or MAC. A cheater's
//! draws and reports that come again do not fail the honest triple.
mod common;

use common::{
    Approves, FAILS, SIGNS, World, drive_keygen, first_coordinator, four_triples, keygen_parties, named,
};
use harness::Meter;
use harness::seed::Seeds;
use nunatak_stateless::coordinator::{Coordinator, Status};
use nunatak_stateless::keys::Keys;
use nunatak_stateless::link::formatted;
use nunatak_stateless::params::DRAWS;
use nunatak_stateless::party::Party;
use nunatak_stateless::{Abort, ext, keygen};

/// Four parties and a message whose first two attempts fail, so that a triple signs in its fourth session.
fn setting() -> (World, Vec<u8>) {
    let world = World::generate(Seeds::Run(44));
    let message = world.message_with("rekeyed", &[(0, 2, SIGNS), (0, 0, FAILS), (0, 1, FAILS)]);
    let approved = formatted(b"", &message).unwrap();
    (world, approved)
}

fn coordinator(world: &World, approved: &[u8], order: Vec<[usize; 3]>) -> Coordinator {
    common::coordinator(&world.pk, world.kd, approved, 1, 1, 0, 1, order).unwrap().with_passes(3)
}

/// Runs rounds until the signing ends or `until` holds.
fn run(world: &mut World, c: &mut Coordinator, approved: &[u8], until: impl Fn(&Coordinator) -> bool) {
    while *c.status() == Status::Going && !until(c) {
        for (party, bytes) in c.requests() {
            let reply = world.parties[party].answer_on(&bytes, approved);
            c.take(party, &bytes, reply);
        }
    }
}

/// Gives party i the keys that draw d of party p brings: a new pair key with p, or, for p itself, a new cookie key
/// and a new pair key with each peer.
fn take_draw(world: &mut World, i: usize, p: usize, d: u8) {
    let mut k = Keys::decode(&world.stored[i]).unwrap();
    for l in 0..4 {
        if l != i && (l == p || i == p) {
            k.pair[l][0] ^= d;
        }
    }
    k.cookie[0] ^= if i == p { d } else { 0 };
    world.parties[i] = Party::decode(&k.encode()).unwrap();
}

/// All four parties take the first new draw of party p.
fn redraw(world: &mut World, p: usize) {
    for i in 0..4 {
        take_draw(world, i, p, 1);
    }
}

/// The draw numbers of a disk on which p alone has drawn anew.
fn drew(p: usize, d: u8) -> [u8; 4] {
    [0, 1, 2, 3].map(|x| if x == p { d } else { 0 })
}

/// The cookies and the facts in each party's jar.
fn held(c: &Coordinator) -> [(usize, usize); 4] {
    [0, 1, 2, 3].map(|i| (c.cookies_of(i).len(), c.facts_of(i).len()))
}

/// The first triple finds the rounding and two failures. Then party p draws anew, the triple fails, and one
/// of the two signs later. The refusals with Fact, where told says whether the caller tells the coordinator.
fn after_a_draw(p: usize, next: [usize; 3], told: bool) -> Vec<usize> {
    let (mut world, approved) = setting();
    let mut c = coordinator(&world, &approved, vec![[0, 1, 2], next]);
    run(&mut world, &mut c, &approved, |c| c.counts().rounds == 8 + 11 + 11);
    redraw(&mut world, p);
    if told {
        c.rekeyed(p, &drew(p, 1));
    } else {
        let (party, bytes) = c.requests().remove(0);
        c.take(party, &bytes, Err(Abort::Link));
    }
    assert_eq!(c.counts().failed_triples, 1);
    run(&mut world, &mut c, &approved, |_| false);
    assert!(c.signer().is_some());
    c.refusals().iter().filter(|r| r.1 == Abort::Fact).map(|r| r.0).collect()
}

#[test]
fn facts_under_replaced_keys_are_given_to_nobody() {
    // The cookie of party 1, the MACs to party 0, and the MAC of party 1 to party 0, each alone in its play.
    for (p, next, refuses) in [(1, [3, 1, 2], 1), (0, [1, 2, 0], 0), (1, [1, 2, 0], 0)] {
        assert_eq!(after_a_draw(p, next, true), [], "{p} {next:?}");
        assert_eq!(after_a_draw(p, next, false)[0], refuses, "the control, {p} {next:?}");
    }
}

#[test]
fn the_facts_of_other_parties_stay() {
    let (mut world, approved) = setting();
    let mut c = coordinator(&world, &approved, vec![[0, 1, 2]]);
    run(&mut world, &mut c, &approved, |c| c.counts().rounds == 8 + 11 + 3);
    assert_eq!(held(&c), [(0, 2), (2, 2), (2, 2), (0, 2)]);
    // Party 3 is outside the triple, so the session goes on. A number above 3 names nobody.
    redraw(&mut world, 3);
    c.rekeyed(3, &drew(3, 1));
    c.rekeyed(4, &[1; 4]);
    assert_eq!(held(&c), [(0, 2), (2, 2), (2, 2), (0, 0)]);
    run(&mut world, &mut c, &approved, |_| false);
    assert_eq!((c.signer(), c.counts().failed_triples, c.counts().sessions), (Some([0, 1, 2]), 0, 4));
    c.rekeyed(1, &drew(1, 1));
    assert_eq!((c.signer(), c.counts().failed_triples, held(&c)[1].0), (Some([0, 1, 2]), 0, 3));
}

#[test]
fn a_report_on_the_draw_of_a_peer_drops_the_macs_between_the_two_alone() {
    // The jars of 0 and 3 hold MACs from 1 and 2 alone. Each pair is reported from either side.
    for (i, x) in [(0, 1), (1, 0)] {
        let (mut world, approved) = setting();
        let mut c = coordinator(&world, &approved, vec![[0, 1, 2]]);
        run(&mut world, &mut c, &approved, |c| c.counts().rounds == 8 + 11 + 3);
        c.rekeyed(i, &drew(x, 1));
        assert_eq!((held(&c), c.counts().failed_triples), ([(0, 2), (2, 2), (2, 2), (0, 2)], 1));
        let (i, x) = if i == 0 { (0, 2) } else { (2, 0) };
        c.rekeyed(i, &drew(x, 1));
        assert_eq!((held(&c), c.counts().failed_triples), ([(0, 0), (2, 2), (2, 2), (0, 2)], 1));
    }
}

#[test]
fn a_peer_that_takes_a_draw_late_leaves_no_old_mac_once_it_reports() {
    // Party 0 draws and reports. Party 1 still holds the old pair key while it finds facts beside 2 and 3.
    let play = |told: bool| {
        let (mut world, approved) = setting();
        let mut c = coordinator(&world, &approved, vec![[3, 1, 2], [1, 2, 0]]);
        for i in [0, 2, 3] {
            take_draw(&mut world, i, 0, 1);
            c.rekeyed(i, &drew(0, 1));
        }
        run(&mut world, &mut c, &approved, |c| c.counts().rounds == 8 + 11);
        take_draw(&mut world, 1, 0, 1);
        if told {
            c.rekeyed(1, &drew(0, 1));
        }
        assert_eq!(c.counts().failed_triples, 0);
        let (party, bytes) = c.requests().remove(0);
        c.take(party, &bytes, Err(Abort::Link));
        run(&mut world, &mut c, &approved, |_| false);
        assert!(c.signer().is_some());
        c.refusals().iter().filter(|r| r.1 == Abort::Fact).map(|r| r.0).collect::<Vec<_>>()
    };
    assert_eq!(play(true), []);
    assert_eq!(play(false), [0], "the control");
}

#[test]
fn the_draws_of_a_cheater_do_not_fail_the_honest_triple() {
    let (mut world, approved) = setting();
    let mut c = coordinator(&world, &approved, four_triples());
    // Party 3 pairs with one peer at a time under each of its three new draws, while the honest triple is at work.
    // It also reports draws of its peers that never took place.
    for d in 1..4 {
        for i in 0..3 {
            let rounds = c.counts().rounds;
            run(&mut world, &mut c, &approved, |c| c.counts().rounds == rounds + 3);
            let cookies = held(&c).map(|h| h.0);
            take_draw(&mut world, i, 3, d);
            c.rekeyed(i, &drew(3, d));
            c.rekeyed(3, &drew(i, d));
            assert_eq!((c.counts().failed_triples, held(&c).map(|h| h.0)), (0, cookies));
        }
    }
    run(&mut world, &mut c, &approved, |_| false);
    assert_eq!((c.signer(), c.counts().failed_triples, c.counts().sessions), (Some([0, 1, 2]), 0, 4));
}

#[test]
fn earlier_draws_that_are_handed_in_first_cost_nothing() {
    // Party 1 drew anew before this signing. Later reports add a draw of party 3, which changes no key here.
    let play = |first: bool| {
        let (mut world, approved) = setting();
        redraw(&mut world, 1);
        let mut c = coordinator(&world, &approved, vec![[0, 1, 2]]);
        for i in 0..4 {
            c.rekeyed(i, &drew(1, first as u8));
        }
        for i in 0..3 {
            let rounds = c.counts().rounds;
            run(&mut world, &mut c, &approved, |c| c.counts().rounds == rounds + 3);
            c.rekeyed(i, &[0, 1, 0, 1]);
        }
        run(&mut world, &mut c, &approved, |_| false);
        (c.signer(), c.counts().failed_triples)
    };
    assert_eq!(play(true), (Some([0, 1, 2]), 0));
    assert_eq!(play(false), (None, 3), "the control");
}

#[test]
fn a_reply_under_an_old_key_that_comes_after_the_report_is_dropped() {
    for late in [1, 2] {
        let (mut world, approved) = setting();
        let mut c = coordinator(&world, &approved, vec![[3, 1, 2], [1, 2, 0]]);
        for i in [0, 3 - late, 3] {
            take_draw(&mut world, i, 0, 1);
            c.rekeyed(i, &drew(0, 1));
        }
        // The late evaluator forms the reply that reports the rounding under the old key with party 0. Its report
        // comes first.
        run(&mut world, &mut c, &approved, |c| c.counts().rounds == 7);
        let requests = c.requests();
        let replies: Vec<_> =
            requests.iter().map(|(p, m)| world.parties[*p].answer_on(m, &approved)).collect();
        take_draw(&mut world, late, 0, 1);
        c.rekeyed(late, &drew(0, 1));
        assert_eq!(c.open(), [3 - late]);
        for ((p, m), reply) in requests.iter().zip(replies) {
            assert_eq!(c.take(*p, m, reply), *p == 3 - late);
        }
        run(&mut world, &mut c, &approved, |c| c.counts().rounds == 8);
        let (party, bytes) = c.requests().remove(0);
        c.take(party, &bytes, Err(Abort::Link));
        run(&mut world, &mut c, &approved, |_| false);
        assert_eq!((c.signer(), c.refusals()), (Some([1, 2, 0]), &[(party, Abort::Link)][..]));
    }
}

#[test]
fn a_report_that_comes_again_does_nothing() {
    for (i, x) in [(1, 1), (2, 1)] {
        let (mut world, approved) = setting();
        let mut c = coordinator(&world, &approved, vec![[0, 1, 2]]);
        redraw(&mut world, 1);
        // Reports of the draws 2 and 1 come after each round. The first one fails the triple.
        while *c.status() == Status::Going {
            let rounds = c.counts().rounds;
            run(&mut world, &mut c, &approved, |c| c.counts().rounds > rounds);
            c.rekeyed(i, &drew(x, 2));
            c.rekeyed(i, &drew(x, 1));
        }
        assert_eq!((c.signer(), c.counts().failed_triples), (Some([0, 1, 2]), 1), "{i} {x}");
    }
}

#[test]
fn only_a_triple_at_work_fails_and_so_reports_of_new_keys_are_outlasted() {
    for place in 0..3 {
        let (mut world, approved) = setting();
        let mut order = four_triples();
        order[0].rotate_right(place);
        let mut c = coordinator(&world, &approved, order);
        for p in 1..4 {
            c.rekeyed(p, &[1; 4]);
        }
        assert_eq!(c.counts().failed_triples, 0);
        // Party 0 reports new keys after each session, so its triples would find the same rounding again and again.
        // Its second report, on its peers, meets a triple that has started no session.
        for d in 1..20 {
            let rounds = c.counts().rounds;
            run(&mut world, &mut c, &approved, |c| c.counts().rounds >= rounds + 8 && c.open().is_empty());
            c.rekeyed(0, &drew(0, d));
            c.rekeyed(0, &[d; 4]);
        }
        assert_eq!((c.signer(), c.counts().failed_triples), (Some([1, 2, 3]), 3), "place {place}");
    }
}

#[test]
fn a_number_that_key_generation_cannot_draw_does_nothing() {
    let (mut world, approved) = setting();
    let mut c = coordinator(&world, &approved, vec![[0, 1, 2]]);
    run(&mut world, &mut c, &approved, |c| c.counts().rounds == 8 + 2);
    c.requests();
    let before = (c.open(), held(&c), c.counts().failed_triples);
    assert!(before.0.contains(&1) && before.1[1].0 > 0);
    for d in [DRAWS, DRAWS + 1, 255] {
        c.rekeyed(1, &[d; 4]);
        assert_eq!((c.open(), held(&c), c.counts().failed_triples), before, "draw {d}");
    }
    // The twins: reports on the party outside the triple close the request once for each number below the bound, and
    // the numbers that were dropped have used up nothing.
    for d in 1..=255 {
        c.rekeyed(1, &drew(3, d));
        assert_eq!(c.open().contains(&1), d >= DRAWS, "draw {d}");
        c.requests();
    }
    c.rekeyed(1, &drew(1, DRAWS - 1));
    assert_eq!((held(&c)[1].0, c.counts().failed_triples), (0, 1));
}

/// The draw numbers on a party's disk, as its caller reports them.
fn draws_on(party: &keygen::Party) -> [u8; 4] {
    let disk = party.disk();
    [0, 1, 2, 3].map(|x| if x == disk.me { disk.draw } else { disk.parts[x].map_or(0, |part| part.draw) })
}

#[test]
fn on_generated_keys_a_draw_fails_only_a_triple_that_holds_the_party_that_drew() {
    let seeds = Seeds::Fixed("rekeyed");
    for (p, failed) in [(3, 0), (1, 1)] {
        let (purpose, mut makers) = keygen_parties(seeds);
        let (mut meter, mut kc, mut stored) = (Meter::new(4), first_coordinator(&purpose), vec![None; 4]);
        assert!(drive_keygen(&mut meter, &mut kc, &mut makers, &mut stored).done);
        let mut world = World::generate(seeds);
        world.stored = makers.iter().map(|m| m.stored().unwrap()).collect();
        world.parties = world.stored.iter().map(|s| Party::decode(s).unwrap()).collect();
        (world.pk, world.kd) = (world.parties[0].keys().pk.clone(), world.parties[0].keys().kd);
        let approved = formatted(b"", &world.message_with("drawn", &[(0, 1, SIGNS), (0, 0, FAILS)])).unwrap();
        let mut c = coordinator(&world, &approved, vec![[0, 1, 2]]);
        run(&mut world, &mut c, &approved, |c| c.counts().rounds == 8 + 11 + 2);
        // Party p draws anew and is repaired. The stored keys of all four change, and each caller reports.
        let (_, secret) = ext::identity(&seeds.get("identity", p, 0));
        makers[p] = named(keygen::Party::redraw(p, &purpose, &secret, 1, &[5; 32]).unwrap());
        assert!(kc.repair(p) && drive_keygen(&mut meter, &mut kc, &mut makers, &mut stored).done);
        for i in 0..4 {
            let new = makers[i].stored().unwrap();
            assert!(new != world.stored[i] && draws_on(&makers[i]) == drew(p, 1), "party {i}");
            world.parties[i] = Party::decode(&new).unwrap();
            c.rekeyed(i, &draws_on(&makers[i]));
        }
        run(&mut world, &mut c, &approved, |_| false);
        assert_eq!((c.signer(), c.counts().failed_triples), (Some([0, 1, 2]), failed));
        assert_eq!(c.refusals(), []);
    }
}
