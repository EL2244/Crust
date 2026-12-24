//! Bounds at their exact values.
mod common;

use common::{World, terms};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::Set;
use nilas::certificate::{Terms, false_vouch};
use nilas::challenge::ball;
use nilas::hash::h;
use nilas::ledger::{Ledger, charge};
use nilas::params::ROWS;
use nilas::party::message_of;
use nilas::suite::{HASH, RETIRE_BELOW, ROOT_FACTOR, WORST};
use nilas::vector::{K, L, packed_len};
use nilas::{Abort, blame};
use std::f64::consts::PI;

#[test]
fn each_part_of_each_root_counts_against_its_bound() {
    let c = ball(&h(b"challenge"));
    for row in ROWS {
        for j in [0, 1, 50, 127] {
            let weight = charge(&c)[j].div_ceil(1 << 32);
            let bound = ROOT_FACTOR * (row.v0 as u64 + row.vs as u64 * weight);
            // A wave of size a has the size 128 a at its own root and none at the others.
            let most = (bound as f64 / K as f64).sqrt() / 128.0;
            for phase in [0.0, PI / 2.0] {
                let passes = |size: f64| {
                    let angle = |k| PI * (k * (2 * j + 1)) as f64 / 256.0 + phase;
                    let wave = std::array::from_fn(|k| (size * angle(k).cos()).round() as i32);
                    blame::plausible(&row, &c, &[[0; 256]; L], &[wave; K])
                };
                assert!(passes(0.99 * most) && !passes(1.01 * most), "{} {j} {phase}", row.t_max);
            }
        }
    }
}

#[test]
fn terms_may_cover_one_date() {
    let world = World::new(Set::MlDsa65, 2, 2, Seeds::Fixed("date"));
    let from = |not_before| Terms { not_before, ..terms() }.fit(world.group.list());
    assert!(from(terms().not_after) && !from(terms().not_after + 1));
}

#[test]
fn up_to_255_vouches_are_tested() {
    let world = World::new(Set::MlDsa65, 2, 2, Seeds::Fixed("vouches"));
    let vouch = world.identities[0].sign(b"ctx", b"v", &[0; 32]).unwrap();
    let first = |n| false_vouch(b"ctx", world.group.list(), &vec![1; n], b"v", &vouch.repeat(n));
    assert_eq!((first(255), first(256)), (None, Some(0)));
}

#[test]
fn a_request_that_ends_before_the_length_of_its_context_is_refused() {
    let world = World::new(Set::MlDsa65, 2, 2, Seeds::Fixed("short"));
    let at = 32 + 64 * 2 + packed_len(K, world.group.row().w_bits);
    assert_eq!(message_of(&world.group, &vec![0; at]), Err(Abort::Malformed));
    assert_eq!(message_of(&world.group, &vec![0; at + 1]), Ok((Vec::new(), Vec::new())));
}

#[test]
fn a_session_fits_when_the_room_is_exact() {
    let (mut world, mut meter) = (World::new(Set::MlDsa65, 2, 2, Seeds::Fixed("room")), Meter::new(2));
    let mut live = world.keygen(&mut meter, &[0, 1]).unwrap();
    let (budget, mut ledger, mut sessions) = (world.group.row().budget, Ledger::empty(), Vec::new());
    // A signature shows the challenge of its session, so a second ledger follows that of the coordinator.
    for _ in 0..8 {
        let (nonces, sent) = world.commit(&mut meter, &mut live).unwrap();
        let group = &world.group;
        let (session, request) = live.key.reveal(group, &sent, &[0; 32], b"", b"m").unwrap();
        let revealing = live.signers.iter_mut().zip(nonces);
        let (bound, openings): (Vec<_>, Vec<_>) =
            revealing.map(|(s, y)| s.reveal(group, y, &request, b"", b"m").unwrap()).unzip();
        let (asked, request) = session.answer(group, &live.key, &openings).unwrap();
        let answering = live.signers.iter_mut().zip(bound);
        let responses: Vec<_> = answering.map(|(s, b)| s.answer(group, b, &request).unwrap()).collect();
        let signature = live.key.combine(group, asked, &responses).unwrap().unwrap();
        let c = ball(&h(&signature[..HASH]));
        assert!(ledger.spend(&c, 0, budget));
        sessions.push((sent, openings, c));
    }
    // The coordinator is charged for these sessions again, in an order that leads to a room with nothing over.
    let (group, worst) = (&world.group, WORST as u32);
    let exact = |ledger: &Ledger| ledger.headroom(budget) % worst == RETIRE_BELOW;
    let mut turn = 0;
    while !exact(&ledger) {
        let hits = |k: &usize| {
            let mut next = ledger.clone();
            next.spend(&sessions[*k].2, 0, budget) && exact(&next)
        };
        let (sent, openings, c) = &sessions[(0..8).find(hits).unwrap_or(turn % 8)];
        let session = live.key.reveal(group, sent, &[0; 32], b"", b"m").unwrap().0;
        let asked = session.answer(group, &live.key, openings).unwrap().0;
        assert!(live.key.combine(group, asked, &[Vec::new(), Vec::new()]).is_err());
        assert!(ledger.spend(c, 0, budget));
        turn += 1;
    }
    let open = ledger.headroom(budget) / worst;
    assert!(live.key.room_beside(group, open) && !live.key.room_beside(group, open + 1));
}
