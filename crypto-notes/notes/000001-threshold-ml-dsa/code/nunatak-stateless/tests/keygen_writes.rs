//! Two writes that must outlast a restart or come before a reply: the note of a loss, and a new part.
mod common;

use common::{first_coordinator, keygen_parties, last_step};
use harness::seed::Seeds;
use nunatak_stateless::keygen::Party;
use nunatak_stateless::keygen::coordinator::Status;
use nunatak_stateless::keygen::seeds::{self, Dealing, Hello};
use nunatak_stateless::keygen::wire::{Reply, Request};
use nunatak_stateless::{Abort, ext};

const SEEDS: Seeds = Seeds::Fixed("keygen writes");

fn secret(i: usize) -> Vec<u8> {
    ext::identity(&SEEDS.get("identity", i, 0)).1.to_vec()
}

fn ids() -> [Vec<u8>; 4] {
    [0, 1, 2, 3].map(|i| ext::identity(&SEEDS.get("identity", i, 0)).0)
}

/// The list request that party 2 meets in an honest run, shown to party 2 after a loss of its writes and a restart
/// from the disk that it wrote since, or after a plain restart before any write.
fn list_after(loss: bool) -> Result<Vec<u8>, Abort> {
    let (purpose, mut parties) = keygen_parties(SEEDS);
    let first = parties[2].disk().encode();
    let mut c = first_coordinator(&purpose);
    let mut list = None;
    for _ in 0..4 {
        for (p, m) in c.requests() {
            if p == 2 && matches!(last_step(&m), Some(Request::List { .. })) {
                list = Some(m.clone());
            }
            let r = parties[p].answer(&m);
            c.take(p, r);
        }
    }
    let before = if loss {
        Party::after_loss(2, &purpose, &secret(2), &first).unwrap().disk().encode()
    } else {
        first
    };
    let mut back = Party::restore(2, &purpose, &secret(2), &before).unwrap();
    back.answer(&list.unwrap())
}

#[test]
fn a_party_that_lost_its_writes_signs_no_accept_after_a_restart() {
    assert_eq!(list_after(true).map(|_| ()), Err(Abort::Order));
}

#[test]
fn twin_a_party_that_lost_nothing_accepts_after_a_restart() {
    assert!(matches!(Reply::decode_named(&list_after(false).unwrap()).unwrap().1, Reply::Accept { .. }));
}

/// After an honest run, party 0 is handed party 3's part of a newer draw with the list, or the list alone. The draw
/// of party 3's part on its disk when the reply leaves, and after it signs its final again.
fn draw_on_disk(handed: bool) -> (Option<u8>, Option<u8>) {
    let (purpose, mut parties) = keygen_parties(SEEDS);
    let pi = purpose.digest();
    let mut c = first_coordinator(&purpose);
    let mut seen: Vec<Request> = Vec::new();
    for _ in 0..40 {
        if c.status() != Status::Going {
            break;
        }
        for (p, m) in c.requests() {
            if p == 0 {
                seen.push(last_step(&m).unwrap());
            }
            let r = parties[p].answer(&m);
            c.take(p, r);
        }
    }
    let other = seeds::purpose_seed(&secret(3), &pi, 1, &[5; 32]);
    let hello = Hello::make(0, 0, &parties[0].disk().sigma, &secret(0), &ids(), &pi).unwrap();
    let d = Dealing::make(3, 1, &other, &secret(3), &ids(), &pi, &[hello]).unwrap();
    let list = parties[0].disk().committed.as_ref().unwrap().list.clone();
    let request = Request::List {
        list,
        deals: if handed { vec![(d.header.clone(), d.items[0].clone())] } else { Vec::new() },
        forwards: Vec::new(),
        windows: Vec::new(),
    };
    parties[0].answer(&request.encode()).unwrap();
    let at_once = parties[0].disk().parts[3].map(|p| p.draw);
    let last = seen.iter().rev().find(|r| matches!(r, Request::Final { .. })).unwrap();
    parties[0].answer(&last.encode()).unwrap();
    (at_once, parties[0].disk().parts[3].map(|p| p.draw))
}

#[test]
fn a_new_part_reaches_the_disk_before_the_reply_leaves() {
    assert_eq!(draw_on_disk(true), (Some(1), Some(1)));
}

#[test]
fn twin_with_no_new_item_the_old_part_stays() {
    assert_eq!(draw_on_disk(false), (Some(0), Some(0)));
}
