//! A reply names its party. Prove has equal bytes for all parties behind its stamp, so a host that swaps the links of
//! two honest parties gets two replies, which would name both parties if they were taken.
mod common;
mod drive;

use drive::*;
use nunatak_stateless::keygen::coordinator::Status;
use nunatak_stateless::keygen::wire::{Reply, Request, unstamped};

/// All parties are honest, and parties 1 and 2 answer the first Prove in each other's place. If renamed holds, each
/// reply also names the place that it takes, as a reply with no name of its party would.
fn swapped(renamed: bool) -> (Status, [bool; 4]) {
    let (mut d, mut done) = (Drive::new(&[]), false);
    for _ in 0..400 {
        if d.c.status() != Status::Going {
            if !d.step(&mut ask) {
                break;
            }
            continue;
        }
        let asked = d.c.requests();
        let mut replies: Vec<_> = asked.iter().map(|(p, m)| d.parties[*p].answer(m)).collect();
        if !done && asked.len() == 4 && asked.iter().all(|x| matches!(bare(&x.1), Ok(Request::Prove { .. })))
        {
            assert_eq!(unstamped(&asked[1].1), unstamped(&asked[2].1), "one request");
            (replies[1], replies[2]) = (d.parties[2].answer(&asked[1].1), d.parties[1].answer(&asked[2].1));
            for p in [1, 2].into_iter().filter(|_| renamed) {
                let reply = Reply::decode_named(replies[p].as_ref().unwrap()).unwrap().1;
                replies[p] = named(p, &asked[p].1, reply);
            }
            done = true;
        }
        for ((p, _), reply) in asked.iter().zip(replies) {
            d.c.take(*p, reply);
        }
    }
    assert!(done, "the swap is played");
    (d.c.status(), d.c.named())
}

#[test]
fn replies_in_each_others_place_name_nobody() {
    assert_eq!(swapped(false), (Status::Done, [false; 4]));
    assert_eq!(swapped(true).1, [false, true, true, false], "the control");
}
