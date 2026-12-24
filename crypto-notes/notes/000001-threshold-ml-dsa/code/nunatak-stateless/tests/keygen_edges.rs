//! Rules of key generation that the runs of other tests do not tell from the check behind them, each beside a twin.
mod by_hand;
mod common;

use by_hand::*;
use nunatak_stateless::keygen::coordinator::Coordinator;

/// Party 1 holds no bytes, so it refuses four hellos of party 3, and these take none of the four places.
#[test]
fn a_refused_forward_does_not_count_as_served() {
    let s = Setup::new();
    let (pi, ids) = (s.purpose.digest(), &s.purpose.identities);
    let mut p = s.fresh(1);
    for d in 0..4 {
        let hello = Hello::make(3, d, &s.drawn(3, d), &s.secrets[3], ids, &pi).unwrap();
        assert_eq!(ask(&mut p, &Request::Forward { list: s.list(0, 2), hello }).err(), Some(Abort::Order));
    }
    let dealt = ask(&mut p, &Request::Hellos(vec![s.hellos[3].clone()]));
    assert!(matches!(dealt, Ok(Reply::Deal(d)) if d.items.len() == 1), "the fifth hello is served");
}

/// Dealer 0 signs a second table, which differs at a place that the forward to party 3 does not carry.
#[test]
fn a_party_forwards_only_from_a_list_that_it_holds_whole() {
    let s = Setup::new();
    let mut p = s.fresh(1);
    accept(&mut p, 1, &s.list(0, 2), s.items(1), [0, 1, 2]).unwrap();
    let mut forward = |list| ask(&mut p, &Request::Forward { list, hello: s.hellos[3].clone() }).err();
    assert_eq!(forward(s.list(0, 2)), None);
    let mut other = s.dealings[0].clone();
    other.header.table[3][0] ^= 1;
    other.resign(&s.secrets[0], &s.purpose.identities, &s.purpose.digest()).unwrap();
    assert_eq!(forward(vec![other.header, s.dealings[2].header.clone()]), Some(Abort::Order));
}

/// A coordinator after the hellos, and the parties.
fn greeted(s: &Setup) -> (Coordinator, Vec<Party>) {
    let (mut c, mut parties) = (common::first_coordinator(&s.purpose), s.parties());
    for (j, m) in c.requests() {
        c.take(j, parties[j].answer(&m));
    }
    (c, parties)
}

/// A hello holds no key at its own place, so the hash of no bytes names that place.
#[test]
fn an_item_of_a_dealer_to_itself_is_not_kept() {
    let s = Setup::new();
    for (to, kept) in [(3, true), (0, false)] {
        let (mut c, mut parties) = greeted(&s);
        for (j, m) in c.requests() {
            let (named, mut reply) = Reply::decode_named(&parties[j].answer(&m).unwrap()).unwrap();
            if let (0, Reply::Deal(d)) = (j, &mut reply) {
                let key_hash = seeds::key_hash(&s.hellos[to].keys[0]);
                d.items[2] = Item { to, key_hash, ct: vec![0; 1568], masked: vec![0xee; 96] };
                d.resign(&s.secrets[0], &s.purpose.identities, &s.purpose.digest()).unwrap();
            }
            c.take(j, Ok(reply.named(&named)));
        }
        c.requests();
        assert_eq!(c.disk().windows(96).any(|w| w == [0xee; 96]), kept, "to {to}");
    }
}

#[test]
fn no_list_is_shown_before_one_stands() {
    let s = Setup::new();
    for (dealers, listed) in [(4, true), (1, false)] {
        let (mut c, mut parties) = greeted(&s);
        for (j, m) in c.requests() {
            c.take(j, if j < dealers { parties[j].answer(&m) } else { Err(Abort::Link) });
        }
        let list = |m: &(usize, Vec<u8>)| matches!(common::last_step(&m.1), Some(Request::List { .. }));
        assert_eq!(c.requests().iter().any(list), listed, "{dealers} dealers");
    }
}

/// An opening needs the MACs of two other parties, also for a caller that puts a key at the party's own place.
#[test]
fn the_own_place_counts_no_mac() {
    let (k, kd0, v) = ([5; 32], [6; 64], [7; 64]);
    let (own, other) = (vec![1, 2], (1, vec![3, 4]));
    let tag = |i: usize| {
        let at = interpolate(&[0, 1], &[&own, &other.1], engine::point(i));
        key::open_tag(&k, &kd0, 1, &v, i, 0, &at)
    };
    let o = key::Opening { me: 0, pair: &[Some(k); 4], kd0: &kd0, step: 1, view: &v };
    let open = |tags: Tags| key::accept_opening(&o, &own, &other, &tags).err();
    assert_eq!(open([[0; 32], tag(1), tag(2), [0; 32]]), None);
    assert_eq!(open([tag(0), tag(1), [0; 32], [0; 32]]), Some(Abort::Tag));
}

/// Party 3 is repaired. If its final signature is false, the repair ends, and nobody is asked to take its part.
#[test]
fn a_false_final_signature_ends_a_repair() {
    let s = Setup::new();
    for lie in [false, true] {
        let (mut c, mut parties) = (common::first_coordinator(&s.purpose), s.parties());
        let mut meter = harness::Meter::new(4);
        meter.tamper(|hop, m| (hop.party != 3).then_some(m));
        let mut stored = vec![None; 4];
        assert!(common::drive_keygen(&mut meter, &mut c, &mut parties, &mut stored).done && c.repair(3));
        let mut paired = false;
        for _ in 0..20 {
            for (j, m) in c.requests() {
                paired |= matches!(common::last_step(&m), Some(Request::PairWith { .. }));
                let (named, mut reply) = Reply::decode_named(&parties[j].answer(&m).unwrap()).unwrap();
                if let (3, Reply::Final { sig, .. }) = (j, &mut reply) {
                    sig[0] ^= lie as u8;
                }
                c.take(j, Ok(reply.named(&named)));
            }
        }
        assert_eq!(paired, !lie);
    }
}
