//! Tokens, views, tags, masks and keys of the order hash what the specification lists, computed apart from the crate.
mod common;

use common::steps::*;
use common::world::ids;
use rime_earned::{Kind, plays};

/// The blocks of F, joined.
fn f(key: &[u8; 32], purpose: u8, label: &[u8; 64], count: usize) -> Vec<u8> {
    let mut out = vec![[0; 136]; count];
    rime::parts::f(key, purpose, 0, label, &mut out);
    out.concat()
}

#[test]
fn the_token_hashes_key_party_fresh_bytes_count_date_and_names() {
    for at in ALL {
        let d = &Desk::sized(at, 0, 1, (1, 1, 16));
        let (gid, i, r) = (d.gid(), d.party(1).to_le_bytes(), d.c.begin(d.set, &[1; 32]).unwrap().1);
        let mut p = d.process(ids(d.set)[1], 3, 4, DATE);
        for made in 0..2u64 {
            let stamp = [&made.to_le_bytes()[..], &DATE.to_le_bytes(), &[3; 32], &[4; 32]].concat();
            let label = h("token", &[&gid, &i, &[5; 48], &stamp]);
            let tk = f(&plays::own(p.signer(&gid).unwrap()), 15, &label, 1);
            let seeds = long("seeds", &[&tk[..64]], 96);
            let reply = p.commit(&LEAD, &[5; 48], &r[1]).unwrap().1;
            assert_eq!(reply[ECHO..ECHO + 64], h("low", &[&gid, &i, &seeds[..48]]));
            assert_eq!(reply[ECHO + 64..ECHO + 128], h("high", &[&gid, &i, &seeds[48..]]));
        }
    }
}

#[test]
fn views_tags_and_masks_hash_what_was_sent() {
    for at in ALL {
        let d = &mut Desk::sized(at, 0, 2, (2, 1, 16));
        let (gid, list, named, t, kind) = (d.gid(), d.list(), d.named(), d.t(), d.row().kind());
        let (states, one, two, three) = loop {
            let (states, session, one) = commit(d);
            let (states, replies) = each(d, states, &one, open_one);
            let first = plays::opened_view(&states[1]);
            let (session, two) = session.opened(&d.c, &replies).unwrap();
            let (states, replies) = each(d, states, &two, refine_one);
            let second = plays::refined_view(&states[1]);
            let (session, three) = session.refined(&d.c, &replies).unwrap().reveal(&d.c, b"", b"m").unwrap();
            let (states, tags) = each(d, states, &three, reveal_one);
            let r = session.revealed(&d.c, &tags).unwrap().1;
            let (states, flags) = each(d, states, &r, sign_one);
            if flags[1][ECHO] == 3 {
                break (states, (one, first), (two, second), (three, tags));
            }
        };
        let (r, end) = (&one.0[1], list + 128 * t);
        let (fd, set, pairs, sums) = (&r[HEAD..HEAD + 64], &r[HEAD + 64..list], &r[list..end], &r[end..]);
        let last = plays::flagged_view(&states[1]);
        if kind == Kind::Fixed {
            assert!(one.1 == h("view", &[&gid, fd, pairs, sums]) && two.1 == one.1 && last == one.1);
            continue;
        }
        assert_eq!(one.1, h("view", &[&gid, fd, set, pairs, sums]));
        let r = &two.0[1];
        assert_eq!(two.1, h("view2", &[&one.1, &r[HEAD..named], &r[named..named + 1], &r[named + 1..]]));
        let (r, tr) = (&three.0[1], mldsa::hash::tr(d.c.group().public_key()));
        let mu = mldsa::hash::mu(&tr, b"", b"m").unwrap();
        assert_eq!(last, h("view3", &[&two.1, &mu, &r[HEAD..HEAD + 1], &r[HEAD + 1..r.len() - 2]]));
        // The second signer tags toward the first and the later ones, and masks with each of them.
        let (own, others): (_, Vec<u16>) =
            (d.party(1), (0..t).filter(|l| *l != 1).map(|l| d.party(l)).collect());
        let keys: Vec<_> =
            others.iter().map(|&l| plays::pair(d.nodes[1].p.signer(&gid).unwrap(), l)).collect();
        for (a, l) in others.iter().enumerate() {
            let label = h("tag", &[&last, &own.to_le_bytes(), &l.to_le_bytes()]);
            let at = ECHO + 48 + 32 * a;
            assert_eq!(three.1[1][at..at + 32], f(&keys[a], 17, &label, 1)[..32]);
        }
        let s = states.into_iter().nth(1).unwrap();
        let (mut z, x, r) = (plays::unmasked(&s, 1), plays::picked(&s, &[1]), ask(&s, &[1]));
        let label = h("mask", &[&last, &[1, 0], &x[..x.len() - 256], &x[x.len() - 256..]]);
        let modulus = (1 << 20) - if kind == Kind::Groups { 3 } else { 0 };
        for (a, &l) in others.iter().enumerate() {
            let b = f(&keys[a], 18, &label, 34);
            let value =
                |p: usize| (b[5 * p / 2..5 * p / 2 + 3].iter().rev()).fold(0, |v, &y| v << 8 | i64::from(y));
            let values = (0..1849).map(|p| value(p) >> (4 * (p % 2)) & 0xfffff).filter(|&v| v < modulus);
            z.iter_mut().zip(values).for_each(|(z, v)| *z += if l > own { v } else { -v });
        }
        let reply = ok(respond_one(d, 1, s, &r)).1;
        let sent = (0..z.len() / 256).flat_map(|l| mldsa::encode::unpack(&reply, ECHO + 640 * l, 20));
        assert!(sent.zip(z).all(|(a, b)| i64::from(a) == b.rem_euclid(modulus)));
    }
}

#[test]
fn the_order_of_places_hashes_view_seeds_and_attempt() {
    for at in [ALL[0], ALL[1]] {
        let row = rime_earned::Row::find(at.0).unwrap();
        let scored = row.format().params().k - 1;
        let (vw, seeds) = ([1; 64], [2; 144]);
        let set = plays::places(&row, &vw, &seeds, 3).unwrap();
        let (m, keys) = (set.len() / scored, long("order", &[&vw, &seeds, &[3, 0]], 1024 * scored));
        for s in 0..scored {
            let key =
                |i: u8| u32::from_le_bytes(keys[1024 * s + 4 * usize::from(i)..][..4].try_into().unwrap());
            let mut least: Vec<u8> = (0..=255).collect();
            least.sort_by_key(|&i| key(i));
            least.truncate(m);
            least.sort();
            assert_eq!(set[m * s..m * (s + 1)], least);
        }
    }
}
