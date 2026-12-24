//! Values on dealt masks against plain forms of them, comparisons of whole digests, and what copies and repeated bytes
//! show.
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
mod dealt_support;
use common::{Source, dealt, keys};
use dealt_support::*;
use glaze::draw::Draw;
use glaze_helped::Abort::{Refused, Test};
use glaze_helped::dealt::coordinator::{After, Session};
use glaze_helped::dealt::deal::Deal;
use glaze_helped::dealt::fp::{Ext, Fp};
use glaze_helped::dealt::gf::Big;
use glaze_helped::dealt::{attempt, groups, names, relation};
use glaze_helped::pieces::{self, Held, Laws};
use harness::seed::Seeds;
use mldsa::keccak::Xof;
use mldsa::ring::{self, Poly};
use pingo::engine::Coins;
use pingo::{names as base, stream, wire};
use std::collections::HashSet;

#[test]
fn seeds_of_groups_hash_their_roots() {
    for (n, cell, a) in [(5, 11, 1), (5, 11, 2), (7, 10, 1), (7, 10, 2), (7, 10, 3)] {
        let plan = dealt::plan(n, cell, a);
        let good = |s| keys::deal(&plan, &[s; 64]).ok().filter(|d| dealt::keys(&d.0).is_ok());
        for store in (0..8).find_map(good).unwrap().0 {
            let (g, key, (held, seeds)) = (store.group(), store.dealt_key().unwrap(), store.held());
            let all = groups::list(n, a, store.party()).unwrap();
            let count =
                (0..1u32 << n).filter(|x| x >> store.party() & 1 == 1 && x.count_ones() as usize <= a + 1);
            assert_eq!(all, count.collect::<Vec<_>>());
            for group in all {
                let root = pieces::root(&g.sid, group as u64, held, seeds);
                let plain =
                    Xof::labelled(b"pingo/key-sigma").with(&g.kid).with(&(group as u64).to_le_bytes());
                assert_eq!(*key.groups().seed(group), plain.with(&root[..]).digest32());
            }
        }
    }
}

#[test]
fn groups_test_their_sizes() {
    let made = |t: usize, me, a, count| {
        groups::Groups::new(&(0..t).collect::<Vec<_>>(), me, a, vec![[0; 32]; count]).is_ok()
    };
    assert_eq!([made(31, 30, 1, 31), made(32, 0, 1, 32), made(5, 5, 1, 6)], [true, false, false]);
    assert_eq!([made(5, 0, 0, 1), made(5, 0, 5, 16), made(5, 0, 1, 4)], [false; 3]);
}

/// Each name reads each of its parts.
#[test]
fn names_read_all_parts() {
    let (x, y, g) = ([1u8; 64], [2u8; 64], five()[0].group());
    let apart = |all: Vec<Vec<u8>>| (1..all.len()).for_each(|i| assert_ne!(all[0], all[i], "part {i}"));
    let leaf = |n: &[u8], k, s, v| names::leaf(n, k, &[s; 32], &[Fp::small(v)]).to_vec();
    apart(vec![
        leaf(&x, 0, 0, 0),
        leaf(&y, 0, 0, 0),
        leaf(&x, 1, 0, 0),
        leaf(&x, 0, 1, 0),
        leaf(&x, 0, 0, 1),
    ]);
    let root = |n: &[u8], l, d| names::block_root(n, l, d).to_vec();
    apart(vec![root(&x, &x, &x), root(&y, &x, &x), root(&x, &y, &x), root(&x, &x, &y)]);
    let sealed = |p, i, s: &[u8]| names::sealed(p, i, s).to_vec();
    apart(vec![sealed(&x, 0, &x), sealed(&y, 0, &x), sealed(&x, 1, &x), sealed(&x, 0, &y)]);
    let turn = |l, digest, d, s: &[u8]| names::turn(l, &Coins { masked: vec![0, d], digest }, s).to_vec();
    apart(vec![
        turn(&x, x, 0, &x),
        turn(&y, x, 0, &x),
        turn(&x, y, 0, &x),
        turn(&x, x, 1, &x),
        turn(&x, x, 0, &y),
    ]);
    let linked = |t, m: &[u8]| names::linked(t, &[x.to_vec(), m.to_vec()]).0.to_vec();
    apart(vec![linked(&x, &x), linked(&y, &x), linked(&x, &y)]);
    let view = |c, k: &[u8], p: &[u8]| names::view(c, k, &[x.to_vec(), p.to_vec()]).0.to_vec();
    apart(vec![view(&x, &x, &x), view(&y, &x, &x), view(&x, &y, &x), view(&x, &x, &y)]);
    let lock = |v, i, one, two| {
        let mut s = names::lock(v, i, &Ext::of(Fp::small(one)), &Big::small(two));
        (0..32).map(|_| s.byte()).collect::<Vec<_>>()
    };
    apart(vec![
        lock(&x, 0, 0, 0),
        lock(&y, 0, 0, 0),
        lock(&x, 1, 0, 0),
        lock(&x, 0, 1, 0),
        lock(&x, 0, 0, 1),
    ]);
    // The masks of the deals of one dealer, and those of two dealers on the key of their pair.
    let zero = |d: Deal| d.make(five()[d.dealer].groups()).zero.iter().map(|v| v.value()).collect::<Vec<_>>();
    let all = [
        zero(names::pool_deal(g, &x, SMALL, 0)),
        zero(names::pool_deal(g, &y, SMALL, 0)),
        zero(names::link_deal(g, &x, SMALL, 0)),
        zero(names::block_deal(g, &x, 0, 0)),
        zero(names::block_deal(g, &x, 1, 0)),
    ];
    assert_eq!(all.concat().len(), all.concat().into_iter().collect::<HashSet<_>>().len());
    let point = |p: usize, j: usize| {
        let deal = names::block_deal(g, &x, 0, p);
        deal.points(deal.drafts(five()[j].groups()), &x, &[]).unwrap().residues[0]
    };
    assert!(![point(2, 0), -point(2, 0)].contains(&point(0, 2)));
    assert_eq!([0, 2, 3].map(|p| names::block_deal(g, &x, 0, p).small), [51, 51, 0]);
}

/// Private draws read the own seed, the block and the fresh bytes of their step.
#[test]
fn draws_read_fresh_bytes() {
    let mut rigs = [Rig::passing(five()), Rig::passing(five())];
    let [one, two] = rigs.each_mut().map(|r| r.pools[0].commit(&[0, 0], &[1; 32]).unwrap());
    assert!(one == two && rigs[0].pools[0].commit(&[1, 0], &[1; 32]).unwrap()[..64] != one[..64]);
    let [one, two] = [0, 1].map(|i| rigs[i].pools[1].commit(&[0, 0], &[1 + i as u8; 32]).unwrap());
    assert!(one[..64] != two[..64] && directions(&rigs[0], 0, 0) != directions(&rigs[0], 0, 1));
    let link = |x| {
        let (mut rig, list) = Rig::before_link(five());
        rig.pools[0].link(&list, &[x; 32]).unwrap()
    };
    assert!(link(1) == link(1) && link(1) != link(2));
    let prove = |x| {
        let mut rig = Rig::passing(five());
        let request = rig.before_prove(0).2;
        rig.pools[0].prove(&request, &[x; 32]).unwrap()
    };
    assert!(prove(1) == prove(1) && prove(1) != prove(2));
}

/// Less its part of the key and its pads, a value toward a keeper is the point of this keeper's blind times one value
/// that serves all keepers.
#[test]
fn values_toward_keepers_lie_under_pads() {
    let mut rig = Rig::passing(five());
    let (s, _, each) = rig.before_answer(0);
    let (reply, own, vw) = (rig.pools[4].answer(&each[4]).unwrap(), rig.keys[4].groups(), s.view());
    let on = |label, j, input: &[u8]| stream::one(label, own.pair(j).0, own.pair(j).1, input);
    let mut pads: Vec<_> =
        (0..4).map(|j| (on("pingo/dealt-pad-prime", j, vw), on("pingo/dealt-pad-binary", j, vw))).collect();
    let mut bare = |m: usize| {
        let (at, ends) = (&reply[62 * m..62 * m + 62], base::input(vw, &[m, 4]));
        let mut x = Ext::decode(at[..30].try_into().unwrap()).unwrap();
        let mut y = Big::decode(at[30..].try_into().unwrap()).unwrap();
        x = x - Ext::draw(&mut on("pingo/dealt-key-prime", m, &ends));
        y = y.plus(&Big::draw(&mut on("pingo/dealt-key-binary", m, &ends)));
        pads.iter_mut().for_each(|p| (x, y) = (x + Ext::draw(&mut p.0), y.plus(&Big::draw(&mut p.1))));
        let deal = names::block_deal(&rig.group, &rig.pid(), 0, m);
        let blind = deal.points(deal.drafts(own), &[0; 64], &[]).unwrap();
        (x, y, Ext::at(&blind.residues, relation::MASKS), Big::of(&blind.small))
    };
    let all = [bare(0), bare(1), bare(2)];
    for (u, v) in [(&all[0], &all[1]), (&all[1], &all[2])] {
        assert!(u.0 * v.2 == v.0 * u.2 && u.1.times(&v.3) == v.1.times(&u.3));
        assert!(u.0 != Ext::ZERO && u.1 != Big::ZERO && u.2 != v.2 && u.3 != v.3);
    }
}

/// The share modulo q and the rest times D of a holder among five.
fn piece(p: usize) -> (Vec<Poly>, Vec<[i64; 256]>) {
    let stores = stores(5);
    let (g, (groups, seeds)) = (stores[p].group(), stores[p].held());
    let held = Held { sid: &g.sid, salt: &g.salt, groups, seeds };
    let drawn = Laws::new(g.plan.row()).draw(&g.plan, held, p, &[g.plan.all()]).unwrap();
    let over = |x: &[i64; 256]| x.map(|v| ring::mul(ring::reduce_signed(v), pingo::key::inverse(1024)));
    (drawn.shares[0].0[..5].iter().map(over).collect(), drawn.shares[0].1.clone())
}

/// The response of a place less the masks of its pairs, and less its lock at a keeper.
fn bare(rig: &Rig, s: &Session, p: usize, reply: &[u8]) -> Vec<Poly> {
    let values = wire::unpack(&reply[62 * 3..], 23, 1280).unwrap();
    let mut z: Vec<Poly> = values.chunks(256).map(|c| c.try_into().unwrap()).collect();
    for other in (0..5).filter(|&o| o != p) {
        let (seed, pair) = rig.keys[p].groups().pair(other);
        base::shift(&mut stream::one("pingo/mask", seed, pair, s.view()), other < p, &mut z);
    }
    if p <= 2 {
        let keys = rig.keys_of(p, s.view());
        base::shift(&mut names::lock(s.view(), p, &keys.0, &keys.1), false, &mut z);
    }
    z
}

/// The rounded directions of a place in block b.
fn directions(rig: &Rig, p: usize, b: u8) -> Vec<[i64; 257]> {
    let (own, pid) = (rig.keys[p].groups().pair(p).0, rig.pid());
    let draw = |e: u8, x: &[u8; 32]| Draw::new("pingo/draw", &[own, &pid, &[b, 0], &[p as u8, 0], &[e], x]);
    let mut r = draw(4, &draw(3, &rig.seeds.get("roots", p, 0)).key());
    (0..2).map(|_| (attempt::fix(&mut r).base.a, r.key()).0).collect()
}

/// The cosine of the angle between the adjoint of the rest times the nonce and the first 256 values of O a.
fn cosine(rest: &[[i64; 256]], nonce: &[Poly], matrix: &[i32], a: &[i64; 257]) -> f64 {
    let mut seen = [0.0; 256];
    for (r, y) in rest.iter().zip(nonce) {
        let y = ring::centred(y);
        for t in 0..256 {
            let term =
                |i: usize| r[i] as f64 * y[(i + t) % 256] as f64 * if i + t < 256 { 1.0 } else { -1.0 };
            seen[t] += (0..256).map(term).sum::<f64>();
        }
    }
    let row = |i: usize| (0..257).map(|j| matrix[257 * i + j] as f64 * a[j] as f64).sum::<f64>();
    let turned: Vec<f64> = (0..256).map(row).collect();
    let dot = |x: &[f64], y: &[f64]| x.iter().zip(y).map(|(u, v)| u * v).sum::<f64>();
    dot(&seen, &turned) / (dot(&seen, &seen) * dot(&turned, &turned)).sqrt()
}

/// The nonce in a response is short, and it leans toward the rotated direction that the proof of this attempt reads, by
/// the rest of this signer. It leans toward no other attempt, and by no other rest.
#[test]
fn a_nonce_follows_its_latent_and_rest() {
    let pieces = [piece(1), piece(4)];
    for (b, k) in [(0, 0), (1, 1)] {
        let mut rig = Rig::passing(five());
        let (mut s, scores, _) = rig.before_prove(b);
        let request = rig.c.scored(&mut s, &scores, k).unwrap().unwrap().1;
        let proofs = rig.proofs(&request).unwrap();
        let each = rig.c.proved(&mut s, &proofs).unwrap();
        let (replies, c) = (rig.answers(&each).unwrap(), base::challenge(&each[0][4..52]).0);
        for (m, p) in [1, 4].into_iter().enumerate() {
            let mut y = bare(&rig, &s, p, &replies[p]);
            (0..5).for_each(|l| ring::sub_assign(&mut y[l], &ring::multiply(&c, &pieces[m].0[l])));
            assert!(ring::vector_norm(&y, 5) < 6 * 51_430);
            let (a, tr) = (directions(&rig, p, b as u8), rig.c.names()[2]);
            let lean = |m: usize, turn, k: usize| {
                cosine(&pieces[m].1[..5], &y, &attempt::twist(tr, b, turn, p).matrix(), &a[k])
            };
            assert!(lean(m, k, k) > 0.4, "{}", lean(m, k, k));
            for other in [lean(1 - m, k, k), lean(m, 1 - k, k), lean(m, k, 1 - k), lean(m, 1 - k, 1 - k)] {
                assert!(other.abs() < 0.25, "{other}");
            }
        }
    }
}

/// The first and the last byte of each digest that a step compares.
#[test]
fn whole_digests_are_compared() {
    let len = names::rooted_len(SMALL);
    for end in [0, 63] {
        let (mut rig, mut each) = Rig::before_toss(seven());
        let at = rig.in_toss(2, 1).0.start;
        assert_eq!(
            rig.pools[2].toss(&flipped(&each[2], at + 128 + end)),
            Err(Test),
            "root of the pool's deal"
        );
        let (mut rig, list) = {
            let mut rig = Rig::before_toss(seven()).0;
            each[2] = flipped(&each[2], at + len - 64 + end);
            each[4] = flipped(&each[4], rig.in_toss(4, 1).0.start + end);
            let sent = rig.tosses(&each).unwrap();
            let list = rig.c.tossed(&sent).unwrap();
            (rig, list)
        };
        assert_eq!(rig.link(2, &list), Err(Test), "digest of an opening");
        let (mut rig, each) = Rig::before_ready(seven());
        let at = rig.in_ready(2, 1).0.start;
        assert_eq!(rig.pools[2].ready(&flipped(&each[2], at + end)), Err(Test), "root of the link's deal");
        let mut rig = Rig::passing(five());
        let (mut s, mut each) = rig.before_reveal(0);
        assert_eq!(rig.reveal(3, &flipped(&each[3], 10 + 64 * 3 + end)), Err(Refused), "the own cm");
        let mut rig = Rig::passing(five());
        rig.commits(0);
        each[3] = flipped(&each[3], 10 + 64 + end);
        let sent = rig.reveals(&each).unwrap();
        let request = rig.c.revealed(&mut s, &sent).unwrap();
        assert_eq!((rig.score(3, &request).err(), rig.score(2, &request).err()), (Some(Test), None), "a cm");
        let mut rig = Rig::passing(five());
        let each = rig.before_answer(0).2;
        assert_eq!(rig.pools[1].answer(&flipped(&each[1], 4 + end.min(47))), Err(Refused), "commitment hash");
        let request = &rig.before_reveal(1).1[0];
        let [mut did, mut kid] = [0; 2].map(|_| common::approval(&rig.group, &[0, 1, 2, 3, 4], 0, CTX, MSG));
        (did.did[end], kid.kid[end]) = (did.did[end] ^ 1, kid.kid[end] ^ 1);
        assert_eq!(rig.pools[0].approve(request, &did), Err(Refused), "did");
        assert_eq!(rig.pools[0].approve(request, &kid), Err(Refused), "kid");
    }
}

/// A signer that was shown another root of a block refuses the proof under the true one.
#[test]
fn whole_roots_of_blocks_are_compared() {
    for (at, want) in [(0, Some(Test)), (63, Some(Test)), (64, None), (127, None)] {
        let (mut rig, mut each) = Rig::before_toss(five());
        each[4] = flipped(&each[4], rig.in_toss(4, 1).0.start + at);
        let sent = rig.tosses(&each).unwrap();
        let list = rig.c.tossed(&sent).unwrap();
        let sent = rig.links(&list).unwrap();
        let each = rig.c.linked(&sent).unwrap();
        rig.readies(&each).unwrap();
        let each = rig.before_answer(0).2;
        assert_eq!(rig.pools[4].answer(&each[4]).err(), want);
    }
}

/// The replies of the engine to place 1, with its messages, until it refuses or passes. edit sees each reply to it.
fn engine(
    (rig, list): (&mut Rig, &[u8]),
    edit: &dyn Fn(usize, &[u8]) -> Vec<u8>,
) -> (Messages, Messages, Option<glaze_helped::Abort>) {
    let (mut sent, mut own, mut got) = (rig.each(|_, p| p.start(list)).unwrap(), Vec::new(), Vec::new());
    for round in 1.. {
        own.push(sent[1].clone());
        let (After::Coins(mut m) | After::Roots(mut m)) = rig.c.coins(&sent).unwrap();
        got.push(m[1].clone());
        m[1] = edit(round, &m[1]);
        if rig.pools[1].roots_due() {
            return (own, got, rig.pools[1].roots(&m[1], &[1; 32], &[2; 32]).err());
        }
        match rig.each(|i, p| p.coins(&m[i], &[i as u8; 32])) {
            Ok(next) => sent = next,
            Err(why) => return (own, got, Some(why)),
        }
    }
    unreachable!()
}

#[test]
fn whole_sums_of_macs_are_compared() {
    let run = |round: usize, back: &[usize]| {
        let (mut rig, list) = Rig::named(five(), SMALL, Seeds::Fixed("macs"));
        let all = |m: &[u8]| back.iter().fold(m.to_vec(), |x, b| flipped(&x, m.len() - b));
        let edit = |r, m: &[u8]| if r == round { all(m) } else { m.to_vec() };
        let (_, got, end) = engine((&mut rig, &list), &edit);
        (got.len(), end)
    };
    let (rounds, end) = run(0, &[1]);
    assert_eq!(end, None);
    for round in [1, 3, 4, rounds - 1, rounds] {
        assert_eq!([run(round, &[1]), run(round, &[32]), run(round, &[1, 2])], [(round, Some(Test)); 3]);
    }
}

/// The masked directions in a proof.
fn masked(proof: &[u8]) -> Vec<Fp> {
    let at = names::proof_len(SMALL) - relation::BODY;
    names::residues(&proof[at..at + 2570], 257).unwrap()
}

/// Calls attempt k of block 0 on a message. Only the corrupt places 3 and 4 approve: each other place is told that it
/// helps. It gives the proofs.
fn with_no_approval(rig: &mut Rig, k: usize) -> Messages {
    rig.approvers = 0b11001;
    let (mut s, each) = rig.before_reveal(0);
    let told = |i: usize| written(&each[1], 2, &[if i == 0 { 0b11010 } else { 0b11001 }]);
    let mut sent: Messages = (0..3).map(|i| rig.pools[i].help(&told(i)).unwrap()).collect();
    sent.extend([3, 4].map(|i| rig.reveal(i, &each[i]).unwrap()));
    let request = rig.c.revealed(&mut s, &sent).unwrap();
    let scores = rig.scores(&request).unwrap();
    let request = rig.c.scored(&mut s, &scores, k).unwrap().unwrap().1;
    rig.proofs(&request).unwrap()
}

/// Limit 2. A ready pool and its restored copy prove two attempts of one block, with no honest approval, and the two
/// proofs show the difference of two directions. Proofs of two blocks do not, and one pool proves once in a block.
#[test]
fn a_restored_pool_shows_directions() {
    let (mut one, mut copy) = (Rig::passing(five()), Rig::passing(five()));
    let (first, second) = (with_no_approval(&mut one, 0), with_no_approval(&mut copy, 1));
    let (a, gap) = (directions(&one, 0, 0), |x: &[u8], y: &[u8]| -> Vec<i128> {
        masked(x).iter().zip(masked(y)).map(|(&u, v)| (u - v).centred()).collect()
    });
    let want: Vec<i128> = (0..257).map(|i| (a[0][i] - a[1][i]) as i128).collect();
    assert_eq!(gap(&first[0], &second[0]), want);
    let other = one.before_answer(1).1;
    assert!(gap(&first[0], &other[0]).iter().all(|x| x.abs() > 1 << 40), "another block");
    let again = [&[0, 0, 1, 0][..], &[0; 10]].concat();
    assert_eq!(one.prove(0, &again), Err(Refused));
}

/// Limit 2. A copy from after Commit answers a second message on the same nonce, and the two responses, less what the
/// other parties know, differ by the difference of the challenges times the share.
#[test]
fn a_second_answer_on_one_nonce_shows_the_share() {
    let answer = |msg: &[u8], fresh: Seeds| {
        let mut rig = Rig::passing(five());
        rig.seeds = fresh;
        let sent = rig.commits(0);
        let (mut s, each) = rig.c.reveal(rig.c.committed(0, &sent).unwrap(), 0b111, CTX, msg).unwrap();
        let mut sent: Messages = (0..3).map(|i| rig.approve(i, &each[i], CTX, msg).unwrap()).collect();
        sent.extend([3, 4].map(|i| rig.pools[i].help(&each[i]).unwrap()));
        let request = rig.c.revealed(&mut s, &sent).unwrap();
        let scores = rig.scores(&request).unwrap();
        let request = rig.c.scored(&mut s, &scores, 0).unwrap().unwrap().1;
        let proofs = rig.proofs(&request).unwrap();
        let each = rig.c.proved(&mut s, &proofs).unwrap();
        let reply = rig.pools[4].answer(&each[4]).unwrap();
        (bare(&rig, &s, 4, &reply), base::challenge(&each[4][4..52]).0)
    };
    let (share, one) = (piece(4).0, answer(b"one", Seeds::Fixed("commit")));
    let shows = |two: (Vec<Poly>, Poly)| {
        let (mut z, mut c) = (one.0[0], one.1);
        ring::sub_assign(&mut z, &two.0[0]);
        ring::sub_assign(&mut c, &two.1);
        c != [0; 256] && z == ring::multiply(&c, &share[0])
    };
    assert!(shows(answer(b"two", Seeds::Fixed("commit"))));
    assert!(!shows(answer(b"two", Seeds::Fixed("new bytes"))), "on new bytes at Commit");
}

/// Limit 2. Name repeats at one signer, which gets the old list and the old reply to round 1. Its dealing and
/// the pads of round 2 repeat, so a changed slice shows with no pad. If Name repeats at all holders and a
/// dealer gives the coins, new bytes at Roots prove new directions under the old masks.
#[test]
fn repeated_bytes_at_name_repeat_deals_and_pads() {
    let named = |seeds| Rig::named(five(), SMALL, Seeds::Fixed(seeds));
    let (mut rig, list) = named("name");
    let (sent, got, _) = engine((&mut rig, &list), &|_, m| m.to_vec());
    let again = |seeds, reply: &[u8]| {
        let mut victim = named(seeds).0.pools.swap_remove(1);
        Ok::<_, glaze_helped::Abort>((victim.start(&list)?, victim.coins(reply, &[7; 32])?))
    };
    assert_eq!(again("new bytes", &got[0]).err(), Some(Refused));
    let (first, second) = again("name", &got[0]).unwrap();
    let cut = second.len() - 32;
    assert!(first == sent[0] && second[..cut] == sent[1][..cut] && second[cut..] != sent[1][cut..]);
    let apart = |at: usize| {
        let other = again("name", &flipped(&got[0], at)).unwrap().1;
        other[..cut].iter().zip(&second).map(|(x, y)| (x ^ y).count_ones()).sum::<u32>()
    };
    let moved: Vec<u32> = (0..got[0].len() - 32).step_by(7).map(apart).collect();
    assert!(moved.iter().any(|&x| x > 0) && moved.iter().all(|&x| x < 16), "{moved:?}");
    let proof = |seeds: Seeds| {
        let (mut rig, list) = named("name");
        let coins = dealt::deal_coins(&rig.group, SMALL, Source::Middle(0), &[3; 32]);
        let masked = coins[0].coins.masked.clone();
        rig.c.coins_dealt(Coins { masked, digest: [0; 64] });
        rig.seeds = seeds;
        let mut sent = Vec::new();
        for (i, passed) in coins.into_iter().enumerate() {
            rig.pools[i].start_dealt(&list).unwrap();
            sent.push(
                rig.pools[i].coins_dealt(passed, &seeds.get("roots", i, 0), &seeds.get("s", i, 0)).unwrap(),
            );
        }
        rig.finish(&sent);
        (masked_of(&with_no_approval(&mut rig, 0)), directions(&rig, 0, 0)[0])
    };
    let (one, two) = (proof(Seeds::Fixed("old")), proof(Seeds::Fixed("new")));
    assert!(
        one.1 != two.1 && (0..257).all(|i| (one.0[i] - two.0[i]).centred() == (one.1[i] - two.1[i]) as i128)
    );
}

fn masked_of(proofs: &Messages) -> Vec<Fp> {
    masked(&proofs[0])
}

/// No mask serves twice: the deals of a pool, of its link and of its blocks, by two dealers and in two pools, have no
/// value at 0 and no own point in common.
#[test]
fn deals_share_no_mask() {
    use glaze_helped::dealt::names::{block_deal, link_deal, pool_deal};
    let (keys, mut seen) = (five(), std::collections::HashSet::new());
    for (p, pid) in [(0, [1; 64]), (3, [1; 64]), (0, [2; 64])] {
        let g = keys[p].group();
        let deals = [
            pool_deal(g, &pid, SMALL, p),
            link_deal(g, &pid, SMALL, p),
            block_deal(g, &pid, 0, p),
            block_deal(g, &pid, 1, p),
        ];
        for made in deals.map(|deal| deal.make(keys[p].groups())) {
            assert!(made.zero.iter().chain(&made.own).all(|x| seen.insert(x.value())));
        }
    }
}

/// A source that repeats its bytes in a pool with another name gives another note and another opening.
#[test]
fn notes_and_openings_read_the_name() {
    let shown = |name| {
        let (mut rig, list) = Rig::named(five(), SMALL, Seeds::Fixed(name));
        let got = engine((&mut rig, &list), &|_, m| m.to_vec()).1;
        let (mut rig, list) = Rig::named(five(), SMALL, Seeds::Fixed(name));
        rig.pools[1].start(&list).unwrap();
        let second = rig.pools[1].coins(&got[0], &[7; 32]).unwrap();
        let (mut rig, list) = Rig::named(five(), SMALL, Seeds::Fixed(name));
        let coins = dealt::deal_coins(&rig.group, SMALL, Source::Middle(0), &[3; 32]);
        let masked = coins[0].coins.masked.clone();
        rig.c.coins_dealt(pingo::engine::Coins { masked, digest: [0; 64] });
        let mut roots = Vec::new();
        for (i, passed) in coins.into_iter().enumerate() {
            rig.pools[i].start_dealt(&list).unwrap();
            roots.push(rig.pools[i].coins_dealt(passed, &[8; 32], &[9; 32]).unwrap());
        }
        let each = rig.c.rooted(&roots).unwrap();
        let openings: Vec<_> = (0..2).map(|i| rig.pools[i].toss(&each[i]).unwrap()).collect();
        // Both are plain draws on the own seed, the name, the party and a byte of their own.
        let (own, pid) = (five()[1].groups().pair(1).0, rig.pid());
        let plain = |e: u8, x: u8| Draw::new("pingo/draw", &[own, &pid, &[1, 0], &[e], &[x; 32]]).key();
        let note = pingo::hash::bytes::<32>("pingo/dealt-note", &[&plain(11, 7)]);
        assert!(second[second.len() - 32..] == note && openings[1] == plain(10, 9));
        (second[second.len() - 32..].to_vec(), openings)
    };
    let (one, two) = (shown("one"), shown("two"));
    assert!(one.0 != two.0 && one.1[0] != two.1[0] && one.1[0] != one.1[1] && one.1[0] != [9; 32]);
}
