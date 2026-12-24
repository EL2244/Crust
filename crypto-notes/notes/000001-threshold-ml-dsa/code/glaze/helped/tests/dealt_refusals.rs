//! Each test on inputs of the form on dealt masks refuses, beside a twin that passes.
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
mod dealt_support;
use common::{Source, approval, dealt, keys};
use dealt_support::*;
use glaze_helped::Abort::{Malformed, Refused, Test};
use glaze_helped::Layout;
use glaze_helped::dealt::coordinator::Coordinator;
use glaze_helped::dealt::fp::P;
use glaze_helped::dealt::session::Pool;
use glaze_helped::dealt::{names, relation};
use glaze_helped::key::Outside;
use glaze_helped::rows::{Kind, Plan, find, find_dealt};
use harness::Meter;
use harness::seed::Seeds;
use pingo::wire::Reader;

const PRIME: [u8; 10] = {
    let (all, mut out, mut i) = (P.to_le_bytes(), [0; 10], 0);
    while i < 10 {
        out[i] = all[i];
        i += 1;
    }
    out
};

fn read(head: &[u8]) -> Result<Plan, glaze_helped::Abort> {
    Plan::read(&mut Reader::new(head))
}

#[test]
fn receivers_and_approvers_of_a_plan() {
    let (five, large) = (find_dealt(5, 11).unwrap(), find_dealt(25, 11).unwrap());
    let plans = |row, t0, a| Plan::dealt(row, t0, a).is_ok();
    assert_eq!([0, 1, 2, 3].map(|a| plans(&five, 3, a)), [false, true, true, false]);
    assert_eq!([2, 3, 5, 6].map(|t0| plans(&five, t0, 1)), [false, true, true, false]);
    assert_eq!([6, 7, 12, 13].map(|a| plans(&large, 13, a)), [true, false, false, false]);
    assert_eq!([1, 4, 6].map(|a| Plan::dealt(&large, 13, a).unwrap().level()), [2, 5, 7]);
    let (mut wide, seeds) = (five, find(Kind::Ramp, false, 9, 9).unwrap());
    wide.base.b += 1;
    assert!(!plans(&wide, 3, 1) && !plans(&seeds, 5, 1) && Plan::new(&seeds, 5, &[]).is_ok());
    assert!(Plan::new(&five, 3, &[]).is_err() && find_dealt(25, 9).is_none());
}

#[test]
fn forms_and_rows_in_a_head() {
    for plan in [dealt::plan(5, 11, 2), dealt::plan(25, 10, 4), dealt::plan(25, 11, 4)] {
        let head = plan.bytes();
        assert_eq!(read(&head), Ok(plan));
        // Version, form, kind, law, T_0 and a past their ranges, and the bits of a cell.
        for (at, x) in
            [(0, 1), (0, 5), (1, 1), (1, 3), (2, 1), (3, 1), (4, 2), (5, 1), (6, 0), (6, 13), (7, 1)]
        {
            assert_eq!(read(&written(&head, at, &[x])), Err(Refused), "byte {at}");
        }
        assert_eq!(read(&written(&head, 8, &[21 - head[8]])), Err(Refused));
        assert_eq!(read(&written(&head, 9, &[1])), Err(Refused));
        (10..head.len()).step_by(8).for_each(|at| assert_eq!(read(&flipped(&head, at)), Err(Refused)));
        assert_eq!(read(&head[..head.len() - 1]), Err(Malformed));
    }
    let seeds = keys::plan(&find(Kind::Ramp, false, 9, 9).unwrap()).bytes();
    assert!(read(&seeds).is_ok());
    for (at, x) in [(1, 2), (6, 1), (8, 11)] {
        assert_eq!(read(&written(&seeds, at, &[x])), Err(Refused), "byte {at}");
    }
}

/// The sampler and the key check read the variance that the bits of a cell give.
#[test]
fn variances_follow_the_cells() {
    let of = |n, cell| pingo::shape::variances(&find_dealt(n, cell).unwrap().shaping().row);
    assert_eq!(of(25, 11), [576_000_000, 18_062_500 - 1_398_102]);
    assert_eq!(of(25, 10), [529_000_000, 19_802_500 - 5_592_406]);
    assert_eq!(of(5, 11), [2_645_000_000, 82_012_500 - 1_398_102]);
}

#[test]
fn a_key_serves_its_own_form() {
    let (seeds, all) = (Seeds::Fixed("forms"), [0, 1, 2, 3, 4]);
    let plan = keys::plan(&find(Kind::Ramp, false, 5, 3).unwrap());
    let on_seeds = keys::generated(&mut Meter::new(5), &plan, seeds).stores;
    let made = keys::generated(&mut Meter::new(5), &dealt::plan(5, 11, 1), seeds);
    assert!(on_seeds[0].key(&all, &[]).is_ok() && made.stores[0].dealt_key().is_ok());
    assert_eq!(on_seeds[0].dealt_key().err(), Some(Refused));
    assert_eq!(made.stores[0].key(&all, &[]).err(), Some(Refused));
    let (one, two) = (on_seeds[0].group().clone(), made.stores[0].group().clone());
    assert!(Coordinator::new(one.clone(), SMALL).is_err() && Coordinator::new(two.clone(), SMALL).is_ok());
    let other = glaze_helped::coordinator::Coordinator::new;
    assert!(other(two.clone(), &all, &[], SMALL).is_err() && other(one, &all, &[], SMALL).is_ok());
    let outside = Outside { did: two.did, kid: two.kid, party: 0, ctx: CTX.to_vec(), message: MSG.to_vec() };
    assert_eq!(made.stores[0].approve(&2u64.to_le_bytes(), &outside), Err(Refused));
}

/// A process that starts again loads its store, holds the same keys and no pool, and signs on a new pool.
#[test]
fn a_restart_drops_pools() {
    let (seeds, mut meter) = (Seeds::Fixed("restart"), Meter::new(5));
    let made = keys::generated(&mut meter, &dealt::plan(5, 11, 2), seeds);
    let load = |d: &Vec<u8>| keys::load(&made.description, d, &made.certificate).unwrap();
    let (before, after) = (
        dealt::keys(&made.stores).unwrap(),
        dealt::keys(&made.disks.iter().map(load).collect::<Vec<_>>()).unwrap(),
    );
    for g in [0b00001, 0b00011, 0b10001, 0b00111, 0b11001] {
        assert_eq!(before[0].groups().seed(g), after[0].groups().seed(g));
    }
    assert_eq!(before[0].groups().seed(0b10011), before[4].groups().seed(0b10011));
    assert_ne!(before[0].groups().seed(0b00011), before[0].groups().seed(0b00101));
    let mut old = dealt::pool(&mut meter, &before, SMALL, Source::Middle(0), seeds, 0, &|_, _| {}).unwrap();
    let request = Coordinator::new(old.group.clone(), SMALL).unwrap().1;
    old.pools[2] = Pool::name(after[2].clone(), &request, SMALL, &seeds.get("name", 2, 7)).unwrap().0;
    assert!(old.sign(&mut meter, 0b111, CTX, MSG).is_err());
    let mut new = dealt::pool(&mut meter, &after, SMALL, Source::Middle(0), seeds, 1, &|_, _| {}).unwrap();
    new.sign(&mut meter, 0b111, CTX, MSG).unwrap();
}

#[test]
fn name() {
    let g = five()[0].group();
    let name = |request: &[u8], most| Pool::name(five()[0].clone(), request, most, &[1; 64]).err();
    let (request, all) = (names::request(g, SMALL), Layout { blocks: 65_535, attempts: 65_535 });
    assert_eq!(name(&request, SMALL), None);
    resized(&request).iter().for_each(|m| assert_eq!(name(m, all), Some(Malformed)));
    assert_eq!(name(&written(&request, 8, &[5]), all), Some(Refused), "a stranger");
    assert_eq!(name(&written(&request, 0, &[1, 0, 0, 0]), all), Some(Refused), "another order");
    let sized = |blocks, attempts| name(&names::request(g, Layout { blocks, attempts }), all);
    assert_eq!([sized(0, 2), sized(2, 0), sized(257, 256)], [Some(Refused); 3]);
    assert_eq!(sized(256, 256), None);
    assert_eq!(name(&request, Layout { blocks: 1, attempts: 2 }), Some(Refused));
    assert_eq!(name(&request, Layout { blocks: 2, attempts: 1 }), Some(Refused));
    let made = |blocks, attempts| Coordinator::new(g.clone(), Layout { blocks, attempts }).is_ok();
    assert_eq!([made(0, 1), made(257, 256), made(65_536, 1), made(256, 256)], [false, false, false, true]);
}

#[test]
fn the_list_of_fresh_bytes() {
    let start = |edit: &dyn Fn(&[u8]) -> Vec<u8>| {
        let (mut rig, list) = Rig::named(five(), SMALL, Seeds::Fixed("list"));
        (rig.pools[1].start(&edit(&list)).err(), rig.pools[1].start(&list).err())
    };
    assert_eq!(start(&|l| l.to_vec()), (None, Some(Refused)), "once");
    assert_eq!(start(&|l| flipped(l, 31)).0, None, "the bytes of others are free");
    assert_eq!(start(&|l| flipped(l, 32)), (Some(Refused), Some(Refused)));
    assert_eq!(start(&|l| flipped(l, 63)).0, Some(Refused));
    (0..2).for_each(|n| assert_eq!(start(&|l| resized(l)[n].clone()).0, Some(Malformed)));
}

/// The last reply of the engine goes to Roots, and no other does.
#[test]
fn coins_and_roots_keep_their_turns() {
    use glaze_helped::dealt::coordinator::After;
    let run = |wrong: bool, last: bool| {
        let (mut rig, list) = Rig::named(five(), SMALL, Seeds::Fixed("turns"));
        let mut sent = rig.each(|_, p| p.start(&list)).unwrap();
        loop {
            match rig.c.coins(&sent).unwrap() {
                After::Coins(m) if wrong && !last => {
                    assert!(!rig.pools[0].roots_due());
                    let first = rig.pools[0].roots(&m[0], &[1; 32], &[2; 32]).err();
                    return (first, rig.pools[0].coins(&m[0], &[3; 32]).err());
                }
                After::Coins(m) => sent = rig.each(|i, p| p.coins(&m[i], &[i as u8; 32])).unwrap(),
                After::Roots(m) => {
                    assert!(rig.pools[0].roots_due());
                    let first = if wrong { rig.pools[0].coins(&m[0], &[3; 32]).err() } else { None };
                    return (first, rig.pools[0].roots(&m[0], &[1; 32], &[2; 32]).err());
                }
            }
        }
    };
    assert_eq!(run(false, true), (None, None));
    assert_eq!(run(true, true), (Some(Refused), Some(Refused)));
    assert_eq!(run(true, false), (Some(Refused), Some(Refused)));
}

/// Dealer 1 among seven has the readers 2 and 3.
#[test]
fn toss() {
    let toss = |j: usize, edit: &dyn Fn(&Rig, &[u8]) -> Vec<u8>| {
        let (mut rig, each) = Rig::before_toss(seven());
        let changed = edit(&rig, &each[j]);
        (rig.pools[j].toss(&changed).err(), rig.pools[j].toss(&each[j]).err())
    };
    assert_eq!(toss(2, &|_, m| m.to_vec()), (None, Some(Refused)), "once");
    (0..2).for_each(|n| assert_eq!(toss(2, &|_, m| resized(m)[n].clone()), (Some(Malformed), Some(Refused))));
    let (rig, each) = Rig::before_toss(seven());
    let ((common, part), root) = (rig.in_toss(2, 1), 64 * SMALL.blocks);
    assert!(!part.is_empty() && rig.in_toss(4, 1).1.is_empty() && rig.in_toss(3, 1).1.len() == part.len());
    for at in [part.start, part.end - 65, part.end - 64, part.end - 1, common.start + root] {
        assert_eq!(toss(2, &|_, m| flipped(m, at)).0, Some(Test), "byte {at}");
    }
    let other = &each[3][rig.in_toss(3, 1).1];
    assert_eq!(toss(2, &|_, m| written(m, part.start, other)).0, Some(Test), "the part of the other reader");
    let at = rig.in_toss(4, 1).1.start;
    assert!(toss(4, &|_, m| [&m[..at], other, &m[at..]].concat()).0.is_some(), "a part outside U");
    assert_eq!(toss(2, &|_, m| written(m, part.start, &PRIME)).0, Some(Malformed));
    for value in [0, 127, 128, names::pooled(SMALL) - 1] {
        let at = common.start + root + 64 + 10 * value;
        assert_eq!(toss(2, &|_, m| written(m, at, &PRIME)).0, Some(Malformed));
        assert_eq!(toss(2, &|_, m| written(&written(m, at, &PRIME), at, &[PRIME[0] - 1])).0, None);
    }
    // Roots of blocks, digests, and the root of a deal at a signer that reads no part are free here.
    for (j, at) in [(2, 0), (2, common.len() - 1), (4, root)] {
        assert_eq!(toss(j, &|r, m| flipped(m, r.in_toss(j, 1).0.start + at)).0, None);
    }
}

/// A free field that one signer is shown otherwise leaves it on another toss, so no lock opens.
#[test]
fn a_split_list_of_roots_opens_nothing() {
    let root = 64 * SMALL.blocks;
    for (at, same) in [(None, true), (Some(64), false), (Some(root), false), (Some(root + 64), false)] {
        let (mut rig, mut each) = Rig::before_toss(seven());
        if let Some(at) = at {
            each[4] = flipped(&each[4], rig.in_toss(4, 1).0.start + at);
        }
        let sent = rig.tosses(&each).unwrap();
        let list = rig.c.tossed(&sent).unwrap();
        let sent = rig.links(&list).unwrap();
        let each = rig.c.linked(&sent).unwrap();
        rig.readies(&each).unwrap();
        let end = rig.whole(0);
        assert!(if same { end.all() } else { end.none() });
    }
}

/// The coordinator changes a masked value of an honest signer toward all others, and in its own list. The owner hashes
/// its own copy.
#[test]
fn a_changed_message_of_roots_opens_nothing() {
    let (mut rig, mut sent) = Rig::roots(five(), SMALL, Seeds::Fixed("own"), Source::Middle(0), &|_, _| {});
    sent[1] = flipped(&sent[1], 64 * SMALL.blocks + 64);
    rig.finish(&sent);
    assert!(rig.whole(0).opened.iter().all(|&x| x == (false, false)));
}

#[test]
fn openings() {
    let link = |edit: &dyn Fn(&[u8]) -> Vec<u8>| {
        let (mut rig, list) = Rig::before_link(five());
        (rig.link(1, &edit(&list)).err(), rig.link(1, &list).err())
    };
    assert_eq!(link(&|l| l.to_vec()), (None, Some(Refused)), "once");
    for p in 0..5 {
        assert_eq!(link(&|l| flipped(l, 32 * p + 31)), (Some(Test), Some(Refused)), "place {p}");
    }
    assert_eq!(link(&|l| [&l[64..96], &l[32..64], &l[..32], &l[96..]].concat()).0, Some(Test));
    (0..2).for_each(|n| assert_eq!(link(&|l| resized(l)[n].clone()).0, Some(Malformed)));
    let (mut rig, mut each) = Rig::before_toss(five());
    each[1] = flipped(&each[1], rig.in_toss(1, 3).0.end - 1);
    let sent = rig.tosses(&each).unwrap();
    let list = rig.c.tossed(&sent).unwrap();
    assert_eq!((rig.link(1, &list).err(), rig.link(2, &list).err()), (Some(Test), None), "a false digest");
}

/// Writes a value into the first of some packed sums.
fn first_sum(m: &[u8], at: usize, bits: u32, value: u32) -> Vec<u8> {
    let old = u32::from_le_bytes(m[at..at + 4].try_into().unwrap());
    written(m, at, &(old >> bits << bits | value).to_le_bytes())
}

#[test]
fn ready() {
    let ready = |j: usize, edit: &dyn Fn(&[u8]) -> Vec<u8>| {
        let (mut rig, each) = Rig::before_ready(seven());
        let first = rig.pools[j].ready(&edit(&each[j])).err();
        assert_eq!(first.is_some(), rig.pools[j].stored() == 0);
        (first, rig.pools[j].ready(&each[j]).err(), rig.commit(j, &[0, 0]).err())
    };
    assert_eq!(
        ready(2, &|m| m.to_vec()),
        (None, Some(Refused), Some(Refused)),
        "a second message ends the pool"
    );
    (0..2).for_each(|n| assert_eq!(ready(2, &|m| resized(m)[n].clone()).0, Some(Malformed)));
    let rig = Rig::before_ready(seven()).0;
    let (common, part) = rig.in_ready(2, 1);
    for at in [part.start, part.end - 65, part.end - 1, common.start] {
        assert_eq!(ready(2, &|m| flipped(m, at)), (Some(Test), Some(Refused), Some(Refused)), "byte {at}");
    }
    let m = names::twins(SMALL);
    let sums = common.start + 84 + 10 * (160 * glaze_helped::dealt::link::width(m) + 96);
    for at in [common.start + 84, sums - 10, sums + 312, common.end - 10, part.start] {
        assert_eq!(ready(2, &|x| written(x, at, &PRIME)).0, Some(Malformed), "byte {at}");
    }
    assert_eq!(ready(2, &|x| first_sum(x, sums, 26, 46 * 1_100_000)).0, None);
    assert_eq!(ready(2, &|x| first_sum(x, sums, 26, 46 * 1_100_000 + 1)).0, Some(Test));
}

/// A link message that is changed toward one signer, or toward all but its owner, leaves all locks shut.
#[test]
fn a_changed_link_opens_nothing() {
    for at in [64, 84, names::linked_len(SMALL) - 10] {
        let (mut rig, mut each) = Rig::before_ready(five());
        each[3] = flipped(&each[3], rig.in_ready(3, 1).0.start + at);
        rig.readies(&each).unwrap();
        assert!(rig.whole(0).none());
        let (mut rig, list) = Rig::before_link(five());
        let mut sent = rig.links(&list).unwrap();
        sent[1] = flipped(&sent[1], at);
        let each = rig.c.linked(&sent).unwrap();
        rig.readies(&each).unwrap();
        assert!(rig.whole(0).opened.iter().all(|&x| x == (false, false)));
    }
    assert!(Rig::passing(five()).whole(0).all());
}

#[test]
fn steps_of_a_pool_keep_their_order() {
    let (mut rig, each) = Rig::before_toss(five());
    assert_eq!(rig.commit(0, &[0, 0]), Err(Refused));
    assert_eq!((rig.pools[0].ahead(0), rig.pools[0].stored()), (Err(Refused), 0));
    assert!(
        rig.pools[0].toss(&each[0]).is_ok(),
        "a step of a block changes nothing in a pool that is not ready"
    );
    assert_eq!(rig.link(1, &[0; 160]), Err(Refused));
    assert_eq!(rig.pools[2].ready(&[]), Err(Refused));
    assert_eq!(rig.pools[3].coins(&[], &[0; 32]), Err(Refused));
    assert_eq!(rig.pools[4].roots(&[], &[0; 32], &[0; 32]), Err(Refused));
    (1..5).for_each(|j| assert_eq!(rig.pools[j].toss(&each[j]), Err(Refused)));
    let mut rig = Rig::passing(five());
    assert!(rig.pools[0].stored() > 0);
    assert_eq!(rig.pools[0].toss(&each[0]), Err(Refused));
    assert_eq!(rig.commit(0, &[0, 0]), Err(Refused), "a step of the pool out of turn ends it");
}

#[test]
fn commit() {
    let mut rig = Rig::passing(five());
    assert_eq!(rig.commit(0, &[2, 0]), Err(Refused));
    assert_eq!(rig.commit(0, &[0]), Err(Malformed));
    assert!(rig.commit(0, &[0, 0]).is_ok(), "a request for no block changes nothing");
    assert_eq!(rig.commit(0, &[0, 0]), Err(Refused));
    assert_eq!(rig.commit(1, &[0, 0, 0]), Err(Malformed));
    assert_eq!(rig.commit(1, &[0, 0]), Err(Refused), "used up");
    assert!(rig.commit(1, &[1, 0]).is_ok());
    rig.pools[2].close(0);
    rig.pools[2].close(2);
    assert_eq!((rig.commit(2, &[0, 0]), rig.pools[2].ahead(0)), (Err(Refused), Err(Refused)));
    assert_eq!([1, 1, 2].map(|b| rig.pools[2].ahead(b)), [Ok(()), Err(Refused), Err(Refused)]);
    let sent = rig.commit(3, &[0, 0]).unwrap();
    assert_eq!(sent.len(), 64 + 2 * 2112);
}

#[test]
fn approvals_name_description_key_set_and_party() {
    let mut rig = Rig::passing(five());
    let (each, g, all) = (rig.before_reveal(0).1, rig.group.clone(), [0, 1, 2, 3, 4]);
    let mut wrong = [
        approval(&g, &all, 0, CTX, MSG),
        approval(&g, &all, 0, CTX, MSG),
        approval(&g, &all[..4], 0, CTX, MSG),
        approval(&g, &[0, 1, 2, 3, 5], 0, CTX, MSG),
        approval(&g, &all, 1, CTX, MSG),
    ];
    wrong[0].did[63] ^= 1;
    wrong[1].kid[63] ^= 1;
    wrong.iter().for_each(|a| assert_eq!(rig.pools[0].approve(&each[0], a), Err(Refused)));
    assert!(rig.approve(0, &each[0], &[7; 255], MSG).is_ok(), "nothing has changed");
    assert_eq!(rig.approve(1, &each[1], &[7; 256], MSG), Err(Refused));
    assert_eq!(rig.approve(1, &each[1], CTX, MSG), Err(Refused), "used up");
}

#[test]
fn reveal() {
    let reveal = |j: usize, edit: &dyn Fn(&[u8]) -> Vec<u8>| {
        let mut rig = Rig::passing(five());
        let each = rig.before_reveal(0).1;
        (rig.reveal(j, &edit(&each[j])).err(), rig.reveal(j, &each[j]).err())
    };
    let named = |v: u64| move |m: &[u8]| written(m, 2, &v.to_le_bytes());
    for (j, me) in [(0, 1u64), (4, 0)] {
        assert_eq!(reveal(j, &|m| m.to_vec()), (None, Some(Refused)), "once");
        assert_eq!(reveal(j, &named(0b01110 ^ (3 * me))).0, None, "other approvers");
        for v in [0b00110 ^ (3 * me), 0b01111, 0b10_0110 ^ (3 * me), 1 << 63 | 0b00110 ^ (3 * me)] {
            assert_eq!(reveal(j, &named(v)), (Some(Refused), Some(Refused)), "approvers {v:b}");
        }
        assert_eq!(
            reveal(j, &named(if me == 1 { 0b01110 } else { 0b10011 })).0,
            Some(Refused),
            "the other role"
        );
        assert_eq!(reveal(j, &|m| flipped(m, 10 + 64 * j + 63)).0, Some(Refused), "the own cm");
        assert_eq!(reveal(j, &|m| flipped(m, 10 + 64 * 2)).0, None, "the cm of another");
        (0..2).for_each(|n| {
            assert_eq!(reveal(j, &|m| resized(m)[n].clone()), (Some(Malformed), Some(Refused)))
        });
    }
    let mut rig = Rig::passing(five());
    let each = rig.before_reveal(0).1;
    assert_eq!(
        rig.pools[0].help(&[&each[0][..], &[0; 64]].concat()),
        Err(Refused),
        "an approver does not help"
    );
    let bare = &each[4][..each[4].len() - 64];
    assert_eq!(rig.approve(4, bare, CTX, MSG), Err(Refused), "a helper does not approve");
    let early = written(&each[1], 0, &[1]);
    assert_eq!(rig.reveal(1, &early), Err(Refused), "before Commit");
    assert_eq!(rig.commit(1, &[1, 0]), Err(Refused));
    let mut rig = Rig::passing(five());
    let sent = rig.commits(0);
    let asks = |v| rig.c.reveal(rig.c.committed(0, &sent).unwrap(), v, CTX, MSG).is_ok();
    assert_eq!([0b11, 0b111, 0b1111].map(asks), [false, true, false]);
}

/// A helper that is shown another digest, or an approver of another message, picks another challenge.
#[test]
fn another_message_at_one_signer_opens_nothing() {
    for j in [0, 4] {
        let mut rig = Rig::passing(five());
        let (mut s, mut each) = rig.before_reveal(0);
        if j == 4 {
            each[4] = flipped(&each[4], each[4].len() - 1);
        }
        let mut sent = vec![rig.approve(0, &each[0], CTX, if j == 0 { b"another" } else { MSG }).unwrap()];
        sent.extend((1..5).map(|i| rig.reveal(i, &each[i]).unwrap()));
        let request = rig.c.revealed(&mut s, &sent).unwrap();
        let scores = rig.scores(&request).unwrap();
        let request = rig.c.scored(&mut s, &scores, 0).unwrap().unwrap().1;
        let proofs = rig.proofs(&request).unwrap();
        let each = rig.c.proved(&mut s, &proofs).unwrap();
        assert_eq!(rig.pools[j].answer(&each[j]), Err(Refused));
    }
}

#[test]
fn score() {
    let score = |edit: &dyn Fn(&[u8]) -> Vec<u8>| {
        let mut rig = Rig::passing(five());
        let request = rig.before_score(0).1;
        (rig.score(1, &edit(&request)).err(), rig.score(1, &request).err())
    };
    assert_eq!(score(&|m| m.to_vec()), (None, Some(Refused)), "once");
    for p in 0..5 {
        assert_eq!(score(&|m| flipped(m, 2 + 48 * p + 47)), (Some(Test), Some(Refused)), "place {p}");
    }
    (0..2).for_each(|n| assert_eq!(score(&|m| resized(m)[n].clone()).0, Some(Malformed)));
    assert_eq!(score(&|m| written(m, 0, &[1])), (Some(Refused), None), "a block that is not bound");
}

/// Adds to the score of a place in a list that starts at head.
fn moved(m: &[u8], head: usize, p: usize, by: u16) -> Vec<u8> {
    let old = u16::from_le_bytes([m[head + 2 * p], m[head + 2 * p + 1]]);
    written(m, head + 2 * p, &(old.wrapping_add(by) & 8191).to_le_bytes())
}

#[test]
fn prove() {
    let prove = |edit: &dyn Fn(&[u8]) -> Vec<u8>| {
        let mut rig = Rig::passing(five());
        let request = rig.before_prove(0).2;
        (rig.prove(1, &edit(&request)).err(), rig.prove(1, &request).err())
    };
    assert_eq!(prove(&|m| m.to_vec()), (None, Some(Refused)), "once");
    assert_eq!(prove(&|m| written(m, 2, &[2])), (Some(Refused), Some(Refused)), "no such attempt");
    assert_eq!(prove(&|m| moved(m, 4, 1, 1)).0, Some(Refused), "the own score");
    assert_eq!(prove(&|m| moved(m, 4, 2, 1)).0, None, "the score of another");
    assert_eq!(prove(&|m| moved(m, 4, 2, 4096)).0, Some(Refused), "outside the window");
    assert_eq!(prove(&|m| written(m, 9, &[32])).0, Some(Malformed));
    (0..2).for_each(|n| assert_eq!(prove(&|m| resized(m)[n].clone()).0, Some(Malformed)));
    assert_eq!(prove(&|m| written(m, 0, &[1])), (Some(Refused), None), "a block that is not scored");
}

/// The window holds its first value and lacks its last.
#[test]
fn the_window() {
    let g = five()[0].group();
    let passes = |v: u16| names::passes(g, v, &[4096, 4096, 4096, 4096, 4096]);
    assert_eq!([g.d.low - 1, g.d.low, g.d.high - 1, g.d.high].map(passes), [false, true, true, false]);
}

#[test]
fn answer() {
    let answer = |j: usize, ahead: bool, edit: &dyn Fn(&[u8]) -> Vec<u8>| {
        let mut rig = Rig::passing(seven());
        if ahead {
            rig.pools[j].ahead(0).unwrap();
        }
        let each = rig.before_answer(0).2;
        (rig.pools[j].answer(&edit(&each[j])).err(), rig.pools[j].answer(&each[j]).err())
    };
    let two = |edit: &dyn Fn(&[u8]) -> Vec<u8>| answer(2, false, edit).0;
    assert_eq!(answer(2, false, &|m| m.to_vec()), (None, Some(Refused)), "once");
    (0..2).for_each(|n| assert_eq!(two(&|m| resized(m)[n].clone()), Some(Malformed)));
    assert_eq!(answer(2, false, &|m| flipped(m, 2)), (Some(Refused), Some(Refused)), "another attempt");
    assert_eq!(two(&|m| written(m, 2, &[2])), Some(Refused));
    assert_eq!(two(&|m| flipped(m, 51)), Some(Refused), "another commitment hash");
    assert_eq!(two(&|m| moved(m, 52, 2, 1)), Some(Refused), "the own score");
    assert_eq!(two(&|m| moved(m, 52, 1, 1)), None, "the score of another");
    assert_eq!(two(&|m| moved(m, 52, 1, 4096)), Some(Refused), "outside the window");
    assert_eq!(two(&|m| written(m, 55, &[32])), Some(Malformed));
    assert_eq!(answer(2, false, &|m| written(m, 0, &[1])), (Some(Refused), None), "a block with no proof");
    let rig = Rig::passing(seven());
    for (j, p) in [(2, 1), (6, 5), (4, 1)] {
        let (common, part) = rig.in_answer(0, j, p);
        let (root, body) = (common.start + 96, common.end - relation::BODY);
        assert_eq!(part.is_empty(), j == 4);
        // Salt, path, root of the deals, the first and the last entry of the leaf, and part with path.
        let mut tested = vec![common.start, common.start + 32, root, body, body + 2580];
        tested.extend([part.start, part.end - 65, part.end - 1].iter().filter(|_| !part.is_empty()));
        for at in tested {
            assert_eq!(answer(j, p == 5, &|m| flipped(m, at)).0, Some(Test), "{j}, {p}: byte {at}");
        }
        assert_eq!(answer(j, false, &|m| written(m, body - 1, &[32])).0, Some(Malformed), "chi");
        for at in [body + 2590, body + 4040, body + 4410, common.end - 10] {
            assert_eq!(answer(j, false, &|m| written(m, at, &PRIME)).0, Some(Malformed), "byte {at}");
        }
        assert_eq!(answer(j, false, &|m| first_sum(m, body + 4050, 30, 46 << 24)).0, None);
        assert_eq!(answer(j, false, &|m| first_sum(m, body + 4050, 30, (46 << 24) + 1)).0, Some(Test));
    }
    // The five bits of the last value in the binary field end inside a byte of the part of a keeper.
    let part = rig.in_answer(0, 2, 1).1;
    assert_eq!(two(&|m| written(m, part.end - 65, &[m[part.end - 65] | 128])), Some(Malformed));
}

/// A free field of an honest proof, changed toward one signer or toward all but its owner, leaves all locks shut.
#[test]
fn a_changed_proof_opens_nothing() {
    let len = names::proof_len(SMALL);
    let body = len - relation::BODY;
    for at in [body - 2, body + 2590, body + 4050, len - 10] {
        let mut rig = Rig::passing(five());
        let (s, _, mut each) = rig.before_answer(0);
        each[3] = flipped(&each[3], rig.in_answer(0, 3, 1).0.start + at);
        let replies = rig.answers(&each).unwrap();
        assert!(rig.end(s, &replies).none());
        let mut rig = Rig::passing(five());
        let (mut s, mut proofs, _) = rig.before_answer(0);
        proofs[1] = flipped(&proofs[1], at);
        let each = rig.c.proved(&mut s, &proofs).unwrap();
        let replies = rig.answers(&each).unwrap();
        assert!(rig.end(s, &replies).opened.iter().all(|&x| x == (false, false)));
    }
}

/// The proofs of one block do not serve another, and drafts that are formed ahead change no byte.
#[test]
fn blocks_stand_apart() {
    let mut rig = Rig::passing(five());
    let (first, second) = (rig.before_answer(0).2, rig.before_answer(1).2);
    let (from, to) = (rig.in_answer(0, 2, 1), rig.in_answer(1, 2, 1));
    let mixed = written(&second[2], to.0.start, &first[2][from.0.start..from.1.end]);
    assert_eq!(rig.pools[2].answer(&mixed), Err(Test));
    let plain = rig.pools[3].answer(&second[3]).unwrap();
    let mut rig = Rig::passing(five());
    rig.pools[3].ahead(1).unwrap();
    rig.before_answer(0);
    let second = rig.before_answer(1).2;
    assert_eq!(rig.pools[3].answer(&second[3]).unwrap(), plain);
}

/// Each part toward a keeper lies under pads, each response under masks, and those of keepers under locks.
#[test]
fn replies_lie_under_pads_and_locks() {
    let mut rig = Rig::passing(five());
    let (s, _, each) = rig.before_answer(0);
    let replies = rig.answers(&each).unwrap();
    for (m, at) in [(0, 0), (0, 30), (2, 124), (2, 154)] {
        let mut rig = Rig::passing(five());
        let (s, _, each) = rig.before_answer(0);
        let mut replies = rig.answers(&each).unwrap();
        replies[4] = flipped(&replies[4], at);
        let end = rig.end(s, &replies);
        assert!(end.signature.is_none() && end.opened[m] == (at % 62 != 0, at % 62 == 0) && end.opened[1].0);
    }
    assert!(rig.end(s, &replies).all());
}

/// A block or a session of another pool is refused at each step of the coordinator.
#[test]
fn the_coordinator_serves_its_own_pool() {
    let (mut rig, other) = (Rig::passing(five()), Rig::changed(five(), Seeds::Fixed("other"), &|_, _| {}).c);
    let sent = rig.commits(0);
    assert!(other.reveal(rig.c.committed(0, &sent).unwrap(), 0b111, CTX, MSG).is_err());
    let (mut s, each) = rig.c.reveal(rig.c.committed(0, &sent).unwrap(), 0b111, CTX, MSG).unwrap();
    let sent = rig.reveals(&each).unwrap();
    assert_eq!(other.revealed(&mut s, &sent), Err(Refused));
    let request = rig.c.revealed(&mut s, &sent).unwrap();
    let sent = rig.scores(&request).unwrap();
    assert_eq!(other.scored(&mut s, &sent, 0), Err(Refused));
    let request = rig.c.scored(&mut s, &sent, 0).unwrap().unwrap().1;
    let sent = rig.proofs(&request).unwrap();
    assert_eq!(other.proved(&mut s, &sent), Err(Refused));
    let each = rig.c.proved(&mut s, &sent).unwrap();
    let sent = rig.answers(&each).unwrap();
    assert_eq!(other.answered(s, &sent), Err(Refused));
}

/// Five steps of the coordinator refuse another count or length, and four refuse a call before its turn.
#[test]
fn the_coordinator_keeps_its_turns() {
    let wrong = |all: &Messages| {
        let [short, long] = resized(&all[4]);
        [all[..4].to_vec(), [&all[..4], &[short]].concat(), [&all[..4], &[long]].concat()]
    };
    let mut new = Coordinator::new(five()[0].group().clone(), SMALL).unwrap().0;
    let fresh = vec![vec![0; 32]; 5];
    wrong(&fresh).iter().for_each(|m| assert_eq!(new.named(m), Err(Malformed)));
    wrong(&fresh).iter().for_each(|m| assert_eq!(new.tossed(m), Err(Malformed)));
    assert!(new.named(&fresh).is_ok() && new.tossed(&fresh).is_ok());
    let (mut rig, roots) = Rig::roots(five(), SMALL, Seeds::Fixed("rig"), Source::Middle(0), &|_, _| {});
    assert_eq!(new.rooted(&roots), Err(Refused), "before the coins");
    rig.finish(&roots);
    let sent = rig.commits(0);
    assert_eq!(new.committed(0, &sent).err(), Some(Refused), "before the coins");
    wrong(&sent).iter().for_each(|m| assert_eq!(rig.c.committed(0, m).err(), Some(Malformed)));
    let (mut s, each) = rig.c.reveal(rig.c.committed(0, &sent).unwrap(), 0b111, CTX, MSG).unwrap();
    assert_eq!(rig.c.scored(&mut s, &vec![vec![0; 4]; 5], 0), Err(Refused), "before Reveal");
    assert_eq!(rig.c.proved(&mut s, &[]), Err(Refused), "before a call");
    let sent = rig.reveals(&each).unwrap();
    wrong(&sent).iter().for_each(|m| assert_eq!(rig.c.revealed(&mut s, m), Err(Malformed)));
    let request = rig.c.revealed(&mut s, &sent).unwrap();
    let sent = rig.scores(&request).unwrap();
    wrong(&sent).iter().for_each(|m| assert_eq!(rig.c.scored(&mut s, m, 0), Err(Malformed)));
    assert!(rig.c.scored(&mut s, &sent, 0).unwrap().is_some());
}

#[test]
fn the_coordinator_reads_exact_lengths() {
    let (mut rig, sent) = Rig::roots(seven(), SMALL, Seeds::Fixed("rig"), Source::Middle(0), &|_, _| {});
    let with = |all: &Messages, m: &Vec<u8>| [&all[..6], std::slice::from_ref(m)].concat();
    resized(&sent[6]).iter().for_each(|m| assert_eq!(rig.c.rooted(&with(&sent, m)), Err(Malformed)));
    assert_eq!(rig.c.rooted(&sent[..6]), Err(Malformed));
    let listing = written(&sent[6], names::rooted_len(SMALL), &PRIME);
    assert_eq!(rig.c.rooted(&with(&sent, &listing)), Err(Malformed));
    rig.finish(&sent);
    let commits = rig.commits(0);
    assert!(rig.c.committed(2, &commits).is_err() && rig.c.committed(0, &commits[..6]).is_err());
    let (s, _, each) = rig.before_answer(1);
    let replies = rig.answers(&each).unwrap();
    let ends = [
        written(&replies[6], 0, &PRIME),
        written(&replies[6], 61, &[128]),
        written(&replies[6], 248, &[255; 3]),
    ];
    for m in ends.iter().chain(&resized(&replies[6])) {
        let mut other = Rig::passing(seven());
        let s = other.before_answer(1).0;
        assert_eq!(other.c.answered(s, &with(&replies, m)), Err(Malformed));
    }
    assert!(rig.end(s, &replies).all());
}
