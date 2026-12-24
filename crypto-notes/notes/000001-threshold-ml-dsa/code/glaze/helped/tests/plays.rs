//! Moves of a lying coordinator and f cheaters against the rules for helpers. Under all rules nothing is released.
//! Where a play names the rule that stops a move and all signers leave it out, the move works.
#![cfg(feature = "lab")]
#[allow(dead_code)]
mod common;
use common::Source;
use common::rig::{
    ACTIVE, CTX, End, LAYOUT, List, MSG, Rig, SIGNERS, World, ramp, set, six, teams, triangle, world,
};
use glaze_helped::Abort::{self, Refused, Test};
use glaze_helped::coordinator::{After, Coordinator, Session};
use glaze_helped::lab::{Cheat, Dropped, approval, rule};
use glaze_helped::rows::{Kind, find};
use glaze_helped::session::Pool;
use glaze_helped::{Layout, names as own};
use pingo::field::Fe;
use pingo::names;
use pingo::relation;
use pingo::wire::Reader;
use std::sync::OnceLock;

fn without(rules: u32) -> Cheat {
    Cheat { without: rules, ..Cheat::default() }
}

/// A passing pool in which all signers follow these rules.
fn under(w: &'static World, rules: &Cheat) -> Rig {
    w.ready(LAYOUT, Source::Middle(0), &|_, pool| pool.cheat(rules.clone()))
}

/// From Score to the end of block 0.
fn finish(run: &mut Rig, mut s: Session, score: &[u8]) -> Result<End, Abort> {
    let sent = run.scores(0, score)?;
    let request = run.coordinator.scored(&mut s, &sent)?.expect("an attempt passes").1;
    let proofs = run.proofs(0, &request)?;
    let each = run.coordinator.proved(&mut s, &proofs)?;
    let replies = run.answers(&each)?;
    Ok(run.end(0, s, &replies))
}

/// The request of Reveal in the form for a helper, under this V, from a request to an approver.
fn as_helper(request: &[u8], v: u64, mu: &[u8; 64]) -> Vec<u8> {
    [&request[..2], &v.to_le_bytes(), &request[10..], mu].concat()
}

/// Nine signers are active, and the parties 0 to 3 are corrupt. The coordinator names to each honest signer a set of
/// approvers that lacks it. All pads open, and the honest signers hold two contents.
fn all_told_that_they_help(rules: &Cheat) -> End {
    static W: OnceLock<World> = OnceLock::new();
    let plan = common::keys::plan(&find(Kind::Ramp, false, 9, 9).unwrap());
    let w = W.get_or_init(|| world(&plan, &[0, 1, 2, 3, 4, 5, 6, 7, 8], &[], &[0, 1, 2, 3, 4], "one each"));
    let (mut run, other) = (under(w, rules), set(&[0, 1, 2, 3, 5]));
    let ((mut s, each), mu) = (run.before_reveal(0), run.mu(CTX, MSG));
    let reveal =
        |p| if p == 4 { run.at(4).help(&as_helper(&each[4], other, &mu)) } else { run.reveal(p, &each[p]) };
    let sent = (0..9).map(reveal).collect::<Result<List, _>>().unwrap();
    let [pid, _, tr] = run.coordinator.names();
    let ct = own::content(tr, 0, &mu, other, &each[4][10..586], &names::sum(pid, 0, &each[4][586..]));
    let score = run.coordinator.revealed(&mut s, &sent).unwrap();
    let sent = run.scores(0, &score).expect("all pads open");
    let request = run.coordinator.scored(&mut s, &sent).unwrap().unwrap().1;
    let proofs = run.proofs(0, &request).unwrap();
    let each = run.coordinator.proved(&mut s, &proofs).unwrap();
    let view = names::view(&ct, &each[4][2..70], &proofs).0;
    let replies = run.answers(&each).unwrap();
    run.end_under(0, s, &replies, &[view])
}

/// The same among five, where the parties 0 and 3 are corrupt. The honest idle helper 4 sends its gates on one content.
fn told_beside_an_idle_helper(rules: &Cheat) -> Result<End, Abort> {
    let (mut run, other) = (under(ramp(), rules), set(&[0, 2, 3]));
    let ((mut s, each), mu) = (run.before_reveal(0), run.mu(CTX, MSG));
    let reveal =
        |p| if p == 1 { run.at(1).help(&as_helper(&each[1], other, &mu)) } else { run.reveal(p, &each[p]) };
    let mut sent = (0..5).map(reveal).collect::<Result<List, _>>()?;
    // The cheater 3 gives party 1 the gate on the content that it bound.
    let ct = own::content(
        run.coordinator.names()[2],
        0,
        &mu,
        rules.hashed.unwrap_or(other),
        &each[3][10..202],
        each[3][202..].try_into().unwrap(),
    );
    let mut fitted = sent.clone();
    fitted[3][32..64].copy_from_slice(&run.gate(&ct, 3, 1));
    for j in [3, 4] {
        run.cover(0, &ct, j, &[1], &mut fitted);
    }
    sent[1] = fitted.swap_remove(1);
    for j in [3, 4] {
        run.cover(0, s.content(), j, &[1], &mut sent);
    }
    let score = run.coordinator.revealed(&mut s, &sent)?;
    finish(&mut run, s, &score)
}

#[test]
fn the_content_names_the_approvers() {
    let hashed = |v: &[usize]| Cheat { hashed: Some(set(v)), ..Cheat::default() };
    assert!(all_told_that_they_help(&Cheat::default()).none());
    assert!(all_told_that_they_help(&hashed(&[0, 1, 2, 3, 4])).signs());
    assert_eq!(told_beside_an_idle_helper(&Cheat::default()).err(), Some(Test));
    assert!(told_beside_an_idle_helper(&hashed(&[0, 1, 3])).unwrap().signs());
}

/// The parties 0 and 3 are corrupt and approve. All honest signers are asked to help under one set V.
fn unapproved(v: u64, rules: u32) -> Result<End, Abort> {
    let mut run = under(ramp(), &without(rules));
    let (block, mu) = (run.committed(0), run.mu(CTX, MSG));
    let (mut s, each) = run.coordinator.reveal_any(block, v, mu);
    let mut sent = vec![Vec::new(); 5];
    for p in [0, 3] {
        run.at(p).cheat(without(rule::COUNT | rule::HOLDERS | rule::ROLE));
        sent[p] = run.approve(p, &each[p], CTX, MSG)?;
    }
    for p in [1, 2, 4] {
        sent[p] = run.at(p).help(&as_helper(&each[p / 4 * 3], v, &mu))?;
    }
    let score = run.coordinator.revealed(&mut s, &sent)?;
    finish(&mut run, s, &score)
}

#[test]
fn too_few_approvers_a_stranger_and_approvers_that_help() {
    let moves = [
        (&[0, 3][..], rule::COUNT),
        (&[0, 3, 7], rule::HOLDERS),
        (&[0, 2, 3], rule::ROLE),
        (&[0, 3, 4], rule::ROLE),
    ];
    for (v, stop) in moves {
        assert_eq!(unapproved(set(v), 0).err(), Some(Refused));
        assert_eq!(
            unapproved(set(v), (rule::COUNT | rule::HOLDERS | rule::ROLE) ^ stop).err(),
            Some(Refused)
        );
        assert!(unapproved(set(v), stop).unwrap().signs());
    }
}

/// On teams: the signers named as corrupt approve, the other signers of V approve honestly, and keys gives what the
/// coordinator holds from each approver outside, toward each keeper.
fn from_outside(
    w: &'static World,
    v: &[usize],
    rules: u32,
    keys: &dyn Fn(&Rig, usize, usize) -> [u8; 32],
) -> Result<End, Abort> {
    let mut run = under(w, &without(rules));
    run.v = set(v);
    let (block, mu) = (run.committed(0), run.mu(CTX, MSG));
    let (mut s, each) = run.coordinator.reveal_any(block, run.v, mu);
    let mut sent = vec![Vec::new(); 25];
    for p in 0..9 {
        sent[run.order[p]] = run.reveal(p, &each[p])?;
    }
    for &j in v.iter().filter(|j| !SIGNERS.contains(j)) {
        sent[j] = ACTIVE[..5].iter().flat_map(|&i| keys(&run, j, i)).collect();
        if rules == rule::OUTSIDE {
            run.cover(0, s.content(), j, &ACTIVE[..5], &mut sent);
        }
    }
    let score = run.coordinator.revealed(&mut s, &sent)?;
    finish(&mut run, s, &score)
}

/// The keepers 1, 5, 9 and 13 are corrupt. V adds the holder 3 outside the signer set, which never approves.
const FOUR: [usize; 5] = [1, 3, 5, 9, 13];

fn true_key(run: &Rig, j: usize, i: usize) -> [u8; 32] {
    run.w.outside(j, &(1u64 << i).to_le_bytes(), CTX, MSG).unwrap().try_into().unwrap()
}

#[test]
fn a_keeper_waits_for_each_approver_outside() {
    let guess = |run: &Rig, j, i| if i == 17 { [0; 32] } else { true_key(run, j, i) };
    assert!(from_outside(teams(), &FOUR, 0, &true_key).unwrap().signs());
    assert_eq!(from_outside(teams(), &FOUR, 0, &guess).err(), Some(Test));
    assert!(from_outside(teams(), &FOUR, rule::OUTSIDE, &guess).unwrap().signs());
}

/// The holder 3 approved another message, or this message under another key, and its keys are replayed.
#[test]
fn an_approval_key_serves_one_message_and_one_key() {
    for rules in [0, rule::MESSAGE] {
        let other =
            |run: &Rig, j, i| approval(&run.link(i, j), &run.group.kid, &run.mu(CTX, b"other"), j, i, rules);
        let end = from_outside(teams(), &FOUR, rules, &other);
        assert!(if rules == 0 { end.err() == Some(Test) } else { end.unwrap().signs() });
    }
    let kid = |run: &Rig, j, i| approval(&run.link(i, j), &[1; 64], &run.mu(CTX, MSG), j, i, 0);
    assert_eq!(from_outside(teams(), &FOUR, 0, &kid).err(), Some(Test));
}

/// At T_0 = f + 2 a signature needs two honest approvals. The keeper 17 approves, as a signer and from outside toward
/// the holder 3, and its key is shown as that of 3 for 17.
#[test]
fn an_approval_key_names_both_ends() {
    let (w, v) = (six(false), [1, 3, 5, 9, 13, 17]);
    for rules in [0, rule::ENDS] {
        let turned = |run: &Rig, j, i| {
            let (from, to) = if i == 17 { (i, j) } else { (j, i) };
            approval(&run.link(i, j), &run.group.kid, &run.mu(CTX, MSG), from, to, rules)
        };
        let end = from_outside(w, &v, rules, &turned);
        assert!(if rules == 0 { end.err() == Some(Test) } else { end.unwrap().signs() });
    }
}

/// Outside the model: all f + 1 keepers are corrupt, and form the keys of an approver outside themselves. On an open key
/// they sign while each honest signer helps. A closed key refuses this V, which closes this road and not all.
#[test]
fn one_keeper_too_many_forms_keys_from_outside() {
    let formed = |run: &Rig, j, i| approval(&run.link(i, j), &run.group.kid, &run.mu(CTX, MSG), j, i, 0);
    let v = [1, 3, 5, 9, 13, 17];
    assert!(from_outside(six(false), &v, 0, &formed).unwrap().signs());
    assert_eq!(from_outside(six(true), &v, 0, &formed).err(), Some(Refused));
    assert!(from_outside(six(true), &v, rule::HOLDERS, &formed).unwrap().all());
    assert!(from_outside(six(true), &[1, 5, 9, 13, 17, 24], 0, &formed).unwrap().all());
}

/// Outside the model: the keeper 2 repeats its bytes of Name, beside the cheaters 0 and 1, which are active with it.
/// The coordinator replays the list, the engine's replies and the messages of the others, and gives a polynomial
/// through the keeper's point. It gives the keeper's scores of both pools.
fn repeat_at_name(rules: u32) -> Result<[Vec<u8>; 2], Abort> {
    let (w, layout, v) = (ramp(), Layout { blocks: 1, attempts: 8 }, set(&[0, 1, 2]));
    let new = || Coordinator::new(w.keys[0].group().clone(), w.keys[0].set(), &[], layout).unwrap();
    let name = |p: usize| {
        let (mut pool, fresh) = Pool::name(w.keys[p].clone(), &new().1, layout, &[p as u8; 64]).unwrap();
        pool.cheat(without(rules));
        (pool, fresh)
    };
    let (mut pools, fresh): (Vec<_>, List) = (0..5).map(name).unzip();
    let (mut c, mut again, mut copy) = (new().0, new().0, name(2).0);
    let list = c.named(&fresh)?;
    again.named(&fresh)?;
    let mut sent: List = pools.iter_mut().map(|p| p.start(&list).unwrap()).collect();
    assert_eq!(copy.start(&list)?, sent[2]);
    let last = loop {
        again.coins(&sent)?;
        match c.coins(&sent)? {
            After::Coins(reply) => {
                sent = pools.iter_mut().map(|p| p.coins(&reply).unwrap()).collect();
                assert_eq!(copy.coins(&reply)?, sent[2]);
            }
            After::Roots(each) => break each,
        }
    };
    let mut roots: List = pools.iter_mut().zip(&last).map(|(p, m)| p.roots(m, &[9; 32]).unwrap()).collect();
    let lists = c.rooted(&roots)?;
    let toss = c.tossed(&pools.iter_mut().zip(&lists).map(|(p, m)| p.toss(m).unwrap()).collect::<List>())?;
    pools.iter_mut().for_each(|p| p.ready(&toss).unwrap());
    let mut cells: List = pools[..3].iter_mut().map(|p| p.commit(&[0, 0], &[1; 32]).unwrap()).collect();
    let mut run = w.with(c, pools);
    run.v = v;
    let (mut s, each) = run.coordinator.reveal(run.coordinator.committed(0, &cells)?, v, CTX, MSG)?;
    let mut sent = run.reveals(0, &each)?;
    let bare: &[usize] = if rules == rule::HELPERS { &[0, 1, 2] } else { &[] };
    [3, 4].into_iter().for_each(|j| run.cover(0, s.content(), j, bare, &mut sent));
    let score = run.coordinator.revealed(&mut s, &sent)?;
    let first = run.at(2).score(&score, &[2; 32]).expect("the first pool serves");
    // The second pool, at the keeper alone, on new bytes from Roots on.
    roots[2] = copy.roots(&last[2], &[10; 32])?;
    let point = copy.toss(&again.rooted(&roots)?[2])?;
    copy.ready(&again.tossed(&vec![point; 5])?)?;
    cells[2] = copy.commit(&[0, 0], &[11; 32])?;
    let (mut s, each) = again.reveal(again.committed(0, &cells)?, v, CTX, MSG)?;
    *run.at(2) = copy;
    sent[2] = run.approve(2, &each[2], CTX, MSG).expect("the copy binds");
    (sent[0], sent[1]) = (score[2..50].to_vec(), score[50..98].to_vec());
    let bare: &[usize] = if rules == rule::HELPERS { &[0, 1, 2] } else { &[0, 1] };
    [3, 4].into_iter().for_each(|j| run.cover(0, s.content(), j, bare, &mut sent));
    let score = again.revealed(&mut s, &sent)?;
    Ok([first, run.at(2).score(&score, &[12; 32])?])
}

/// The gates of the honest idle helpers stop the second Score. With no covers for them, one mask hides two scores.
#[test]
fn a_repeat_at_name_stops_at_the_gate_of_an_idle_helper() {
    assert_eq!(repeat_at_name(0).err(), Some(Test));
    let [first, second] = repeat_at_name(rule::HELPERS).unwrap();
    let score = |m: &[u8]| u16::from_le_bytes([m[0], m[1]]);
    let near = |(a, b): (&[u8], &[u8])| (score(a).wrapping_sub(score(b)).wrapping_add(600) & 8191) < 1200;
    assert!(first != second && first.chunks(2).zip(second.chunks(2)).all(near));
}

/// An approval key serves later blocks on its message, and the two kinds of approval do not stand for each other: a
/// signer's approval key is no gate, and its gate for another block is none either.
#[test]
fn keys_from_outside_last_and_are_no_gates() {
    let with = |change: &dyn Fn(&Rig, &List, &mut List)| {
        let mut run = teams().passing();
        let each = run.before_reveal(0).1;
        let first = run.reveals(0, &each).unwrap();
        let (mut s, each) = run.before_reveal(1);
        let mut sent = run.reveals(1, &each).unwrap();
        change(&run, &first, &mut sent);
        let score = run.coordinator.revealed(&mut s, &sent).unwrap();
        run.scores(1, &score).err()
    };
    assert_eq!(with(&|_, first, sent| (sent[3], sent[22]) = (first[3].clone(), first[22].clone())), None);
    assert_eq!(with(&|_, first, sent| sent[10] = first[10].clone()), Some(Test));
    let outside = |run: &Rig, _: &List, sent: &mut List| {
        sent[10] = run.w.outside(10, &run.coordinator.keepers(1), CTX, MSG).unwrap();
    };
    assert_eq!(with(&outside), Some(Test));
}

/// The places 0 and 1 are corrupt. The coordinator picks a toss through the points of the honest places 2 and 3, and
/// gives the idle helper at place 4 the true polynomial. It forms ct on its own tr, or takes the coordinator's.
fn false_toss(w: &'static World, told: bool, rules: u32) -> Result<End, Abort> {
    let (mut c, mut pools, tossed) = w.tossed(&|_, _| {});
    let truth = c.tossed(&tossed.points).unwrap();
    let moved = |p: usize| {
        let x = p as i128 + 1;
        (Reader::new(&tossed.points[p]).field().unwrap() + Fe::signed(77 * (x - 3) * (x - 4)))
            .encode()
            .to_vec()
    };
    let lie = c.tossed(&(0..5).map(moved).collect::<List>()).unwrap();
    let tr = *c.names()[2];
    for (p, pool) in pools.iter_mut().enumerate() {
        pool.ready(if p == 2 || p == 3 { &lie } else { &truth }).unwrap();
        pool.cheat(without(rules));
        if p < 2 || told {
            pool.take_tr(&tr);
        }
    }
    let mut run = w.with(c, pools);
    let ((mut s, each), order) = (run.before_reveal(0), run.order.clone());
    let mut sent = run.reveals(0, &each)?;
    run.cover(0, s.content(), order[4], &order[..if rules == 0 { 0 } else { 3 }], &mut sent);
    let score = run.coordinator.revealed(&mut s, &sent)?;
    finish(&mut run, s, &score)
}

/// Its gates stop Score, and with no covers for them its view keeps the locks shut.
#[test]
fn an_idle_helper_reads_its_own_toss() {
    for w in [ramp(), triangle()] {
        assert_eq!(false_toss(w, false, 0).err(), Some(Test));
        assert!(false_toss(w, false, rule::HELPERS).unwrap().none());
        assert!(false_toss(w, true, 0).unwrap().all());
    }
}

/// The signer at a place adds by to its scores, on coins that lie off steps from the middle of the window. All leave
/// out the equations named. It gives the first block in which the locks stay shut or the sum signs.
fn false_score(w: &'static World, place: usize, by: i64, off: i32, equations: u64) -> End {
    let rules = Cheat { off: Dropped { equations, late: false }, ..Cheat::default() };
    let cheat =
        |p, pool: &mut Pool| pool.cheat(Cheat { shift: if p == place { by } else { 0 }, ..rules.clone() });
    let mut run = w.ready(Layout { blocks: 16, attempts: 3 }, Source::Middle(off), &cheat);
    for b in (0..16).filter(|&b| w.keys[0].group().slot(b, place).is_some()) {
        if let Some((mut s, _, request)) = run.before_prove(b, 0) {
            let proofs = run.proofs(b, &request).unwrap();
            let each = run.coordinator.proved(&mut s, &proofs).unwrap();
            let replies = run.answers(&each).unwrap();
            let end = run.end(b, s, &replies);
            // A sum whose locks opened misses the format in a few calls of a hundred.
            if !end.all() || end.signature.is_some() {
                return end;
            }
        }
    }
    panic!("no attempt was called");
}

/// An active helper, an active approver and a signer past the keepers lie. The coins of the first lie are out of the
/// reach of true scores, and a shift of three steps already leaves the tolerance.
#[test]
fn false_scores_open_no_lock() {
    let (bound, norm) = (1 << relation::rule::BOUND, 1 << relation::rule::NORM);
    for (w, place) in [(ramp(), 2), (ramp(), 1), (triangle(), 0), (teams(), 5)] {
        assert!(false_score(w, place, 0, 0, bound).signs());
        for (by, off) in [(1108, -1500), (-3, 0)] {
            assert!(false_score(w, place, by, off, 0).none());
            assert!(false_score(w, place, by, off, norm).none());
            assert!(false_score(w, place, by, off, bound).signs());
        }
    }
}
