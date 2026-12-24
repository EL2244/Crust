//! Accounts and audits on small firm runs, with lies at places, tallies and accounts.
mod common;

use common::ran::*;
use mldsa::Q;
use seed_engine::firm::account::{self, Account, Record, Sheet, Unread};
use seed_engine::firm::audit;
use seed_engine::firm::mirror::Mirror;
use seed_engine::firm::{Data, Fault, fit, rule};
use seed_engine::hash;
use seed_engine::keys::{Keys, Terms};
use seed_engine::program::{Ring, members};
use seed_engine::run::Run;
use seed_engine::{Abort, Set, fp};

#[test]
fn true_accounts_clear_all() {
    for (f, online) in SETS {
        for attempts in [1, 2] {
            let p = Play::new(f, online, attempts, true, 1);
            let mut w = World::new(&p.t);
            let mut ran = run(&w.keys, &p, 0, &none).unwrap();
            assert_eq!(ran.failed, None);
            for check in 0..2 {
                ran.failed = Some(check);
                assert_eq!(accounts(&mut w, &[(&p, &ran)], None, 31, Way::True, 0), (0, 0), "{f} {online:b}");
            }
        }
    }
}

#[test]
fn a_lie_on_the_checked_attempt_names_its_sender() {
    for (f, online) in SETS {
        let p = Play::new(f, online, 1 + f % 2, true, 2);
        let (mut w, c, mut seen) = (World::new(&p.t), members(online)[1], [0; 3]);
        let mut unseen = Vec::new();
        for (r, share) in
            (1..=p.plan.rounds()).flat_map(|r| (0..if f < 3 { 4 } else { 1 }).map(move |k| (r, k)))
        {
            let told = std::cell::Cell::new(false);
            let lie = |round: usize, j: usize, m: &mut Vec<u8>, _: &mut Run| {
                if round == r && j == c && !m.is_empty() {
                    let at = share * m.len() / 4;
                    m[at] ^= 1;
                    told.set(true);
                }
            };
            match run(&w.keys, &p, r as u8, &lie) {
                Err(fault) => assert_eq!(fault, Fault::Named(1 << c)),
                Ok(ran) if ran.failed.is_none() => {
                    seen[2] += 1;
                    unseen.extend(told.get().then_some((r, share)));
                }
                Ok(ran) => {
                    let way = [Way::True, Way::Signs, Way::Bends(share), Way::Signs][(r + share) % 4];
                    let (named, late) = accounts(&mut w, &[(&p, &ran)], None, c, way, 0);
                    assert_eq!(named | late, 1 << c, "{f} {online:b} {r} {share}");
                    assert_eq!(late != 0, way == Way::True);
                    seen[(way == Way::True) as usize] += 1;
                }
            }
        }
        println!("{f} {online:b}: named, late, unseen {seen:?}");
        // Both tallies cover the first attempt, so lies on a second one wait for an audit.
        let second: &[(usize, usize)] = match online {
            0b1111 => &[(2, 2)],
            0b1101 => &[(1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 3), (4, 2), (4, 3)],
            _ => &[],
        };
        assert!(seen[0] > 0 && unseen == second);
    }
}

#[test]
fn audits_find_lies_in_closed_runs() {
    for (f, online) in SETS {
        let count = if online.count_ones() as usize > 3 * f { 1 } else { 2 + 3 * (f == 1) as usize };
        let plays: Vec<_> = (0..count).map(|i| Play::new(f, online, 1, false, 10 + i as u8)).collect();
        let (mut w, c) = (World::new(&plays[0].t), members(online)[2]);
        let last = plays[0].plan.rounds();
        let (mark, first) = (flip(last, c), flip(1, c));
        for case in 0..3 {
            let mut lies: Vec<Lie> = vec![&none; count];
            if case == 1 {
                lies[count - 1] = &mark;
            }
            if case == 2 && count == 1 {
                continue;
            }
            let (rans, audit) = audited(&w, &plays, &lies, if case == 2 { &first } else { &none }, None);
            assert_eq!(audit.1.failed.is_some(), case > 0);
            let runs: Vec<_> = plays.iter().zip(&rans).collect();
            let want = if case > 0 { 1 << c } else { 0 };
            assert_eq!(
                accounts(&mut w, &runs, Some(&audit), if case > 0 { c } else { 31 }, Way::Signs, 0),
                (want, 0)
            );
        }
    }
}

fn plain(t: &Terms, keys: Option<&Keys>, j: usize, x: u32, rules: u64) -> Sheet {
    let mut out = Sheet::new(t, j, keys).without(rules, None);
    out.plain(Ring::Residue, 1, &Data::Residues(vec![x])).unwrap();
    out
}

/// An account of holder 0 on the row x - claim, with the values of the other holders.
fn one_row(w: &mut World, x: &Item, claim: u32, rules: u64, by: usize) -> Result<Vec<Vec<u8>>, Abort> {
    let t = w.keys[0].terms;
    let (own, shadow) = (plain(&t, Some(&w.keys[0]), 0, x.points[0][0], rule::TRUE_ROWS), |r| {
        plain(&t, None, 0, Q - claim, r)
    });
    let message = account::prove(&mut w.signers[by], &w.keys[0], &KID, b"row", own, shadow(0))?;
    let mut tail = match account::summarize(&w.roster, &KID, b"row", shadow(0), &message) {
        Ok(held) => held.tail,
        Err(_) => {
            let own = plain(&t, Some(&w.keys[0]), 0, x.points[0][0], rule::TRUE_ROWS);
            let good = account::prove(&mut w.signers[0], &w.keys[0], &KID, b"row", own, shadow(0))?;
            account::summarize(&w.roster, &KID, b"row", shadow(0), &good).unwrap().tail
        }
    };
    let end = tail.len() - message.len();
    tail[end..].copy_from_slice(&message);
    (1..t.n)
        .map(|l| {
            account::answer(
                &w.roster,
                &w.keys[l],
                &KID,
                b"row",
                &tail,
                plain(&t, Some(&w.keys[l]), 0, x.points[l][0], rules),
            )
        })
        .collect()
}

#[test]
fn the_veil_and_the_signature_hide_a_live_wire() {
    let p = Play::new(1, 15, 1, true, 3);
    let (mut w, x) = (World::new(&p.t), p.items.last().unwrap());
    // Without the veil, the differences of the values of one account follow the points of the wire.
    let shows = |w: &mut World, rules| {
        let all = one_row(w, x, 5, rules, 0).unwrap();
        let points: Vec<_> = all.iter().map(|b| seed_engine::wire::take_f(b).unwrap()).collect();
        let step = |a: u32, b: u32| seed_engine::fq::F::embed((a + Q - b) % Q);
        let (d, e) = (points[0].minus(&points[1]), points[1].minus(&points[2]));
        let at = |l: usize| x.points[l][0];
        d.times(&step(at(2), at(3))) == e.times(&step(at(1), at(2))) && {
            let again = one_row(w, x, 5, rules, 0).unwrap();
            let zero = fit::read(
                &p.t,
                Ring::F,
                1,
                0b1110,
                &points.iter().map(|x| Data::F(vec![*x])).collect::<Vec<_>>(),
                fit::At::Holder(0),
            );
            // The weight is the value at the prover over its known row, and it gives the slope of the wire.
            let weight = zero.f()[0].scale(seed_engine::fq::inverse((at(0) + Q - 5) % Q));
            again == all && d == weight.times(&step(at(1), at(2)))
        }
    };
    assert!(!shows(&mut w, 0) && shows(&mut w, rule::VEIL));
    assert_eq!(one_row(&mut w, x, 5, 0, 1).err(), Some(Abort::Test));
    assert!(one_row(&mut w, x, 5, rule::SIGNED, 1).is_ok());
}

#[test]
fn rules_of_the_account() {
    let (f, online) = (1, 0b1111);
    let p = Play::new(f, online, 1, true, 4);
    let mut w = World::new(&p.t);
    // theta after x: a false row in K alone, with x fitted to theta.
    let ran = run(&w.keys, &p, 0, &flip(3, 1)).unwrap();
    assert_eq!(ran.failed, Some(1));
    for (rules, named) in [(0, 2), (rule::THETA, 0)] {
        assert_eq!(accounts(&mut w, &[(&p, &ran)], None, 1, Way::Bends(4), rules), (named, 0));
    }
    // Tallies in accounts: true messages at all places, and a false term in the tally.
    let low = p.items.last().unwrap().wire;
    let term = |r: usize, j: usize, _: &mut Vec<u8>, run: &mut Run| {
        if let (5, 1, Data::Residues(x)) = (r, j, run.points_mut(low)) {
            x[0] = (x[0] + 1) % Q;
        }
    };
    let ran = run(&w.keys, &p, 1, &term).unwrap();
    assert_eq!(ran.failed, Some(1));
    for (rules, named) in [(0, 2), (rule::TALLY_ROWS, 0)] {
        assert_eq!(accounts(&mut w, &[(&p, &ran)], None, 1, Way::Signs, rules), (named, 0));
    }
    // Values that fit: f + 1 of them can frame the prover, and 2f + 1 cannot.
    let x = p.items.last().unwrap();
    let mut all = one_row(&mut w, x, x.points[0][0], 0, 0).unwrap();
    all[0][0] ^= 1;
    let points: Vec<_> = all.iter().map(|b| Data::F(vec![seed_engine::wire::take_f(b).unwrap()])).collect();
    assert!(
        fit::read(&p.t, Ring::F, 1, 0b110, &points[..2], fit::At::Holder(0)).f()[0] != Default::default()
    );
    let held = Account { j: 0, rings: vec![Ring::F], summary: [0; 64], tail: vec![] };
    let list: Vec<_> = all.iter().enumerate().map(|(i, b)| (i + 1, b.clone())).collect();
    assert_eq!(account::decide(&p.t, &held, &list), account::Decision { cleared: Some(true), named: 2 });
    assert_eq!(account::decide(&p.t, &held, &list[..2]).cleared, None);
    assert_eq!(account::decide(&p.t, &held, &[list[1].clone(), list[2].clone(), (1, Vec::new())]).named, 2);
}

#[test]
fn a_statement_holds_only_what_was_sent() {
    let p = Play::new(1, 0b1111, 1, true, 5);
    let mut w = World::new(&p.t);
    let commit = p.plan.commit(p.checks[0]);
    for done in [commit - 1, commit, commit + 1] {
        let ran = upto(&w.keys, &p, 0, done, &none).unwrap();
        assert_eq!(sheet(&w.keys, &[(&p, &ran)], None, 0, Role::Own, 0).is_ok(), done > commit);
    }
    // A false row, other rows than the signed ones, another case, another prover and changed tails.
    let (ran, other) = (run(&w.keys, &p, 0, &flip(1, 0)).unwrap(), run(&w.keys, &p, 1, &none).unwrap());
    let World { keys, signers, roster } = &mut w;
    let at = |ran, j, role| sheet(keys, &[(&p, ran)], None, j, role, 0).unwrap();
    let false_row = account::prove(
        &mut signers[0],
        &keys[0],
        &KID,
        b"c",
        at(&ran, 0, Role::Holder(0)),
        at(&ran, 0, Role::Kept),
    );
    assert_eq!(false_row.err(), Some(Abort::Test));
    let message = account::prove(
        &mut signers[2],
        &keys[2],
        &KID,
        b"c",
        at(&ran, 2, Role::Holder(2)),
        at(&ran, 2, Role::Own),
    )
    .unwrap();
    let held = account::summarize(roster, &KID, b"c", at(&ran, 2, Role::Kept), &message).unwrap();
    assert_eq!(account::rings(&held.tail), Ok(held.rings.clone()));
    let answer =
        |case: &[u8], tail: &[u8], sheet| account::answer(roster, &keys[1], &KID, case, tail, sheet).err();
    assert_eq!(answer(b"c", &held.tail, at(&ran, 2, Role::Holder(1))), None);
    assert_eq!(answer(b"c", &held.tail, at(&other, 2, Role::Holder(1))), Some(Abort::Order));
    assert_eq!(answer(b"c", &held.tail, at(&ran, 3, Role::Holder(1))), Some(Abort::Order));
    assert_eq!(answer(b"c", &held.tail, at(&ran, 2, Role::Holder(2))), Some(Abort::Order));
    let on_self = account::answer(roster, &keys[2], &KID, b"c", &held.tail, at(&ran, 2, Role::Holder(2)));
    assert_eq!(on_self, Err(Abort::Order));
    let (own, shadow) = (at(&ran, 2, Role::Holder(2)), at(&ran, 2, Role::Own));
    assert_eq!(account::prove(&mut signers[2], &keys[1], &KID, b"c", own, shadow), Err(Abort::Order));
    assert_eq!(answer(b"d", &held.tail, at(&ran, 2, Role::Holder(1))), Some(Abort::Test));
    for i in (0..held.tail.len()).step_by(37) {
        let mut tail = held.tail.clone();
        tail[i] ^= 4;
        assert!(answer(b"c", &tail, at(&ran, 2, Role::Holder(1))).is_some());
        assert!(answer(b"c", &tail[..i], at(&ran, 2, Role::Holder(1))).is_some());
    }
    for i in (0..message.len()).step_by(53) {
        let mut bent = message.clone();
        bent[i] ^= 1;
        let end = account::summarize(roster, &KID, b"c", at(&ran, 2, Role::Kept), &bent).err();
        assert!(matches!(end, Some(Fault::Late(4) | Fault::Named(4))));
        let end = account::summarize(roster, &KID, b"c", at(&ran, 2, Role::Kept), &message[..i]).err();
        assert_eq!(end, Some(Fault::Named(4)));
    }
}

/// If one summary serves two sets of rows, the veil cancels and a form in live wires shows.
#[test]
fn the_case_must_fix_all_rows() {
    let p = Play::new(1, 15, 1, true, 6);
    let (mut w, x) = (World::new(&p.t), p.items.last().unwrap());
    let t = p.t;
    let own = plain(&t, Some(&w.keys[0]), 0, x.points[0][0], 0);
    let shadow = || plain(&t, None, 0, Q - x.points[0][0], 0);
    let message = account::prove(&mut w.signers[0], &w.keys[0], &KID, b"lane 0", own, shadow()).unwrap();
    let tail = account::summarize(&w.roster, &KID, b"lane 0", shadow(), &message).unwrap().tail;
    let ask = |case: &[u8], l: usize, lane: usize| {
        let value = account::answer(
            &w.roster,
            &w.keys[l],
            &KID,
            case,
            &tail,
            plain(&t, Some(&w.keys[l]), 0, x.points[l][lane], 0),
        );
        value.map(|b| seed_engine::wire::take_f(&b).unwrap())
    };
    assert!(ask(b"lane 1", 1, 1).is_err());
    let gap = |l: usize| ask(b"lane 0", l, 0).unwrap().minus(&ask(b"lane 0", l, 1).unwrap());
    let true_gap = |l: usize| (x.points[l][0] + Q - x.points[l][1]) % Q;
    assert!(gap(1).scale(true_gap(2)) == gap(2).scale(true_gap(1)));
}

#[test]
fn mirrors_and_words_of_a_batch() {
    use common::firm::{Batch, Moves, batch, crews, some, terms};
    for (f, count) in [(1, 3), (1, 4), (2, 6)] {
        let t = terms(f);
        let (mut w, set) = (World::new(&t), some(&t, count));
        let play = Batch::new(&t, set, 100);
        let moves =
            Moves { rules: 0, alter: &mut |_, _, _| {}, sent: &mut |_, _, _| {}, lie: &mut |_, _, _| {} };
        let end = batch(&w.keys, &crews(&w.keys, set), &play, 0, moves);
        let rid = end.runs[0].rid();
        let wanted: Vec<_> =
            play.cells.iter().flat_map(|c| c.z.clone()).chain(play.dots.iter().map(|d| d.2)).collect();
        let mut shadow = Mirror::of_relay(&end.relay);
        assert!(
            shadow.form(None, &[], &wanted) && !Mirror::holder(play.plan.clone()).form(None, &[], &wanted)
        );
        let holders: Vec<_> = w
            .keys
            .iter()
            .map(|k| {
                let mut m = Mirror::holder(play.plan.clone());
                assert!(m.form(Some(k), &[rid], &wanted) && !m.form(Some(k), &[rid], &[play.gate.side]));
                m
            })
            .collect();
        for c in &play.cells {
            let (z, q) = (c.z[0], if c.ring == Ring::Short { fp::MOD } else { Q });
            let whole = |l: usize| match c.ring {
                Ring::Bit => {
                    Data::Words(holders[l].bits(z).iter().zip(shadow.bits(z)).map(|(a, b)| a ^ b).collect())
                }
                _ => Data::Residues(
                    holders[l].residues(z).iter().zip(shadow.residues(z)).map(|(a, b)| (a + b) % q).collect(),
                ),
            };
            let all: Vec<_> = (0..t.n).map(whole).collect();
            assert!(fit::fits(&t, c.ring, play.plan.count(z), (1 << t.n) - 1, &all));
            for &j in &end.ids {
                assert!(all[j].words() == end.run(j).bits(z) && all[j].residues() == end.run(j).residues(z));
            }
        }
        for (j, bent) in [(end.ids[0], false), (end.ids[1], true)] {
            let mut claim = seed_engine::k::K::decode(&end.relay.message(0, j)[..32]);
            claim.0[0] ^= bent as u64;
            let row = |keys, claim: Option<&Data>| {
                let mut out = Sheet::new(&t, j, keys).without(rule::TRUE_ROWS, None);
                out.word(keys, (&rid, 0, &rid), (set, &[Ring::K], Ring::K), claim).unwrap();
                out
            };
            let claim = Data::K(vec![claim]);
            let message = account::prove(
                &mut w.signers[j],
                &w.keys[j],
                &KID,
                b"join",
                row(Some(&w.keys[j]), None),
                row(None, Some(&claim)),
            );
            let held =
                account::summarize(&w.roster, &KID, b"join", row(None, Some(&claim)), &message.unwrap())
                    .unwrap();
            let others = (0..t.n).filter(|&l| l != j);
            let all: Vec<_> = others
                .map(|l| {
                    (
                        l,
                        account::answer(
                            &w.roster,
                            &w.keys[l],
                            &KID,
                            b"join",
                            &held.tail,
                            row(Some(&w.keys[l]), None),
                        )
                        .unwrap(),
                    )
                })
                .collect();
            let end = account::decide(&t, &held, &all);
            assert_eq!(end, account::Decision { cleared: Some(!bent), named: (bent as Set) << j });
        }
    }
}

/// The weights of a joined audit read the last digests of all attempts. If a cheater knows them before it lies, false
/// values of Shift cancel.
#[test]
fn the_name_of_a_joined_audit_reads_all_runs() {
    const P: u32 = fp::MOD;
    let (online, c) = (0b1101, 2);
    let plays: Vec<_> = (0..5).map(|i| Play::new(1, online, 1, false, 20 + i)).collect();
    let w = World::new(&plays[0].t);
    let honest: Vec<Lie> = vec![&none; 5];
    let g = audited(&w, &plays, &honest, &none, None).1.1.relay.views()[0];
    // Slot by slot and run by run, Fetch has three groups and Shift three.
    let mut weights = vec![0; 26 * 60];
    fp::residues(&mut hash::oracle("seed-engine/firm-coins", &[&g, &[0, 0], &[2]]), &mut weights);
    let column = |k: usize| &weights[26 * (6 * (k / 3) + 3 + k % 3)..][..26];
    let mut rows: Vec<Vec<u32>> = (0..26).map(|i| (0..27).map(|k| column(k)[i]).collect()).collect();
    for i in 0..26 {
        let at = (i..26).find(|&r| rows[r][i] != 0).unwrap();
        rows.swap(i, at);
        let (over, pivot) = (fp::inverse(rows[i][i]), rows[i].clone());
        for (r, row) in rows.iter_mut().enumerate() {
            let by = if r == i { fp::sub(1, over) } else { fp::mul(row[i], over) };
            row.iter_mut().zip(&pivot).for_each(|(x, y)| *x = fp::sub(*x, fp::mul(by, *y)));
        }
    }
    let gap = |k: usize| if k < 26 { P - rows[k][26] } else { (k == 26) as u32 };
    let lies: Vec<_> = (0..5)
        .map(|run| {
            move |r: usize, j: usize, m: &mut Vec<u8>, _: &mut Run| {
                for slot in 0..if r == 3 && j == c { 2 } else { 0 } {
                    let old = fp::take(&m[4 * slot..4 * slot + 4], 3).unwrap();
                    let new: Vec<_> = (0..3).map(|l| (old[l] + gap(3 * (5 * slot + run) + l)) % P).collect();
                    let mut b = Vec::new();
                    seed_engine::wire::put_values(&mut b, &new, 10);
                    m[4 * slot..4 * slot + 4].copy_from_slice(&b);
                }
            }
        })
        .collect();
    let lies: Vec<Lie> = lies.iter().map(|x| x as Lie).collect();
    assert!(audited(&w, &plays, &lies, &none, None).1.1.failed.is_some());
    assert!(audited(&w, &plays, &lies, &none, Some(g)).1.1.failed.is_none());
}

#[test]
fn the_name_of_an_audit_reads_each_digest() {
    let list: Vec<_> = (0..5u8).map(|i| ([i; 64], i as u16, [9; 64])).collect();
    let name = audit::name(&KID, &list).unwrap();
    for i in 0..list.len() {
        let mut other = list.clone();
        other[i].2[63] ^= 1;
        assert_ne!(audit::name(&KID, &other).unwrap(), name);
        // An attempt that stands twice is refused at any two places, also under another digest.
        for k in 0..i {
            (other[i].0, other[i].1) = (list[k].0, list[k].1);
            assert!(audit::name(&KID, &other).is_err());
        }
    }
}

#[test]
fn one_mirror_serves_all_provers_and_bears_any_record() {
    let p = Play::new(2, 0b1101111, 1, true, 7);
    let mut w = World::new(&p.t);
    let ran = run(&w.keys, &p, 0, &flip(2, 1)).unwrap();
    let (runs, record) = ([(&p, &ran)], Record::of_relay(&ran.relay, p.plan.commit(p.checks[0])).unwrap());
    let mut mirror = p.fill(Mirror::holder(p.plan.clone()), Some(4));
    mirror.serve(p.online);
    for j in [0, 3, 0] {
        let (own, shadow) = (
            sheet(&w.keys, &runs, None, j, Role::Holder(j), 0),
            sheet(&w.keys, &runs, None, j, Role::Own, 0),
        );
        let message =
            account::prove(&mut w.signers[j], &w.keys[j], &KID, b"a case", own.unwrap(), shadow.unwrap())
                .unwrap();
        let kept = sheet(&w.keys, &runs, None, j, Role::Kept, 0).unwrap();
        let held = account::summarize(&w.roster, &KID, b"a case", kept, &message).unwrap();
        let mut shared = Sheet::new(&p.t, j, Some(&w.keys[4]));
        let mut on = |keys| shared.check(keys, &mut mirror, (&p.names, &record), &Unread, p.checks[0]);
        assert!(on(None) == Err(Abort::Order) && on(Some(&w.keys[1])) == Err(Abort::Order));
        on(Some(&w.keys[4])).unwrap();
        let other = sheet(&w.keys, &runs, None, j, Role::Holder(4), 0).unwrap();
        let wrong = account::answer(&w.roster, &w.keys[1], &KID, b"a case", &held.tail, other);
        assert_eq!(wrong, Err(Abort::Order));
        let value = account::answer(&w.roster, &w.keys[4], &KID, b"a case", &held.tail, shared).unwrap();
        assert!(answers(&w, &runs, None, &held, 31, 0).0.contains(&(4, value)));
    }
    let bytes = record.encode();
    let (views, opened) = (record.views.len(), bytes.len() - 4 - 64 * record.views.len());
    for (count, len, fill) in [
        (1, 0, 0),
        (views - 1, opened, 0),
        (views, opened - 1, 0),
        (views, opened, 255),
        (views + 9, opened, 0),
    ] {
        let head = [count as u8, 0, len as u8, (len >> 8) as u8];
        let bent = Record::decode(&[&head[..], &vec![7; 64 * count], &vec![fill; len]].concat()).unwrap().0;
        let (a, b) = (Some(&w.keys[4]), Some(&w.keys[0]));
        let checked = Sheet::new(&p.t, 0, a).check(a, &mut mirror, (&p.names, &bent), &Unread, p.checks[0]);
        assert_eq!(checked.is_ok(), count > views);
        assert!(Sheet::new(&p.t, 4, b).closed(b, &mut mirror, (&[], &bent), &Unread, 0).is_err());
    }
    assert!((0..bytes.len()).all(|i| Record::decode(&bytes[..i]).is_err()));
    let (closed, audit) = (|done, attempt| (&p.plan, done, attempt), |list: &[_]| audit_of(&p.plan, list));
    assert!(audit(&[closed(3, 0)]).is_ok() && audit(&[closed(3, 1)]).is_err());
    assert!(audit(&[]).is_err() && audit(&[closed(3, 0); 6]).is_err() && audit(&[closed(3, 0); 5]).is_ok());
    assert!(audit(&[closed(p.plan.rounds(), 0)]).is_err() && audit(&[closed(3, 1), closed(3, 0)]).is_err());
}

#[test]
fn a_judge_takes_the_certificate_of_a_false_account_only() {
    use seed_engine::firm::{certificate, spot::Signed};
    let p = Play::new(1, 15, 1, true, 3);
    let (mut w, x) = (World::new(&p.t), p.items.last().unwrap());
    for (claim, off, named) in [(x.points[0][0], 9, None), (5, 9, Some(1)), (x.points[0][0], 2, Some(4))] {
        let own = plain(&p.t, Some(&w.keys[0]), 0, x.points[0][0], rule::TRUE_ROWS);
        let shadow = || plain(&p.t, None, 0, Q - claim, 0);
        let message = account::prove(&mut w.signers[0], &w.keys[0], &KID, b"row", own, shadow()).unwrap();
        let held = account::summarize(&w.roster, &KID, b"row", shadow(), &message).unwrap();
        let mut entry = |by: usize| {
            let sheet = plain(&p.t, Some(&w.keys[by]), 0, (x.points[by][0] + (by == off) as u32) % Q, 0);
            let values = account::answer(&w.roster, &w.keys[by], &KID, b"row", &held.tail, sheet).unwrap();
            let signature =
                certificate::sign_value(&mut w.signers[by], &KID, &held.summary, &held.rings, &values);
            Signed { by, values, signature }
        };
        let (list, signature) = ([entry(1), entry(2), entry(3)], &held.tail[held.tail.len() - 4627..]);
        let c = certificate::of_account(0, &held.summary, signature, &held.rings, &list);
        assert_eq!(certificate::judge(&p.t, &w.keys[0].name, &w.roster, &c).ok(), named);
    }
}
