//! Moves of Table 3 of proofs/exact-robust.md that fail under all rules and work with one left out.
mod common;

use common::dead::{At, Cheat, End, Group, More, Play, play};
use common::firm::{Attempt, Batch, Moves, coins, crews, request, terms};
use common::moves::SEEDS;
use common::{KID, dealt, ran};
use mldsa::ring;
use seed_engine::firm::dispute::{Basic, Held, Outer, Read};
use seed_engine::firm::spot::{self, Class, Signed, Spot};
use seed_engine::firm::tally::{self, Birth};
use seed_engine::firm::{Data, Fault, fit, rule};
use seed_engine::k::K;
use seed_engine::program::{Ring, Wire};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::run::firm::Phase;
use seed_engine::{Abort, Set, fq, name};

fn quiet<'a>(who: Set, rules: u64) -> Cheat<'a> {
    let (alter, sent) = (
        Box::leak(Box::new(|_, _, _: &mut Run| {})),
        Box::leak(Box::new(|_, _, _: &mut Run, _: &mut Vec<u8>| {})),
    );
    let answer = Box::leak(Box::new(|_, _: &[u8], _: &mut Run, x| Some(x)));
    Cheat { who, rules, carried: 0, points: 0, alter, sent, answer }
}

fn out(end: &End) -> Set {
    match end {
        End::Out(Fault::Named(x)) | End::Accounts(_, x) => *x,
        _ => 0,
    }
}

/// Holder 2 never joins. If holder 0 shows its point on the word of holder 1, then 1 passes a forged Join, fails, opens
/// and shows a carried residue.
#[test]
fn the_word_of_join_stays_shut() {
    let t = terms(1);
    let (keys, program) = (dealt(&t, SEEDS), Play::Second(More::new(&t, 15)));
    let (all, plan) = (crews(&keys, 15), program.plan());
    for rules in [0, rule::JOIN_WORD] {
        let (salts, asked) = request(&keys, 15, 0);
        let start = |(j, salt)| {
            let rules = if j == 3 { rule::JOIN_WORD } else { rules };
            Run::start_firm_without(
                &keys[j],
                &all[j],
                salt,
                (&asked, b""),
                (plan.clone(), rules),
                &coins(j, 0),
            )
        };
        let (mut runs, commits): (Vec<_>, Vec<_>) =
            salts.into_iter().enumerate().map(|x| start(x).unwrap()).unzip();
        runs[0].take(&keys[0], &[1; 64]).unwrap();
        runs[0].send(&keys[0]).unwrap();
        assert!(runs[0].take(&keys[0], &[0; 192]).is_err() && runs[0].open_batch().is_err());
        let shown = runs[0].join_word(&keys[0], 1).unwrap_or(Data::K(vec![K::ZERO]));
        let points = [shown, runs[3].join_word(&keys[3], 1).unwrap()];
        let word = fit::read(&t, Ring::K, 1, 0b1001, &points, fit::At::Holder(1)).k()[0];
        let (mut last, zero) = (Vec::new(), [0; 64]);
        word.times(&K::embed(t.small(), t.small().lagrange(15, 1))).encode(&mut last);
        last.resize(64, 0);
        let from =
            [(0, &zero[..], true), (1, &commits[1][..], false), (2, &zero[..], true), (3, &last[..], true)];
        let (run, at) = (&mut runs[1], At(&program, 1, 0));
        run.take(&keys[1], &tally::root_of_join(&Birth::of(&asked, b"").rid(), &from)).unwrap();
        run.send(&keys[1]).unwrap();
        let mut reply = [&zero[..], &zero, &last].concat();
        for r in 1..=plan.rounds() {
            if run.take(&keys[1], &reply).is_ok() {
                program.before(&at, run);
                run.send(&keys[1]).unwrap();
                reply = vec![0; plan.replied(r, 1)];
            }
        }
        let _ = run.take(&keys[1], &reply);
        assert_eq!(run.open_batch().is_ok(), rules != 0);
        let carried = run.basic(&keys[1], &at, Basic::Carried(Ring::Residue, 3));
        assert_eq!(carried.ok().map(|x| x.residues()[0]), at.carried(3).filter(|_| rules != 0));
    }
}

/// A signing layer that also gives the two values behind carried residue 3, under the numbers 100 and 101.
struct Split<'a>(At<'a>);

impl Outer for Split<'_> {
    fn reads(&self, w: Wire, lane: usize) -> (Vec<(Read, u32)>, u32) {
        self.0.reads(w, lane)
    }
}

impl Held for Split<'_> {
    fn carried(&self, n: usize) -> Option<u32> {
        let first = 7 * (self.0.1 as u32 + 1) + 11;
        match n {
            100 => Some(first),
            101 => Some(ring::sub(self.0.carried(3)?, first)),
            _ => self.0.carried(n),
        }
    }
}

/// The residue is x + y, and the neighbouring line x + 2y is live.
#[test]
fn a_carried_residue_stays_whole() {
    let t = terms(1);
    let (g, program) = (Group::new(dealt(&t, SEEDS)), Play::Second(More::new(&t, 15)));
    let sent = &mut |step, _, _: &mut Run, m: &mut Vec<u8>| {
        m.iter_mut().take(1).for_each(|x| *x ^= (step == 3) as u8)
    };
    let mut runs =
        common::dead::batch(&g, &crews(&g.keys, 15), &program, &mut Cheat { sent, ..quiet(8, 0) }).0;
    runs[0].open_batch().unwrap();
    let row = |n| Basic::Carried(Ring::Residue, n);
    let whole = At(&program, 0, 0);
    assert!(runs[0].basic(&g.keys[0], &whole, row(3)).is_ok());
    assert_eq!(runs[0].basic(&g.keys[0], &whole, row(100)).err(), Some(Abort::Order));
    let value = |n| {
        let shown = runs[0].basic(&g.keys[0], &Split(At(&program, 0, 0)), row(n)).unwrap();
        let own = Data::Residues(vec![Split(At(&program, 3, 0)).carried(n).unwrap()]);
        fit::read(&t, Ring::Residue, 1, 0b1001, &[shown, own], fit::At::Slot(0)).residues()[0]
    };
    assert_eq!(ring::add(value(100), ring::mul(2, value(101))), ring::sub(11, 14));
}

/// A cheater moves a value of the first level, and claims the term that fits it.
#[test]
fn one_panel_ties_the_levels() {
    for (f, p) in [(1, 0b0111), (2, 0b0111111)] {
        let t = terms(f);
        let (mut g, program) = (Group::new(dealt(&t, SEEDS)), Play::First(Batch::new(&t, p, 600)));
        let (all, (commit, rings)) = (crews(&g.keys, p), program.plan().tally_of(0));
        let round = commit - 1 - rings.iter().map(|r| r.1.len()).max().unwrap();
        let at = program.plan().carried_at(program.plan().places_in(round)[0], 1).start;
        for rules in [0, rule::ONE_PANEL] {
            let sent = &mut |step, _, _: &mut Run, m: &mut Vec<u8>| {
                if step == round + 1 {
                    m[at] ^= 1;
                }
            };
            let answer = &mut |_, q: &[u8], _: &mut Run, mut x: Vec<u8>| {
                if q[0] == 1 {
                    x[32 * (rings[0].2.len() + t.slots + 2)] ^= 1;
                }
                Some(x)
            };
            let end = play(&mut g, &all, &program, Cheat { sent, answer, ..quiet(2, rules) }).end;
            assert_eq!(end, End::Out(if rules == 0 { Fault::Named(2) } else { Fault::Order }));
        }
    }
}

/// Cheaters shift their points on an own claim of holder 0 along a polynomial that is zero at f honest places.
#[test]
fn claims_fit_among_all_preparers() {
    for f in [1, 2] {
        let (t, who): (_, Set) = (terms(f), ((1 << f) - 1) << f);
        let (p, e) = ((1 << t.n) - 1, t.small());
        let (mut g, b) = (Group::new(dealt(&t, SEEDS)), Batch::new(&t, p, 100));
        let (all, c, program) = (crews(&g.keys, p), b.own.1[2], Play::First(b));
        for rules in [0, rule::FIT_ALL] {
            let alter = &mut |step, j: usize, run: &mut Run| {
                let shift = (0..f).fold(1, |x, l| e.mul(x, (j as u8 + 1) ^ (l as u8 + 1)));
                if let (3, Data::Words(x)) = (step, run.points_mut(c)) {
                    (0..e.m).for_each(|i| x[2 * i] ^= (shift as u64 >> i) & 1);
                }
            };
            let named = out(&play(&mut g, &all, &program, Cheat { alter, ..quiet(who, rules) }).end);
            assert!(if rules == 0 { named != 0 && named & !who == 0 } else { named == 1 });
        }
    }
}

/// One claim of holder 0 and a forged one open the key of an honest pair, which gives its pads in another batch.
#[test]
fn a_key_needs_two_signatures() {
    let t = terms(1);
    let (mut g, b) = (Group::new(dealt(&t, SEEDS)), Batch::new(&t, 15, 100));
    let (all, coin, program) = (crews(&g.keys, 15), b.plan.coins()[1], Play::First(Batch::new(&t, 15, 100)));
    let mut claim = |number| {
        let sent = &mut |step, m: &mut [Vec<u8>], _: &mut [Run]| {
            m[3].iter_mut().take(1).for_each(|x| *x ^= (step == 3) as u8)
        };
        let moves = Moves { rules: 0, alter: &mut |_, _, _| {}, sent, lie: &mut |_, _, _| {} };
        let run = &mut common::firm::batch(&g.keys, &all, &b, number, moves).runs[0];
        run.open_batch().unwrap();
        let n = [coin.number() as u32, 0, 3, 0, 0];
        let q: Vec<_> = [8, 0].into_iter().chain(n.iter().flat_map(|x| x.to_le_bytes())).collect();
        let x = run.claim(&g.keys[0], (&mut g.signers[0], &KID), &At(&program, 0, 0), &q).unwrap();
        let (rid, round) = (run.rid(), b.plan.round(coin));
        let view = run.views()[round - 1];
        let spot = Spot { rid, set: 3, class: Class::Bits, round, view, first: 0, count: 256, step: 1 };
        (spot, Signed { by: 0, values: x[..32].to_vec(), signature: x[32..].to_vec() })
    };
    let ((spot, one), (other, later)) = (claim(0), claim(1));
    let asked = spot.request(&[one.clone(), Signed { by: 1, values: vec![0; 32], ..one }]);
    for rules in [0, rule::TWO_SIGNATURES] {
        let points: Vec<_> =
            g.keys.iter().filter_map(|k| spot::point_without(k, &g.roster, &asked, rules).ok()).collect();
        assert_eq!(points.len(), 4 * (rules != 0) as usize);
        if rules != 0 {
            let list: Vec<_> = points.iter().map(|x| x.1.clone()).collect();
            assert_eq!(other.named((&t, &g.keys[0].name), std::slice::from_ref(&later), 15, &list), Some(0));
        }
    }
}

/// Holders 1 and 2 close after their commit and reveal for an audit. Holder 0 then takes these entries for check 1.
#[test]
fn an_audit_has_labels_of_its_own() {
    let p = ran::Play::new(1, 15, 1, true, 8);
    let (keys, g, commit) = (dealt(&p.t, SEEDS), name::run(&[0]), p.plan.commit(p.checks[0]));
    for rules in [0, rule::AUDIT_LABELS] {
        let open = |j| Run::open_firm_without(&keys[j], &g, &p.names, (p.plan.clone(), rules), &coins(j, 0));
        let round = |runs: &mut [Run], relay: &mut Relay, give: bool| {
            let send = |(j, run): (usize, &mut Run)| {
                if give {
                    ran::give(&p, run, j);
                }
                run.send(&keys[j]).unwrap()
            };
            let sent: Vec<_> = runs.iter_mut().enumerate().map(send).collect();
            let replies = relay.round_firm(&sent).unwrap();
            (0..4).for_each(|j| _ = runs[j].take(&keys[j], &replies[j]));
            sent
        };
        let played = || {
            let (mut runs, mut relay): (Vec<_>, _) =
                ((0..4).map(|j| open(j).unwrap()).collect(), Relay::open(p.plan.clone(), &g));
            (0..commit).for_each(|_| _ = round(&mut runs, &mut relay, true));
            runs
        };
        // Closed copies stand for what the cheaters send in the audit in place of 0 and 3.
        let (mut runs, mut copies) = (played(), played());
        runs[1..3].iter_mut().chain(&mut copies).for_each(Run::close);
        let audit = ran::audit_of(&p.plan, &[(&p.plan, commit, 0)]).unwrap();
        let start = |j: usize| {
            ran::opened(&audit, &keys[j], (&[4; 64], &p.names[0]), &[&copies[j]], &coins(j, 1)).unwrap()
        };
        let (mut audits, mut desk): (Vec<_>, _) = ((0..4).map(start).collect(), audit.relay(&[4; 64]));
        round(&mut audits, &mut desk, false);
        let mut entries = round(&mut audits, &mut desk, false);
        for j in 1..3 {
            entries[j] = runs[j].reveal_closed().unwrap_or(entries[j].clone());
        }
        entries[3] = runs[3].send(&keys[3]).unwrap();
        assert_eq!(runs[0].send(&keys[0]).unwrap().len(), entries[1].len());
        let passed = runs[0].take(&keys[0], &entries[1..].concat()).is_ok();
        assert_eq!((passed, runs[0].phase() == Phase::Working), (rules != 0, rules != 0));
    }
}

/// Two honest senders open u + m by weighted points with no word, and holder 0 knows its own points. If u and m lie in
/// one slot, both messages say the same. Else they give u.
#[test]
fn bare_points_read_one_slot() {
    let t = terms(1);
    let (near, far) = (Attempt::new(&t, 1, 0), Attempt::new(&t, 2, 1));
    let u = &near.last[3];
    for (m, slot) in [(&near.last[4], 0), (&far.last[3], 1)] {
        // Row j holds the factors of both values in the message of j, and the message less what holder 0 knows.
        let row = |j: usize| {
            let w = [0, slot].map(|s| fq::lagrange_at(0b110, j, s));
            let hidden = [0, slot].map(|s| fq::phi_at(1, j, s));
            let known = |k: usize, x: u32| ring::mul(ring::mul(w[k], ring::sub(1, hidden[k])), x);
            let sent = ring::add(ring::mul(w[0], u.points[j][0]), ring::mul(w[1], m.points[j][0]));
            let rest = ring::sub(sent, ring::add(known(0, u.points[0][0]), known(1, m.points[0][0])));
            [ring::mul(w[0], hidden[0]), ring::mul(w[1], hidden[1]), rest]
        };
        let (a, b) = (row(1), row(2));
        let det = ring::sub(ring::mul(a[0], b[1]), ring::mul(a[1], b[0]));
        let value = ring::mul(ring::sub(ring::mul(a[2], b[1]), ring::mul(a[1], b[2])), fq::inverse(det));
        assert_eq!((det != 0, value == u.values[0]), (slot == 1, slot == 1));
    }
}
