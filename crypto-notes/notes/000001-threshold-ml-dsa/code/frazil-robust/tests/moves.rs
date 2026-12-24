//! Moves that begin ahead of the message or at a Show and end in c s_1. Each fails under all rules, and works once
//! its rule is left out.
#![cfg(feature = "lab")]
mod common;

use common::World;
use common::play::{Play, stock, times};
use frazil_robust::ahead::{Ahead, Stage};
use frazil_robust::audit::Opening;
use frazil_robust::commit::{self, At};
use frazil_robust::ideal::Public;
use frazil_robust::items::Order;
use frazil_robust::letter::{CLOSE, SHOW};
use frazil_robust::rule::{AUDIT_VIEW, SHOWING};
use frazil_robust::watch::{self, Next, Watch};
use harness::seed::Seeds;
use mldsa::ring;
use seed_engine::firm::Data;
use seed_engine::firm::fit::{self, read};
use seed_engine::firm::rule::COMMIT;
use seed_engine::name::Salt;
use seed_engine::program::Ring;
use seed_engine::relay::Relay;
use seed_engine::rule::CHECKS;
use seed_engine::run::{Run, firm::Phase};
use seed_engine::{hash, wire};

const S: u32 = 0b111;
const ATTEMPTS: usize = 6;
type Sent = Vec<Option<Vec<u8>>>;

/// The root of the run's tally under the view of one holder, where reveals that came early stand for their commits.
fn root(run: &Run, commits: &Sent, early: &Sent) -> [u8; 64] {
    let (name, view) =
        (hash::digest("seed-engine/firm-tally", &[&run.views()[0], &[0; 4]]), &run.views()[run.done()]);
    let one = |j: usize| match &early[j] {
        Some(entry) => hash::digest("seed-engine/firm-commit", &[&name, view, &[j as u8], entry]),
        None => *commits[j].as_ref().unwrap().last_chunk().unwrap(),
    };
    let all: Vec<_> = (0..4).map(one).collect();
    hash::digest("seed-engine/firm-root", &[&name, view, all.as_flattened()])
}

/// A list of three entries that cancels this entry of 256 values and a salt, and that no root holds.
fn around(entry: &[u8]) -> Vec<u8> {
    let (values, mut out) = (wire::take_values(&entry[..entry.len() - 32], 256, 17).unwrap(), Vec::new());
    wire::put_values(&mut out, &Vec::from_iter(values.iter().map(|x| x.wrapping_neg() % (1 << 17))), 17);
    out.resize(3 * entry.len(), 0);
    out
}

/// A batch in which the coordinator names all attempts to holder 3 for the audit and none to the others, and forms
/// roots and lists of the run's tally itself, from the entries that were sent or made up. It gives the states, the points of mu that holder 0 holds, and what each
/// holder sends at its pass.
fn split(w: &mut World, run: u8, made_up: bool) -> (Vec<Ahead>, Vec<Vec<u32>>, Sent) {
    let (group, terms) = (w.parties[0].group().clone(), w.parties[0].inside().0.keys.terms);
    let salts: Vec<_> =
        w.parties.iter_mut().map(|p| Salt::draw(&p.inside().0.keys, &group.kid, &[run; 64])).collect();
    let order = Order { attempts: ATTEMPTS, kits: ATTEMPTS, coins: 1, short: true, late: [0; 32] };
    let bytes: Vec<_> = salts.iter().map(Salt::bytes).collect();
    let (mut watch, request) = Watch::new((&group, &terms), (15, &bytes), (&order, 1), &[run; 32]).unwrap();
    let join = |(p, salt): (&mut frazil_robust::Party, _)| {
        let (ahead, message) = Ahead::join(p.inside().0, salt, &request).unwrap();
        (ahead, Some(message))
    };
    let (mut all, mut got): (Vec<_>, Sent) = w.parties.iter_mut().zip(salts).map(join).unzip();
    let (mut own, last) = (Vec::new(), |r: &Relay| r.views().len() == r.plan().rounds());
    loop {
        let ends = matches!(&watch.stage, watch::Stage::Run(r, _) if last(r));
        let mut bodies: Vec<Vec<u8>> = if ends {
            let from = |v, j: usize| got[j].clone().filter(|_| j != v).unwrap_or_default();
            let list = |v| (0..4).flat_map(|j| from(v, j)).collect();
            (0..4).map(|v| if made_up { around(&from(4, v)) } else { list(v) }).collect()
        } else {
            let Next::Send(_, _, bodies) = watch.round((&group, &w.parties[0].inside().0.roster), 15, &got)
            else {
                panic!("the batch ends before the last step of the tally");
            };
            bodies
        };
        if matches!(&watch.stage, watch::Stage::Run(r, _) if r.views().len() == 2) {
            (0..4)
                .for_each(|j| *bodies[j].last_mut().unwrap() = if j == 3 { (1 << ATTEMPTS) - 1 } else { 0 });
            own = all[0].nonces.iter().flatten().map(|n| n.drawn.mask.clone()).collect();
        }
        let before = std::mem::replace(&mut got, vec![None; 4]);
        for j in 0..4 {
            if let Stage::Run(run, _) = &all[j].stage
                && run.done() + 2 == run.plan().rounds()
            {
                *bodies[j].last_chunk_mut().unwrap() = root(run, &before, &got);
            }
            let (h, stock) = w.parties[j].inside();
            got[j] = all[j].step(h, stock, &bodies[j % bodies.len()]).ok();
        }
        if ends {
            return (all, own, got);
        }
    }
}

/// Whether a list of holders 0, 1 and 2 opens an attempt whose mu holder 3 has shown to the cheater 0.
fn audited_and_signed((rules, made_up): ((u64, u64), bool)) -> bool {
    let mut w = World::dealt(1, Seeds::Run(4), false);
    w.parties.iter_mut().for_each(|p| p.leave_out(rules));
    let (p, group, terms) = (w.p, w.parties[0].group().clone(), w.parties[0].inside().0.keys.terms);
    (1..4).any(|run| {
        let (mut all, own, got) = split(&mut w, run, made_up);
        if rules == (0, 0) {
            // The test of the tally fails at each holder, which sends nothing and holds no attempt.
            let closed = |a: &Ahead| matches!(&a.stage, Stage::Run(r, _) if r.phase() == Phase::Closed);
            assert!(all.iter().all(closed) && got.iter().flatten().all(Vec::is_empty));
            assert!(w.parties.iter().all(|p| p.held()[0] == 0));
            return false;
        }
        let got: Vec<_> = got.into_iter().flatten().collect();
        // The openings of holder 3 give its Commits, so the coordinator holds e and w of each attempt.
        let (source, mut shown, mut answers) = (all[0].source.clone(), vec![None; ATTEMPTS], Vec::new());
        for (j, sent) in got.iter().enumerate() {
            let (mut from, mut leaves, mut out) = (0, Vec::new(), Vec::new());
            for at in (0..ATTEMPTS).map(|a| At::new(&p, &source, a)).filter(|at| at.sends(1, j)) {
                let len = if j == 3 { Opening::bytes(&p, &at, j) } else { 32 + at.bytes(&p, j) };
                let mut part = sent[from..from + len].to_vec();
                if j == 3 {
                    let x = Opening::take(&p, &at, j, &part).unwrap();
                    let again = at.form(&group, j, (&x.centres[0], &x.centres[1], &x.mask), &x.keys);
                    (part, shown[at.index]) = ([&x.salt[..], &again].concat(), Some(x.mask));
                }
                leaves.push(at.leaf(j, &part[..32], &part[32..]));
                out.extend(part);
                from += len;
            }
            answers.push([&commit::root(&source.rid, j, &leaves)[..], &out].concat());
        }
        let held = w.parties[0].inside().1.0.last().unwrap();
        let told = Public {
            source,
            digest: all[0].digest,
            last: all[0].last,
            audited: Vec::new(),
            shown: held.attempts.iter().flatten().map(|x| x.data.shown.clone()).collect(),
            kits: held.kits.iter().flatten().map(|x| x.0.told).collect(),
        };
        w.coordinator.dealt(&told, &answers);
        let ([attempts, kits, coins], mut take) =
            ([0, 1, 2].map(|kind| w.coordinator.take(kind)), Vec::new());
        for a in &attempts {
            let values: Vec<_> = w.coordinator.kept(a).unwrap().w.iter().map(|x| *x as u32).collect();
            wire::put_values(&mut take, &values, 14);
        }
        (0..3).for_each(|j| all[j].take(w.parties[j].inside().1, &take).unwrap());
        let positions: Vec<_> = attempts.into_iter().filter(|a| shown[a.index].is_some()).zip(kits).collect();
        let x = Play::new(&w, S, b"m", coins[0], &positions).all(&mut w).unwrap();
        x.passed().is_some_and(|i| {
            let a = positions[i].0.index;
            let points = [own[a].clone(), shown[a].take().unwrap()].map(Data::Residues);
            let mu = read(&terms, Ring::Residue, 1280, 0b1001, &points, fit::At::Slot(0));
            less(&bare(&w, &x, i), mu.residues()) == times(&w, x.c(i))
        })
    })
}

fn less(a: &[u32], b: &[u32]) -> Vec<u32> {
    a.iter().zip(b).map(|(a, b)| ring::sub(*a, *b)).collect()
}

/// mu + c s_1 at a position that has passed.
fn bare(w: &World, x: &Play, i: usize) -> Vec<u32> {
    less(x.opened[i].z.as_ref().unwrap(), &w.coordinator.kept(&x.positions[i].0).unwrap().e)
}

/// Whether two lists have opened one nonce under two challenges, so that their responses differ by (c - c') s_1.
fn twice(w: &World, first: &(Vec<u32>, Vec<i64>), y: &Play) -> bool {
    let c: Vec<_> = first.1.iter().zip(y.c(0)).map(|(a, b)| a - b).collect();
    y.passed() == Some(0) && c != [0; 256] && less(&first.0, &bare(w, y, 0)) == times(w, &c)
}

#[test]
fn an_attempt_is_audited_and_signed_without_the_set_in_the_chain_or_without_the_tally() {
    let plays = [(0, 0), (AUDIT_VIEW, 0), (0, CHECKS)].map(|rules| audited_and_signed((rules, false)));
    assert_eq!(plays, [false, true, true]);
}

#[test]
fn an_attempt_is_audited_and_signed_on_made_up_lists_without_the_root_of_the_tally() {
    assert_eq!([(0, 0), (0, COMMIT)].map(|rules| audited_and_signed((rules, true))), [false, true]);
}

/// After a refusal at position 0 and a pass at position 1, a Show at position 0 with the key of the refusal frees the
/// attempt that has opened.
fn reclaimed(rules: u64) -> bool {
    let mut w = World::dealt(1, Seeds::Run(9), true).small(40);
    w.coins = 60;
    w.parties.iter_mut().for_each(|p| p.leave_out((rules, 0)));
    (0..4).any(|_| {
        let [attempts, mut kits, mut coins] = stock(&mut w);
        attempts.as_chunks::<2>().0.iter().take(12).any(|two| {
            let positions: Vec<_> = two.iter().map(|a| (*a, kits.pop().unwrap())).collect();
            let x = Play::new(&w, S, b"m", coins.pop().unwrap(), &positions).all(&mut w).unwrap();
            let kind = if x.passed() == Some(1) { SHOW } else { CLOSE };
            let letter = |j| if kind == SHOW { x.show(SHOW, 0, j, &[]) } else { x.part(CLOSE, &[]) };
            (0..3).for_each(|j| drop(w.parties[j].take(None, &letter(j))));
            kind == SHOW && {
                let (first, again) = ((bare(&w, &x, 1), x.c(1).to_vec()), [(two[1], kits.pop().unwrap())]);
                let y = Play::new(&w, S, b"other", coins.pop().unwrap(), &again).all(&mut w);
                y.is_ok_and(|y| twice(&w, &first, &y))
            }
        })
    })
}

#[test]
fn a_show_on_a_refused_position_frees_an_opened_attempt_if_its_key_is_not_tested() {
    assert_eq!([0, SHOWING].map(reclaimed), [false, true]);
}
