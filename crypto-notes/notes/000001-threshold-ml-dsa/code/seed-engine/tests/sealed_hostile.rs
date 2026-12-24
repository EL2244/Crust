//! Altered messages of the sealed form cause no panic, and no pass on two views or on false outputs under a check.
mod common;

use common::sealed::{BUILD, Case, attached, start};
use common::signer::{self, Attempt, SETTINGS, Script, names};
use common::{honest, plain, plane};
use harness::hostile::{Watch, campaign};
use harness::meter::{Meter, Phase, To, all};
use harness::seed::Seeds;
use seed_engine::keys::{Keys, Terms, sets};
use seed_engine::program::members;
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::{Abort, Set, sealed, setup};

#[global_allocator]
static WATCH: Watch = Watch;

#[test]
fn batches_refuse_or_bear_each_change() {
    [(0, 7, false), (1, 7, false), (2, 15, false), (2, 15, true)].into_iter().for_each(batches);
}

fn batches((kind, guards, lean): (usize, u32, bool)) {
    let case = Case::new(kind, None, guards, lean);
    // Replays take these seeds.
    let first = Seeds::Fixed("hostile/first");
    let end = honest(&mut Meter::new(6), &attached(&case.terms, first), &case, first, 0);
    let view = end.unwrap().relay.digest();
    let run = |m: &mut Meter, seeds: Seeds| {
        let end = plain(m, &attached(&case.terms, seeds), &case, seeds, 0)?;
        if end.ends.iter().any(Result::is_err) {
            assert!(end.ends.iter().flatten().all(|g| *g == view));
            return Err(Abort::Test);
        }
        assert!(end.ends.iter().all(|g| *g == end.ends[0]));
        case.checked(&end);
        Ok(())
    };
    campaign(|| Meter::new(6), run).assert_clean();
}

/// A run after the message, which all online parties guard. A party that sends the last place holds the true replies of
/// all earlier ones.
fn guarded(m: &mut Meter, keys: &[Keys], a: &Attempt, online: Set, flat: bool) -> Result<(), Abort> {
    let (mut script, ids, (g, item)) = (Script::new(a, online, flat, 0), members(online), names(0, 0));
    script.program.guard(online, false);
    let (mut plan, mut stage, mut replies) = (script.stage(0), 0, vec![Vec::new(); ids.len()]);
    assert_ne!(plan.sealers(1).0, 0);
    let mut runs: Vec<_> = keys.iter().map(|k| Run::open(k, &g, &[item], plan.clone()).ok()).collect();
    let mut relay = Relay::open(plan.clone(), &g);
    m.begin(Phase::Online);
    for round in 1.. {
        let grows = round > plan.rounds();
        stage += grows as usize;
        if stage == 3 {
            break;
        }
        if grows {
            plan = script.stage(stage);
            relay.grow(plan.clone())?;
        }
        let (s, plan) = (&script, &plan);
        let step = |j: usize, run: &mut Option<Run>, reply: &[u8]| {
            let run = run.as_mut().unwrap();
            if round > 1 {
                run.take(&keys[j], reply)?;
            }
            if grows {
                run.grow(&keys[j], plan.clone())?;
            }
            if stage == 2 {
                assert!((0..a.parts.len()).all(|k| {
                    run.public_bits(s.top[k]) == plane(&a.parts[k].w.values, 0)
                        && run.public_residues(s.shift[k]) == a.shifted(k)
                }));
                assert!(run.public_bits(s.others[0]) == plane(&a.marks(), 0));
                assert!(run.public_residues(s.others[1]) == a.low());
            }
            s.given.iter().filter(|g| g.2 + 1 == round).for_each(|(w, d, _)| d.give(&a.terms, run, *w, j));
            run.send(&keys[j])
        };
        let sent = all(m.round(&ids, &mut runs, To::Each(&replies), step)).map_err(|_| Abort::Test)?;
        replies = m.coordinator(|| relay.round(&sent))?;
    }
    let last = |j: usize, run: &mut Option<Run>, reply: &[u8]| run.as_mut().unwrap().take(&keys[j], reply);
    all(m.deliver(&ids, &mut runs, To::Each(&replies), last)).map(|_| ()).map_err(|_| Abort::Test)
}

#[test]
fn runs_refuse_or_bear_each_change() {
    for (n, f, slots, online, flat) in [SETTINGS[0], SETTINGS[5]] {
        let t = signer::terms(n, f, slots);
        let a = Attempt::new(&t, 1);
        let run = |m: &mut Meter, seeds| guarded(m, &attached(&t, seeds), &a, online, flat);
        campaign(|| Meter::new(n), run).assert_clean();
    }
}

/// The keys of the holders that store.
fn stored(m: &mut Meter, t: &Terms, seeds: Seeds) -> Result<Vec<Keys>, Abort> {
    let ids: Vec<_> = (0..t.n).collect();
    m.begin(Phase::Keygen);
    let first = |j, (), _: &[u8]| start(t, j, seeds, &[0; 64]);
    let mut next = m.round_by_value(&ids, vec![(); t.n], To::All(&[]), first);
    for round in 1..setup::ROUNDS {
        let (states, sent): (Vec<_>, Vec<_>) = all(next).map_err(|_| Abort::Test)?.into_iter().unzip();
        let replies = m.coordinator(|| setup::relay(t, round, &sent))?;
        next = m.round_by_value(&ids, states, To::Each(&replies), |_, s, b| s.step(b));
    }
    let (states, sent): (Vec<_>, Vec<_>) = all(next).map_err(|_| Abort::Test)?.into_iter().unzip();
    let replies = m.coordinator(|| setup::relay(t, setup::ROUNDS, &sent))?;
    Ok(m.deliver_by_value(&ids, states, To::Each(&replies), |_, s, b| s.finish(b))
        .into_iter()
        .flatten()
        .collect())
}

#[test]
fn a_set_up_gives_equal_keys_or_none() {
    let t = common::terms(4, 1);
    let both = |a: &Keys, b: &Keys| {
        let lack = sets(t.n, t.f, 1 << a.me | 1 << b.me);
        a.name == b.name
            && a.pair_key(b.me) == b.pair_key(a.me)
            && lack.iter().all(|&u| a.seed(u) == b.seed(u))
    };
    let run = |m: &mut Meter, seeds: Seeds| {
        let keys = stored(m, &t, seeds)?;
        assert!(keys.iter().all(|a| keys.iter().all(|b| a.me == b.me || both(a, b))));
        assert!(keys.iter().all(|k| sealed::load(&k.encode(), &mut sealed::Process::new(&BUILD)).is_ok()));
        if keys.len() == t.n { Ok(()) } else { Err(Abort::Test) }
    };
    let report = campaign(|| Meter::new(4), run);
    report.assert_clean();
    assert!(report.borne.iter().all(|x| x.contains("step: 0,") && x.contains("from_party: false")));
}
