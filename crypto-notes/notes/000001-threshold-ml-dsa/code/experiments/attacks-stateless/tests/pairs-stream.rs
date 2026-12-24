//! The stream ST_1 of the proof of E1 under a pair key that changes (proofs/stateless-keygen.md, section 6).
//!
//! J signs messages as E1. Then it deals in sessions on the nonces that signed, up to the proofs. It changes its pair
//! key with E1, and replays the sessions to E1. No slot names this key before the proofs, so the views stay. If ST_1
//! comes from this key, the levels and the coins change under one pad. V_P stays, so the proofs of a session share
//! ST_2 and its draw pv. No party keeps a session across a change, and none is copied. All sizes are the crate's.
#[path = "../../../nunatak-stateless/tests/common/mod.rs"]
mod common;
mod pairs;
use attacks_stateless::{report, roomy};
use nunatak_stateless::oracle::Key;
use pairs::levels::{self, Names, Pair, Proved};
use pairs::{Group, J, Judge, Signed, Talk, answer, difference, hidden, open};

/// A session, and under each key the proof of E1: the key, the message to J in the clear, and the message to E2.
type Runs = (Talk, Vec<(Key, Vec<u8>, Vec<u8>)>);

/// The sessions on these messages and plans, each under the first `keys` pair keys of J and E1.
fn sessions(group: &mut Group, list: &[(&Signed, u8)], keys: u8) -> Vec<Runs> {
    let mut runs = Vec::new();
    for (s, plan) in list {
        let mut talk = Talk::new(&group.own, &s.session(*plan, [J, 0, 1], &[s.nu]), Default::default());
        talk.run(&mut group.signers, talk.plan().exchanges()).expect("a session");
        runs.push((talk, Vec::new()));
    }
    for draw in 0..keys {
        if draw > 0 {
            group.change_key(0, draw);
        }
        for (talk, proofs) in &mut runs {
            let last = talk.plan().exchanges() + 1;
            let reply = answer(&mut group.signers[0], &talk.replay(1, last), &talk.session.message);
            let [Some(coins), None, Some(levels)] = reply.expect("a proof").out else {
                panic!("two messages")
            };
            proofs.push((group.own.pair[0], open(&group.own, &talk.views[last], 0, &coins), levels));
        }
    }
    runs
}

/// The first proof of a session beside each later one.
fn pairs(group: &Group, (talk, proofs): &Runs, names: &mut Names, k: usize) -> Vec<Pair> {
    let proved = |i: usize| Proved::new(talk, &group.own, 1, proofs[i].1.clone(), &proofs[i].0);
    let xor = |i: usize| difference(&proofs[0].2, &proofs[i].2);
    (1..proofs.len())
        .map(|i| Pair::new(talk, &group.own, names, [proved(0), proved(i)], &xor(i), [k, k]))
        .collect()
}

/// The play reads nothing in the release.
#[test]
fn two_sessions_on_one_nonce_under_three_keys() {
    roomy(|| {
        let mut group = Group::generate("attacks-stateless/pairs");
        let (judge, signed, mut names) = (Judge::of(&group), group.sign("message 0"), Names::default());
        let runs = sessions(&mut group, &[(&signed, 1), (&signed, 0)], 3);
        let all: Vec<Pair> = (0..2).flat_map(|k| pairs(&group, &runs[k], &mut names, k)).collect();
        let (equations, unknowns, r) = levels::read(&all, &names.any());
        let read = judge.read(&signed, &hidden(&group.own, &runs[0].0.session, &r));
        let outcome = format!("equations {equations}, unknowns {unknowns}, indices read {read} of 1280");
        let none = "equations 0, unknowns 63232, indices read 0 of 1280";
        report("two sessions on one nonce under three keys", &outcome, none);
    })
}

#[test]
fn one_session_on_each_of_two_nonces_under_two_keys() {
    roomy(|| {
        let mut group = Group::generate("attacks-stateless/pairs");
        let (judge, signed) = (Judge::of(&group), [group.sign("message 0"), group.sign("message 1")]);
        let (runs, mut seen) = (sessions(&mut group, &[(&signed[0], 1), (&signed[1], 1)], 2), Vec::new());
        for m in 0..2 {
            let mut names = Names::default();
            let pair = pairs(&group, &runs[m], &mut names, 0);
            let (equations, _, r) = levels::read(&pair, &names.beside(&signed[m], &runs[m].0, &group.own));
            let claimed = hidden(&group.own, &runs[m].0.session, &r);
            let outcome =
                format!("equations {equations}, indices read {} of 1280", judge.read(&signed[m], &claimed));
            let play = format!("one session under two keys, beside release {m}");
            report(&play, &outcome, "equations 0, indices read 0 of 1280");
            seen.push(signed[m].seen(|c, index| claimed[c] == Some(index)));
        }
        report("both releases", &judge.on(&seen), "polynomials of s1 0 of 5, forgery false");
    })
}
