//! A cached session that outlives a pair key (proofs/stateless-keygen.md, sections 6 and 7).
//!
//! J signs messages as E1. Then honest party 0 loses its disk and draws anew, and J, as the coordinator, holds back
//! the new parts from honest parties 1 and 2. J deals in a session on one nonce between party 0 and one of these. It
//! starts this one, hands it the part, runs the session up to the proofs, and replays it there. If the first run kept
//! the salt of the old key, two lists of levels travel under one pad, and J holds ST_1, the weights and the coins of
//! both. One such pair of runs on a party needs no copy. All sizes are the crate's.
#[path = "../../../nunatak-stateless/tests/common/mod.rs"]
mod common;
mod pairs;
use attacks_stateless::hosts::{new_keys, second_process};
use attacks_stateless::{report, roomy};
use nunatak_stateless::keygen::wire;
use nunatak_stateless::party::Party;
use pairs::levels::{self, Names, Pair, Proved};
use pairs::{Group, J, Judge, Signed, Talk, answer, ask, difference, hidden, open};

/// What the host does with the signer that holds the session, once the stored keys have changed.
type Host = fn(&mut Party, &[u8]);

struct Setting {
    group: Group,
    judge: Judge,
    signed: Vec<Signed>,
    pairings: [Option<wire::Request>; 4],
}

fn setting(messages: usize) -> Setting {
    let mut group = Group::generate("attacks-stateless/pairs");
    let judge = Judge::of(&group);
    let signed = (0..messages).map(|m| group.sign(&format!("message {m}"))).collect();
    let (pairings, finals) = group.repair(0, Some([5; 32]));
    let given = group.pair(J, &pairings[J]);
    group.deliver(0, finals, given);
    Setting { group, judge, signed, pairings }
}

/// Pair k of runs on the nonce of message m, or the refusal that ends the first run.
fn pair(
    s: &mut Setting,
    m: usize,
    plan: u8,
    roles: [usize; 3],
    host: Host,
    names: &mut Names,
    k: usize,
) -> Made {
    let (group, session) = (&mut s.group, s.signed[m].session(plan, roles, &[s.signed[m].nu]));
    let place = if roles[1] == 0 { 2 } else { 1 };
    let late = roles[place];
    let mut talk = Talk::new(&group.own, &session, Default::default());
    talk.run(&mut group.signers, 0).expect("a start");
    ask(&mut group.makers[late], s.pairings[late].as_ref().expect("a pairing")).expect("a pairing");
    host(&mut group.signers[late], &group.makers[late].stored().expect("keys"));
    let last = talk.plan().exchanges() + 1;
    talk.run(&mut group.signers, last - 1).map_err(|(p, e)| format!("party {p} refuses ({e:?})"))?;
    let first = talk.reply(&mut group.signers[late], place).expect("a proof");
    let again =
        answer(&mut group.signers[late], &talk.replay(place, last), &session.message).expect("a proof").out;
    let own = &group.own;
    let proved = |out: &[Option<Vec<u8>>; 3]| {
        let sent = open(own, &talk.views[last], late, out[0].as_ref().expect("coins"));
        Proved::new(&talk, own, place, sent, &own.seeds[0])
    };
    let xor =
        difference(first[3 - place].as_ref().expect("levels"), again[3 - place].as_ref().expect("levels"));
    let pair = Pair::new(&talk, own, names, [proved(&first), proved(&again)], &xor, [2 * k, 2 * k + 1]);
    Ok((pair, talk))
}

type Made = Result<(Pair, Talk), String>;

/// The second and the third pair start party 1 from a copy of its old disk. The play reads nothing in the release.
#[test]
fn three_pairs_of_runs_on_one_nonce() {
    roomy(|| {
        let (mut s, mut names, mut pairs) = (setting(1), Names::default(), Vec::new());
        let old = s.group.makers[1].disk().encode();
        for (k, (plan, roles)) in [(1, [J, 0, 1]), (1, [J, 1, 0]), (0, [J, 0, 1])].into_iter().enumerate() {
            if k > 0 {
                s.group.makers[1] = s.group.restore(1, &old);
                s.group.signers[1] = s.group.signer(1);
            }
            pairs.push(pair(&mut s, 0, plan, roles, new_keys, &mut names, k).expect("two runs").0);
        }
        let (equations, unknowns, r) = levels::read(&pairs, &names.any());
        let claimed = hidden(&s.group.own, &s.signed[0].session(1, [J, 0, 1], &[s.signed[0].nu]), &r);
        let read = s.judge.read(&s.signed[0], &claimed);
        let outcome = format!("equations {equations}, unknowns {unknowns}, indices read {read} of 1280");
        report(
            "three pairs of runs on one nonce",
            &outcome,
            "equations 0, unknowns 64256, indices read 0 of 1280",
        );
    })
}

/// One pair on party 1 and one on party 2, each on the nonce of a message whose release J has seen.
fn two_pairs(host: Host, by: &str, none: &str) {
    let (mut s, mut seen) = (setting(2), Vec::new());
    for m in 0..2 {
        let (mut names, mut claimed) = (Names::default(), vec![None; 1280]);
        let outcome = pair(&mut s, m, 1, [J, 0, m + 1], host, &mut names, 0).map(|(pair, talk)| {
            let (equations, _, r) = levels::read(&[pair], &names.beside(&s.signed[m], &talk, &s.group.own));
            claimed = hidden(&s.group.own, &talk.session, &r);
            format!("equations {equations}, indices read {} of 1280", s.judge.read(&s.signed[m], &claimed))
        });
        let play = format!("one pair of runs on party {}{by}, beside release {m}", m + 1);
        report(&play, &outcome.unwrap_or_else(|refusal| refusal), none);
        seen.push(s.signed[m].seen(|c, index| claimed[c] == Some(index)));
    }
    report(&format!("both releases{by}"), &s.judge.on(&seen), "polynomials of s1 0 of 5, forgery false");
}

#[test]
fn two_pairs_of_runs_with_no_copy() {
    roomy(|| two_pairs(new_keys, "", "equations 0, indices read 0 of 1280"))
}

#[test]
fn a_second_process_on_one_store() {
    roomy(|| two_pairs(second_process, ", both runs by a second process", "party 0 refuses (Link)"))
}
