//! Reports that confirm a key. An outsider has the list (C, V, W) in its record and asks its three members on a
//! fresh string. C is corrupt and signs any names. V and W are honest and report truthfully on what they store.
use attacks_nunatak::group::{Host, ROLES, batch, stock_key};
use attacks_nunatak::hosts::{self, Machine, Origin, Report, Rule};
use attacks_nunatak::insider::Insider;
use attacks_nunatak::links::Links;
use attacks_nunatak::ring::SET;
use attacks_nunatak::runs::{Setting, under_any_key};
use attacks_nunatak::{judge, report};
use harness::seed::Seeds;
use nunatak::engine::Plan;
use nunatak::hash::Sid;
use nunatak::keygen::{Job, split};
use nunatak::{Abort, Roles};

const SEEDS: Seeds = Seeds::Fixed("attacks-nunatak/reports");
const OTHERS: Seeds = Seeds::Fixed("attacks-nunatak/reports/others");
const STRING: [u8; 32] = [9; 32];

/// The identities of the list, and those of the adversary: C at number 0 and strangers at numbers 1 and 2.
fn identities() -> (Links, Links) {
    let list = Links::signed(SEEDS);
    let theirs = hosts::mixed(&Links::signed(OTHERS), &list, &[0]);
    (list, theirs)
}

fn machines(list: &Links, dropped: &[Rule]) -> [Machine; 2] {
    [1, 2].map(|i| Machine::new(&list.secrets[i], dropped))
}

/// V and W ask their peers about the shares at place 0. C signs for each what it holds, if it answers at all.
fn clear(honest: &mut [Machine; 2], answers: [bool; 2]) {
    for i in [0, 1].into_iter().filter(|&i| answers[i]) {
        let (r, string) = (&honest[i].records[0], [i as u8; 32]);
        let secret = &Links::signed(SEEDS).secrets[0];
        let from_c = Report::signed(secret, (true, 0), r.names.as_ref().unwrap(), r.share.pk(), string);
        let from_other = honest[1 - i].report(0, string);
        honest[i].clear(0, string, [from_c, from_other]);
    }
}

/// The key that the outsider takes from the reports of C, and of V and W on their first stored shares. C carries the
/// outsider's string to V and W, as a peer's question if a share is not cleared.
fn asked(dropped: &[Rule], origin: Origin, honest: &[Machine; 2], pk: &[u8], sid: Sid) -> Option<Vec<u8>> {
    let list = Links::signed(SEEDS);
    let from_c = Report::signed(&list.secrets[0], (true, 0), &(list.keys.clone(), origin, sid), pk, STRING);
    let reports = [from_c, honest[0].report(0, STRING), honest[1].report(0, STRING)];
    hosts::taken(dropped, &list.keys, origin, STRING, &reports)
}

/// V runs on a list with a stranger in the place of W, and W on a list with a stranger in the place of V. The
/// strangers pass the replies of V and W on under their own keys, so the two end with one key. V's application then
/// consents to a message for its list with the stranger.
#[test]
fn two_honest_parties_that_each_ran_beside_a_stranger() {
    let (list, theirs) = identities();
    let lists = [list.clone(), hosts::mixed(&list, &theirs, &[2]), hosts::mixed(&list, &theirs, &[1])];
    let mut callers = hosts::generators(&list, SEEDS, 0);
    (0..3).for_each(|i| callers[i].links.keys = lists[i].keys.clone());
    callers[0].links.keys = lists[1].keys.clone();
    let pass_on = |step, replies: &[Vec<u8>], inputs: &mut [Vec<u8>]| {
        let again = |from: usize, to: usize| hosts::signed_again(&theirs, from, &replies[from], &replies[to]);
        if step == 1 {
            inputs[0] = [replies[1].clone(), again(2, 0)].concat();
            inputs[1] = [again(0, 1), again(2, 1)].concat();
            inputs[2] = [again(0, 2), again(1, 2)].concat();
        }
    };
    let mut run = hosts::rounds(Job::Generate(ROLES), callers, pass_on).unwrap();
    let (mut c, mut honest) = (Insider::new(&run.deliver(0).unwrap()), machines(&list, &[]));
    for i in [1, 2] {
        honest[i - 1].keep(run.deliver(i).unwrap(), &lists[i].keys, Origin::Generated, run.sid).unwrap();
        honest[i - 1].cleared_by(0, &theirs);
    }
    honest[0].consent(0, b"for another list");
    let [mut v, w] = honest.each_mut().map(|m| m.process(0, SEEDS).unwrap());
    assert!(honest[0].consented(&mut v, b"for another list"));
    let sig = honest[0].sign(&mut v, &mut c, &w.host, b"for another list").unwrap();
    for (dropped, expected) in
        [(&[][..], "no key taken"), (&[Rule::List], "a consent for another list signs")]
    {
        let taken = asked(dropped, Origin::Generated, &honest, &c.pk, run.sid);
        let signs = taken.is_some_and(|pk| harness::stock::verifies(&pk, b"", b"for another list", &sig));
        let outcome = if signs { "a consent for another list signs" } else { "no key taken" };
        report(&format!("one run on two lists, dropped {dropped:?}"), outcome, expected);
    }
}

/// V and W each run a generation of their own beside C and a stranger, who end it under the adversary's own key.
#[test]
fn two_runs_that_end_under_the_key_of_the_adversary() {
    let ((list, theirs), (pk, sk)) = (identities(), stock_key(OTHERS));
    let parts = mldsa::encode::sk_decode(SET, &sk);
    let (mut honest, mut names) = (machines(&list, &[]), Vec::new());
    for i in [1, 2] {
        let mut setting = Setting::generation(ROLES, [SEEDS, OTHERS][i - 1]);
        setting.links = hosts::mixed(&list, &theirs, &[3 - i]);
        let (share, sid) =
            under_any_key(&setting, i, [(i as u64, 0); 3], &pk, &parts.t0[..6].concat()).unwrap();
        honest[i - 1].keep(share, &setting.links.keys, Origin::Generated, sid).unwrap();
        honest[i - 1].cleared_by(0, &theirs);
        names.push(sid);
    }
    for dropped in [&[][..], &[Rule::List], &[Rule::OneSid], &[Rule::List, Rule::OneSid]] {
        let taken = asked(dropped, Origin::Generated, &honest, &pk, names[0]);
        let signs = taken.is_some_and(|pk| judge::signs(&pk, &parts.s1[..5].concat()));
        let line = |signs| format!("taken, and the adversary signs alone: {signs}");
        report(&format!("two runs, dropped {dropped:?}"), &line(signs), &line(dropped.len() == 2));
    }
}

/// A second owner, whom the operators of V and W have named for the list, imports to C, V and W. Its key is its
/// own, or it has pk alone, which C knows before the last delivery of a generation reaches V and W.
#[test]
fn an_import_in_the_place_of_a_generation() {
    let (list, _) = identities();
    let second = Origin::Imported("second");
    let import = |bytes: Vec<Vec<u8>>, honest: &mut [Machine; 2]| {
        let mut run =
            hosts::rounds(Job::Import, hosts::importers(&bytes, &list, [SEEDS; 3], 1), |_, _, _| ()).unwrap();
        for i in [1, 2] {
            honest[i - 1].keep(run.deliver(i).unwrap(), &list.keys, second, run.sid).unwrap();
        }
        clear(honest, [true; 2]);
        run.sid
    };
    let (own_pk, own_sk) = stock_key(OTHERS);
    let mut with_own_key = machines(&list, &[]);
    let bytes = split(&own_sk, &[3; 32], &list.keys).unwrap().iter().map(|b| b.to_vec()).collect();
    let own_sid = import(bytes, &mut with_own_key);
    let s1 = mldsa::encode::sk_decode(SET, &own_sk).s1[..5].concat();

    let mut run =
        hosts::rounds(Job::Generate(ROLES), hosts::generators(&list, SEEDS, 0), |_, _, _| ()).unwrap();
    let (pk, mut first) = (run.deliver(0).unwrap().pk().to_vec(), machines(&list, &[]));
    let false_sid = import((0..3).map(|i| hosts::from_pk_alone(&pk, i)).collect(), &mut first);
    let keep = |i: usize| first[i - 1].keep(run.deliver(i).unwrap(), &list.keys, Origin::Generated, run.sid);
    let kept = [1, 2].map(keep).iter().flatten().count();

    for dropped in [&[][..], &[Rule::Origin]] {
        let passes = !dropped.is_empty();
        let taken = asked(dropped, Origin::Generated, &with_own_key, &own_pk, own_sid);
        let outcome = format!(
            "taken, and the adversary signs alone: {}",
            taken.is_some_and(|pk| judge::signs(&pk, &s1))
        );
        let expected = format!("taken, and the adversary signs alone: {passes}");
        report(&format!("an import of the adversary's key, dropped {dropped:?}"), &outcome, &expected);
        let taken = asked(dropped, Origin::Generated, &first, &pk, false_sid).is_some();
        let outcome = format!("taken {taken}, honest holders of the generated share {kept}");
        let expected = format!("taken {passes}, honest holders of the generated share 0");
        report(&format!("a false import that ends first, dropped {dropped:?}"), &outcome, &expected);
    }
}

/// One split is handed twice. The network brings the last delivery of the first run to V alone, and that of the
/// second to W alone. C takes both. The judge tries a batch in each order of the roles, with C on the pair keys that
/// it shares with V and with W.
#[test]
fn shares_of_one_key_from_two_runs() {
    let ((list, _), (pk, sk)) = (identities(), stock_key(SEEDS));
    let bytes: Vec<Vec<u8>> = split(&sk, &[4; 32], &list.keys).unwrap().iter().map(|b| b.to_vec()).collect();
    let run =
        |start| hosts::rounds(Job::Import, hosts::importers(&bytes, &list, [SEEDS; 3], start), |_, _, _| ());
    let origin = Origin::Imported("owner");
    for (second, dropped, expected) in [
        (false, &[][..], "taken true, batches that end 6, refused at a MAC 0"),
        (true, &[], "taken false, batches that end 0, refused at a MAC 6"),
        (true, &[Rule::OneSid], "taken true, batches that end 0, refused at a MAC 6"),
    ] {
        let (mut endings, mut honest) = ([run(1).unwrap(), run(2).unwrap()], machines(&list, dropped));
        let [mut c, later] = endings.each_mut().map(|e| e.deliver(0).unwrap());
        for (i, at) in [(1, 0), (2, usize::from(second))] {
            honest[i - 1].keep(endings[at].deliver(i).unwrap(), &list.keys, origin, endings[at].sid).unwrap();
        }
        if second {
            c.fields().keys[1] = later.keys()[1];
        }
        clear(&mut honest, [true; 2]);
        let taken = asked(dropped, origin, &honest, &pk, endings[0].sid).is_some();
        let tried = |roles: Roles| {
            let shares = [&c, &honest[0].records[0].share, &honest[1].records[0].share];
            let plan = Plan { roles, fresh: 1, old: Vec::new(), attempts: vec![0] };
            batch(&mut shares.map(|s| Host::start(s, SEEDS)), plan).err()
        };
        let ends: Vec<Option<Abort>> = (0..8).filter_map(Roles::from_byte).map(tried).collect();
        let count = |end| ends.iter().filter(|&&e| e == end).count();
        let outcome = format!(
            "taken {taken}, batches that end {}, refused at a MAC {}",
            count(None),
            count(Some(Abort::Mac))
        );
        report(&format!("W keeps the second run {second}, dropped {dropped:?}"), &outcome, expected);
    }
}

/// After an honest generation C answers the question of V and not that of W, so W may not use its share, and
/// answers the outsider's string under the first label.
#[test]
fn a_cheater_asks_as_a_peer_on_the_string_of_the_outsider() {
    let (list, _) = identities();
    for (answers, dropped, expected) in [
        ([true, true], &[][..], "taken true, cleared at V true, at W true"),
        ([true, false], &[], "taken false, cleared at V true, at W false"),
        ([true, false], &[Rule::SecondLabel], "taken true, cleared at V true, at W false"),
    ] {
        let callers = hosts::generators(&list, SEEDS, 0);
        let (mut run, mut honest) =
            (hosts::rounds(Job::Generate(ROLES), callers, |_, _, _| ()).unwrap(), machines(&list, &[]));
        for i in [1, 2] {
            honest[i - 1].keep(run.deliver(i).unwrap(), &list.keys, Origin::Generated, run.sid).unwrap();
        }
        clear(&mut honest, answers);
        let taken =
            asked(dropped, Origin::Generated, &honest, run.deliver(0).unwrap().pk(), run.sid).is_some();
        let [v, w] = honest.each_ref().map(|m| m.records[0].cleared);
        let outcome = format!("taken {taken}, cleared at V {v}, at W {w}");
        report(&format!("C answers {answers:?}, dropped {dropped:?}"), &outcome, expected);
    }
}
