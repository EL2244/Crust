//! The duties of the sample host.
mod common;

use common::steps::{ALL, HEAD, LEAD, OTHER, STRANGER, flipped, keys, wait, with};
use common::world::{Halt, NOW, World, ids};
use harness::seed::Seeds;
use harness::{Meter, Phase};
use rime_earned::{Abort, Answer, Host, Limits, Parties, Session, plays};

type Step = (Session, Vec<Vec<u8>>);
const REFUSED: Result<Vec<u8>, Abort> = Err(Abort::Refused);

fn world(at: (u8, Parties), test: u64) -> World {
    let mut w = World::new(&keys(at.0, 0), &common::files::stored(), Seeds::Run(2000 + test), 0);
    w.meet(at.1);
    let gid = w.gid();
    for i in ids(at.1) {
        w.host(i).admit(&OTHER).unwrap();
        w.host(i).grant(&OTHER, &gid, 1 << 20).unwrap();
        w.host(i).approve_message(&gid, b"", b"m");
    }
    w
}
fn round(w: &mut World, set: Parties, requests: &[Vec<u8>]) -> Vec<Vec<u8>> {
    w.round(&mut Meter::new(w.hosts.len()), &ids(set), requests).unwrap()
}
/// A new session with the requests of the step of this number, from 1 to 5.
fn until(w: &mut World, set: Parties, step: u8) -> Step {
    assert!(w.begun < 800, "no end");
    w.begun += 1;
    let (mut session, mut r) = w.coordinator.begin(set, &w.seeds.get("session", 0, w.begun)).unwrap();
    for done in 1..step {
        let replies = round(w, set, &r);
        let c = &w.coordinator;
        (session, r) = match done {
            1 => session.committed(c, &replies).unwrap(),
            2 => session.opened(c, &replies).unwrap(),
            3 => session.refined(c, &replies).unwrap().reveal(c, b"", b"m").unwrap(),
            _ => session.revealed(c, &replies).unwrap(),
        };
    }
    (session, r)
}
/// A session with the requests of Respond.
fn asking(w: &mut World, set: Parties) -> Step {
    loop {
        let (session, r) = until(w, set, 5);
        let replies = round(w, set, &r);
        let session = session.flagged(&w.coordinator, &replies).unwrap();
        let handles: Vec<_> = (0..r.len()).filter_map(|l| session.handle(l)).collect();
        if let Some(step) = session.ask(&w.coordinator) {
            return step;
        }
        ids(set).into_iter().zip(&handles).for_each(|(i, cm)| w.host(i).expire(&LEAD, cm));
    }
}
/// Opens and drops sessions until the first signer has this credit.
fn earn(w: &mut World, set: Parties, credit: u64) {
    while own_credit(w, set) < credit {
        let session = until(w, set, 3).0;
        w.expire(set, &session);
    }
}
fn own_credit(w: &mut World, set: Parties) -> u64 {
    let gid = w.gid();
    first(w, set).process().credit(&gid, &LEAD)
}
fn first(w: &mut World, set: Parties) -> &mut Host {
    w.host(ids(set)[0])
}
fn send(w: &mut World, set: Parties, account: &[u8; 32], request: &[u8]) -> Result<Vec<u8>, Abort> {
    first(w, set).request(account, &[3; 48], NOW, request)
}

#[test]
fn a_repeated_request_gets_the_stored_reply_and_moves_no_credit() {
    for at in ALL {
        let (w, set) = (&mut world(at, 1), at.1);
        earn(w, set, 4);
        for step in 1..=6 {
            let r = if step < 6 { until(w, set, step).1.remove(0) } else { asking(w, set).1.remove(0) };
            let reply = send(w, set, &LEAD, &r).unwrap();
            let (credit, sessions) = (own_credit(w, set), first(w, set).sessions(&LEAD));
            assert_eq!(first(w, set).request(&LEAD, &[4; 48], NOW, &r), Ok(reply.clone()));
            assert!(own_credit(w, set) == credit && first(w, set).sessions(&LEAD) == sessions);
            // Under another cue or account: a new Commit, no state that waits, or an attempt that is erased.
            for (account, again) in [(LEAD, flipped(&r, 65)), (OTHER, r.clone())] {
                let other = send(w, set, &account, &again);
                match step {
                    1 => assert_ne!(other.unwrap()[16..80], reply[16..80]),
                    _ => assert_eq!(other, REFUSED),
                }
            }
        }
    }
}

#[test]
fn a_wait_is_not_stored() {
    for at in ALL {
        let (w, set) = (&mut world(at, 2), at.1);
        // The list names the attempt of the coordinator and three past K, and four responses cost 16.
        let r = loop {
            let (session, r) = asking(w, set);
            if own_credit(w, set) < 16 {
                break r;
            }
            round(w, set, &r);
            w.expire(set, &session);
        };
        let long = [&r[0][..], &[9, 0, 10, 0, 11, 0]].concat();
        for _ in 0..2 {
            assert_eq!(send(w, set, &LEAD, &long), Ok(wait(&long)));
        }
        earn(w, set, 16);
        assert_eq!(send(w, set, &LEAD, &long), Err(Abort::Malformed));
        // After a restart of all, a signature comes through waits on the same bytes.
        w.crash(set);
        let before = w.waits;
        while w.waits == before {
            assert!(w.begun < 800, "no end");
            w.crash(set);
            w.sign(&mut Meter::new(w.hosts.len()), set, b"", b"m").unwrap();
        }
    }
}

#[test]
fn a_request_reaches_only_a_state_of_its_account_that_waits_for_its_step() {
    let (w, set) = (&mut world(ALL[0], 3), ALL[0].1);
    earn(w, set, 4);
    for step in 2..=6 {
        let (session, r) = if step < 6 { until(w, set, step) } else { asking(w, set) };
        let cm = session.handle(0).unwrap();
        assert_eq!(send(w, set, &OTHER, &r[0]), REFUSED);
        assert_eq!(send(w, set, &STRANGER, &r[0]), REFUSED);
        assert_eq!(send(w, set, &LEAD, &flipped(&r[0], 1)), REFUSED);
        assert_eq!(send(w, set, &LEAD, &r[0][..HEAD - 1]), Err(Abort::Malformed));
        for other in (2..=6).filter(|x| *x != step) {
            assert_eq!(send(w, set, &LEAD, &with(&r[0], 0, &[other])), REFUSED);
        }
        first(w, set).expire(&OTHER, &cm);
        first(w, set).expire(&LEAD, &[0; 64]);
        assert!(send(w, set, &LEAD, &r[0]).is_ok());
        first(w, set).expire(&LEAD, &cm);
        assert_eq!(send(w, set, &LEAD, &r[0]), REFUSED);
        w.expire(set, &session);
    }
}

#[test]
fn a_refused_step_ends_the_state() {
    let (w, set) = (&mut world(ALL[0], 4), ALL[0].1);
    earn(w, set, 4);
    for step in 2..=6 {
        let (session, r) = if step < 6 { until(w, set, step) } else { asking(w, set) };
        assert!(send(w, set, &LEAD, &[&r[0][..], &[0]].concat()).is_err());
        assert_eq!(send(w, set, &LEAD, &r[0]), REFUSED);
        w.expire(set, &session);
    }
}

#[test]
fn reveal_and_sign_come_once() {
    for at in ALL {
        let (w, set) = (&mut world(at, 5), at.1);
        let gid = w.gid();
        first(w, set).approve_message(&gid, b"", b"n");
        let (session, r) = until(w, set, 4);
        let replies = round(w, set, &r);
        let other = with(&r[0], r[0].len() - 1, b"n");
        assert_eq!(send(w, set, &LEAD, &other), REFUSED);
        let r = session.revealed(&w.coordinator, &replies).unwrap().1;
        assert!(send(w, set, &LEAD, &r[0]).is_ok());
        assert_eq!(send(w, set, &LEAD, &flipped(&r[0], 65)), REFUSED);
        // On a state that waits for Reveal, the second message passes.
        let r = until(w, set, 4).1;
        assert!(send(w, set, &LEAD, &with(&r[0], r[0].len() - 1, b"n")).is_ok());
    }
}

#[test]
fn reveal_needs_an_approval_under_this_key() {
    let (w, set) = (&mut world(ALL[0], 6), ALL[0].1);
    let (gid, other) = (w.gid(), *keys(ALL[0].0, 1).group().gid());
    first(w, set).approve_message(&other, b"", b"n");
    first(w, set).approve_message(&gid, b"n", b"");
    first(w, set).approve_message(&gid, b"x", b"n");
    let named = |r: &[u8], tail: &[u8]| [&r[..r.len() - 2], tail].concat();
    for (tail, passes) in
        [(&b"\0m"[..], true), (b"\0n", false), (b"\x01n", true), (b"\x01xn", true), (b"\x01xm", false)]
    {
        let (session, r) = until(w, set, 4);
        assert_eq!(send(w, set, &LEAD, &named(&r[0], tail)).is_ok(), passes);
        // With no approval the state is erased.
        assert!(passes || send(w, set, &LEAD, &r[0]) == REFUSED);
        w.expire(set, &session);
    }
    first(w, set).withdraw_message(&other, b"", b"m");
    first(w, set).withdraw_message(&gid, b"x", b"m");
    first(w, set).withdraw_message(&gid, b"", b"n");
    let r = until(w, set, 4).1;
    assert!(send(w, set, &LEAD, &r[0]).is_ok());
    first(w, set).withdraw_message(&gid, b"", b"m");
    let r = until(w, set, 4).1;
    assert_eq!(send(w, set, &LEAD, &r[0]), REFUSED);
}

#[test]
fn open_needs_the_file_and_the_approval_of_the_set_and_a_lack_leaves_the_state() {
    for at in ALL {
        let (w, set) = (&mut world(at, 7), at.1);
        let (gid, other) = (w.gid(), [5; 64]);
        first(w, set).withdraw_set(&other, set);
        first(w, set).withdraw_set(&gid, set ^ 1);
        let r = until(w, set, 2).1.remove(0);
        assert!(send(w, set, &LEAD, &r).is_ok() && own_credit(w, set) == 3);
        let r = until(w, set, 2).1.remove(0);
        assert_eq!(send(w, set, &LEAD, &flipped(&r, HEAD)), REFUSED);
        assert_eq!(send(w, set, &LEAD, &r[..HEAD + 63]), REFUSED);
        first(w, set).withdraw_set(&gid, set);
        first(w, set).approve_set(&other, set);
        first(w, set).approve_set(&gid, set ^ 1);
        assert_eq!(send(w, set, &LEAD, &r), REFUSED);
        assert_eq!(own_credit(w, set), 3);
        first(w, set).approve_set(&gid, set);
        assert!(send(w, set, &LEAD, &r).is_ok() && own_credit(w, set) == 6);
    }
}

#[test]
fn commit_spends_the_ration_of_its_account() {
    let (w, set) = (&mut world(ALL[0], 13), ALL[0].1);
    let gid = w.gid();
    let commit = |seed: u8| w.coordinator.begin(set, &[seed + 1; 32]).unwrap().1.remove(0);
    let r: Vec<_> = (0..4).map(commit).collect();
    first(w, set).grant(&OTHER, &gid, 3).unwrap();
    first(w, set).grant(&LEAD, &gid, 2).unwrap();
    assert_eq!(send(w, set, &LEAD, &r[0]), REFUSED);
    first(w, set).grant(&LEAD, &gid, 8).unwrap();
    // A key that the process lacks costs nothing, a stored reply neither, and a Commit that fails is paid.
    assert_eq!(send(w, set, &LEAD, &flipped(&r[0], 1)), REFUSED);
    assert!(send(w, set, &LEAD, &r[0]).is_ok() && send(w, set, &LEAD, &r[0]).is_ok());
    assert_eq!(send(w, set, &LEAD, &[&r[1][..], &[0]].concat()), Err(Abort::Malformed));
    assert_eq!(send(w, set, &LEAD, &r[1]), REFUSED);
    // Expire gives nothing back.
    first(w, set).sweep(u64::MAX);
    assert_eq!(send(w, set, &LEAD, &r[1]), REFUSED);
    assert!(send(w, set, &OTHER, &r[1]).is_ok() && send(w, set, &OTHER, &r[2]) == REFUSED);
    first(w, set).grant(&LEAD, &gid, 3).unwrap();
    assert!(send(w, set, &LEAD, &r[3]).is_ok());
    assert_eq!(first(w, set).grant(&STRANGER, &gid, 3), Err(Abort::Refused));
}

#[test]
fn a_grant_serves_the_key_that_it_names() {
    let (w, set, other) = (&mut world(ALL[0], 23), ALL[0].1, keys(ALL[0].0, 1));
    let (gid, theirs, stored) = (w.gid(), *other.group().gid(), common::files::stored());
    let commit = |gid: &[u8; 64], cue: u8| [&[1], &gid[..], &[cue; 8]].concat();
    // No grant stands under a key before the process holds it, and older grants do not serve it.
    assert_eq!(first(w, set).grant(&LEAD, &theirs, 3), Err(Abort::Refused));
    assert!(first(w, set).take_up(other.signer(0), 1));
    assert_eq!(send(w, set, &LEAD, &commit(&theirs, 1)), REFUSED);
    assert_eq!(first(w, set).install(&LEAD, &theirs, &stored), Err(Abort::Refused));
    assert_eq!(first(w, set).install(&LEAD, &theirs, &stored[1..]), Err(Abort::Refused));
    // A grant to another account opens the key to that account alone.
    first(w, set).grant(&OTHER, &theirs, 3).unwrap();
    assert_eq!(send(w, set, &LEAD, &commit(&theirs, 1)), REFUSED);
    assert_eq!(first(w, set).install(&LEAD, &theirs, &stored), Err(Abort::Refused));
    assert!(first(w, set).install(&OTHER, &theirs, &stored).is_ok());
    // Each key has its own ration, which only its own grants set and its own Commits spend.
    first(w, set).grant(&LEAD, &theirs, 3).unwrap();
    first(w, set).grant(&LEAD, &gid, 6).unwrap();
    assert!(first(w, set).install(&LEAD, &theirs, &stored).is_ok());
    let got = [(&theirs, 1), (&theirs, 2), (&gid, 3), (&gid, 4), (&gid, 5), (&theirs, 6)]
        .map(|(key, cue)| send(w, set, &LEAD, &commit(key, cue)).is_ok());
    assert_eq!(got, [true, false, true, true, false, false]);
    first(w, set).grant(&LEAD, &theirs, 3).unwrap();
    assert!(
        send(w, set, &LEAD, &commit(&gid, 7)) == REFUSED && send(w, set, &LEAD, &commit(&theirs, 8)).is_ok()
    );
    assert!(send(w, set, &OTHER, &commit(&theirs, 9)).is_ok());
}

#[test]
fn a_dealer_that_copies_a_public_key_gains_no_ration_under_it() {
    use rime_earned::groups::{self, probe};
    let (w, set) = (&mut world(ALL[4], 24), ALL[4].1);
    let (common::Keys::Dealt(ours), common::Keys::Dealt(k)) = (keys(205, 0), keys(205, 1)) else {
        panic!("deals")
    };
    // The record of the second group with rho and t of the first, and the string of party 0 under its name.
    let record = [&k.record[..262], &ours.record[262..]].concat();
    let string = probe::moved_string(&k.description, 0, &k.strings[0], &k.host_keys[0], &record);
    let kid = probe::name_of(&record);
    let copy = groups::load(&k.description, &kid, 0, &string, &k.host_keys[0]).unwrap();
    assert_eq!(copy.group().public_key(), w.coordinator.group().public_key());
    let host = first(w, set);
    assert!(
        host.take_up(copy, 1) && host.admit(&STRANGER).is_ok() && host.grant(&STRANGER, &kid, 99).is_ok()
    );
    assert_eq!(host.install(&STRANGER, &ours.kid, &common::files::stored()), Err(Abort::Refused));
    for (gid, passes) in [(ours.kid, false), (kid, true)] {
        assert_eq!(send(w, set, &STRANGER, &[&[1], &gid[..], &[1; 8]].concat()).is_ok(), passes);
    }
}

#[test]
fn two_keys_of_one_description_have_a_ration_each() {
    let row = rime_earned::Row::find(205).unwrap();
    let c = common::groups::Committee::new(&row, Seeds::Run(25), 1);
    let mut host = Host::new(&[0; 32], &[9; 32], common::world::LIMITS);
    host.admit(&LEAD).unwrap();
    let kids = [1, 2].map(|fresh| {
        let deal =
            rime_earned::groups::Deal::new(&c.dealer, &c.description, &c.asks(1), &[fresh; 64]).unwrap();
        let dealt = common::groups::hand_out(deal, row.parties(), 1).unwrap();
        let taken = c.receiver(0, 1).0.take(&dealt.parcels[0], &[1; 32]).map_err(|e| e.why()).unwrap();
        let key = rime_earned::groups::load(&c.description, &dealt.kid, 0, taken.string(), &[1; 32]);
        assert!(host.take_up(key.unwrap(), 1));
        dealt.kid
    });
    host.grant(&LEAD, &kids[0], 99).unwrap();
    let got = kids.map(|kid| host.request(&LEAD, &[1; 48], NOW, &[&[1], &kid[..], &[1; 8]].concat()).is_ok());
    assert_eq!(got, [true, false]);
}

#[test]
fn a_ration_starts_empty_and_accounts_sessions_and_files_are_bounded() {
    let (w, set) = (&mut world(ALL[0], 8), ALL[0].1);
    let (gid, stored, unit) = (w.gid(), common::files::stored(), common::files::unit());
    let mut host =
        Host::new(&[0; 32], &[9; 32], Limits { accounts: 2, sessions: 2, files: 2, ..common::world::LIMITS });
    assert!(host.take_up(w.keys.signer(0), 1) && !host.take_up(w.keys.signer(0), 2));
    assert_eq!(host.install(&LEAD, &gid, &stored), Err(Abort::Refused));
    assert!(host.admit(&LEAD).is_ok() && host.admit(&LEAD).is_ok() && host.admit(&OTHER).is_ok());
    assert!(host.admit(&STRANGER).is_err() && host.admit(&OTHER).is_ok());
    assert_eq!(host.install(&LEAD, &gid, &stored), Err(Abort::Refused));
    host.grant(&LEAD, &gid, 0).unwrap();
    assert_eq!(host.install(&LEAD, &[0; 64], &stored), Err(Abort::Refused));
    assert_eq!(host.install(&LEAD, &gid, &stored[1..]), Err(Abort::Malformed));
    assert_eq!(host.install(&LEAD, &gid, &stored), Ok(*w.coordinator.file().name()));
    host.approve_set(&gid, set);
    host.approve_message(&gid, b"", b"m");
    w.hosts[0] = Some(host);
    let commit = w.coordinator.begin(set, &[1; 32]).unwrap().1.remove(0);
    assert_eq!(send(w, set, &LEAD, &commit), REFUSED);
    first(w, set).grant(&LEAD, &gid, 30).unwrap();
    first(w, set).grant(&OTHER, &gid, 30).unwrap();
    let (one, r) = until(w, set, 2);
    let opened = round(w, set, &r);
    // The bound on sessions holds for each account apart, and Expire frees a place.
    let (two, _) = until(w, set, 2);
    assert_eq!(send(w, set, &LEAD, &commit), REFUSED);
    assert!(send(w, set, &OTHER, &commit).is_ok() && send(w, set, &STRANGER, &commit) == REFUSED);
    w.expire(set, &two);
    assert!(first(w, set).sessions(&LEAD) == 1 && first(w, set).sessions(&OTHER) == 1);
    assert!(send(w, set, &LEAD, &commit).is_ok());
    // A file of one account serves no other. At the bound the oldest file that no session waits for leaves.
    let (second, third) = (flipped(&unit, 0), flipped(&unit, 1));
    assert!(
        first(w, set).install(&LEAD, &gid, &unit).is_ok()
            && first(w, set).install(&LEAD, &gid, &unit).is_ok()
    );
    assert!(first(w, set).install(&LEAD, &gid, &second).is_ok());
    assert!(first(w, set).install(&LEAD, &gid, &third).is_ok());
    let r = one.opened(&w.coordinator, &opened).unwrap().1;
    assert!(send(w, set, &LEAD, &r[0]).is_ok());
    assert!(first(w, set).install(&LEAD, &gid, &unit).is_ok());
    first(w, set).sweep(u64::MAX);
    let r = until(w, set, 2).1;
    assert_eq!(send(w, set, &LEAD, &r[0]), REFUSED);
    assert!(first(w, set).install(&OTHER, &gid, &stored).is_ok());
    assert_eq!(send(w, set, &LEAD, &r[0]), REFUSED);
    assert!(first(w, set).install(&LEAD, &gid, &stored).is_ok());
    assert!(send(w, set, &LEAD, &r[0]).is_ok());
}

#[test]
fn a_file_that_a_session_waits_for_stays() {
    let (w, set) = (&mut world(ALL[0], 9), ALL[0].1);
    let (gid, stored, unit) = (w.gid(), common::files::stored(), common::files::unit());
    let mut host =
        Host::new(&[0; 32], &[9; 32], Limits { accounts: 2, sessions: 2, files: 1, ..common::world::LIMITS });
    host.take_up(w.keys.signer(0), 1);
    for account in [LEAD, OTHER] {
        host.admit(&account).unwrap();
        host.grant(&account, &gid, 30).unwrap();
        host.install(&account, &gid, &stored).unwrap();
    }
    host.approve_set(&gid, set);
    w.hosts[0] = Some(host);
    let r = until(w, set, 3).1;
    assert_eq!(first(w, set).install(&LEAD, &gid, &unit), Err(Abort::Refused));
    assert!(first(w, set).install(&OTHER, &gid, &unit).is_ok());
    assert!(first(w, set).install(&LEAD, &gid, &stored).is_ok());
    assert!(send(w, set, &LEAD, &r[0]).is_ok() && first(w, set).install(&LEAD, &gid, &unit).is_ok());
}

#[test]
fn a_sweep_drops_the_sessions_that_stand_still() {
    let (w, set) = (&mut world(ALL[0], 10), ALL[0].1);
    w.begun = 10;
    let r = until(w, set, 3).1;
    first(w, set).sweep(NOW + 11);
    assert!(first(w, set).request(&LEAD, &[0; 48], NOW + 20, &r[0]).is_ok());
    first(w, set).sweep(NOW + 20);
    assert_eq!(first(w, set).sessions(&LEAD), 1);
    first(w, set).sweep(NOW + 21);
    assert!(first(w, set).sessions(&LEAD) == 0 && send(w, set, &LEAD, &r[0]) == REFUSED);
    // Commit files its time too.
    w.begun = 29;
    let r = until(w, set, 2).1;
    first(w, set).sweep(NOW + 30);
    assert_eq!(first(w, set).sessions(&LEAD), 1);
    first(w, set).sweep(NOW + 31);
    assert!(first(w, set).sessions(&LEAD) == 0 && send(w, set, &LEAD, &r[0]) == REFUSED);
}

#[test]
fn a_cheater_with_an_account_cannot_drain_the_credit_of_another() {
    let (w, set) = (&mut world(ALL[0], 11), ALL[0].1);
    earn(w, set, 8);
    let (session, r) = asking(w, set);
    let credit = own_credit(w, set);
    // It knows the handle and all bytes of the honest request.
    for request in [r[0].clone(), flipped(&r[0], 65)] {
        assert_eq!(send(w, set, &OTHER, &request), REFUSED);
    }
    assert_eq!(own_credit(w, set), credit);
    let replies = round(w, set, &r);
    assert!(!matches!(session.responded(&w.coordinator, &replies).unwrap().1, Answer::Waiting(_)));
    assert_eq!(own_credit(w, set), credit - 4);
}

#[test]
fn a_false_wait_costs_the_refill_and_ends_the_session() {
    let (w, set) = (&mut world(ALL[0], 12), ALL[0].1);
    let (mut meter, mut last) = (Meter::new(3), Vec::new());
    meter.tamper(move |hop, bytes| {
        if hop.party == 1 && !hop.from_party {
            last = bytes.clone();
        }
        Some(if hop.party == 1 && hop.from_party && last[0] == 6 { wait(&last) } else { bytes })
    });
    earn(w, set, 8);
    let stop = loop {
        assert!(w.begun < 800, "no end");
        w.open(&mut meter, set, Phase::Offline).unwrap();
        let begun = w.begun;
        if let Err(stop) = w.finish(&mut meter, set, b"", b"m") {
            assert_eq!(w.begun - begun, 2);
            break stop;
        }
    };
    assert_eq!(stop, Halt::Coordinator(Abort::Waited));
}

#[test]
fn files_and_approvals_of_two_keys_stay_apart() {
    let (w, set, other) = (&mut world(ALL[0], 14), ALL[0].1, keys(ALL[0].0, 1));
    let (gid, theirs) = (w.gid(), *other.group().gid());
    assert!(first(w, set).take_up(other.signer(0), 1));
    first(w, set).grant(&LEAD, &theirs, 0).unwrap();
    let fd = first(w, set).install(&LEAD, &theirs, &common::files::stored()).unwrap();
    let r = until(w, set, 2).1.remove(0);
    assert_eq!(send(w, set, &LEAD, &with(&r, HEAD, &fd)), REFUSED);
    assert!(send(w, set, &LEAD, &r).is_ok());
    // Approvals under the other key, context or message stand first, and hide none.
    first(w, set).approve_message(&theirs, b"c", b"n");
    first(w, set).approve_message(&gid, b"d", b"n");
    first(w, set).approve_message(&gid, b"c", b"o");
    first(w, set).approve_message(&gid, b"c", b"n");
    let r = until(w, set, 4).1.remove(0);
    assert!(send(w, set, &LEAD, &[&r[..r.len() - 2], b"\x01cn"].concat()).is_ok());
    w.sign(&mut Meter::new(3), set, b"a context", b"n").unwrap();
}

#[test]
fn reveal_needs_the_approval_of_its_set_to_stand() {
    for at in ALL {
        let (w, set) = (&mut world(at, 15), at.1);
        let gid = w.gid();
        for withdrawn in [false, true] {
            let r = until(w, set, 4).1.remove(0);
            first(w, set).approve_set(&[5; 64], set);
            first(w, set).approve_set(&gid, set ^ 1);
            if withdrawn {
                first(w, set).withdraw_set(&gid, set);
            }
            assert_eq!(send(w, set, &LEAD, &r).is_ok(), !withdrawn);
            // The state is erased, so a new approval comes too late.
            first(w, set).approve_set(&gid, set);
            assert_eq!(send(w, set, &LEAD, &r).is_ok(), !withdrawn);
        }
    }
}

#[test]
fn a_fault_at_open_ends_the_process() {
    for at in [ALL[3], ALL[4]] {
        for faulty in [false, true] {
            let (w, set) = (&mut world(at, 16), at.1);
            let (gid, i, mut s) = (w.gid(), ids(set)[0], w.keys.signer(ids(set)[0]));
            if faulty {
                plays::narrow(plays::group_of(&mut s), 1);
                rime_earned::units::session::reseal(&mut s);
            }
            let mut host = Host::new(&[0; 32], &[9; 32], common::world::LIMITS);
            assert!(host.take_up(s, 1) && host.admit(&LEAD).is_ok() && host.grant(&LEAD, &gid, 99).is_ok());
            host.install(&LEAD, &gid, &common::files::stored()).unwrap();
            host.approve_set(&gid, set);
            w.hosts[i] = Some(host);
            let (r, later) = (until(w, set, 2).1.remove(0), until(w, set, 2).1.remove(0));
            // A refusal on public values ends one state alone.
            let spoiled = until(w, set, 2).1.remove(0);
            assert!(send(w, set, &LEAD, &spoiled[..spoiled.len() - 1]).is_err() && !first(w, set).ended());
            assert_eq!(send(w, set, &LEAD, &r).err(), faulty.then_some(Abort::Fault));
            assert_eq!(first(w, set).ended(), faulty);
            let commit = w.coordinator.begin(set, &[1; 32]).unwrap().1.remove(0);
            for request in [&r, &later, &commit] {
                assert_eq!(send(w, set, &LEAD, request).err(), faulty.then_some(Abort::Refused));
            }
            let (sound, host) = (w.keys.signer(i), first(w, set));
            assert!(host.process().group(&gid).is_some() != faulty && (host.sessions(&LEAD) == 0) == faulty);
            assert!(!host.take_up(sound, 2) && host.admit(&OTHER).is_err() == faulty);
            assert!(host.admit(&LEAD).is_err() == faulty && host.grant(&LEAD, &gid, 9).is_err() == faulty);
        }
    }
}

#[test]
fn a_withdrawn_approval_ends_the_sessions_that_have_passed_reveal() {
    for at in ALL {
        let (w, set) = (&mut world(at, 17), at.1);
        let gid = w.gid();
        // No withdrawal, another message, the message as context, another key twice; then message and set.
        for case in 0..7 {
            let r = until(w, set, 5).1.remove(0);
            match case {
                1 => first(w, set).withdraw_message(&gid, b"", b"n"),
                2 => first(w, set).withdraw_message(&gid, b"m", b""),
                3 => first(w, set).withdraw_message(&[5; 64], b"", b"m"),
                4 => first(w, set).withdraw_set(&[5; 64], set),
                5 => first(w, set).withdraw_message(&gid, b"", b"m"),
                6 => first(w, set).withdraw_set(&gid, set),
                _ => (),
            }
            assert_eq!(send(w, set, &LEAD, &r).is_ok(), case < 5, "case {case}");
            first(w, set).approve_message(&gid, b"", b"m");
            first(w, set).approve_set(&gid, set);
        }
        // A session under a context is bound to this context.
        let all = ids(set);
        all.iter().for_each(|&i| w.host(i).approve_message(&gid, b"ctx", b"m"));
        for ctx in [&b""[..], b"ctx"] {
            let (session, r) = until(w, set, 3);
            let replies = round(w, set, &r);
            let session = session.refined(&w.coordinator, &replies).unwrap();
            let (session, r) = session.reveal(&w.coordinator, b"ctx", b"m").unwrap();
            let replies = round(w, set, &r);
            let r = session.revealed(&w.coordinator, &replies).unwrap().1.remove(0);
            first(w, set).withdraw_message(&gid, ctx, b"m");
            assert_eq!(send(w, set, &LEAD, &r).is_ok(), ctx.is_empty());
        }
        // A session before Reveal is bound to no message, and stays.
        let r = until(w, set, 3).1.remove(0);
        first(w, set).withdraw_message(&gid, b"", b"m");
        assert!(send(w, set, &LEAD, &r).is_ok());
    }
}

#[test]
fn bytes_of_zeros_and_the_date_zero_are_refused() {
    let (w, set) = (&mut world(ALL[0], 18), ALL[0].1);
    let r = w.coordinator.begin(set, &[3; 32]).unwrap().1.remove(0);
    let mut last = [0; 48];
    assert_eq!(first(w, set).request(&LEAD, &last, NOW, &r), Err(Abort::Refused));
    last[47] = 1;
    assert!(first(w, set).request(&LEAD, &last, NOW, &r).is_ok());
    let mut p = rime_earned::Process::new(&[1; 32], &[2; 32]);
    assert!(!p.take_up(w.keys.signer(0), 0) && p.take_up(w.keys.signer(0), 1));
}

#[test]
fn the_first_commit_waits_for_a_later_second_than_the_date_of_its_key() {
    let (w, set) = (&mut world(ALL[0], 20), ALL[0].1);
    let r = w.coordinator.begin(set, &[3; 32]).unwrap().1.remove(0);
    let (gid, attempts) = (w.gid(), w.coordinator.group().row().attempts() as u64);
    first(w, set).grant(&LEAD, &gid, attempts).unwrap();
    // The key was taken up at NOW - 1. A refusal spends no ration and files no session.
    for early in [0, NOW - 2, NOW - 1] {
        assert_eq!(first(w, set).request(&LEAD, &[3; 48], early, &r), REFUSED);
    }
    assert_eq!(first(w, set).sessions(&LEAD), 0);
    assert!(first(w, set).request(&LEAD, &[3; 48], NOW, &r).is_ok());
}

#[test]
fn a_coordinator_expires_the_states_that_a_silent_signer_leaves() {
    let (w, set) = (&mut world(ALL[0], 19), ALL[0].1);
    let (session, r) = w.coordinator.begin(set, &[4; 32]).unwrap();
    let reply = send(w, set, &LEAD, &r[0]).unwrap();
    let silent = session.committed(&w.coordinator, &[reply.clone(), Vec::new(), Vec::new()]);
    assert_eq!(silent.err(), Some(Abort::Nobody));
    assert_eq!(rime_earned::handle_named(&reply[..79]), None);
    let held = first(w, set).sessions(&LEAD);
    first(w, set).expire(&LEAD, &rime_earned::handle_named(&reply[..80]).unwrap());
    assert_eq!(first(w, set).sessions(&LEAD), held - 1);
}

#[test]
fn a_request_over_the_bound_changes_nothing() {
    let (w, set, bytes) = (&mut world(ALL[0], 40), ALL[0].1, common::world::LIMITS.bytes);
    let r = asking(w, set).1.remove(0);
    let long = |n: usize| [&r[..], &vec![0; n - r.len()]].concat();
    assert_eq!(send(w, set, &STRANGER, &long(bytes + 1)), Err(Abort::Refused));
    assert_eq!(send(w, set, &LEAD, &long(bytes + 1)), Err(Abort::Malformed));
    assert_eq!(send(w, set, &LEAD, &long(bytes)), Ok(wait(&long(bytes))));
    earn(w, set, 16);
    assert!(send(w, set, &LEAD, &r).unwrap() != wait(&r));
}
