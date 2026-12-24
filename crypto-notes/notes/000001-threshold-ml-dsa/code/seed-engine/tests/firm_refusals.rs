//! Refusals of accounts, audits and certificates, each beside a call that passes.
mod common;

use common::firm::{request, terms};
use common::ran::*;
use seed_engine::firm::account::{self, MOST, MOST_BYTES, MOST_VIEWS, Record, Sent, Sheet, Unread};
use seed_engine::firm::audit::{Audit, Draft};
use seed_engine::firm::claims::{Signer, Tag};
use seed_engine::firm::crew::Crew;
use seed_engine::firm::mirror::Mirror;
use seed_engine::firm::spot::Signed;
use seed_engine::firm::{Data, Fault, certificate, rule};
use seed_engine::fq::F;
use seed_engine::k::K;
use seed_engine::keys::{Keys, Terms, deal};
use seed_engine::program::{Family, Form, Plan, Program, Ring, Wire};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::run::firm::Phase;
use seed_engine::{Abort, Set, hash, name};

const ORDER: Result<(), Abort> = Err(Abort::Order);

/// A run with given wires, where the first ones open in round 1, each in an attempt of its own.
fn small(t: Terms, online: Set, (wires, opens): (usize, usize), checked: bool) -> Play {
    let (mut p, s) = (Program::firm_run(&t, online), &mut hash::oracle("small", &[]));
    let given = |_| item(&t, p.given(Ring::Residue, 4, 0, 0), Ring::Residue, 4, 0, s);
    let items: Vec<_> = (0..wires).map(given).collect();
    for a in 0..opens {
        p.named(a, 0);
        p.open(Form::linear(items[a].wire), online, 0);
    }
    let checks = if checked { vec![p.tally(1, 1)] } else { Vec::new() };
    let names = (0..opens).map(|a| name::item(&[1; 64], a as u16)).collect();
    Play { t, online, plan: p.grow().unwrap(), checks, items, names }
}

fn batch(t: &Terms, preparers: Set) -> Plan {
    let mut p = Program::firm(t, preparers);
    let x = p.source(Family::All, Ring::Bit, 8);
    p.open(Form::linear(x), preparers, 0);
    p.finish().unwrap()
}

/// Keys on the same terms under another name.
fn foreign(t: &Terms) -> Vec<Keys> {
    deal(t, &[6; 64], &[1; 64]).unwrap()
}

fn decoded(views: usize, opened: &[u8]) -> Result<Record, Abort> {
    let head = [views, opened.len()].map(|x| (x as u16).to_le_bytes());
    Record::decode(&[head.as_flattened(), &vec![7; 64 * views], opened].concat()).map(|x| x.0)
}

fn record(views: usize) -> Record {
    decoded(views, &[]).unwrap()
}

fn k(count: usize) -> Data {
    Data::K(vec![K::ZERO; count])
}

fn f(count: usize) -> Data {
    Data::F(vec![F::ZERO; count])
}

fn rows(t: &Terms, j: usize, keys: Option<&Keys>, count: usize) -> Sheet {
    let mut out = Sheet::new(t, j, keys);
    out.plain(Ring::K, count, &k(count)).unwrap();
    out
}

#[test]
fn a_certificate_with_a_value_of_its_prover_fails() {
    let (t, on, rings) = (terms(1), [9; 64], [Ring::K]);
    let mut w = World::new(&t);
    let signature = w.signers[2].sign(&KID, Tag::Summary, &on, &[]);
    let mut judge = |list: &[(usize, u8)]| {
        let entry = |&(by, x): &(usize, u8)| {
            let values = vec![x; 32];
            let signature = certificate::sign_value(&mut w.signers[by], &KID, &on, &rings, &values);
            Signed { by, values, signature }
        };
        let paper =
            certificate::of_account(2, &on, &signature, &rings, &list.iter().map(entry).collect::<Vec<_>>());
        certificate::judge(&t, &w.keys[0].name, &w.roster, &paper)
    };
    assert_eq!(judge(&[(0, 0), (1, 0), (3, 1)]), Ok(8));
    assert_eq!(judge(&[(0, 0), (1, 0), (2, 1), (3, 0)]), Err(Abort::Test));
}

/// Two closed runs and their audit.
fn two() -> (World, Vec<Play>, Vec<Ran>, (Audit, Ran)) {
    let (w, plays) = (World::new(&terms(1)), [0; 2].map(|_| small(terms(1), 15, (1, 1), false)));
    let (rans, audit) = audited(&w, &plays, &[&none, &none], &none, None);
    (w, plays.into(), rans, audit)
}

#[test]
fn a_refused_pour_stops_the_part() {
    let (w, plays, rans, (audit, _)) = two();
    let no_reply = run(&w.keys, &plays[1], 1, &|_, _, _, run| run.close()).unwrap();
    let mut no_wire = run(&w.keys, &plays[1], 1, &none).unwrap();
    no_wire.runs[0].stop();
    for (from, want) in [(&rans[1], Ok(())), (&no_reply, ORDER), (&no_wire, ORDER)] {
        let mut part = opened(&audit, &w.keys[0], (&KID, &KID), &[&rans[0].runs[0]], &[1; 64]).unwrap();
        assert_eq!(audit.pour(1, &mut part, &from.runs[0]), want);
        assert_eq!(part.phase() == Phase::Stopped, want.is_err());
        assert_eq!(part.send(&w.keys[0]).map(drop), want);
    }
}

#[test]
fn a_pour_takes_the_open_part_of_its_holder() {
    let (w, _, rans, (audit, _)) = two();
    let part = |j: usize| {
        opened(&audit, &w.keys[j], (&KID, &KID), &[&rans[0].runs[j], &rans[1].runs[j]], &[1; 64]).unwrap()
    };
    let pour = |into: &mut Run, j: usize| (audit.pour(0, into, &rans[0].runs[j]), into.phase());
    let (mut all, refused): (Vec<_>, _) = ((0..4).map(part).collect(), (ORDER, Phase::Stopped));
    assert_eq!(pour(&mut all[0], 0), (Ok(()), Phase::Working));
    let sent: Vec<_> = (0..4).map(|j| all[j].send(&w.keys[j]).unwrap()).collect();
    all[1].take(&w.keys[1], &audit.relay(&KID).round_firm(&sent).unwrap()[1]).unwrap();
    assert_eq!([pour(&mut all[0], 0), pour(&mut all[1], 1)], [refused; 2]);
    let (mut stopped, same_size) = (part(0), small(terms(1), 15, (2, 2), true));
    stopped.stop();
    let mut no_audit = Run::open_firm(&w.keys[0], &KID, &same_size.names, same_size.plan, &[1; 64]).unwrap();
    assert_eq!([pour(&mut stopped, 0), pour(&mut part(0), 1), pour(&mut no_audit, 0)], [refused; 3]);
}

#[test]
fn a_pour_takes_a_closed_run() {
    let (w, plays, _, (audit, audited)) = two();
    let (p, keys) = (&plays[0], &w.keys);
    let open = |j: usize| Run::open_firm(&keys[j], &KID, &p.names, p.plan.clone(), &[1; 64]).unwrap();
    let (mut runs, mut relay): (Vec<_>, _) = ((0..4).map(open).collect(), Relay::open(p.plan.clone(), &KID));
    for _ in 0..p.plan.rounds() {
        (0..4).for_each(|j| common::ran::give(p, &mut runs[j], j));
        let sent: Vec<_> = (0..4).map(|j| runs[j].send(&keys[j]).unwrap()).collect();
        let replies = relay.round_firm(&sent).unwrap();
        (0..4).for_each(|j| runs[j].take(&keys[j], &replies[j]).unwrap());
    }
    let pour = |from: &Run| audit.pour(0, &mut audit.open(&keys[0], (&KID, &KID), &[1; 64]).unwrap(), from);
    assert_eq!((runs[0].phase(), pour(&runs[0])), (Phase::Working, ORDER));
    runs[0].close();
    assert_eq!(pour(&runs[0]), Ok(()));
    let plain = Run::open(&keys[0], &KID, &[KID], Program::run(&p.t, 15, true, false).grow().unwrap());
    assert_eq!(pour(&plain.unwrap()), ORDER);
    // A closed run on another set-up, the run of an audit and a firm batch, each with room for the wires.
    let other = run(&foreign(&p.t), p, 0, &none).unwrap();
    let (play, crews) = (common::firm::Batch::new(&p.t, 15, 40), common::firm::crews(keys, 15));
    let sent = &mut |step, m: &mut [Vec<u8>], _: &mut [Run]| m[1][0] ^= (step == 2) as u8;
    let moves = common::firm::Moves { rules: 0, alter: &mut |_, _, _| {}, sent, lie: &mut |_, _, _| {} };
    let batch = common::firm::batch(keys, &crews, &play, 0, moves).runs.swap_remove(0);
    assert_eq!((batch.phase(), audited.runs[0].phase()), (Phase::Closed, Phase::Closed));
    assert_eq!([&other.runs[0], &audited.runs[0], &batch].map(pour), [ORDER; 3]);
}

#[test]
fn a_signer_takes_no_zeros() {
    let made =
        [0, 63, 64].map(|at| Signer::new(&[1; 32], 0, &core::array::from_fn(|i| (i == at) as u8)).is_some());
    assert_eq!(made, [true, true, false]);
}

/// The parts of a shadow are public, so no points of a holder go there.
#[test]
fn a_fill_keeps_holders_and_shadows_apart() {
    let (w, plays, rans, (audit, ran)) = two();
    let (p, record) = (&plays[0], Record::of_relay(&rans[0].relay, rans[0].done).unwrap());
    let mut holder = p.fill(Mirror::holder(p.plan.clone()), Some(1));
    let mut sheet = Sheet::new(&p.t, 0, Some(&w.keys[1]));
    sheet.closed(Some(&w.keys[1]), &mut holder, (&p.names, &record), &Unread, 0).unwrap();
    let shadow = p.fill(Mirror::of_relay(&rans[0].relay), None);
    let ends = [&holder, &shadow].map(|from| {
        [Mirror::holder(audit.plan.clone()), Mirror::of_relay(&ran.relay)]
            .map(|mut m| audit.fill(0, &mut m, from))
    });
    assert_eq!(ends, [[Ok(()), ORDER], [ORDER, Ok(())]]);
}

#[test]
fn less_serves_no_other_ring() {
    use seed_engine::firm::lanes::less;
    let t = terms(1);
    let row = |ring, x: Data| Sheet::new(&t, 0, None).plain(ring, 1, &less(ring, 0, &x));
    assert_eq!([row(Ring::K, k(1)), row(Ring::F, f(1))], [Ok(()); 2]);
    assert_eq!(row(Ring::Bit, Data::Words(vec![1; t.small().m])), Ok(()));
    assert_eq!(row(Ring::Large, Data::Wide(vec![1])), ORDER);
    assert_eq!(row(Ring::L(22), Data::L(vec![seed_engine::lab::Lam::ZERO])), ORDER);
}

#[test]
fn a_mirror_takes_residues_under_their_modulus() {
    let p = small(terms(1), 15, (1, 1), false);
    for x in p.items.iter().filter(|x| x.ring != Ring::Bit) {
        let end = if x.ring == Ring::Short { 1021 } else { mldsa::Q };
        let gives = |value| {
            let give =
                || Mirror::holder(p.plan.clone()).give_residues(x.wire, vec![value; p.plan.count(x.wire)]);
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(give)).is_ok()
        };
        assert_eq!([gives(end - 1), gives(end)], [true, false]);
    }
}

#[test]
fn a_refused_fill_leaves_the_attempt_empty() {
    let (_, plays, rans, (audit, ran)) = two();
    let shadow = |i: usize, relay: &Relay| plays[i].fill(Mirror::of_relay(relay), None);
    let good = [shadow(0, &rans[0].relay), shadow(1, &rans[1].relay)];
    let no_reply = shadow(0, &Relay::open(plays[0].plan.clone(), &KID));
    let (no_wire, record) = (Mirror::of_relay(&rans[0].relay), ran.relay.shadow(1).unwrap().1);
    for (from, want) in [(&good[0], Ok(())), (&no_reply, ORDER), (&no_wire, ORDER)] {
        let mut into = Mirror::of_relay(&ran.relay);
        audit.fill(0, &mut into, &good[0]).unwrap();
        assert_eq!(audit.fill(0, &mut into, from), want);
        audit.fill(1, &mut into, &good[1]).unwrap();
        let mut sheet = Sheet::new(&terms(1), 0, None);
        assert_eq!(sheet.check(None, &mut into, (&plays[0].names, &record), &ran.relay, audit.check), want);
    }
}

#[test]
fn a_fill_takes_mirrors_with_room() {
    let (_, plays, rans, (audit, _)) = two();
    let sized = |size| small(terms(1), 15, size, false);
    let mirror = |p: Play| p.fill(Mirror::of_relay(&Relay::open(p.plan.clone(), &KID)), None);
    let good = plays[1].fill(Mirror::of_relay(&rans[1].relay), None);
    let into = [(3, 2), (3, 1), (4, 2), (2, 2)].map(|size| audit.fill(1, &mut mirror(sized(size)), &good));
    assert_eq!(into, [Ok(()), ORDER, ORDER, ORDER]);
    assert_eq!(audit.fill(2, &mut mirror(sized((3, 2))), &good), ORDER);
    let from = [(0, 0), (1, 0)].map(|size| audit.fill(1, &mut mirror(sized((3, 2))), &mirror(sized(size))));
    assert_eq!(from, [ORDER; 2]);
}

#[test]
fn a_draft_takes_runs_of_one_set_on_the_same_terms() {
    let (t, plan) = (terms(1), |t, online| small(t, online, (1, 1), false).plan);
    let first = plan(t, 15);
    let audit = audit_of(&first, &[(&first, 1, 0)]).unwrap().plan;
    let take = |other: &Plan| Draft::new(&first, 9).take(other, 1, 0);
    assert_eq!(take(&first), Ok(()));
    let others = [plan(t, 7), plan(Terms { holders: [4; 64], ..t }, 15), audit, batch(&t, 15)];
    assert_eq!(others.each_ref().map(take), [ORDER; 4]);
}

#[test]
fn a_batch_starts_on_a_crew_of_its_keys() {
    let t = terms(1);
    let (keys, other) = (deal(&t, &[5; 64], &[1; 64]).unwrap(), foreign(&t));
    let start = |from: &Keys, kid, set| {
        let (crew, (mut salts, asked)) = (Crew::new(from, kid, set).unwrap(), request(&keys, 15, 0));
        Run::start_firm(&keys[0], &crew, salts.remove(0), (&asked, b""), batch(&t, 15), &[1; 64]).map(drop)
    };
    let kid = &common::KID;
    assert_eq!(start(&keys[0], kid, 15), Ok(()));
    let all = [(&keys[1], kid, 15), (&other[0], kid, 15), (&keys[0], &KID, 15), (&keys[0], kid, 7)];
    assert_eq!(all.map(|x| start(x.0, x.1, x.2)), [ORDER; 4]);
}

#[test]
fn a_sheet_takes_the_keys_that_made_it() {
    let p = small(terms(1), 15, (1, 1), true);
    let (mut w, other, record) = (World::new(&p.t), foreign(&p.t), record(3));
    let (own, shadow) = (rows(&p.t, 0, Some(&w.keys[0]), 1), || rows(&p.t, 0, None, 1));
    let message = account::prove(&mut w.signers[0], &w.keys[0], &KID, b"c", own, shadow()).unwrap();
    let tail = account::summarize(&w.roster, &KID, b"c", shadow(), &message).unwrap().tail;
    for (keys, want) in [(&w.keys[1], Ok(())), (&w.keys[2], ORDER), (&other[1], ORDER)] {
        let (made, seen) = (Some(&w.keys[1]), (&p.names[..], &record));
        let (sheet, mirror) =
            (|| Sheet::new(&p.t, 0, made), || p.fill(Mirror::holder(p.plan.clone()), Some(1)));
        assert_eq!(sheet().check(Some(keys), &mut mirror(), seen, &Unread, p.checks[0]), want);
        assert_eq!(sheet().closed(Some(keys), &mut mirror(), seen, &Unread, 0), want);
        assert_eq!(sheet().word(Some(keys), (&KID, 1, &KID), (15, &[Ring::K], Ring::K), None), want);
        let answer = account::answer(&w.roster, keys, &KID, b"c", &tail, rows(&p.t, 0, made, 1));
        assert_eq!(answer.map(drop), want);
    }
}

#[test]
fn a_prover_takes_its_own_sheet_and_a_shadow_of_the_same_form() {
    let t = terms(1);
    let (World { keys, mut signers, .. }, other) = (World::new(&t), foreign(&t));
    let mut prove = |by: &Keys, made: &Keys, shadow| {
        account::prove(&mut signers[0], by, &KID, b"c", rows(&t, 0, Some(made), 1), shadow).map(drop)
    };
    assert_eq!(prove(&keys[0], &keys[0], rows(&t, 0, None, 1)), Ok(()));
    for (by, made) in [(&other[0], &keys[0]), (&keys[0], &keys[1]), (&keys[1], &keys[1])] {
        assert_eq!(prove(by, made, rows(&t, 0, None, 1)), ORDER);
    }
    let mut no_row = Sheet::new(&t, 0, None);
    assert_eq!(no_row.plain(Ring::K, 1, &f(1)), ORDER);
    for shadow in [rows(&t, 1, None, 1), rows(&t, 0, Some(&keys[0]), 1), no_row] {
        assert_eq!(prove(&keys[0], &keys[0], shadow), ORDER);
    }
}

#[test]
fn rows_of_a_run_keep_their_bounds() {
    let (p, two_checks) = (small(terms(1), 15, (1, 1), true), Play::new(1, 15, 1, true, 1).checks);
    let keys = foreign(&p.t);
    let (own, names) = (Some(&keys[1]), vec![p.names[0]; 256]);
    let (sheet, mirror) = (|| Sheet::new(&p.t, 0, own), || p.fill(Mirror::holder(p.plan.clone()), Some(1)));
    let check = |count: usize, record: Record, c: usize| {
        sheet().check(own, &mut mirror(), (&names[..count], &record), &Unread, two_checks[c])
    };
    let closed =
        |count: usize, at| sheet().closed_at(own, &mut mirror(), (&names[..count], &record(3)), &Unread, at);
    assert_eq!([check(255, record(3), 0), closed(255, (0, 2)), closed(1, (0xffff, 2))], [Ok(()); 3]);
    assert_eq!([check(256, record(3), 0), check(1, record(3), 1), check(1, record(2), 0)], [ORDER; 3]);
    assert_eq!([closed(256, (0, 2)), closed(1, (0, 3)), closed(1, (1 << 16, 2))], [ORDER; 3]);
    assert_eq!(check(1, decoded(3, &[0]).unwrap(), 0), Err(Abort::Malformed));
}

#[test]
fn rows_come_from_a_closed_firm_run_of_the_prover() {
    let (p, record) = (small(terms(1), 7, (1, 1), false), record(1));
    let (keys, mut plain) = (foreign(&p.t), Program::run(&p.t, 15, true, false));
    let x = plain.given(Ring::Residue, 4, 0, 0);
    plain.open(Form::linear(x), 15, 0);
    let closed = |t: Terms, j, plan: &Plan| {
        let own = Some(&keys[1]);
        Sheet::new(&t, j, own).closed(own, &mut Mirror::holder(plan.clone()), (&[], &record), &Unread, 0)
    };
    assert_eq!(closed(p.t, 0, &p.plan), Ok(()));
    assert_eq!([closed(p.t, 0, &batch(&p.t, 7)), closed(p.t, 0, &plain.grow().unwrap())], [ORDER; 2]);
    let other = Terms { holders: [4; 64], ..p.t };
    assert_eq!([(other, 0), (p.t, 3), (p.t, 32)].map(|x| closed(x.0, x.1, &p.plan)), [ORDER; 3]);
    let mut run = Run::open_firm(&keys[0], &KID, &p.names, p.plan.clone(), &[1; 64]).unwrap();
    let on =
        |run: &Run| Sheet::new(&p.t, 0, None).closed(None, &mut Mirror::of_run(run), (&[], &record), run, 0);
    assert_eq!(on(&run), ORDER);
    run.close();
    assert_eq!(on(&run), Ok(()));
}

/// One message for all rounds.
struct Message(Vec<u8>);

impl Sent for Message {
    fn closed(&self) -> bool {
        true
    }

    fn message(&self, _: usize, _: usize) -> &[u8] {
        &self.0
    }

    fn shadow(&self, _: usize) -> Result<(Mirror, Record), Abort> {
        Err(Abort::Order)
    }
}

#[test]
fn a_shadow_takes_messages_of_the_right_length() {
    let p = small(terms(1), 15, (1, 1), false);
    let closed = |len| {
        let mut mirror = p.fill(Mirror::of_relay(&Relay::open(p.plan.clone(), &KID)), None);
        Sheet::new(&p.t, 0, None).closed(None, &mut mirror, (&p.names, &record(2)), &Message(vec![0; len]), 0)
    };
    let len = p.plan.sent(1, 0);
    assert_eq!([len, len + 1, len - 1].map(closed), [Ok(()), ORDER, ORDER]);
}

#[test]
fn words_wait_for_the_same_record_vectors_and_prover() {
    let p = small(terms(1), 15, (2, 2), false);
    let mut w = World::new(&p.t);
    let ran = run(&w.keys, &p, 0, &none).unwrap();
    let (real, other, own) = (ran.relay.shadow(1).unwrap().1, record(2), Some(&w.keys[2]));
    for (before, attempt) in [(&real, 1), (&real, 0), (&other, 1)] {
        let mut mirror = p.fill(Mirror::holder(p.plan.clone()), Some(2));
        mirror.serve(15);
        Sheet::new(&p.t, 0, own).closed(own, &mut mirror, (&p.names, before), &Unread, attempt).unwrap();
        let (mut mine, mut shadow) = (Sheet::new(&p.t, 2, own), Sheet::new(&p.t, 2, None));
        mine.closed(own, &mut mirror, (&p.names, &real), &Unread, 1).unwrap();
        let mut kept = p.fill(Mirror::of_relay(&ran.relay), None);
        shadow.closed(None, &mut kept, (&p.names, &real), &ran.relay, 1).unwrap();
        assert!(account::prove(&mut w.signers[2], &w.keys[2], &KID, b"c", mine, shadow).is_ok());
    }
}

#[test]
fn the_row_of_a_word_takes_a_tally_that_can_stand() {
    let (t, one) = (terms(1), k(1));
    let keys = foreign(&t);
    let word = |j, senders, rings: &[Ring], claim| {
        Sheet::new(&t, j, None).word(None, (&KID, 1, &KID), (senders, rings, Ring::K), claim)
    };
    let all = [Ring::K, Ring::F, Ring::P26, Ring::L(17)];
    assert_eq!(word(0, 7, &all[..3], Some(&one)), Ok(()));
    let senders = [(0, 3), (3, 7), (0, 0b10111), (32, 7)];
    assert_eq!(senders.map(|x| word(x.0, x.1, &all[..1], Some(&one))), [ORDER; 4]);
    let rings = [&all[..], &all[1..], &[Ring::K; 2], &[Ring::K, Ring::Large6]];
    assert_eq!(rings.map(|x| word(0, 7, x, Some(&one))), [ORDER; 4]);
    assert_eq!([None, Some(&k(2))].map(|x| word(0, 7, &all[..1], x)), [ORDER; 2]);
    let (own, label) = (Some(&keys[1]), (&KID, 1, &KID));
    assert_eq!(Sheet::new(&t, 0, own).word(own, label, (7, &all[..1], Ring::K), Some(&one)), ORDER);
}

#[test]
fn the_name_of_the_row_of_a_word_reads_its_tally() {
    let t = terms(1);
    let World { keys, mut signers, .. } = World::new(&t);
    let row = |keys: Option<&Keys>, (rid, round, view, senders, ring): (u8, usize, u8, Set, Ring)| {
        let (mut out, claim) = (Sheet::new(&t, 0, keys).without(rule::TRUE_ROWS, None), k(1));
        let (label, claim) = ((&[rid; 64], round, &[view; 64]), keys.is_none().then_some(&claim));
        out.word(keys, label, (senders, &[Ring::K, ring], Ring::K), claim).unwrap();
        out
    };
    let mut prove = |other| {
        let own = row(Some(&keys[0]), (1, 1, 1, 15, Ring::F));
        account::prove(&mut signers[0], &keys[0], &KID, b"c", own, row(None, other)).map(drop)
    };
    assert_eq!(prove((1, 1, 1, 15, Ring::F)), Ok(()));
    let others = [(2, 1, 1, 15), (1, 2, 1, 15), (1, 1, 2, 15), (1, 1, 1, 7)];
    assert_eq!(others.map(|x| prove((x.0, x.1, x.2, x.3, Ring::F))), [ORDER; 4]);
    assert_eq!(prove((1, 1, 1, 15, Ring::P26)), ORDER);
}

#[test]
fn rows_have_the_form_of_their_ring() {
    let sheet = || Sheet::new(&terms(1), 0, None);
    let empty = || {
        let (words, residues, wide) = (Data::Words(vec![]), Data::Residues(vec![]), Data::Wide(vec![]));
        [words, residues, k(0), f(0), Data::P(vec![]), Data::L(vec![]), wide, Data::Large(vec![]), Data::None]
    };
    let rings = [Ring::Bit, Ring::Short, Ring::K, Ring::F, Ring::P26, Ring::L(22), Ring::Large, Ring::Large6];
    for (i, ring) in rings.into_iter().enumerate() {
        let taken = empty().map(|x| sheet().plain(ring, 0, &x).is_ok());
        assert_eq!(taken, core::array::from_fn(|at| at == i));
    }
    assert!(empty().iter().all(|x| sheet().plain(Ring::Z(17), 0, x) == ORDER));
    assert_eq!([0, 1, 2].map(|count| sheet().plain(Ring::K, count, &k(1))), [ORDER, Ok(()), ORDER]);
    let row = |left, right| sheet().row(Ring::K, &left, &right, &k(1));
    assert_eq!([row(k(0), k(0)), row(f(0), k(0)), row(k(0), f(0))], [Ok(()), ORDER, ORDER]);
}

#[test]
fn a_refused_row_leaves_no_product() {
    let t = terms(1);
    let World { keys, mut signers, .. } = World::new(&t);
    let sheet = |keys, x| {
        let mut out = Sheet::new(&t, 0, keys);
        assert_eq!(out.row(Ring::K, &Data::K(vec![x]), &Data::K(vec![x]), &f(1)), ORDER);
        out.plain(Ring::K, 1, &k(1)).unwrap();
        out
    };
    let (own, shadow) = (sheet(Some(&keys[0]), K::ONE), sheet(None, K::ZERO));
    assert!(account::prove(&mut signers[0], &keys[0], &KID, b"c", own, shadow).is_ok());
}

#[test]
fn a_summary_takes_a_shadow_with_one_row_to_most() {
    let t = terms(1);
    let w = World::new(&t);
    let fault = |sheet| account::summarize(&w.roster, &KID, b"c", sheet, &[]).err();
    let product = |count| {
        let mut out = Sheet::new(&t, 0, None);
        out.row(Ring::K, &k(count), &k(count), &k(1)).unwrap();
        out
    };
    assert_eq!([rows(&t, 0, None, MOST), product(MOST - 1)].map(fault), [Some(Fault::Named(1)); 2]);
    let (none, holder) = (rows(&t, 0, None, 0), rows(&t, 0, Some(&w.keys[1]), 1));
    assert_eq!(
        [rows(&t, 0, None, MOST + 1), product(MOST), none, holder].map(fault),
        [Some(Fault::Order); 4]
    );
}

#[test]
fn a_case_has_most_bytes_at_most() {
    let t = terms(1);
    let (World { keys, mut signers, roster }, case) = (World::new(&t), vec![1; MOST_BYTES + 1]);
    let shadow = || rows(&t, 0, None, 1);
    let mut prove = |case| {
        account::prove(&mut signers[0], &keys[0], &KID, case, rows(&t, 0, Some(&keys[0]), 1), shadow())
    };
    assert_eq!(prove(&case), Err(Abort::Order));
    let message = prove(&case[1..]).unwrap();
    assert_eq!(account::summarize(&roster, &KID, &case, shadow(), &message).err(), Some(Fault::Order));
    let tail = account::summarize(&roster, &KID, &case[1..], shadow(), &message).unwrap().tail;
    let signed = |case| account::signed(&roster, &KID, case, &tail).map(|x| x.0);
    assert_eq!([signed(&case[1..]), signed(&case)], [Ok(0), Err(Abort::Malformed)]);
}

#[test]
fn a_record_has_one_view_to_most_views() {
    let all = [1, MOST_VIEWS, 0, MOST_VIEWS + 1].map(|count| decoded(count, &[]).err());
    assert_eq!(all, [None, None, Some(Abort::Malformed), Some(Abort::Malformed)]);
    let p = small(terms(1), 15, (1, 1), false);
    let ran = run(&foreign(&p.t), &p, 0, &none).unwrap();
    assert_eq!([1, 2].map(|done| Record::of_relay(&ran.relay, done).map(drop)), [Ok(()), ORDER]);
}

/// Each check opens 544 bytes in each of two slots. All messages are zeros, but for the commits.
#[test]
fn the_replies_of_a_record_fit_their_count_of_two_bytes() {
    let mut p = Program::firm_run(&terms(1), 7);
    p.check_ring(17);
    p.pack(true);
    let check = |a: usize| {
        p.named(a, 0);
        for slot in 0..2 {
            p.turn_to(slot);
            let [x, s, r] = [0; 3].map(|_| p.given(Ring::Z(17), 256, 0, 0));
            p.open(Form { products: Vec::new(), linear: Some(r), star: Some((x, s)) }, 7, 0);
        }
        p.tally(1, 1 + 2 * a)
    };
    let checks: Vec<_> = (0..61).map(check).collect();
    let plan = p.grow().unwrap();
    let (mut relay, last) = (Relay::open(plan.clone(), &KID), plan.commit(checks[60]) - 1);
    for r in 1..last + 1 {
        let mut sent: Vec<_> = (0..3).map(|j| vec![0; plan.sent(r, j)]).collect();
        if let Some(c) = checks.iter().position(|c| plan.commit(*c) == r) {
            let name = hash::digest("seed-engine/firm-tally", &[&KID, &[c as u8, 0, c as u8, 0]]);
            for (j, m) in sent.iter_mut().enumerate() {
                let (at, entry) = (m.len() - 64, [&name[..], &relay.views()[r - 1], &[j as u8], &[0; 576]]);
                m[at..].copy_from_slice(&hash::digest("seed-engine/firm-commit", &entry));
            }
        }
        relay.round_firm(&sent).unwrap();
    }
    let bytes = |done| Record::of_relay(&relay, done).map(|x| x.encode().len() - 4 - 64 * x.views.len());
    assert_eq!([last - 1, last].map(bytes), [Ok(120 * 544), Err(Abort::Order)]);
}

/// So no plan reaches the refusals of whole places outside the check, of products, and of masks and parts at stars.
#[test]
fn a_firm_run_has_no_place_without_rows() {
    let rings = [Ring::Bit, Ring::Residue, Ring::Short, Ring::Z(17), Ring::K, Ring::F, Ring::P26];
    let grows = |packs: bool, place: fn(&mut Program, Wire)| {
        rings.map(|ring| {
            let mut p = Program::firm_run(&terms(1), 15);
            p.check_ring(17);
            p.pack(packs);
            let x = p.given(ring, 256, 0, 0);
            place(&mut p, x);
            p.grow().is_ok() as u8
        })
    };
    let both = |place| [grows(false, place), grows(true, place)];
    let (small, none) = ([1, 1, 1, 0, 0, 0, 0], [0; 7]);
    assert_eq!(both(|p, x| _ = p.open(Form::linear(x), 15, 0)), [small, [1, 1, 1, 1, 0, 0, 0]]);
    assert_eq!(both(|p, x| _ = p.keep(Form::linear(x), 15, 0)), [small; 2]);
    assert_eq!(both(|p, x| _ = p.open_parts(&[x], 15, 0)), [small; 2]);
    assert_eq!(both(|p, x| _ = p.open(Form::product(x, x, None), 15, 0)), [none; 2]);
    let star = |p: &mut Program, x| _ = p.open(Form { star: Some((x, x)), ..Form::linear(x) }, 15, 0);
    assert_eq!(both(star), [none, [0, 0, 0, 1, 0, 0, 0]]);
}
