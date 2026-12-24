//! The sealed form: honest runs, refusals, and plays by copies beside their twins.
mod common;

use common::moves::SEEDS;
use common::rings::Bare;
use common::sealed::{BUILD, Case, attached, set_up, start};
use common::signer::{self, Attempt, SETTINGS, Script, names};
use common::{KID, Play, dealt, generated, honest, parties, plain, terms};
use harness::seed::Seeds;
use harness::{Meter, Vectors};
use seed_engine::hash::{self, Digest};
use seed_engine::keys::{Keys, Terms};
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Family, Form, Plan, Program, Ring, members};
use seed_engine::relay::Relay;
use seed_engine::run::Run;
use seed_engine::sealed::{self, Process, rule};
use seed_engine::setup::Setup;
use seed_engine::{Abort, Set, setup};

/// A new process on the same store.
fn copy(keys: &Keys) -> Keys {
    if keys.sealed() {
        sealed::load(&keys.encode(), &mut Process::new(&BUILD))
    } else {
        Keys::decode(&keys.encode())
    }
    .unwrap()
}

fn salt(keys: &mut Keys) -> Salt {
    Salt::sealed(keys, &KID, &[0; 64], &[1; 64]).unwrap_or_else(|_| Salt::draw(keys, &KID, &[1; 64]))
}

/// A recorded batch, whose parties can be started again on its name.
struct Record<'a> {
    keys: &'a [Keys],
    play: &'a dyn Play,
    request: Request,
    rules: u64,
    sent: Vec<Vec<Vec<u8>>>,
    replies: Vec<Vec<Vec<u8>>>,
}

impl<'a> Record<'a> {
    fn new(keys: &'a [Keys], play: &'a dyn Play, rules: u64) -> Record<'a> {
        let (ids, p) = (play.plan().targets(), play.plan().parties());
        let salts = ids.iter().map(|&j| salt(&mut copy(&keys[j])).bytes()).collect();
        let (setup, body) = (keys[0].name, Vec::new());
        let request =
            Request { kid: KID, setup, preparers: p.preparers, outsiders: p.outsiders, body, salts };
        let mut out = Record { keys, play, request, rules, sent: Vec::new(), replies: Vec::new() };
        let mut relay = Relay::new(play.plan().clone(), &out.request.name(b""));
        if rules & rule::TAGS != 0 {
            relay.without_tags();
        }
        let (mut runs, mut now): (Vec<_>, Vec<_>) = ids.iter().map(|&j| out.start(j)).unzip();
        while !runs[0].waits_for_verdict() {
            let replies = relay.round(&now).unwrap();
            let next = ids.iter().map(|&j| out.step(j, &mut runs[j], &replies[j]).unwrap()).collect();
            out.sent.push(std::mem::replace(&mut now, next));
            out.replies.push(replies);
        }
        out
    }

    fn start(&self, j: usize) -> (Run, Vec<u8>) {
        let (mut keys, plan) = (copy(&self.keys[j]), self.play.plan().clone());
        let salt = salt(&mut keys);
        Run::start_without(&keys, salt, &self.request, b"", plan, self.rules).unwrap()
    }

    fn step(&self, j: usize, run: &mut Run, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        run.take(&self.keys[j], reply)?;
        self.play.before(j, run)?;
        run.send(&self.keys[j])
    }

    /// A copy of j, whose reply to round r - 1 has one bit changed, with its message of round r.
    fn astray(&self, j: usize, r: usize, at: usize) -> Result<(Run, Vec<u8>), Abort> {
        let (mut run, mut out) = self.start(j);
        for step in 0..r {
            let mut reply = self.replies[step][j].clone();
            reply[at.min(31)] ^= (step + 1 == r) as u8;
            out = self.step(j, &mut run, &reply)?;
        }
        Ok((run, out))
    }
}

/// The tag of guard l toward j in its message.
fn tag(plan: &Plan, r: usize, l: usize, j: usize, message: &[u8]) -> Vec<u8> {
    let to = members(plan.sealers(r).0 & !(1 << l));
    let at = message.len() - 32 * (to.len() - to.iter().position(|&x| x == j).unwrap());
    message[at..at + 32].to_vec()
}

#[test]
fn batches_pass_under_any_guards() {
    for (kind, guards, lean) in
        [(0, 7, false), (0, 31, false), (1, 0b10101, false), (2, 3, false), (2, 15, true)]
    {
        let keys = set_up(&mut Meter::new(6), &Case::new(kind, None, 0, false).terms, SEEDS).unwrap();
        let case = Case::new(kind, Some(keys[0].terms), guards, lean);
        case.check(&honest(&mut Meter::new(6), &keys, &case, SEEDS, 0).unwrap());
        let sealed = (1..=case.plan.rounds()).filter(|&r| case.plan.sealers(r).0 != 0).count();
        assert!(case.plan.sealers(1).0 == 0 && sealed > 0);
    }
}

#[test]
fn a_place_is_sealed_unless_its_senders_hold_the_guards() {
    let t = terms(5, 1);
    let mut p = Program::new(&t, parties(1, 5, 5));
    p.guard(3, false);
    let x = p.source(Family::All, Ring::Bit, 8);
    for (round, panel) in [0b1100, 0b1100, 0b0111, 0b0110, 0b0011].into_iter().enumerate() {
        p.open(Form::linear(x), panel, round);
    }
    p.input(0, Ring::Bit, 8, 6);
    p.open(Form::linear(x), 0b110, 5);
    p.seal(true);
    p.open(Form::linear(x), 0b111, 6);
    p.seal(false);
    p.open(Form::linear(x), 0b111, 7);
    let plan = p.finish().unwrap();
    let all: Vec<_> = (1..9).map(|r| plan.sealers(r)).collect();
    assert_eq!(all, [(0, 0), (12, 0), (0, 0), (6, 0), (0, 0), (7, 1), (7, 0), (0, 0)]);
    assert_eq!([0, 1, 2, 3].map(|j| plan.sent(4, j)), [64, 33, 1, 0]);
    assert_eq!([0, 1].map(|j| plan.replied(6, j)), [33, 2]);
}

#[test]
fn guards_keep_their_rules() {
    let build = |t, m, guards: Set, lean, early: bool| {
        let mut p = Program::new(&t, common::programs::all(&common::terms(m, 1)));
        let x = p.source(Family::All, Ring::Bit, 8);
        if early {
            p.open(Form::linear(x), 3, 0);
        }
        p.guard(guards, lean);
        p.open(Form::linear(x), 15, 0);
        p.finish().is_ok()
    };
    let (one, two) = (terms(5, 1), common::programs::spare(1));
    assert!(build(one, 4, 3, false, false) && build(two, 4, 15, true, false));
    assert!(
        !build(one, 4, 1, false, false) && !build(one, 4, 17, false, false) && !build(one, 4, 3, false, true)
    );
    assert!(!build(one, 4, 15, true, false) && !build(two, 4, 7, true, false));
    let run = |guards, seal: bool| {
        let mut p = Program::run(&one, 7, true, true);
        if guards != 0 {
            p.guard(guards, false);
        }
        p.seal(seal);
        let w = p.given(Ring::Bit, 8, 0, 0);
        p.open(Form::linear(w), 7, 0);
        p.grow()
    };
    assert!(run(7, false).is_ok() && run(3, false).is_err() && run(0, false).is_err());
    let (keys, (g, item)) = (attached(&one, SEEDS), names(0, 0));
    let grows =
        |seal| Run::open(&keys[0], &g, &[item], run(7, false).unwrap())?.grow(&keys[0], run(7, seal)?);
    assert!(grows(false).is_ok() && grows(true).is_err());
    let drops = |seal| Run::open(&keys[0], &g, &[item], run(7, true).unwrap())?.grow(&keys[0], run(7, seal)?);
    assert!(drops(true).is_ok() && drops(false).is_err());
    let mut twice = Program::run(&one, 7, true, true);
    twice.guard(7, false);
    twice.guard(7, false);
    assert!(twice.grow().is_err());
    #[cfg(feature = "firm")]
    for firm in [false, true] {
        let mut p = if firm { Program::firm_run(&two, 15) } else { Program::run(&two, 15, true, false) };
        p.guard(15, false);
        assert_eq!(p.grow().is_err(), firm);
    }
    let mut bare = Program::run(&one, 7, true, true);
    let w = bare.given(Ring::Bit, 8, 0, 0);
    bare.open(Form::linear(w), 7, 0);
    let plan = bare.grow().unwrap();
    assert!(Relay::open(run(7, false).unwrap(), &g).grow(plan.clone()).is_err());
    assert!(Relay::open(plan, &g).grow(run(7, false).unwrap()).is_err());
    // After a Verdict an open place may be packed, and a kept one is sealed.
    for kept in [false, true] {
        let mut p = Program::run(&two, 15, true, false);
        p.guard(15, false);
        let w = p.given(Ring::Short, 8, 0, 0);
        p.open(Form::linear(w), 15, 0);
        let check = p.check(0);
        p.named(0, 1);
        p.pack(true);
        let after = p.verdict(check);
        if kept {
            p.keep(Form::linear(w), 15, after);
        } else {
            p.open(Form::linear(w), 15, after);
        }
        assert_eq!(p.grow().unwrap().sealers(after + 1).0, 15 * kept as Set);
    }
}

#[test]
fn plan_keys_and_salt_are_all_sealed_or_all_plain() {
    let t = terms(5, 2);
    let keys = [dealt(&t, SEEDS).remove(0), attached(&t, SEEDS).remove(0)];
    for case in 0..8 {
        let (k, plan) = (&keys[case & 1], Case::new(1, None, 7 * (case as Set >> 2), false).plan);
        let salt = if case & 2 > 0 { salt(&mut copy(&keys[1])) } else { Salt::draw(k, &KID, &[1; 64]) };
        let salts = vec![salt.bytes(); 5];
        let request = Request { kid: KID, setup: k.name, preparers: 31, outsiders: 0, body: vec![], salts };
        assert_eq!(Run::start(k, salt, &request, b"", plan).is_ok(), case % 7 == 0);
    }
    assert!(
        Salt::sealed(&mut copy(&keys[0]), &KID, &[0; 64], &[1; 64]).is_err()
            && keys[0].own(&[0; 64]).is_none()
    );
    let a = Attempt::new(&signer::terms(5, 2, 1), 1);
    let (plan, (g, item)) = (Script::new(&a, 31, false, 0).stage(0), names(0, 0));
    let other = attached(&a.terms, SEEDS).remove(0);
    assert!(Run::open(&other, &g, &[item], plan).is_err());
    let empty = Program::run(&a.terms, 31, true, true).grow().unwrap();
    assert!(Run::open(&other, &g, &[item], empty).is_err());
    let (t, claims) = (terms(5, 1), |t: &Terms| {
        let mut p = Program::new(t, common::programs::all(t));
        let x = p.source(Family::Known(0, 0), Ring::Bit, 8);
        p.claim(Form::product(x, x, Some(x)));
        p.output(x);
        Bare(p.finish().unwrap())
    });
    assert!(honest(&mut Meter::new(5), &dealt(&t, SEEDS), &claims(&t), SEEDS, 0).is_ok());
    assert!(honest(&mut Meter::new(5), &attached(&t, SEEDS), &claims(&t), SEEDS, 0).is_err());
}

#[test]
fn a_process_draws_each_salt_once_and_a_salt_names_its_store() {
    let t = terms(3, 1);
    let (mut sealed_keys, mut plain_keys) = (attached(&t, SEEDS).remove(0), dealt(&t, SEEDS).remove(0));
    assert!(salt(&mut plain_keys).bytes() == salt(&mut plain_keys).bytes());
    let first = salt(&mut sealed_keys).bytes();
    assert!(salt(&mut sealed_keys).bytes() != first && salt(&mut copy(&sealed_keys)).bytes() == first);
    let other = |kid: &Digest, store: &Digest, build: &Digest| {
        let mut keys = sealed::load(&sealed_keys.encode(), &mut Process::new(build)).unwrap();
        Salt::sealed(&mut keys, kid, store, &[1; 64]).unwrap().bytes() != first
    };
    assert!(!other(&KID, &[0; 64], &BUILD) && other(&[0; 64], &[0; 64], &BUILD));
    assert!(other(&KID, &[1; 64], &BUILD) && other(&KID, &[0; 64], &[6; 64]));
    assert!(salt(&mut marked(&sealed_keys, 1)).bytes() != first);
    // The bytes are known, and another lasting key gives another salt.
    let mut stranger =
        sealed::attach(dealt(&t, SEEDS).remove(0), &[9; 32], &mut Process::new(&BUILD)).unwrap();
    assert!(salt(&mut stranger).bytes() != first && stranger.own(&KID) != sealed_keys.own(&KID));
}

/// The keys of holder 0 with another mark toward l.
fn marked(keys: &Keys, l: usize) -> Keys {
    let (mut b, n) = (keys.encode().to_vec(), keys.terms.n);
    let (end, at) = (b.len() - 64, b.len() - 32 - 64 * n);
    let first: Vec<_> = b[at - 64..at].iter().map(|x| !x).collect();
    b[at + 32 + 64 * (l - 1)] ^= 1;
    let mark = hash::short(b[at..at + 32].try_into().unwrap(), "seed-engine/print-mark", &[&[0], &keys.name]);
    let sum = hash::digest("seed-engine/sealed-form", &[&first, &mark, &b[at + 32..end]]);
    b[end..].copy_from_slice(&sum);
    sealed::load(&b, &mut Process::new(&BUILD)).unwrap()
}

#[test]
fn later_steps_refuse_another_store_and_join_reads_the_echo() {
    let case = Case::new(1, None, 7, false);
    let mut keys = attached(&case.terms, SEEDS);
    let record = Record::new(&keys, &case, 0);
    let swapped = [
        copy(&keys[0]),
        sealed::load(&keys[0].encode(), &mut Process::new(&[6; 64])).unwrap(),
        marked(&keys[0], 3),
    ];
    let ends = swapped.each_ref().map(|k| record.start(0).0.take(k, &record.replies[0][0]));
    assert_eq!(ends, [Ok(()), Err(Abort::Order), Err(Abort::Order)]);
    let start = |k: &Keys| Run::start(k, salt(&mut copy(&keys[0])), &record.request, b"", case.plan.clone());
    assert_eq!(swapped.each_ref().map(|k| start(k).is_ok()), [true, false, false]);
    keys[0] = marked(&keys[0], 3);
    let end = plain(&mut Meter::new(5), &keys, &case, SEEDS, 0).unwrap();
    assert_eq!([0, 3].map(|j| end.ends[j].err()), [Some(Abort::Test); 2]);
}

#[test]
fn the_stored_form_is_its_own() {
    let keys = set_up(&mut Meter::new(4), &terms(4, 1), SEEDS).unwrap();
    let b = keys[2].encode();
    assert!(b.len() == keys[2].stored_bytes() && b[b.len() - 64..] == keys[2].digest()[..]);
    assert!(copy(&keys[2]).encode() == b && Keys::decode(&b).is_err());
    assert!(Keys::decode(&b[..b.len() - 288]).is_err());
    for at in [0, 70, b.len() - 290, b.len() - 280, b.len() - 70, b.len() - 1] {
        let mut bad = b.to_vec();
        bad[at] ^= 1;
        assert_eq!(sealed::load(&bad, &mut Process::new(&BUILD)).err(), Some(Abort::Malformed));
    }
    let plain_keys = generated(&mut Meter::new(4), &terms(4, 1), SEEDS).remove(0);
    for bad in [&b[..b.len() - 1], &b[..100], &[], &[0; 500], &plain_keys.encode()[..]] {
        assert_eq!(sealed::load(bad, &mut Process::new(&BUILD)).err(), Some(Abort::Malformed));
    }
    assert!(sealed::attach(plain_keys, &[1; 32], &mut Process::new(&BUILD)).is_err());
    assert!(
        sealed::attach(attached(&terms(4, 1), SEEDS).remove(0), &[1; 32], &mut Process::new(&BUILD)).is_err()
    );
}

#[test]
fn sealed_dealt_keys_give_no_plain_string() {
    let t = terms(4, 1);
    let (plain, sealed_keys) = (dealt(&t, SEEDS).remove(1), attached(&t, SEEDS).remove(1));
    assert!(plain.sent().is_some() && sealed_keys.origin() == plain.origin());
    assert!(sealed_keys.sent().is_none() && copy(&sealed_keys).sent().is_none());
}

#[test]
fn copies_in_a_set_up_repeat_their_ciphertexts_and_a_stale_one_fails() {
    let t = terms(3, 1);
    let first =
        |run: u8| (0..3).map(|j| start(&t, j, SEEDS, &[run; 64]).unwrap()).unzip::<_, _, Vec<_>, Vec<_>>();
    let ciphertexts = |run| {
        let (states, salts) = first(run);
        let replies = setup::relay(&t, 1, &salts).unwrap();
        states.into_iter().zip(&replies).map(|(s, r)| s.step(r).unwrap()).unzip::<_, _, Vec<_>, Vec<_>>()
    };
    assert!(ciphertexts(0).1 == ciphertexts(0).1 && ciphertexts(0).1 != ciphertexts(1).1);
    // A recorded ciphertext of another run gives another key, and the echo fails.
    let (mut states, mut sent) = ciphertexts(0);
    sent[1] = ciphertexts(1).1.remove(1);
    for round in 2..setup::ROUNDS {
        let replies = setup::relay(&t, round, &sent).unwrap();
        (states, sent) = states.into_iter().zip(&replies).map(|(s, r)| s.step(r).unwrap()).unzip();
    }
    let replies = setup::relay(&t, setup::ROUNDS, &sent).unwrap();
    assert!(states.into_iter().zip(&replies).all(|(s, r)| s.finish(r).err() == Some(Abort::Test)));
}

/// All parties but one guard are copied and led to another view. No sealed message opens there, but for the twins in
/// which this guard is copied too. A run whose stream reads no tag gives the clear bytes.
#[test]
fn a_seal_opens_on_one_view() {
    for (kind, guards, good) in [(0, 0b10011, 1), (1, 0b111, 2), (2, 0b11, 0)] {
        let case = Case::new(kind, None, guards, false);
        let (keys, plan, mut tried) = (attached(&case.terms, SEEDS), &case.plan, 0);
        let (held, bare) = (Record::new(&keys, &case, 0), Record::new(&keys, &case, rule::TAGS));
        for r in 2..=plan.rounds() {
            for j in members(plan.sealers(r).0 & !(1 << good)) {
                let others = members(guards & !(1 << j));
                let ends: Result<Vec<_>, _> =
                    others.iter().chain([&j]).map(|&l| held.astray(l, r, 0)).collect();
                let (Ok(ends), Ok((_, mut clear))) = (ends, bare.astray(j, r, 0)) else { continue };
                let (run, message) = &ends[others.len()];
                if ends.iter().any(|e| e.0.digest() != run.digest()) {
                    continue;
                }
                let own = (guards >> j & 1) * (plan.sealers(r).0.count_ones() - 1);
                let len = message.len() - 32 * own as usize;
                sealed::open(guards, r, &run.digest(), j, &[], &mut clear[..len]);
                let opens = |all: bool| {
                    let from = |(i, &l): (usize, &usize)| {
                        tag(plan, r, l, j, if l == good && !all { &held.sent[r][l] } else { &ends[i].1 })
                    };
                    let (tags, mut b) =
                        (others.iter().enumerate().flat_map(from).collect::<Vec<_>>(), message.clone());
                    sealed::open(guards, r, &run.digest(), j, &tags, &mut b[..len]);
                    b[..len] == clear[..len]
                };
                assert!(opens(true) && !opens(false));
                assert!(message[..len & !15].chunks(16).zip(clear.chunks(16)).all(|(a, b)| a != b));
                tried += 1;
            }
        }
        assert!(tried > 3, "{kind} {tried}");
    }
}

/// A copy on a false view seals a list. If it went on, its tag toward a cheater would test guesses at the list.
#[test]
fn the_sum_of_tags_comes_before_the_chain() {
    let t = terms(3, 1);
    let mut p = Program::new(&t, parties(1, 3, 3));
    p.guard(7, false);
    let a = p.source(Family::All, Ring::Bit, 8);
    p.open(Form::linear(a), 7, 0);
    let wires = [p.input(0, Ring::Bit, 8, 2), p.input(2, Ring::Bit, 8, 3)];
    struct Lists(Bare, [seed_engine::program::Wire; 2]);
    impl Play for Lists {
        fn plan(&self) -> &Plan {
            &self.0.0
        }
        fn before(&self, me: usize, run: &mut Run) -> Result<(), Abort> {
            if me != 1 && run.done() == 1 + me / 2 {
                run.enter_bits(self.1[me / 2], vec![run.digest()[0] as u64]);
            }
            Ok(())
        }
    }
    let (play, keys) = (Lists(Bare(p.finish().unwrap()), wires), attached(&t, SEEDS));
    for rules in [0, rule::SUM] {
        let record = Record::new(&keys, &play, rules);
        let (mut run, _) = record.astray(0, 2, 0).unwrap();
        let (view, next) = (run.digest(), record.step(0, &mut run, &record.replies[2][0]));
        let fits = |list: u8| {
            let g = hash::close(hash::chain(2, &view).with(&[list])).0;
            let mut want = [0; 32];
            keys[2].pair_stream(0, "seed-engine/seal-tag", &[&[3, 0], &g, &[0, 2]]).squeeze(&mut want);
            next.as_ref().is_ok_and(|m| m[m.len() - 32..] == want)
        };
        assert_eq!((0..=255).filter(|&x| fits(x)).count(), (rules != 0) as usize);
        assert_eq!(next.err(), (rules == 0).then_some(Abort::Test));
    }
}

/// Each sender of an input, a note or a cut place tests each byte of the sum.
#[test]
fn each_list_waits_for_the_whole_sum() {
    for kind in 0..2 {
        let case = Case::new(kind, None, 7, false);
        let (keys, plan, mut tried) = (attached(&case.terms, SEEDS), &case.plan, 0);
        let record = Record::new(&keys, &case, 0);
        for r in 2..=plan.rounds() {
            for (j, at) in
                members(plan.sealers(r).1).into_iter().take(1).flat_map(|j| (1..33).map(move |at| (j, at)))
            {
                let mut run = record.start(j).0;
                (0..r).for_each(|step| drop(record.step(j, &mut run, &record.replies[step][j]).unwrap()));
                let mut reply = record.replies[r][j].clone();
                let len = reply.len();
                reply[len - at] ^= 128;
                assert_eq!(run.take(&keys[j], &reply), Err(Abort::Test));
                tried += 1;
            }
        }
        assert!(tried >= 9);
    }
    let mut p = Program::new(&terms(3, 1), parties(1, 3, 3));
    p.guard(3, false);
    let x = p.source(Family::All, Ring::Bit, 8);
    p.open(Form::linear(x), 3, 0);
    p.note(2, 1, 2);
    p.cut(3, 4, common::programs::CUT, 3);
    let plan = p.finish().unwrap();
    assert_eq!([2, 3].map(|r| plan.sealers(r)), [(4, 4), (3, 3)]);
}

/// On bytes that repeat, one process never meets a name or a salt again, and a second process does.
#[test]
fn a_process_numbers_its_set_ups_and_values() {
    let (t, mut process) = (terms(3, 1), Process::new(&BUILD));
    let kems: Vec<_> = (0..3).map(|l| setup::kem_key(&SEEDS.get("kem", l, 0))).collect();
    let t = Terms { holders: setup::holders(&kems).unwrap(), ..t };
    let begin = |lasting: &[u8; 32], p: &mut Process| {
        Setup::sealed(&t, 0, &kems, &SEEDS.get("kem", 0, 0), (lasting, p), &[0; 64])
    };
    let first = begin(&[1; 32], &mut process).unwrap().1;
    assert!(begin(&[1; 32], &mut process).unwrap().1 != first);
    assert!(begin(&[1; 32], &mut Process::new(&BUILD)).unwrap().1 == first);
    assert!(
        begin(&[2; 32], &mut Process::new(&BUILD)).unwrap().1 != first
            && begin(&[0; 32], &mut process).is_err()
    );
    assert!(sealed::attach(dealt(&t, SEEDS).remove(0), &[0; 32], &mut process).is_err());
    let keys = set_up(&mut Meter::new(3), &t, SEEDS).unwrap();
    let mut process = Process::new(&BUILD);
    let mut read = |k: &Keys| sealed::load(&k.encode(), &mut process).map(|mut k| salt(&mut k).bytes());
    let (one, two) = (read(&keys[0]).unwrap(), read(&keys[0]).unwrap());
    let three = read(&keys[0]).unwrap();
    assert!(one != two && two != three && three != one && one == salt(&mut copy(&keys[0])).bytes());
    assert!(read(&keys[1]).is_ok());
    // The second salt of the first value is not the first salt of the second.
    let mut alone = copy(&keys[0]);
    assert!(salt(&mut alone).bytes() == one && salt(&mut alone).bytes() != two);
    let mut other = Process::new(&BUILD);
    let mut seal = |lasting| sealed::attach(dealt(&t, SEEDS).remove(0), &[lasting; 32], &mut other);
    assert!(salt(&mut seal(1).unwrap()).bytes() != salt(&mut seal(1).unwrap()).bytes());
    assert_eq!(seal(2).err(), Some(Abort::Used));
    let second = set_up(&mut Meter::new(3), &t, Seeds::Fixed("other")).unwrap();
    assert!(read(&second[0]).is_ok() && read(&marked(&second[0], 2)) == Err(Abort::Used));
    assert_eq!(read(&marked(&keys[0], 1)).err(), Some(Abort::Used));
    // A set-up with the number 1 ends, and a new process that has read its keys meets its name.
    let again = |held: Option<&Keys>| {
        let mut p = Process::new(&BUILD);
        match held {
            Some(k) => drop(sealed::load(&k.encode(), &mut p).unwrap()),
            None => drop(begin(&[1; 32], &mut p).unwrap()),
        }
        let others = (1..3).map(|j| start(&t, j, SEEDS, &[0; 64]).unwrap());
        let (mut states, mut sent): (Vec<_>, Vec<_>) =
            [begin(&[1; 32], &mut p).unwrap()].into_iter().chain(others).unzip();
        for round in 1..setup::ROUNDS {
            let replies = setup::relay(&t, round, &sent)?;
            let next: Result<Vec<_>, _> = states.into_iter().zip(&replies).map(|(s, r)| s.step(r)).collect();
            (states, sent) = next?.into_iter().unzip();
        }
        states.remove(0).finish(&setup::relay(&t, setup::ROUNDS, &sent)?[0])
    };
    let mut ended = again(None).unwrap();
    assert_eq!(again(Some(&ended)).err(), Some(Abort::Used));
    assert!(Salt::sealed(&mut ended, &KID, &[0; 64], &[1; 64]).is_err());
}

/// Salt, name, kept key, marks, print, salt of a batch, own key and private values, formed again from the text.
#[test]
fn values_follow_the_text() {
    let keys = set_up(&mut Meter::new(3), &terms(3, 1), SEEDS).unwrap();
    let (k, lasting): (_, [u8; 32]) = (&keys[1], SEEDS.get("lasting", 1, 0));
    let long = |key: &[u8; 32], label, parts: &[&[u8]]| {
        let mut out = [0; 64];
        hash::prf(key, label, parts).squeeze(&mut out);
        out
    };
    let drawn = |j: usize| {
        let parts: [&[u8]; 5] = [&[j as u8], &k.terms.encode(), &BUILD, &[0; 4], &[0; 64]];
        hash::digest(
            "seed-engine/setup-salt",
            &[&long(&SEEDS.get("lasting", j, 0), "seed-engine/sealed-setup", &parts)],
        )
    };
    let kems: Vec<_> = (0..3).flat_map(|l| setup::kem_key(&SEEDS.get("kem", l, 0))).collect();
    let salts = [drawn(0), drawn(1), drawn(2)].concat();
    let name = hash::digest("seed-engine/setup-name", &[&k.terms.encode(), &kems, &salts]);
    assert_eq!(k.name, hash::digest("seed-engine/sealed-name", &[&name]));
    let (kept, b) = (hash::short(&lasting, "seed-engine/kept", &[&[1], &k.name]), k.encode());
    assert_eq!(b[b.len() - 224..b.len() - 192], kept);
    let seed = hash::digest("seed-engine/setup-seed", &[&k.seed(4).unwrap(), &k.name, &[4, 0, 0, 0]]);
    assert_eq!(b[b.len() - 192..b.len() - 128], hash::digest("seed-engine/setup-both", &[&seed]));
    let print = hash::digest("seed-engine/print-keys", &[&BUILD, &k.digest()[..]]);
    let print = hash::digest("seed-engine/print", &[&print, &KID, &[0; 64]]);
    let want = long(&kept, "seed-engine/sealed-salt", &[&[1], &k.name, &print, &[0; 8], &[1; 64]]);
    assert_eq!(salt(&mut copy(k)).bytes(), want);
    for share in [KID, [2; 64]] {
        assert_eq!(*k.own(&share).unwrap(), hash::short(&kept, "seed-engine/own", &[&[1], &k.name, &share]));
    }
    let mut value = [0; 32];
    k.private(&KID, b"x", &mut value).unwrap();
    assert_eq!(value, hash::short(&kept, "seed-engine/private", &[&[1], &k.name, &KID, b"x"]));
    let (mut stream, mut want) = ([0; 300], [0; 300]);
    sealed::open(7, 258, &KID, 1, &[9; 64], &mut stream);
    hash::oracle("seed-engine/seal", &[&[7, 0, 0, 0, 2, 1, 1], &KID, &[9; 64]]).squeeze(&mut want);
    assert_eq!(stream, want);
}

/// A forced seal runs, in round 1 too, and a lean batch takes no value modulo 2^n.
#[test]
fn forced_seals_run_and_lean_batches_keep_their_rings() {
    let t = terms(3, 1);
    let mut p = Program::new(&t, parties(1, 3, 3));
    p.guard(3, false);
    p.seal(true);
    let x = p.source(Family::All, Ring::Bit, 8);
    let shown = [0, 1].map(|after| p.open(Form::linear(x), 7, after));
    let play = Bare(p.finish().unwrap());
    let end = honest(&mut Meter::new(3), &attached(&t, SEEDS), &play, SEEDS, 0).unwrap();
    assert!(play.0.sealers(1).0 == 7 && end.relay.public_bits(shown[0]) == end.run(2).public_bits(shown[1]));
    let (t, among) = common::rings::flat(4, 1, 2);
    for lean in [false, true] {
        let mut rings = common::rings::Rings::new(&t, among, false);
        rings.plan = rings.plan.guarded(15, lean);
        assert_eq!(honest(&mut Meter::new(4), &attached(&t, SEEDS), &rings, SEEDS, 0).is_ok(), !lean);
        let mut product = common::rings::Product::new(&t, among, 17, 8, false);
        product.plan = product.plan.guarded(15, lean);
        assert_eq!(honest(&mut Meter::new(4), &attached(&t, SEEDS), &product, SEEDS, 0).is_ok(), !lean);
    }
}

#[test]
fn private_values_read_key_name_and_place() {
    let keys = attached(&terms(3, 1), SEEDS);
    let value = |j: usize, rid: u8, place: &[u8]| {
        let mut out = [0; 32];
        keys[j].private(&[rid; 64], place, &mut out).unwrap();
        out
    };
    let all = [value(0, 0, b"a"), value(1, 0, b"a"), value(0, 1, b"a"), value(0, 0, b"b"), [0; 32]];
    assert!((0..5).all(|i| (0..i).all(|k| all[i] != all[k])) && all[0] == value(0, 0, b"a"));
    assert!(dealt(&terms(3, 1), SEEDS)[0].private(&[0; 64], b"a", &mut [0; 8]).is_err());
    let (plain, mut other) = (dealt(&terms(3, 1), SEEDS).remove(0), [0; 32]);
    let stranger = sealed::attach(plain, &[9; 32], &mut Process::new(&BUILD)).unwrap();
    stranger.private(&[0; 64], b"a", &mut other).unwrap();
    assert_ne!(other, all[0]);
}

#[test]
fn runs_seal_top_and_packed_fetch() {
    for (n, f, slots, online, flat) in SETTINGS {
        let t = signer::terms(n, f, slots);
        let (keys, a, mut first) = (attached(&t, SEEDS), Attempt::new(&t, 1), Vec::new());
        let end = signer::play(&keys, &a, (online, flat), names(0, 0), 0, &mut |turn| {
            first = if turn.round == 1 { turn.sent.to_vec() } else { std::mem::take(&mut first) }
        });
        assert!(end.stops.iter().all(Option::is_none));
        let (plan, s) = (end.relay.plan(), &end.script);
        assert_eq!(end.relay.public_bits(s.top[0]), common::plane(&a.parts[0].w.values, 0));
        assert_eq!(
            plan.sealers(1).0,
            if slots > 1 { online } else { s.panel() * (s.panel() != online) as Set }
        );
        let fetch = plan.round(plan.place_of(s.fetch[0]));
        assert_eq!(plan.sealers(fetch).0, online * (slots > 1) as Set);
        assert!(s.checks.iter().all(|&c| plan.sealers(s.program.verdict(c) + 1).0 == 0));
        // One party starts on another request, so its tags open nothing.
        let other = signer::play(&keys, &a, (online, flat), (names(1, 0).0, names(0, 0).1), 0, &mut |turn| {
            if turn.round == 1 {
                first[0].clone_from(&turn.sent[0]);
            }
        });
        let mut script = Script::new(&a, online, flat, 0);
        script.program.guard(online, false);
        let mut relay = Relay::open(script.stage(0), &names(0, 0).0);
        let shown =
            relay.round(&first).is_ok() && relay.public_bits(s.top[0]) == other.relay.public_bits(s.top[0]);
        assert!(!shown);
    }
}

#[test]
fn vectors() {
    let head = "The sealed form on the programs in tests/common/sealed.rs, with the build 05...05 and 64 zeros for each set-up.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/sealed.txt"), head);
    for (kind, guards, lean) in [(0, 7, false), (1, 0b10101, false), (2, 15, false), (2, 15, true)] {
        let (mut m, name) =
            (Meter::new(6).with_transcript(), format!("program {kind}, guards {guards}, {lean}"));
        let keys = set_up(&mut m, &Case::new(kind, None, 0, false).terms, SEEDS).unwrap();
        let case = Case::new(kind, Some(keys[0].terms), guards, lean);
        v.digest(&format!("{name}, store of holder 1"), &keys[1].encode());
        v.bytes(&format!("{name}, own key of holder 1"), &keys[1].own(&KID).unwrap()[..]);
        let mut value = [0; 32];
        keys[1].private(&KID, b"x", &mut value).unwrap();
        v.bytes(&format!("{name}, private value of holder 1"), &value);
        let end = honest(&mut m, &keys, &case, SEEDS, 0).unwrap();
        v.bytes(&format!("{name}, last digest"), &end.relay.digest());
        v.bytes(&format!("{name}, transcript"), &m.transcript());
    }
    v.finish();
}
