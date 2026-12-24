//! Families of sets, checks that fold on slots, and parts of replies.
mod common;

use common::covered::{Parted, first, folded, kems, lines, pairs, plane, second};
use common::dots::{Dots, SHAPES};
use common::moves::{NOBODY, change, pair, play, residues, xor};
use common::rings::{Bare, Rings};
use common::signer::{Attempt, Script, names};
use common::{End, KID, Moves, Turn, batch, dealt, honest, terms};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::ring;
use seed_engine::Abort::{Malformed, Order, Test};
use seed_engine::draw::outside;
use seed_engine::family::Family;
use seed_engine::k::K;
use seed_engine::keys::{Keys, Terms, deal_on, sets};
use seed_engine::lab::Data;
use seed_engine::name::{Request, Salt};
use seed_engine::program::{Factors, Family as Sets, Form, Parties, Plan, Program, Ring, members};
use seed_engine::run::Run;
use seed_engine::setup::{Setup, holders, relay_on};
use seed_engine::{Set, hash, rule};

const SEEDS: Seeds = Seeds::Fixed("family");

fn all_fail(end: &End) -> bool {
    end.ends.iter().all(|e| *e == Err(Test))
}

#[test]
fn a_covering_is_tested_on_all_sets() {
    let lines = plane();
    assert!(lines.len() == 12 && Family::covering(9, 2, 3, &lines).is_some());
    assert!((0..12).all(|i| Family::covering(9, 2, 3, &[&lines[..i], &lines[i + 1..]].concat()).is_none()));
    let turned: Vec<Set> = lines.iter().rev().copied().collect();
    assert!(Family::covering(9, 2, 3, &turned).is_none() && Family::covering(9, 3, 3, &lines).is_none());
    assert!(Family::covering(6, 2, 3, &sets(6, 3, 0)).is_none());
    let more = |x: Set| Family::covering(9, 2, 3, &[&lines[..], &[x]].concat()).is_some();
    assert_eq!([0b111000000 + 1, 0b1100000001, 0b110000000 + 256].map(more), [false; 3]);
    assert!(
        Family::for_signers(9, 2, 3, 0b1000001111).is_none() && Family::for_signers(8, 2, 4, 31).is_none()
    );
    for (n, f, d) in [(27, 2, 3), (64, 2, 3), (9, 0, 3), (9, 2, usize::MAX), (9, usize::MAX, 3)] {
        assert!(Family::covering(n, f, d, &[7]).is_none() && Family::for_signers(n, f, d, 31).is_none());
    }
}

/// Two cheaters form the seeds of four holders from their own. With a line left out, each pair on it reads all values.
#[test]
fn a_pair_in_no_member_reads_each_value() {
    let (t, parties) = folded(9, 3, 1);
    let mut p = Program::new(&t, parties);
    p.on_covering();
    let (x, plan) = (p.source(Sets::All, Ring::K, 1), p.outside().unwrap());
    let value = |keys: &dyn Fn(usize) -> K| {
        (0..4).fold(K::ZERO, |s, j| s.plus(&keys(j).times(&K::embed(t.small(), t.small().lagrange(15, j)))))
    };
    let read = |family: &Family| {
        let keys = deal_on(&t, family, &[5; 64], &[1; 64]).unwrap();
        let point = |k: &Keys| outside(k, &plan, &[2; 64]).k(x)[0];
        let forged = |c: &[usize]| value(&|j| point(&Keys::shadow(family, &[&keys[c[0]], &keys[c[1]]], j)));
        sets(9, 2, 0).into_iter().filter(|c| forged(&members(*c)) == value(&|j| point(&keys[j]))).count()
    };
    assert_eq!((read(&lines()), read(&Family::untested(9, 2, &plane()[1..]))), (0, 3));
}

#[test]
fn a_family_for_signers_covers_and_keeps_its_bounds() {
    for (n, f, d, signers) in [(9, 2, 3, 0b101010101), (9, 2, 3, 0b111111), (13, 3, 5, 0b1111111)] {
        let v = Family::for_signers(n, f, d, signers).unwrap();
        assert!(sets(n, f, 0).iter().all(|c| v.sets().iter().any(|x| x & c == *c)));
        let fits = |x: &Set| x.count_ones() as usize <= v.size() && (x & signers).count_ones() as usize <= f;
        assert!(v.sets().iter().all(fits) && v.size() + d < n);
        let keys = deal_on(&terms(n, d), &v, &[5; 64], &[1; 64]).unwrap();
        assert!(keys[1].signed().iter().all(|s| s.count_ones() as usize == f && s & !signers == 0));
    }
    assert!(Family::for_signers(9, 2, 3, 0b1111).is_none() && Family::for_signers(9, 2, 3, 127).is_none());
    // Both degrees give members of four holders, and seven signers are too many for the lower one.
    let seven = Family::for_signers(9, 3, 4, 127).unwrap();
    assert!(seven.fits(&terms(9, 4)) && !seven.fits(&terms(9, 2)) && !seven.fits(&terms(10, 4)));
    // Members of eight holders are too large at degree five.
    let eight = Family::for_signers(13, 3, 4, 127).unwrap();
    assert!(eight.fits(&terms(13, 4)) && !eight.fits(&terms(13, 5)));
}

#[test]
fn stored_keys_name_their_family() {
    assert!(hash::same(&[1], &[1]) && !hash::same(&[], &[0]) && !hash::same(&[0], &[]));
    let (t, family) = (folded(9, 3, 3).0, lines());
    let (keys, other) =
        (deal_on(&t, &family, &[5; 64], &[1; 64]).unwrap(), Family::covering(9, 1, 3, &plane()).unwrap());
    let stored = keys[4].encode();
    assert_eq!(Keys::decode_on(&family, &stored).unwrap().encode(), stored);
    assert!(Keys::decode(&stored).is_err() && Keys::decode_on(&other, &stored).is_err());
    assert!(keys[0].name != deal_on(&t, &other, &[5; 64], &[1; 64]).unwrap()[0].name);
    assert_eq!((stored[67], keys[4].cheaters(), dealt(&t, SEEDS)[4].cheaters()), (132, 2, 3));
    // Eight pair keys, eight seeds and eight keys for covers, whose anchors read f.
    assert_eq!(stored.len(), 132 + 32 * 24 + 193);
    // Valid terms of another degree or generator.
    let as_run = |at: usize, x: u8| {
        let body = [&stored[..at], &[x], &stored[at + 1..stored.len() - 193], &[0; 129]].concat();
        let end = hash::digest("seed-engine/stored", &[family.digest(), &body]);
        Keys::decode_on(&family, &[&body[..], &end].concat())
    };
    assert!(as_run(1, 3).unwrap().beside(&keys[4]) && !as_run(2, stored[2] ^ 1).unwrap().beside(&keys[4]));
    let two = Terms { f: 2, ..t };
    assert!(as_run(1, 2).is_err() && deal_on(&two, &family, &[5; 64], &[1; 64]).is_none());
    assert_eq!([&t, &two].map(|x| relay_on((x, &family), 1, &vec![vec![0; 64]; 9]).is_ok()), [true, false]);
    // Zero and torn forms.
    let signers = Family::for_signers(9, 2, 3, 31).unwrap();
    let ciphertexts = vec![vec![0; 8 * 1568]; 9];
    let second = [&family, &signers].map(|x| relay_on((&t, x), 2, &ciphertexts).err());
    assert_eq!(second, [None, Some(Order)]);
    let stored = deal_on(&t, &signers, &[5; 64], &[1; 64]).unwrap()[4].encode();
    assert!(Keys::decode_on(&signers, &stored).is_ok());
    let (body, end) = stored.split_at(stored.len() - 64);
    assert_eq!(end, hash::digest("seed-engine/stored", &[signers.digest(), body]));
    for at in (68..stored.len() - 32).step_by(32) {
        let torn = [&stored[..at], &[0; 32], &stored[at + 32..]].concat();
        assert_eq!(Keys::decode_on(&signers, &torn).err(), Some(Malformed));
    }
    for head in [[0, 0], [9, 9], [9, 0], [0, 3], [255, 255]] {
        let torn = [&head, &stored[2..]].concat();
        assert_eq!(Keys::decode_on(&signers, &torn).err(), Some(Malformed));
        let terms = Terms { n: head[0] as usize, f: head[1] as usize, ..t };
        assert!(
            deal_on(&terms, &signers, &[5; 64], &[1; 64]).is_none()
                && relay_on((&terms, &signers), 1, &[]).is_err()
        );
    }
    // With nine of the ten pairs, the form of holder 0 is as long as on all sets. The top bit alone names its kind.
    let nine = Family::covering(5, 1, 2, &sets(5, 2, 0)[1..]).unwrap();
    let stored = deal_on(&terms(5, 2), &nine, &[5; 64], &[1; 64]).unwrap()[0].encode();
    for bit in [0, 128] {
        let body = [&stored[..67], &[bit], &stored[68..stored.len() - 193], &[0; 129]].concat();
        let form =
            |family: &[u8]| [&body[..], &hash::digest("seed-engine/stored", &[family, &body])].concat();
        let read = [Keys::decode(&form(&[])).is_ok(), Keys::decode_on(&nine, &form(nine.digest())).is_ok()];
        assert_eq!(read, [bit == 0, bit != 0]);
    }
}

/// Whether holder j joins a batch on this plan.
fn joins(keys: &[Keys], j: usize, plan: &Plan) -> bool {
    let (salt, preparers) = (Salt::draw(&keys[j], &KID, &[1; 64]), plan.parties().preparers);
    let (setup, body, salts) = (keys[j].name, Vec::new(), vec![salt.bytes(); keys.len()]);
    let request = Request { kid: KID, setup, preparers, outsiders: 0, body, salts };
    let end = Run::start(&keys[j], salt, &request, b"", plan.clone()).err();
    assert!(end.is_none() || end == Some(Order));
    end.is_none()
}

/// Plans run on all sets or on a covering, as they say, and never on a family for signers. Among six signers of nine the
/// helpers hold no seed of it.
#[test]
fn a_plan_names_its_kind_of_family() {
    let (t, parties) = folded(9, 3, 2);
    let on = |x: &Family| deal_on(&t, x, &[5; 64], &[1; 64]).unwrap();
    let [five, six] = [31, 63].map(|s| on(&Family::for_signers(9, 2, 3, s).unwrap()));
    let keys = [dealt(&t, SEEDS), on(&lines()), five, six];
    assert!(keys[3][8].signed().is_empty());
    let run = Script::new(&Attempt::new(&Terms { slots: 1, ..t }, 1), 511, false, 0).stage(0);
    for covered in [false, true] {
        let want = [!covered, covered, false, false];
        let plan = Parted::new((t, parties), 8, covered).plan;
        assert_eq!([0, 1, 2, 3].map(|i| joins(&keys[i], 8, &plan)), want);
        let mut p = Program::new(&t, parties);
        (0..covered as usize).for_each(|_| p.on_covering());
        p.source(Sets::All, Ring::K, 1);
        let plan = p.outside().unwrap();
        let draws =
            |i: usize| std::panic::catch_unwind(|| drop(outside(&keys[i][8], &plan, &[1; 64]))).is_ok();
        assert_eq!([0, 1, 2, 3].map(draws), want);
    }
    let t = Terms { slots: 1, ..t };
    let opens = |keys: &Keys| Run::open(keys, &names(0, 0).0, &[names(0, 0).1], run.clone()).err();
    let on_lines = deal_on(&t, &lines(), &[5; 64], &[1; 64]).unwrap();
    assert_eq!([opens(&dealt(&t, SEEDS)[0]), opens(&on_lines[0])], [None, Some(Order)]);
}

type Calls = fn(&mut Program);

/// Whether a program with one gate in slot 0 and these calls gives a plan.
fn builds((t, parties): (Terms, Parties), calls: &[Calls]) -> bool {
    let mut p = Program::new(&t, parties);
    let x = p.source(Sets::All, Ring::Bit, 8);
    p.keep(Form::product(x, x, None), parties.preparers, 0);
    calls.iter().for_each(|call| call(&mut p));
    p.finish().is_ok()
}

fn link(p: &mut Program) {
    let side = p.source(Sets::All, Ring::Residue, 4);
    let (bits, tie) = (p.given(Ring::Bit, 4, 0, 1), p.tie(side));
    p.numbers(0, &[(bits, 1)], Factors::Direct(tie, 1));
}

#[test]
fn a_covering_serves_no_value_that_someone_knows() {
    let known: [Calls; 7] = [
        |p| _ = p.source(Sets::Known(2, 0), Ring::Bit, 8),
        |p| _ = p.source(Sets::Known(2, 11), Ring::Residue, 8),
        |p| _ = p.source(Sets::One(7), Ring::Bit, 8),
        |p| _ = p.of_set(7, 8, 0),
        |p| _ = p.given(Ring::Bit, 8, 0, 4),
        |p| _ = p.input(2, Ring::Bit, 8, 1),
        link,
    ];
    let (nine, on): (_, Calls) = (folded(9, 3, 1), Program::on_covering);
    assert!(builds(nine, &[on]));
    for call in known {
        assert_eq!([&[call][..], &[on, call], &[call, on]].map(|x| builds(nine, x)), [true, false, false]);
    }
    for covered in [false, true] {
        let mut p = Program::new(&nine.0, nine.1);
        p.source(Sets::Known(2, 0), Ring::K, 1);
        (0..covered as usize).for_each(|_| p.on_covering());
        assert_eq!(p.outside().is_err(), covered);
    }
}

#[test]
fn programs_that_folds_on_slots_and_parts_refuse() {
    let ((t, folds), parts, follow): (_, Calls, Calls) =
        (folded(7, 2, 2), Program::in_parts, Program::follow);
    let flat = Parties { wide: 127, folds: false, ..folds };
    for call in [link, follow] {
        assert_eq!([builds((t, flat), &[call]), builds((t, folds), &[call])], [true, false]);
    }
    let orders = [&[parts][..], &[parts, follow], &[follow, parts]];
    assert_eq!(orders.map(|x| builds((t, flat), x)), [true, false, false]);
    let outsider = (terms(4, 1), common::parties(1, 3, 4));
    assert_eq!([builds(outsider, &[]), builds(outsider, &[parts])], [true, false]);
    let run = |slots, folds, call: Calls| {
        let mut p = Program::run(&Terms { slots, ..t }, 127, true, folds);
        call(&mut p);
        let x = p.given(Ring::Bit, 8, 0, 0);
        p.open(Form::linear(x), 127, 0);
        p.grow().is_ok()
    };
    assert_eq!([run(1, true, |_| {}), run(2, false, |_| {}), run(2, true, |_| {})], [true, true, false]);
    assert!(!run(1, true, parts) && !run(1, true, Program::on_covering));
    // Products modulo p fold in slot 0 alone.
    for slot in [0, 1] {
        let (t, parties) = folded(6, 2, 2);
        let mut p = Program::new(&t, parties);
        p.turn_to(slot);
        let x = p.source(Sets::All, Ring::Short, 52);
        p.keep(Form::product(x, x, None), 63, 0);
        let end = p.finish().and_then(|x| honest(&mut Meter::new(6), &dealt(&t, SEEDS), &Bare(x), SEEDS, 0));
        assert_eq!(end.err(), (slot == 1).then_some(Order));
    }
}

#[test]
fn set_ups_refuse_a_family_in_another_role() {
    let (t, [covering, signers], list) = (folded(6, 2, 2).0, pairs(), kems(6, SEEDS));
    let t = Terms { holders: holders(&list).unwrap(), ..t };
    let on = |t: &Terms, x: &Family| Setup::on((t, x), 0, &list, &SEEDS.get("kem", 0, 0), &[1; 64]).err();
    let wrong = [on(&t, &signers), on(&Terms { f: 1, ..t }, &covering)];
    assert_eq!((on(&t, &covering), wrong), (None, [Some(Order); 2]));
    let beside = |keys: Vec<Keys>, x: &Family| Setup::beside(&keys[0], x, &[1; 64]).err();
    let dealt_on = |x: &Family| deal_on(&t, x, &[5; 64], &[1; 64]).unwrap();
    assert_eq!(beside(dealt_on(&covering), &signers), None);
    let all = Family::covering(6, 2, 2, &sets(6, 2, 0)).unwrap();
    for (keys, x) in [
        (dealt_on(&covering), &covering),
        (dealt_on(&signers), &signers),
        (dealt_on(&all), &signers),
        (dealt(&t, SEEDS), &signers),
        (dealt_on(&covering), &Family::for_signers(7, 1, 2, 21).unwrap()),
    ] {
        assert_eq!(beside(keys, x), Some(Order));
    }
}

/// The digests of families and the names of set-ups, from the text.
#[test]
fn names_hash_their_family() {
    let (t, [covering, signers], list) = (folded(6, 2, 2).0, pairs(), kems(6, SEEDS));
    let le = |x: &[Set]| x.iter().flat_map(|u| u.to_le_bytes()).collect::<Vec<_>>();
    let digest = |size: u8, words: &[Set]| hash::digest("seed-engine/family", &[&[6, 1, size], &le(words)]);
    assert_eq!(*covering.digest(), digest(2, &[0, 3, 3, 12, 48]));
    assert_eq!(*signers.digest(), digest(3, &[21, 3, 14, 26, 35, 4, 16, 1]));
    // specs/reference/seed_engine.py forms these members and sets of signers (V13 in vectors/steps.txt). Four come from the fill.
    let all = [183, 190, 318, 694, 884, 1134, 2513, 3129, 3598, 3619, 5600, 6531, 7196, 7938];
    let signed = [9, 9, 9, 513, 576, 72, 65, 9, 520, 513, 4160, 4097, 4104, 4608];
    let words = le(&[&[4681, 14], &all[..], &signed].concat());
    let want = hash::digest("seed-engine/family", &[&[13, 2, 6], &words]);
    assert_eq!(*Family::for_signers(13, 2, 3, 4681).unwrap().digest(), want);
    let end =
        |x: Result<Vec<Result<Keys, _>>, _>| x.unwrap().into_iter().map(Result::unwrap).collect::<Vec<_>>();
    let keys = end(first(&mut Meter::new(6), &t, &covering, SEEDS));
    let more = end(second(&mut Meter::new(6), &keys, &signers, SEEDS));
    let salt = |j, run| hash::digest("seed-engine/setup-salt", &[&SEEDS.get::<64>("fresh", j, run)]);
    let name = |middle: &[u8], run, x: &Family| {
        let salts: Vec<u8> = (0..6).flat_map(|j| salt(j, run)).collect();
        hash::digest("seed-engine/setup-name", &[&keys[0].terms.encode(), middle, &salts, x.digest()])
    };
    assert!(keys.iter().all(|k| k.name == name(&list.concat(), 0, &covering)));
    assert!(more.iter().all(|k| k.name == name(&keys[0].name, 1, &signers)));
    assert!((0..6).all(|j| more[j].beside(&keys[j]) && !more[j].beside(&keys[(j + 1) % 6])));
    assert!(!more[0].beside(&deal_on(&keys[0].terms, &covering, &[5; 64], &[1; 64]).unwrap()[0]));
    let salt = hash::digest("seed-engine/dealt-salt", &[&t.encode(), &[1; 64]]);
    let dealt = hash::digest("seed-engine/dealt-name", &[&[5; 64], &t.encode(), &salt, covering.digest()]);
    assert_eq!(deal_on(&t, &covering, &[5; 64], &[1; 64]).unwrap()[0].name, dealt);
    for (keys, x) in [(&keys, &covering), (&more, &signers)] {
        let held = |u: &Set| keys.iter().filter_map(|k| k.seed(*u)).collect::<Vec<_>>();
        assert!(x.sets().iter().all(|u| held(u) == vec![held(u)[0]; 6 - u.count_ones() as usize]));
    }
}

#[test]
fn batches_fold_on_slots_and_refuse_each_false_reply() {
    for (n, d, slots) in [(6, 2, 2), (9, 3, 3), (9, 3, 2), (11, 4, 3)] {
        let (t, parties) = folded(n, d, slots);
        let mut p = Program::new(&t, parties);
        (0..(n == 9) as usize).for_each(|_| p.on_covering());
        let keys = if n == 9 { deal_on(&t, &lines(), &[5; 64], &[2; 64]).unwrap() } else { dealt(&t, SEEDS) };
        let play = Rings::of(p, &t, parties.preparers, n == 6);
        assert_eq!(play.wrong(&honest(&mut Meter::new(n), &keys, &play, SEEDS, 0).unwrap()), 0);
        for step in 1..if n == 9 && slots == 3 { play.plan.rounds() + 1 } else { 0 } {
            let len = play.plan.replied(step, 0);
            for at in [0, len / 3, len / 2, len - 1] {
                let mut lie = |turn: Turn| {
                    turn.replies.iter_mut().filter(|_| turn.step == step).for_each(|reply| reply[at] ^= 1)
                };
                let moves = Moves { rules: 0, enter: &|_, _| {}, alter: None, lie: &mut lie };
                let end = batch(&mut Meter::new(n), &keys, &play, SEEDS, 1, moves);
                assert!(end.ends.iter().all(Result::is_err), "{step} {at}");
            }
        }
    }
    let t = folded(6, 2, 2).0;
    let dots = Dots::new(&t, Ring::Bit, true, &SHAPES, 30);
    assert_eq!(dots.wrong(&honest(&mut Meter::new(6), &dealt(&t, SEEDS), &dots, SEEDS, 0).unwrap()), (0, 0));
    for place in dots.parts.iter().map(|x| dots.plan.place_of(x.kept)) {
        let lie = || change(&dots, place, None, |b| b[0] ^= 1);
        assert_eq!(dots.wrong(&pair(&t, &dots, rule::KEPT_ROWS, 1, &NOBODY, None, &|| Box::new(lie()))).0, 1);
    }
}

/// All right factors are zero, so that X - x alone sees a false Open. Two that cancel pass under one blind for all slots.
#[test]
fn each_open_has_a_wire_and_a_blind_of_its_own() {
    let (t, parties) = folded(6, 2, 2);
    for (small, check) in [(Ring::Bit, Ring::K), (Ring::Residue, Ring::F), (Ring::Z(9), Ring::L(17))] {
        let (mut p, mut right) = (Program::new(&t, parties), Vec::new());
        for s in 0..2 {
            p.turn_to(s);
            let [x, y] =
                [0; 2].map(|_| if check == Ring::F { p.paired(9).1 } else { p.source(Sets::All, small, 9) });
            p.open(Form::product(x, y, None), 63, 0);
            right.push(y);
        }
        let p = Bare(p.finish().unwrap());
        let zero = |_, run: &mut Run| {
            for y in right.iter().filter(|_| run.done() == 0).collect::<Vec<_>>() {
                match run.points_mut(*y) {
                    Data::Words(x) | Data::Wide(x) => x.fill(0),
                    Data::Residues(x) => x.fill(0),
                    _ => panic!(),
                }
            }
        };
        let shift = |s: usize| -> Box<dyn FnMut(Turn) + '_> {
            let (place, by) = (p.0.opens(check)[s], [|x| ring::add(x, 1), |x| ring::sub(x, 1)][s]);
            let top = change(&p, place, None, |b| b[b.len() - 1] ^= 128);
            if check == Ring::F { Box::new(residues(&p, place, 11, by)) } else { Box::new(top) }
        };
        let end = |rules, slots: &[usize]| {
            let mut all: Vec<_> = slots.iter().map(|s| shift(*s)).collect();
            let mut lie = |x: Turn| {
                let Turn { step, sent, replies, runs } = x;
                all.iter_mut().for_each(|lie| lie(Turn { step, sent, replies, runs }))
            };
            play(&t, &p, 0, Moves { rules, enter: &zero, alter: None, lie: &mut lie })
        };
        assert!(end(0, &[]).passed(&[0, 1, 2, 3, 4, 5]) == 6, "{small:?}");
        assert!([&[0][..], &[1], &[0, 1]].iter().all(|x| all_fail(&end(0, x))));
        assert!(all_fail(&end(rule::SLOT_BLINDS, &[1])));
        assert!(end(rule::SLOT_BLINDS, &[0, 1]).passed(&[0, 1, 2, 3, 4, 5]) == 6);
    }
}

/// The sum over F reads slot 1 too.
#[test]
fn a_false_square_in_slot_one() {
    let p = Parted::new(folded(6, 2, 2), 8, false);
    let lie = || residues(&p, p.plan.place_of_public(p.square.1), 30, |x| ring::add(x, 1));
    assert_eq!(p.wrong(&pair(&p.terms, &p, rule::OPEN_ROWS, 1, &NOBODY, None, &|| Box::new(lie()))), 30);
}

#[test]
fn parts_that_some_do_not_see() {
    for (n, d, sizes) in [(6, 2, [407, 535]), (8, 3, [407, 599])] {
        let p = Parted::new(folded(n, d, 2), 1024, false);
        let (keys, len) = (dealt(&p.terms, SEEDS), (0..n).map(|v| p.plan.replied(1, v)).collect::<Vec<_>>());
        assert_eq!([*len.iter().min().unwrap(), *len.iter().max().unwrap()], sizes);
        assert_eq!(p.wrong(&honest(&mut Meter::new(n), &keys, &p, SEEDS, 0).unwrap()), 0);
        for (v, last) in (0..n).flat_map(|v| [(v, false), (v, true)]) {
            let at = if last { len[v] - 1 } else { 0 };
            let mut lie = |turn: Turn| {
                turn.replies[v].iter_mut().skip(at).take((turn.step == 1) as usize).for_each(|b| *b ^= 1)
            };
            let moves = Moves { rules: 0, enter: &|_, _| {}, alter: None, lie: &mut lie };
            assert!(batch(&mut Meter::new(n), &keys, &p, SEEDS, 1, moves).ends.iter().all(Result::is_err));
        }
    }
    // With no hash of a part in the chain, the weights are known before the replies.
    let p = Parted::new(folded(8, 3, 2), 1024, false);
    let (place, square) = (p.plan.place_of(p.wires[0][3]), p.plan.place_of_public(p.square.1));
    let lie = |turn: Turn| {
        if turn.step == 1 {
            let seen = &turn.replies[0][p.plan.reply_at(square, 0)];
            let (mut coins, mut shift) =
                (hash::close(hash::chain(1, &turn.run(0).digest()).with(seen)).1, Vec::new());
            let (a, b) = (K::draw(&mut coins), K::draw(&mut coins));
            b.encode(&mut shift);
            a.encode(&mut shift);
            (0..8).for_each(|v| xor(&mut turn.replies[v][p.plan.reply_at(place, v)], &shift));
        }
    };
    assert!(p.wrong(&pair(&p.terms, &p, rule::PART_HASHES, 1, &NOBODY, None, &|| Box::new(lie))) > 200);
}

/// The sets, the replies and the chain of a round in parts, from the text. Holder 4 sees all.
#[test]
fn parts_follow_the_text() {
    let (p, mut seen) = (Parted::new(folded(8, 3, 2), 1024, false), Vec::new());
    let mut look = |turn: Turn| seen.push((turn.run(0).digest(), turn.replies.to_vec()));
    play(&p.terms, &p, 0, Moves { rules: 0, enter: &NOBODY, alter: None, lie: &mut look });
    let ((g, replies), r) = (&seen[1], 1u16.to_le_bytes());
    let all: Vec<_> = replies[4].chunks(128).collect();
    let h = [0, 1].map(|i| hash::digest("seed-engine/part", &[&r, g, &[i as u8], all[i], all[i + 2]]));
    for (v, reply) in replies.iter().enumerate() {
        let want = match v {
            6 | 7 | 0 => [all[1], all[3], all[4], &h[0]].concat(),
            1..4 => [all[0], all[2], all[4], &h[1]].concat(),
            _ => all.concat(),
        };
        assert_eq!(*reply, want);
    }
    assert_eq!(seen[2].0, hash::digest("seed-engine/chain", &[&r, g, all[4], &h[0], &h[1]]));
    // A round whose least part has 64 bytes has none.
    let unseen = |p: Parted| p.plan.reply_at(p.plan.place_of(p.wires[0][3]), 0).is_empty();
    assert_eq!([256, 264].map(|lanes| unseen(Parted::new(folded(8, 3, 2), lanes, false))), [false, true]);
}

/// Outputs, replies that the caller reads, places in further slots, open places and other rings lie in no part.
#[test]
fn some_places_lie_in_no_part() {
    let (t, parties) = folded(8, 3, 2);
    let mut p = Program::new(&t, parties);
    p.in_parts();
    let x = p.source(Sets::All, Ring::Bit, 800);
    let form = || Form::product(x, x, None);
    let gates = [0; 3].map(|_| p.keep(form(), 255, 0));
    p.output(gates[2]);
    let others = [p.keep_in(form(), 255, 0, 2)[0], p.keep(Form::linear(gates[0]), 255, 1)];
    let shown = p.open(form(), 255, 0);
    let plan = p.finish().unwrap();
    let seen = |plan: &Plan, place| (0..8).filter(|&v| !plan.reply_at(place, v).is_empty()).count();
    assert_eq!(gates.map(|w| seen(&plan, plan.place_of(w))), [5, 5, 8]);
    assert_eq!(others.map(|w| seen(&plan, plan.place_of(w))), [8, 8]);
    assert_eq!(seen(&plan, plan.place_of_public(shown)), 8);
    let mut p = Program::new(&t, parties);
    p.in_parts();
    let [x, y, under] = [Ring::Bit, Ring::Z(5), Ring::Z(5)].map(|ring| p.source(Sets::All, ring, 800));
    let gates = [0; 2].map(|_| p.keep(Form::linear(x), 255, 0));
    let others = [p.keep_under(Form::linear(x), 255, 0, under).0, p.keep(Form::linear(y), 255, 0)];
    let plan = p.finish().unwrap();
    assert_eq!([gates, others].map(|x| x.map(|w| seen(&plan, plan.place_of(w)))), [[5, 5], [8, 8]]);
}
