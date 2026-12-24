//! Fixed seeds give fixed keys, messages and signatures.
#[allow(dead_code)]
mod common;
#[allow(dead_code)]
mod engine_support;
use common::{Source, bound};
use harness::Meter;
use harness::seed::Seeds;
use harness::vectors::Vectors;
use pingo::bound::Form;
use pingo::engine::Layout;
use pingo::key::Key;
use pingo::seeds::mask_of;
use pingo::{names, params};
use rayon::prelude::*;
use std::sync::Arc;

#[test]
fn runs_repeat() {
    let head = "Runs of tests/common on the fixed seeds of the harness under the label vectors: a key, a pool of six blocks\n\
                on the engine, and blocks until one signs. The first key is generated and the others are dealt. A transcript\n\
                is the digest of all messages so far. Long values are given by their digests.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/runs.txt"), head);
    let rows: [(usize, usize, usize, &[usize]); 4] = [
        (5, 5, 3, &[0, 1, 2, 3, 4]),
        (5, 7, 3, &[0, 2, 3, 5, 6]),
        (5, 7, 5, &[1, 2, 3, 4, 5]),
        (7, 10, 4, &[0, 1, 2, 4, 6, 8, 9]),
    ];
    for (t, n, active, set) in rows {
        let (name, row) = (format!("{t} of {n}, {active} active"), params::row(t, n, active).unwrap());
        let (mut meter, seeds) = (Meter::new(n).with_transcript(), Seeds::Fixed("vectors"));
        let keys = if n == t {
            let stores = common::keys::generate(&mut meter, &row, seeds, 0).unwrap().1;
            v.bytes(&format!("{name}, transcript of key generation"), &meter.transcript());
            stores.iter().map(|s| Arc::new(s.key(set).unwrap())).collect()
        } else {
            common::dealt(&row, set, seeds).1
        };
        v.digest(&format!("{name}, public key"), &keys[0].group().public.pk);
        v.bytes(&format!("{name}, kid"), &keys[0].group().kid);
        let layout = Layout { blocks: 6, attempts: 5 };
        let mut run = common::pool(&mut meter, &keys, layout, Source::Engine, seeds, 0, &|_, _| {}).unwrap();
        for (what, value) in ["pid", "lst", "tr"].iter().zip(run.coordinator.names()) {
            v.bytes(&format!("{name}, {what}"), value);
        }
        v.bytes(&format!("{name}, transcript with the pool"), &meter.transcript());
        let sig = run.sign(&mut meter, b"vectors", b"a message").unwrap();
        v.text(&format!("{name}, blocks used"), &run.next.to_string());
        v.bytes(&format!("{name}, transcript with the signature"), &meter.transcript());
        v.digest(&format!("{name}, signature"), &sig);
        let (s, proofs, _) = run.before_answer(5);
        v.bytes(&format!("{name}, ct of block 5"), s.content());
        v.digest(&format!("{name}, proofs of block 5"), &proofs.concat());
        v.bytes(&format!("{name}, view of block 5"), s.view());
    }
    v.finish();
}

#[test]
fn bound_runs_repeat() {
    let head = "Runs of the bound form, as in runs.txt. The first key is generated, with the digests of builds of\n\
                tests/common/keys.rs, and the others are dealt, with 32 bytes 7 for this digest.";
    in_form(Form::Bound, Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/bound.txt"), head));
}

#[test]
fn late_runs_repeat() {
    let head = "Runs of the bound form with late binding, as in bound.txt.";
    in_form(Form::Late, Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/late.txt"), head));
}

fn in_form(form: Form, mut v: Vectors) {
    let rows: [(usize, usize, usize, &[usize]); 3] =
        [(5, 5, 3, &[0, 1, 2, 3, 4]), (5, 7, 5, &[1, 2, 3, 4, 5]), (7, 10, 4, &[0, 1, 2, 4, 6, 8, 9])];
    for (t, n, active, set) in rows {
        let (name, row) = (format!("{t} of {n}, {active} active"), params::row(t, n, active).unwrap());
        let (mut meter, seeds) = (Meter::new(n).with_transcript(), Seeds::Fixed("vectors"));
        let keys = if n == t {
            let stores = common::keys::make_bound(&mut meter, &row, form, seeds, 0).unwrap().1;
            v.bytes(&format!("{name}, transcript of key generation"), &meter.transcript());
            stores.iter().map(|s| s.key(set).unwrap()).collect()
        } else {
            bound::bind_as(&common::dealt(&row, set, seeds).1, form)
        };
        v.bytes(&format!("{name}, kid"), keys[0].group().kid());
        let layout = Layout { blocks: 6, attempts: 5 };
        let mut run = bound::pool(&mut meter, &keys, layout, Source::Engine, seeds, 0, false).unwrap();
        for (what, value) in ["pid", "lst", "tr"].iter().zip(run.coordinator.names()) {
            v.bytes(&format!("{name}, {what}"), value);
        }
        v.bytes(&format!("{name}, transcript with the pool"), &meter.transcript());
        let sig = run.sign(&mut meter, b"vectors", b"a message").unwrap();
        v.text(&format!("{name}, blocks used"), &run.next.to_string());
        v.bytes(&format!("{name}, transcript with the signature"), &meter.transcript());
        v.digest(&format!("{name}, signature"), &sig);
        let (s, each) = run.before_prove(5);
        let sent = run.all(&bound::Step::Prove, &each).unwrap();
        v.bytes(&format!("{name}, ct of block 5"), s.content());
        v.digest(&format!("{name}, replies to Prove in block 5"), &sent.concat());
        v.digest(
            &format!("{name}, proofs of block 5"),
            &run.coordinator.unsealed(&s, &sent).unwrap().concat(),
        );
    }
    v.finish();
}

#[test]
fn bound_keys_repeat() {
    let head = "Key generation in the bound forms by tests/common, on the fixed seeds of the harness under the label vectors.\n\
                Party i gives 32 bytes i as the digest of its build. A transcript is the digest of all messages.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/bound-keys.txt"), head);
    for (form, t, n, active) in [(Form::Bound, 5, 5, 3), (Form::Late, 5, 7, 5)] {
        let (name, row) = (format!("form {}, {t} of {n}", form.byte()), params::row(t, n, active).unwrap());
        let mut meter = Meter::new(n).with_transcript();
        let group = common::keys::make_bound(&mut meter, &row, form, Seeds::Fixed("vectors"), 0).unwrap().0;
        v.bytes(&format!("{name}, transcript"), &meter.transcript());
        v.digest(&format!("{name}, public key"), &group.values().public.pk);
        v.bytes(&format!("{name}, kid"), group.kid());
    }
    v.finish();
}

/// A pool of 70 attempts, so that each row of drawn bits has two words.
#[test]
fn a_pool_of_two_words() {
    let (row, layout) = (params::row(5, 7, 3).unwrap(), Layout { blocks: 7, attempts: 10 });
    let out = engine_support::run(
        &mut Meter::new(5),
        &engine_support::group(&row, 1),
        &[[5; 64]; 5],
        layout,
        0,
        &mut |_| {},
    );
    let hex: String = out[0].as_ref().expect("passes").digest.iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(
        hex,
        "1483dfcfe46db64e6e8d3521a1bacc9e3c06d746307a7858c207ec4e0a1fb42e86f7f7787cb712174a2b78a419f2afa120c5e45628505f076428d6c89620cc05"
    );
}

/// The masks of Score stand beside the run, since a pool also passes if the engine takes other masks.
#[test]
fn wide_pools_repeat() {
    let head = "The engine alone, among the parties 2 to 6 of 7, on pools that reach the second byte of a block's number and\n\
                read 600 bytes of the stream bit. A group has one bit for each party. Groups of three give set seeds, and pairs give\n\
                pair keys. The masked coins are given by the digest of their values in two bytes each, and the masks are\n\
                those of Score in the last attempt, by active signer.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/engine.txt"), head);
    let held = engine_support::group(&params::row(5, 7, 3).unwrap(), 1);
    let mut seeds = std::collections::BTreeMap::new();
    for h in &held {
        seeds.extend(h.seeds.groups.iter().copied().zip(h.seeds.seeds.iter().copied()));
        seeds.extend(h.set.iter().map(|p| 1 << p | 1 << h.set[h.place]).zip(h.pairs.iter().copied()));
    }
    for (group, seed) in seeds.iter().filter(|s| s.0.count_ones() > 1) {
        v.bytes(&format!("seed of the group {group}"), seed);
    }
    for (active, blocks, attempts) in [(5, 300, 1), (3, 3, 100)] {
        let (row, layout) = (params::row(5, 7, active).unwrap(), Layout { blocks, attempts });
        let (name, pid) = (format!("{active} active, {blocks} blocks of {attempts}"), [active as u8; 64]);
        let held = engine_support::group(&row, 1);
        let mut meter = Meter::new(5).with_transcript();
        let out = engine_support::run(&mut meter, &held, &[pid; 5], layout, 0, &mut |_| {});
        let coins = out[0].as_ref().expect("passes");
        v.bytes(&format!("{name}, pid"), &pid);
        v.bytes(&format!("{name}, transcript"), &meter.transcript());
        v.bytes(&format!("{name}, digest of the run"), &coins.digest);
        let masked: Vec<u8> = coins.masked.iter().flat_map(|x| x.to_le_bytes()).collect();
        v.digest(&format!("{name}, masked coins"), &masked);
        let (input, actives) = (names::input(&pid, &[blocks - 1]), row.actives((blocks - 1) % row.turns()));
        let mask = |(slot, &p): (usize, &usize)| {
            mask_of(&held[p].seeds.bit_sums(&input, active, slot, attempts)[attempts - 1])
        };
        let masks: Vec<u16> = actives.iter().enumerate().map(mask).collect();
        v.text(&format!("{name}, masks"), &format!("{masks:?}"));
        let coin = engine_support::plain(&row, 1, &pid, layout)[layout.count() - 1].0;
        assert_eq!((coin + masks.iter().sum::<u16>()) % 8192, coins.masked[layout.count() - 1]);
    }
    v.finish();
}

/// Whole runs in the three forms that reach the second byte of a block's number and of an attempt's number.
#[test]
fn far_runs_repeat() {
    let head = "Runs as in runs.txt, bound.txt and late.txt, on a dealt key for 5 of 7 with three active signers. A long pool has\n\
                270 blocks of two attempts and signs twice from block 258 on, the second time with points ahead. A wide pool\n\
                has one block of 270 attempts, and the coordinator calls the first that passes from attempt 258 on. Form 1 is\n\
                the plain form, and all values are given by their digests.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/far.txt"), head);
    let keys = common::dealt(&params::row(5, 7, 3).unwrap(), &[0, 2, 3, 5, 6], Seeds::Fixed("vectors")).1;
    let forms = [None, Some(Form::Bound), Some(Form::Late)];
    let runs: Vec<_> = forms.par_iter().map(|&form| far(&keys, form)).collect();
    for (form, run) in [1, 2, 3].iter().zip(runs) {
        run.iter().for_each(|(what, value)| v.digest(&format!("form {form}, {what}"), value));
    }
    v.finish();
}

fn far(keys: &[Arc<Key>], form: Option<Form>) -> Vec<(String, Vec<u8>)> {
    let (long, wide) = (Layout { blocks: 270, attempts: 2 }, Layout { blocks: 1, attempts: 270 });
    let (mut meter, seeds, mut out) = (Meter::new(7).with_transcript(), Seeds::Fixed("vectors"), Vec::new());
    let mut note = |what: &str, value: &[u8]| out.push((what.to_string(), value.to_vec()));
    // The plain and the bound runs have the same calls and no trait in common.
    macro_rules! sign {
        ($run:ident) => {
            note("long pool, tr", $run.coordinator.names()[2]);
            $run.next = 258;
            for ahead in [false, true] {
                $run.ahead = ahead;
                let sig = $run.sign(&mut meter, b"vectors", b"a message").unwrap();
                note(&format!("long pool, signature in block {}", $run.next - 1), &sig);
                note(&format!("long pool, transcript with block {}", $run.next - 1), &meter.transcript());
            }
        };
    }
    macro_rules! end {
        ($run:ident, $s:ident, $k:ident, $proofs:ident, $answers:ident) => {
            note("wide pool, tr", $run.coordinator.names()[2]);
            note(&format!("wide pool, replies to Prove on attempt {}", $k), &$proofs.concat());
            note("wide pool, replies to Answer", &$answers.concat());
            assert!($run.end(0, $s, &$answers).all());
        };
    }
    if let Some(form) = form {
        let keys = bound::bind_as(keys, form);
        let mut run = bound::pool(&mut meter, &keys, long, Source::Engine, seeds, 0, false).unwrap();
        sign!(run);
        let mut run = bound::pool(&mut meter, &keys, wide, Source::Engine, seeds, 1, false).unwrap();
        let (mut s, sent) = run.scored(0);
        let (k, each) = run.coordinator.scored_from(&mut s, &sent, 258).unwrap().expect("an attempt passes");
        let proofs = run.all(&bound::Step::Prove, &each).unwrap();
        let each = run.coordinator.proved(&mut s, &proofs).unwrap().expect("proofs");
        let answers = run.all(&bound::Step::Answer, &each).unwrap();
        end!(run, s, k, proofs, answers);
    } else {
        let mut run = common::pool(&mut meter, keys, long, Source::Engine, seeds, 0, &|_, _| {}).unwrap();
        sign!(run);
        let mut run = common::pool(&mut meter, keys, wide, Source::Engine, seeds, 1, &|_, _| {}).unwrap();
        let (mut s, k, request) = run.before_prove(0, 258).expect("an attempt passes");
        let proofs = run.proofs(0, &request).unwrap();
        let each = run.coordinator.proved(&mut s, &proofs).unwrap();
        let answers = run.answers(&each).unwrap();
        end!(run, s, k, proofs, answers);
    }
    out
}

/// Tables 1 and 2 of the specification, with B in units of 10^-4 and the level in units of 10^-2.
#[test]
fn vector_of_the_tables() {
    #[rustfmt::skip]
    let one: [[u64; 14]; 10] = [
        [5, 5, 2, 3, 115_000, 20_250, 658, 107, 12, 398_162, 396, 2_612, 5_376, 50],
        [5, 7, 2, 3, 115_000, 20_250, 696, 114, 12, 421_156, 422, 2_638, 5_376, 50],
        [5, 7, 2, 5, 115_000, 20_250, 427, 90, 12, 258_382, 333, 2_549, 5_376, 50],
        [5, 9, 2, 3, 115_000, 20_250, 716, 117, 12, 433_258, 433, 2_649, 5_632, 50],
        [7, 10, 3, 4, 117_500, 20_750, 845, 160, 14, 511_318, 591, 2_807, 5_632, 51],
        [7, 10, 3, 7, 115_000, 20_250, 460, 115, 12, 278_350, 425, 2_641, 5_376, 51],
        [9, 13, 4, 7, 117_500, 20_750, 616, 154, 13, 372_747, 569, 2_785, 5_632, 52],
        [9, 13, 4, 9, 117_500, 20_500, 475, 135, 13, 287_427, 499, 2_715, 5_632, 52],
        [13, 19, 6, 13, 117_500, 21_250, 495, 169, 14, 299_529, 625, 2_841, 5_632, 54],
        [17, 25, 8, 17, 117_500, 21_750, 516, 202, 15, 312_236, 747, 2_963, 5_888, 56],
    ];
    #[rustfmt::skip]
    let two: [[u64; 11]; 10] = [
        [5, 3, 2, 198_298_641, 8_322_213, 224_716_716, 9_430_928, 356_553, 133_444, 0, 0],
        [7, 3, 3, 291_359_844, 12_227_812, 668_605_613, 28_060_091, 133_696, 37_547, 47_482, 0],
        [7, 5, 2, 6_914_361, 290_183, 228_847_938, 9_604_308, 75_614, 47_349, 0, 0],
        [9, 3, 4, 331_530_539, 13_913_699, 2_275_976_990, 95_518_373, 41_236, 10_624, 12_182, 0],
        [10, 4, 4, 359_144_495, 15_072_604, 2_242_274_919, 94_103_962, 41_652, 10_773, 12_274, 9_964],
        [10, 7, 3, 9_143_046, 383_717, 29_940_486, 1_256_545, 231_703, 112_519, 77_815, 0],
        [13, 7, 3, 9_110_431, 382_348, 950_724_566, 39_900_080, 36_569, 13_656, 9_643, 0],
        [13, 9, 3, 3_477_837, 145_959, 73_927_125, 3_102_580, 102_366, 48_275, 33_213, 0],
        [19, 13, 3, 376_105, 15_785, 254_287_566, 10_671_960, 33_002, 14_348, 9_865, 0],
        [25, 17, 3, 31_224, 1_311, 607_724_451, 25_505_026, 14_840, 5_904, 4_183, 0],
    ];
    let bytes = |x: &[u64]| x.iter().flat_map(|v| v.to_le_bytes()).collect::<Vec<_>>();
    for ((row, one), two) in params::ROWS.iter().zip(one).zip(two) {
        let d = params::derive(row);
        assert_eq!(row.bytes()[..], bytes(&one[..9]));
        assert_eq!([d.b as u64, d.low.into(), d.high.into(), d.far.into(), d.extra.into()], one[9..]);
        assert_eq!(pingo::ramp::Ramp::new(row).unwrap().bytes()[..], bytes(&two));
    }
}
