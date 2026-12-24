//! Fixed seeds give fixed keys, messages and signatures with helpers ahead.
use crate::common::{Source, ahead, keys};
use glaze_helped::ahead::Shape;
use glaze_helped::rows::{self, Kind};
use harness::meter::Phase::{Offline, Online};
use harness::seed::Seeds;
use harness::vectors::Vectors;
use harness::{Meter, hex};
use std::cell::RefCell;
use std::rc::Rc;

#[test]
fn vector_runs_repeat() {
    let head = "Runs of tests/common/ahead.rs on the fixed seeds of the harness under the label ahead: a generated key, and in\n\
                each form a pool of three series of two blocks on the engines, and blocks until one signs. A transcript is\n\
                the digest of all messages so far. Long values are given by their digests.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/ahead.txt"), head);
    for (name, kind, stock, n) in [("ramp", Kind::Ramp, false, 5), ("stock", Kind::Triangle, true, 7)] {
        let fits = |r: &rows::Row| (r.kind, r.stock, r.base.n) == (kind, stock, n);
        let plan = ahead::plan(&rows::ahead().into_iter().find(fits).unwrap());
        let (mut meter, seeds) = (Meter::new(n).with_transcript(), Seeds::Fixed("ahead"));
        let made = keys::generated(&mut meter, &plan, seeds);
        v.bytes(&format!("{name}, kid"), &made.group.kid);
        let (set, signers) = ahead::sets(&plan, 1);
        let own = keys::keys(&made.stores, &set, &signers);
        for (form, coin) in [("plain", false), ("coin", true)] {
            let shape = Shape { coin, series: 3, blocks: 2, attempts: n };
            let run = ahead::pool(&mut meter, &own, shape, Source::Engine, seeds, coin as u64, &|_, _| {});
            let mut run = run.unwrap();
            for (what, value) in ["pid", "lst", "tr"].iter().zip(run.coordinator.names()) {
                v.bytes(&format!("{name}, {form}, {what}"), value);
            }
            v.bytes(&format!("{name}, {form}, transcript with the pool"), &meter.transcript());
            let sig = run.sign(&mut meter, b"vectors", b"a message").unwrap();
            v.text(&format!("{name}, {form}, attempts used"), &run.used.to_string());
            v.bytes(&format!("{name}, {form}, transcript with the signature"), &meter.transcript());
            v.digest(&format!("{name}, {form}, signature"), &sig);
        }
    }
    v.finish();
}

#[test]
fn vector_steps_repeat() {
    let head = "Values that specs/reference/glaze_helped_ahead.py forms again from the specification. Lines that begin with\n\
                input are given to it. The key is the ramp for 3 of 5 with both forms, the holders are 0 to 4 and the signers 1 to 3. A seed\n\
                stands under its group as a number. A pool has two series of two blocks of two attempts, on dealt coins, and\n\
                block 3 signs. Lists follow places, and long values are given by the first 32 bytes of SHAKE256.";
    let mut v = Vectors::open(concat!(env!("CARGO_MANIFEST_DIR"), "/vectors/ahead-steps.txt"), head);
    let plan = ahead::plan(&rows::find(Kind::Ramp, false, 5, 3).unwrap());
    let seeds = Seeds::Fixed("ahead");
    let made = keys::generated(&mut Meter::new(5), &plan, seeds);
    let own = keys::keys(&made.stores, &[0, 1, 2, 3, 4], &[1, 2, 3]);
    v.bytes("head of the description", &plan.bytes());
    v.bytes("input kid", &made.group.kid);
    let mut all = std::collections::BTreeMap::new();
    for key in &own {
        all.extend(key.seeds().groups.iter().copied().zip(key.seeds().seeds.iter().copied()));
        all.extend((0..5).map(|j| (1u64 << key.party() | 1 << j, key.links()[j])));
    }
    all.iter().for_each(|(group, seed)| v.bytes(&format!("input seed {group}"), seed));
    for (form, coin) in [("plain", false), ("coin", true)] {
        let (mut meter, log) = (Meter::new(5), Rc::new(RefCell::new(Vec::new())));
        let kept = log.clone();
        meter.tamper(move |hop, m| {
            kept.borrow_mut().push((hop, m.clone()));
            Some(m)
        });
        let shape = Shape { coin, series: 2, blocks: 2, attempts: 2 };
        let run = ahead::pool(&mut meter, &own, shape, Source::Middle(0), seeds, coin as u64, &|_, _| {});
        let (mut run, pool) = (run.unwrap(), log.take());
        run.next = 3;
        assert!(run.block(&mut meter, b"vectors", b"a message").unwrap().is_some());
        let (block, last) = (log.take(), pool.last().unwrap().0.step);
        let of = |from: &[(harness::meter::Hop, Vec<u8>)], phase, step, reply| -> Vec<Vec<u8>> {
            let here = from.iter().filter(|(h, _)| (h.phase, h.step, h.from_party) == (phase, step, reply));
            here.map(|(_, m)| m.clone()).collect()
        };
        let mut text = |what: &str, all: &[Vec<u8>]| {
            v.text(&format!("{what}, {form}"), &all.iter().map(|m| hex(m)).collect::<Vec<_>>().join(" "))
        };
        text("request of Name", &of(&pool, Offline, 0, false)[..1]);
        text("input list", &of(&pool, Offline, 1, false)[..1]);
        text("input messages of Roots", &of(&pool, Offline, last - 3, true)[..3]);
        text("points of the toss", &of(&pool, Offline, last - 2, true));
        text("input tr", &[run.coordinator.names()[2].to_vec()]);
        text("tags toward each signer", &of(&pool, Offline, last, false));
        text("input request of Reveal to its cells", &[of(&block, Online, 0, false)[0][..194].to_vec()]);
        text("input request of Prove", &of(&block, Online, 2, false)[..1]);
        text("input call", &[of(&block, Online, 3, false)[0][2..58].to_vec()]);
        text("input proofs", &of(&block, Online, 2, true));
        let open = if coin { 5 } else { 3 };
        if coin {
            text("parts of the coin", &of(&block, Online, 3, true));
            text("input second parts", &of(&block, Online, 4, true));
        }
        text("messages of Open", &of(&block, Online, open, true));
        text("request of Answer", &of(&block, Online, open + 1, false)[..1]);
        let parts: Vec<_> = of(&block, Online, open + 1, true).iter().map(|m| m[..192].to_vec()).collect();
        text("parts of Answer", &parts);
        for (what, value) in ["pid", "lst"].iter().zip(run.coordinator.names()) {
            v.bytes(&format!("{what}, {form}"), value);
        }
        v.bytes(&format!("input ct, {form}"), &run.content);
        v.digest(
            &format!("messages of Echo of the helpers, {form}"),
            &of(&pool, Offline, last - 1, true)[3..].concat(),
        );
        let tail = |r: usize, m: &Vec<u8>| m[m.len() - [64, 32, 128][r.saturating_sub(30)]..].to_vec();
        let round = |r| of(&pool, Offline, r, true).iter().flat_map(|m| tail(r, m)).collect::<Vec<u8>>();
        if coin {
            v.digest(
                "messages for the powers by round and place",
                &(1..33).flat_map(round).collect::<Vec<u8>>(),
            );
        }
    }
    v.finish();
}
