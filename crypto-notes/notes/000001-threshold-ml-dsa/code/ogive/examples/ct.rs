//! Key generations, pools, blocks and signatures of each form, with later stages and freed places, for the check that
//! no branch or address depends on a secret (ct.sh). Then runs in which a changed message makes a party refuse, or
//! go on from false values. A refusal must come from the stated place, in key generation and pools also in the stated
//! round. The ends hold for the seeds of this file.
#[allow(dead_code)]
#[path = "../tests/common/mod.rs"]
mod common;

use common::Run;
use common::keys::{described, keygen, run};
use common::pools::pool;
use harness::seed::Seeds;
use harness::{Meter, Phase};
use ogive::Form::{Pairs, Slots, Three};
use ogive::{Abort, Form, KeyGen, Plan, PoolRelay, Signer, identity_key};
use std::cell::Cell;
use std::rc::Rc;

const SEEDS: Seeds = Seeds::Fixed("ct");

/// The messages to change: those of a step, or those of a length.
#[derive(Clone, Copy)]
enum On {
    Step(usize),
    Len(usize),
}
/// A change: one bit of a byte, which counts from the end if negative, or the next of so many places in a call.
#[derive(Clone, Copy)]
enum Change {
    Flip(i64),
    Place(u8, u8),
}
use Change::{Flip, Place};
use On::{Len, Step};

/// Changes such messages to the parties of a set, and gives a mark that shows whether one came.
fn alter(meter: &mut Meter, on: On, to: u16, change: Change) -> Rc<Cell<bool>> {
    let struck = Rc::new(Cell::new(false));
    let mark = struck.clone();
    meter.tamper(move |hop, mut m| {
        let picked = match on {
            Step(step) => hop.step == step,
            Len(len) => m.len() == len,
        };
        if picked && !hop.from_party && to >> hop.party & 1 == 1 {
            let len = m.len() as i64;
            match change {
                Flip(at) => m[at.rem_euclid(len) as usize] ^= 1,
                Place(first, count) => m[16] = first + (m[16] - first + 1) % count,
            }
            mark.set(true);
        }
        Some(m)
    });
    struck
}
/// The end of a run in which the party at a place refuses.
fn by(place: usize, why: Abort) -> String {
    format!("({place}, Aborted({why:?}))")
}
fn size(form: Form) -> (u8, usize, u16) {
    if form == Three { (2, 3, 0) } else { (3, 4, 3) }
}

/// Own entries, a signature, a tag, private messages, an opening, an identifier and an image. Run number long ends at
/// the key check.
fn refused_keys(form: Form, row: u8, long: u64) {
    let (t, n, team) = size(form);
    let (own, description) = described(form, row, t, n, team, SEEDS);
    // Party 1 lists its tags, its identifiers, and its images after 64 bytes. Party 3 tests the identifier at id, and
    // the holder, counted from 0, has the piece of the first image. Load tests both in the last round.
    let (id, image, holder) = if form == Three { (128, 320, 2) } else { (320, 512, 1) };
    let cases = [
        (1, 0, 0, Abort::Coordinator, 1),
        (2, 0, 0, Abort::Coordinator, 2),
        (3, 0, 0, Abort::Coordinator, 3),
        (4, 0, 0, Abort::Coordinator, 4),
        (2, 1, 0, Abort::Nobody, 2),
        (3, 1, 0, Abort::Nobody, 3),
        (3, 1, -1, Abort::Nobody, 3),
        (3, 1, -100, Abort::Nobody, 3),
        (4, 1, 0, Abort::Nobody, 4),
        (3, 2, id, Abort::Nobody, 4),
        (3, holder, image, Abort::Nobody, 4),
    ];
    for (step, party, at, why, last) in cases {
        let mut meter = Meter::new(n);
        alter(&mut meter, Step(step), 1 << party, Flip(at));
        assert_eq!(run(&mut meter, &own, &description, SEEDS, 0), Err(by(party, why)));
        assert_eq!(meter.of(Phase::Keygen).rounds, last + 1);
    }
    assert_eq!(run(&mut Meter::new(n), &own, &description, SEEDS, long), Ok(None));
    let (zeros, other) = (ct::secret([0; 32]), SEEDS.get("unlisted", 0, 0));
    assert_eq!(identity_key(&zeros).err(), Some(Abort::Refused));
    assert_eq!(KeyGen::start(&own[0], &description, &zeros).err(), Some(Abort::Refused));
    assert_eq!(KeyGen::start(&own[0], &description, &own[0]).err(), Some(Abort::Refused));
    assert_eq!(KeyGen::start(&other, &description, &own[0]).err(), Some(Abort::Nobody));
}

/// Fresh bytes, digests, strings, the bits of a layer and MACs. Swap runs at step swap, then Show and Keep.
fn refused_pools(w: &common::keys::World, swap: usize) {
    let (n, three) = (w.signers.len(), w.group.form() == Three);
    let (set, kits, signers) =
        ((1 << n) - 1, if three { 16 } else { 0 }, w.signers.iter().collect::<Vec<_>>());
    let request = PoolRelay::begin(&w.group, set, 16, kits).unwrap().1;
    let second = std::array::from_fn(|at| u8::from(at < 48));
    for fresh in [[0; 96], [7; 96], second].into_iter().take(if three { 3 } else { 1 }) {
        assert_eq!(signers[0].toss(&request, &ct::secret(fresh)).err(), Some(Abort::Refused));
    }
    let other = SEEDS.get("unlisted", 0, 0);
    assert_eq!(Signer::recover(&other, &w.description, &w.data).err(), Some(Abort::Nobody));
    let cases = [
        (1, 0, 0, 0, Abort::Coordinator),
        (2, 0, 0, 0, Abort::Coordinator),
        (2, 0, 48, 0, Abort::Coordinator),
        (3, 1, 0, 0, Abort::Nobody),
        (swap, 1, 0, 1, Abort::Nobody),
        (swap, 1, -1, 1, Abort::Nobody),
        (swap + 1, 2, 96, 2, Abort::Nobody),
        (swap + 1, 2, -1, 2, Abort::Nobody),
        (swap + 2, 0, 0, 0, Abort::Nobody),
        (swap + 2, 0, -1, 0, Abort::Nobody),
        (swap + 2, 0, 64, 0, Abort::Coordinator),
    ];
    for (number, (step, party, at, place, why)) in
        cases.into_iter().take(if three { 11 } else { 1 }).enumerate()
    {
        let mut meter = Meter::new(n);
        meter.begin(Phase::Offline);
        alter(&mut meter, Step(step), 1 << party, Flip(at));
        let end = pool(&mut meter, &w.group, &signers, set, (16, kits), SEEDS, 100 + number as u64);
        assert_eq!(end.err(), Some(by(place, why)));
        // False bits of a layer show at Swap, and the last step counts as no round.
        let last = if step == 3 { swap } else { step.min(swap + 1) };
        assert_eq!(meter.of(Phase::Offline).rounds, last as u64 + u64::from(three));
    }
}

/// Spends the coordinator's stock, the open lists and the blocks in work.
fn clear(run: &mut Run, meter: &mut Meter, plan: Plan) {
    meter.tamper(|_, m| Some(m));
    while run.c.free() > 0 {
        let ask = run.c.list(run.pools.last().unwrap(), run.approvers, plan, b"", b"").unwrap().1;
        run.ks.iter_mut().for_each(|k| k.decline(&ask).unwrap());
    }
    for k in &mut run.ks {
        k.lists().iter().for_each(|name| k.close(name));
        k.drop_blocks();
    }
}
/// Lists on new blocks until the change strikes, and gives the refusal, or None if the list ends with no signature.
fn listed(
    run: &mut Run,
    meter: &mut Meter,
    plan: Plan,
    (len, to, change): (usize, u16, Change),
) -> Option<String> {
    loop {
        if run.left().0 < plan.places {
            run.pool(meter, 96, 96).unwrap();
        }
        run.stock(meter, plan.places).unwrap();
        let struck = alter(meter, Len(len), to, change);
        meter.begin(Phase::Online);
        let end = run.list(meter, plan, b"", b"m");
        clear(run, meter, plan);
        if struck.get() {
            assert!(!matches!(end, Ok(Some(_))));
            return end.err();
        }
    }
}

/// Digests, sums, seeds and link strings of blocks, then coins, claims and showings of lists.
fn refused_signing(form: Form, row: u8, swap: usize) {
    let ((t, n, team), nobody) = (size(form), |place| Some(by(place, Abort::Nobody)));
    let mut meter = Meter::new(n);
    let w = keygen(&mut meter, form, row, t, n, team, SEEDS).unwrap();
    refused_pools(&w, swap);
    let mut run = Run::new(&mut meter, w, (1 << n) - 1, SEEDS).unwrap();
    let plan = Plan { places: 6, first: 3, later: 3, slots: if form == Slots { 2 } else { 0 } };
    if form != Three {
        // A false link key spoils the coin of the other pair, and the true string is then refused.
        run.pool(&mut meter, 16, 0).unwrap();
        alter(&mut meter, Step(1), 1, Flip(-1));
        run.stock(&mut meter, 6).unwrap();
        meter.tamper(|_, m| Some(m));
        assert_eq!(run.list(&mut meter, plan, b"", b"m").err(), nobody(2));
        assert_eq!(run.stock(&mut meter, 1), Err(by(0, Abort::Refused)));
        clear(&mut run, &mut meter, plan);
    }
    run.pool(&mut meter, 96, 96).unwrap();
    run.stock(&mut meter, 1).unwrap();
    clear(&mut run, &mut meter, plan);
    let blocks = [
        (1, 0, 19, by(0, Abort::Coordinator)),
        (1, 0, 19 + 64, "Nobody".into()),
        (1, 1, 19 + 64 * n as i64, "Nobody".into()),
        (2, 1, 19 + 48, by(1, Abort::Coordinator)),
        (2, 1, 19, by(1, Abort::Coordinator)),
    ];
    for (step, party, at, end) in blocks {
        alter(&mut meter, Step(step), 1 << party, Flip(at));
        assert_eq!(run.stock(&mut meter, 2), Err(end));
        clear(&mut run, &mut meter, plan);
    }
    // Score has 115 bytes and then 22, Release 20 and Reclaim 48. Flags has 82 bytes at first, and Call 49.
    let lists = if form == Three {
        vec![
            ((115, 1, Flip(19)), nobody(0)),
            ((115, 1, Flip(-1)), nobody(0)),
            ((115, 1, Flip(19 + 32)), None),
            ((22, 2, Flip(18)), Some(by(1, Abort::Refused))),
            ((22, 2, Flip(19)), None),
            ((20, 4, Flip(17)), None),
            ((20, 7, Place(1, 3)), None),
            ((48, 2, Flip(-1)), nobody(1)),
        ]
    } else {
        vec![
            ((82, 1, Flip(18)), nobody(0)),
            ((82, 8, Flip(-1)), nobody(3)),
            ((82, 1, Flip(-1)), Some("Nobody".into())),
            ((49, 2, Flip(-1)), nobody(1)),
            ((49, 15, Place(0, 3)), nobody(0)),
        ]
    };
    for (case, end) in lists {
        assert_eq!(listed(&mut run, &mut meter, plan, case), end);
    }
    run.ks.iter_mut().for_each(|k| k.forget(run.pools.last().unwrap()));
}

fn main() {
    for (form, row, n) in [(Three, 10, 3), (Pairs, 15, 4), (Slots, 14, 4), (Slots, 16, 4)] {
        common::once(&mut Meter::new(n), form, row, SEEDS, true).unwrap();
    }
    for (form, row, team, set) in [(Three, 2, 0, 11), (Pairs, 13, 3, 15)] {
        let mut meter = Meter::new(4);
        let w = keygen(&mut meter, form, row, 3, 4, team, SEEDS).unwrap();
        let mut run = Run::new(&mut meter, w, set, SEEDS).unwrap();
        run.pool(&mut meter, 16, 32).unwrap();
        for m in 0..2u8 {
            run.stock(&mut meter, 8).unwrap();
            run.sign(&mut meter, Plan { places: 3, first: 1, later: 1, slots: 0 }, b"", &[m]).unwrap();
        }
    }
    for (form, row, long) in [(Three, 10, 49), (Slots, 14, 3)] {
        refused_keys(form, row, long);
    }
    for (form, row, swap) in [(Three, 1, 29), (Three, 10, 30), (Pairs, 15, 0), (Slots, 14, 0)] {
        refused_signing(form, row, swap);
    }
}
