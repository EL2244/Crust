//! A short history that uses every rule, for tests and benchmarks.
use crate::{
    hash::*,
    ledger::*,
    relation::*,
    rules::Half,
    seal,
    swap::{self, Deal, Partner},
    wallet::*,
    *,
};
use prover::{circuit::*, field::F};

pub type Case = (&'static str, Proof, Wit);
/// The names of the checks that fail.
pub fn check(p: &Params, shape: Proof, w: &Wit) -> Vec<&'static str> {
    base::failed();
    let mut c = Cx::native();
    relation(&mut c, p, shape, w);
    let mut f = base::failed();
    if !c.ok && f.is_empty() {
        f.push("unnamed");
    }
    f
}
/// Whether a witness meets the rows that the proof system is given, which are set up without it.
pub fn rows_hold(setup: impl Fn(&mut Cx), fill: impl Fn(&mut Cx)) -> bool {
    let sh = Shape::parse(shapes::SHAPES[7].1);
    let (mut a, mut b) = (Cx::new(Mode::Setup, &sh), Cx::new(Mode::Witness, &sh));
    setup(&mut a);
    fill(&mut b);
    let (m, w) = (a.finish().1.unwrap().top, b.finish().0.w);
    let at = |s: usize, r: usize| {
        m[s].row(r).iter().fold(F::ZERO, |t, (i, c)| t + c.mulk(w[(*i as usize >> 8) * sh.stride() + (*i as usize & 255)]))
    };
    let all = |s: usize, f: &dyn Fn(usize) -> bool| (0..m[s].ptr.len()).all(f);
    (0..sh.lanes).all(|l| {
        all(4 * l, &|r| at(4 * l, r) * at(4 * l + 1, r) == at(4 * l + 2, r)) && all(4 * l + 3, &|r| at(4 * l + 3, r).is_zero())
    }) && all(S_DC, &|r| (0..8).fold(F::ZERO, |t, i| t + at(S_DA + i, r) * at(S_DB + i, r)) == at(S_DC, r))
}
/// The named check refuses the witness, and no other does, natively and in the rows of the circuit.
pub fn only(p: &Params, shape: Proof, w: &Wit, name: &'static str) {
    let mut f = check(p, shape, w);
    f.dedup();
    assert_eq!(f, vec![name]);
    assert!(base::without(&[name], || check(p, shape, w)).is_empty(), "{name}");
    let rows = || rows_hold(|c| drop(relation(c, p, shape, &Wit::default())), |c| drop(relation(c, p, shape, w)));
    assert!(!rows() && base::without(&[name], rows), "{name}: rows");
    println!("{name}: refused, and accepted without the check");
}
pub fn ledger(p: Params, now: u64) -> Ledger {
    let mut l = Ledger { p, epochs: vec![], branch: [9; 4] };
    advance(&mut l, now);
    l
}
pub fn advance(l: &mut Ledger, to: u64) {
    for e in l.epochs.len() as u64..=to {
        l.epochs.push(Epoch { beta: base::prf(&[5; 4], 0, e), unit: 100, blocks: Default::default() });
    }
}
/// Files statements as one batch; returns the place of its first slot and credit.
pub fn file(l: &mut Ledger, block: u64, xs: &[&Wit], cut: &[usize]) -> Place {
    let (e, sigma) = (l.now(), base::prf(&[6; 4], l.now(), block));
    let parts = seal::parts(&xs.iter().map(|w| w.x.clone()).collect::<Vec<_>>(), &sigma).unwrap();
    let b = seal::batch(&parts, sigma, cut, l.p.swap);
    let v = l.epochs[e as usize].blocks.entry(block).or_default();
    v.push(b);
    (e, block, v.len() as u64 - 1, 0)
}
/// Places notes in a block directly, as a deposit would.
pub fn deposit(l: &mut Ledger, block: u64, notes: &[Note]) -> Place {
    let (e, sigma) = (l.now(), [block; 4]);
    l.epochs[e as usize].blocks.insert(
        block,
        vec![Batch {
            sigma,
            credits: (0..).zip(notes).map(|(i, n)| word(&sigma, KIND_F, i, &n.cm())).collect(),
            ..Default::default()
        }],
    );
    (e, block, 0, 0)
}
pub fn at(p: Place, i: u64) -> Place {
    (p.0, p.1, p.2, i)
}
pub fn to(k: &Keys, value: u64, asset: u64) -> Note {
    Note { value, asset, rcm: [value, asset, 3, 4], pk: k.address().1 }
}
pub const ONE: Proof = Proof::Pay { outputs: 1 };
const TWO: Proof = Proof::Pay { outputs: 2 };

pub fn payments(p: Params, steps: usize) -> Vec<Case> {
    let (alice, bob, mut l, mut out) = (Keys::new([1; 4], 5, 0), Keys::new([2; 4], 12, 0), ledger(p, 5), vec![]);
    let notes = [to(&alice, 100_000, 0), to(&alice, 40_000, 0)];
    let fund = Prover::new(&l, &alice, &[0, 0], 64, 5, 0).fund(&Spend {
        public: 0u64.wrapping_sub(140_000),
        outs: notes.map(|n| Out::Note(n, None)).to_vec(),
        bd: [1; 4],
        ..Default::default()
    });
    let f = file(&mut l, 70, &[&fund], &[]);
    out.push(("fund", Proof::Fund { outputs: 2 }, fund));
    // a first spend that reserves four vouchers and carries a handshake
    let mut a = Prover::new(&l, &alice, &[0, 0], 80, 5, 0);
    let first = a
        .claim(f, &notes[0])
        .claim(at(f, 1), &notes[1])
        .pay(&Spend {
            amount: 30_000,
            kcode: 1,
            level: 3,
            public: 1_000,
            outs: vec![Out::Note(to(&bob, 29_000, 0), None), Out::Carrier],
            bd: [2; 4],
            ..Default::default()
        })
        .0;
    let (fact, s1) = (a.f, file(&mut l, 90, &[&first], &[]));
    out.push(("first spend", TWO, first));
    let mut a = Prover::new(&l, &alice, &[0, 0], 104, 0, 0);
    let carrier = Some((chain(CAR, &[2; 4]), at(s1, 1)));
    let child = a
        .load(Some((Where::State, s1)), [7; 4], &fact, Half::Loaded, Half::Loaded)
        .pay(&Spend {
            amount: 3_000,
            level: 9,
            child: Some(0),
            outs: vec![Out::Note(to(&bob, 3_000, 0), carrier)],
            bd: [3; 4],
            ..Default::default()
        })
        .0;
    let (fact, s2) = (a.f, file(&mut l, 120, &[&child], &[]));
    out.push(("voucher", ONE, child));
    // seven epochs later: settle three vouchers, miss seven epochs, and pay Bob, who pays on in the same unit
    advance(&mut l, 12);
    let mut a = Prover::new(&l, &alice, &[0, 0], 200, 0, 0);
    a.load(Some((Where::State, s2)), [7; 4], &fact, Half::Loaded, Half::Loaded)
        .run(0, 8, &[true, true, true, false, false, false, false])
        .run(1, 11, &[false, false, false]);
    assert_eq!((a.f.e, a.f.n, a.f.debit[0], a.f.credit[0]), (12, 1, 30_300 + 4_000, 140_000));
    let (gift, before) = (to(&bob, 50_000, 0), a.f);
    let s = |x, y| {
        (
            Spend {
                amount: 50_000,
                level: 6,
                outs: vec![Out::Note(gift, None), Out::Fact([8; 4])],
                bd: [4; 4],
                unit: Some((vec![], vec![y])),
                ..Default::default()
            },
            Spend {
                amount: 49_000,
                level: 2,
                outs: vec![Out::Note(to(&alice, 49_000, 0), None)],
                received: Some(gift),
                bd: [5; 4],
                unit: Some((vec![x], vec![])),
                ..Default::default()
            },
        )
    };
    let (ea, eb) = (a.pay(&s(Z, Z).0).1, Prover::new(&l, &bob, &[0, 0], 200, 12, 0).pay(&s(Z, Z).1).1);
    a.f = before;
    let (pa, pb) = (a.pay(&s(ea, eb).0).0, Prover::new(&l, &bob, &[0, 0], 200, 12, 0).pay(&s(ea, eb).1).0);
    let (fact, s3) = (a.f, file(&mut l, 210, &[&pa, &pb], &[]));
    out.extend([("idle, then a unit", TWO, pa), ("received note", ONE, pb)]);
    // early in the next epoch, from the fact output, with the string back
    advance(&mut l, 13);
    let mut a = Prover::new(&l, &alice, &[0, 0], 8, 0, 0);
    let early = a
        .load(Some((Where::Credit, at(s3, 1))), [8; 4], &fact, Half::Loaded, Half::Loaded)
        .claim(at(s3, 2), &to(&alice, 49_000, 0))
        .pay(&Spend {
            amount: 1_000,
            level: 2,
            use_back: true,
            outs: vec![Out::Note(to(&bob, 1_000, 0), None)],
            bd: [6; 4],
            ..Default::default()
        })
        .0;
    file(&mut l, 12, &[&early], &[]);
    out.push(("back", ONE, early));
    // replay from the first slot in two work proofs, across an interval, and join the halves
    advance(&mut l, 17);
    let keys = [0, 1, 0, 0, 0, 0, 0];
    let mut a = Prover::new(&l, &alice, &keys, 72, 5, 0);
    a.filed(false)
        .filed(true)
        .absent(true)
        .absent(true)
        .absent(true)
        .absent(false)
        .claim(f, &notes[0])
        .claim(at(f, 1), &notes[1]);
    let (one, low) = (a.work(), a.f);
    let mut a = Prover::new(&l, &alice, &keys, 72, 6, 1);
    for _ in 6..12 {
        a.absent(false);
    }
    a.filed(false).absent(false).filed(false);
    for _ in 13..17 {
        a.absent(false);
    }
    a.w.init[1] = l.position(s3);
    a.f.p = [l.position(s3); 2];
    a.claim(at(s3, 2), &to(&alice, 49_000, 0)).load(None, [7; 4], &low, Half::LoadedFirst, Half::LoadedFirst);
    let (two, all) = (a.work(), a.f);
    assert_eq!((all.e, all.n, all.debit[0], all.credit[0]), (17, 3, 34_300 + 50_600 + 1_200, 189_000));
    let last = Prover::new(&l, &alice, &[1, 1], 72, 0, 0)
        .load(None, [7; 4], &all, Half::Loaded, Half::Loaded)
        .pay(&Spend {
            amount: 102_500,
            level: 4,
            outs: vec![Out::Note(to(&bob, 102_500, 0), None), Out::Port],
            bd: [7; 4],
            ..Default::default()
        })
        .0;
    out.extend([
        ("work, first half", Proof::Work { steps }, one),
        ("work, second half", Proof::Work { steps }, two),
        ("after replay", TWO, last),
    ]);
    out
}

/// Alice gives 50,000 of asset 0 for 70,000 of Bob's asset 7. Bob closes with Last, stays silent, or
/// makes a null payment from his 500 of asset 0.
pub fn swaps(p: Params) -> Vec<Case> {
    let (alice, bob, mut out) = (Keys::new([1; 4], 5, 7), Keys::new([2; 4], 5, 7), vec![]);
    let notes = [to(&alice, 60_000, 0), to(&bob, 70_000, 7), to(&bob, 500, 0)];
    for outcome in [Partner::True, Partner::Absent, Partner::Failed] {
        let mut l = ledger(p, 5);
        let d = deposit(&mut l, 1, &notes);
        let q = |k: &Keys, s| chain(Q, &[k.a, s].concat());
        let words = cat(&[
            &l.branch,
            &l.epochs[5].beta,
            &alice.tag(&l, 5, 0, 0),
            &q(&alice, [1; 4]),
            &bob.tag(&l, 5, 0, 0),
            &q(&bob, [2; 4]),
            &[5, block_code(4095), 0, 50_000, 7, 70_000],
        ]);
        let deal = |side| Deal { words: words.clone(), side };
        let mut a = Prover::new(&l, &alice, &[0, 0], 64, 5, 0);
        a.w.swap = swap::Wit { leg: Some(deal(false)), salt: [1; 4], ..Default::default() };
        let leg = a
            .claim(d, &notes[0])
            .pay(&Spend { amount: 50_000, level: 4, outs: vec![Out::Leg], bd: [1; 4], ..Default::default() })
            .0;
        let (fact, la) = (a.f, file(&mut l, 70, &[&leg], &[]));
        let mut b = Prover::new(&l, &bob, &[0, 0], 80, 5, 0);
        let mut seen = swap::Wit { claim: deal(false), partner: outcome, ..Default::default() };
        if outcome == Partner::True {
            b.w.swap = swap::Wit { leg: Some(deal(true)), salt: [2; 4], last: true, ..Default::default() };
            let closing = b
                .claim(at(d, 1), &notes[1])
                .pay(&Spend {
                    amount: 70_000,
                    bit: 1,
                    level: 4,
                    outs: vec![Out::Leg],
                    bd: [2; 4],
                    last: Some(la),
                    ..Default::default()
                })
                .0;
            let lb = file(&mut l, 90, &[&closing], &[]);
            (seen.sigma_index, seen.path) = (cat(&[&l.batch(lb).sigma, &[0]]), l.forest_path(Where::Credit, lb));
            out.extend([("leg", ONE, leg), ("leg with Last", ONE, closing)]);
        } else if outcome == Partner::Failed {
            let null = b
                .claim(at(d, 2), &notes[2])
                .pay(&Spend { level: 4, outs: vec![Out::Carrier], bd: [3; 4], ..Default::default() })
                .0;
            let other = Wit { x: [&null.x[..12], &[4; 4], &null.x[16..]].concat(), ..null.clone() };
            let n = file(&mut l, 90, &[&other, &null], &[0]);
            let batch = l.batch(n);
            (seen.sigma_index, seen.path, seen.first_word, seen.lower) =
                (cat(&[&batch.sigma, &[1]]), l.forest_path(Where::Debit, at(n, 1)), batch.credits[1], batch.credit_path(1));
        } else {
            advance(&mut l, 6);
            (seen.free_leaf, seen.upper, seen.path) = l.absence(5, &bob.tag(&l, 5, 0, 0));
        }
        let (ok, mut a) = (outcome == Partner::True, Prover::new(&l, &alice, &[0, 0], 200, 0, 0));
        a.load(Some((Where::State, la)), [7; 4], &fact, Half::Loaded, Half::Loaded).skip().skip();
        if outcome == Partner::Absent {
            a.run(0, 5, &[false]);
        }
        let (asset, value, most) = if ok { (7, 70_000, 70_000) } else { (0, 50_000, 59_200) };
        let spend = a
            .leg_claim(la, [1; 4], (asset, value), seen)
            .pay(&Spend {
                amount: most,
                bit: ok as u64,
                level: 4,
                outs: vec![Out::Note(to(&bob, most, asset), None)],
                bd: [4; 4],
                ..Default::default()
            })
            .0;
        out.push((
            if ok {
                "claim of the payout"
            } else if outcome == Partner::Absent {
                "refund, partner silent"
            } else {
                "refund after a null"
            },
            ONE,
            spend,
        ));
    }
    out
}

/// A batch of statements, its seal slots, and the key sigma that the seal derives.
pub fn sealing(xs: &[Vec<u64>]) -> seal::Wit {
    let anchors: Vec<Dg> = xs.iter().map(|x| dg(&x[8..])).collect();
    let (ah, rho, slots) = seal::slots(xs, &anchors);
    let mut w = seal::Wit { context: [dg(&xs[0][4..]), ah, rho, Z], state: seal::initial(), slots };
    let s = seal::seal(&mut Cx::native(), &w).state;
    w.context[3] = hw(app(FIN, 0), &cat(&[&s[5..9], &s[..2]]));
    w
}
