//! Each attack builds a complete, signed witness that breaks one rule. Exactly the named check refuses it.
use circuits::{
    hash::*,
    ledger::*,
    relation::*,
    rules::Half::*,
    sample::*,
    swap::{self, Deal, Partner},
    wallet::*,
    *,
};

fn spend(k: &Keys, amount: u64) -> Spend {
    Spend { amount, level: 1, outs: vec![Out::Note(to(k, amount, 0), None)], bd: [amount; 4], ..Default::default() }
}

/// Shows a cut part's record in the debit tree, with the filed bit clear.
fn unfiled(l: &mut Ledger, at: Place, w: &Wit) {
    let batch = &mut l.epochs[at.0 as usize].blocks.get_mut(&at.1).unwrap()[at.2 as usize];
    batch.entries[at.3 as usize] = Entry { tag: dg(&w.x[12..]), rec: w.x[3], aux: w.x[32] & 0xffff_ffff };
}

#[test]
fn accounts() {
    let (p, a) = (LOW, Keys::new([1; 4], 5, 0));
    let mut l = ledger(p, 5);
    let note = to(&a, 100_000, 0);
    let d = deposit(&mut l, 1, &[note]);
    let new = |l, block, e, n| Prover::new(l, &a, &[0, 1], block, e, n);
    assert!(check(&p, ONE, &new(&l, 64, 5, 0).claim(d, &note).pay(&spend(&a, 99_900)).0).is_empty());
    only(&p, ONE, &new(&l, 64, 5, 0).claim(d, &note).pay(&spend(&a, 99_901)).0, "afford");
    only(&p, ONE, &new(&l, 64, 5, 0).claim(d, &note).claim(d, &note).pay(&spend(&a, 150_000)).0, "range.order");
    only(&p, ONE, &new(&l, 64, 5, 0).claim(d, &note).pay(&Spend { amount: 10, ..spend(&a, 11) }).0, "balance");
    only(&p, ONE, &new(&l, 64, 5, 1).claim(d, &note).pay(&spend(&a, 10)).0, "genesis");
    only(&p, ONE, &new(&l, 64, 5, 0).claim(d, &note).pay(&Spend { bit: 1, ..spend(&a, 0) }).0, "second.asset");
    only(
        &p,
        ONE,
        &new(&l, 64, 5, 0).pay(&Spend { received: Some(to(&Keys::new([3; 4], 5, 0), 900, 0)), ..spend(&a, 10) }).0,
        "received",
    );
    // a spend with four vouchers of 8,192, and a version of it that the miner cuts
    let mut w = new(&l, 64, 5, 0);
    let first = w.claim(d, &note).pay(&Spend { kcode: 1, ..spend(&a, 50_000) }).0;
    let fact = w.f;
    let mut w = new(&l, 64, 5, 0);
    let small = w.claim(d, &note).pay(&spend(&a, 1)).0;
    let (cheap, s) = (w.f, file(&mut l, 70, &[&first, &small], &[1]));
    let new = |l, block, e, n| Prover::new(l, &a, &[0, 1], block, e, n);
    let from = |l| {
        let mut w = new(l, 80, 0, 0);
        w.load(Some((Where::State, s)), [7; 4], &fact, Loaded, Loaded);
        w
    };
    only(
        &p,
        ONE,
        &new(&l, 80, 0, 0).load(Some((Where::State, at(s, 1))), [7; 4], &cheap, Loaded, Loaded).pay(&spend(&a, 90_000)).0,
        "load.mask",
    );
    only(&p, ONE, &from(&l).pay(&spend(&a, 17_033)).0, "afford");
    only(&p, ONE, &from(&l).pay(&Spend { child: Some(4), ..spend(&a, 5) }).0, "child.range");
    only(&p, ONE, &from(&l).pay(&Spend { child: Some(1), ..spend(&a, 8_093) }).0, "child.budget");
    let mut w = new(&l, 80, 5, 0);
    w.load(Some((Where::State, s)), [7; 4], &fact, Loaded, Loaded).load(Some((Where::State, s)), [7; 4], &fact, Own, OwnFirst);
    only(&p, ONE, &w.pay(&spend(&a, 90_000)).0, "range.order");
    let (mut w, gap) = (new(&l, 80, 5, 0), Fact { from: 5 << 48 | 1, e: 5, n: 1, ..Default::default() });
    only(&p, ONE, &w.claim(d, &note).load(None, [7; 4], &gap, OwnFirst, Own).pay(&spend(&a, 90_000)).0, "join.ends");
    advance(&mut l, 6);
    let new = |l, block, e, n| Prover::new(l, &a, &[0, 1], block, e, n);
    let from = |l| {
        let mut w = new(l, 80, 0, 0);
        w.load(Some((Where::State, s)), [7; 4], &fact, Loaded, Loaded);
        w
    };
    only(&p, ONE, &new(&l, 80, 5, 0).claim(d, &note).run(0, 5, &[false]).pay(&spend(&a, 90_000)).0, "absent.high");
    only(&p, ONE, &from(&l).run(0, 5, &[true, true, true, true, true, false]).pay(&spend(&a, 55_000)).0, "settle.range");
    only(&p, ONE, &from(&l).pay(&Spend { child: Some(0), ..spend(&a, 5) }).0, "child.plain");
    only(&p, ONE, &from(&l).pay(&Spend { use_back: true, ..spend(&a, 5) }).0, "back.flag");
    let mut w = from(&l);
    w.height -= 72;
    let mut early = w.pay(&Spend { use_back: true, ..spend(&a, 5) }).0;
    early.x[2] ^= 1 << 20;
    only(&p, ONE, &early, "back.prefix");
    let mut w = new(&l, 80, 5, 0);
    w.filed(false).absent(false);
    let (mut work, shape) = (w.work(), Proof::Work { steps: 3 });
    work.account.keys.resize(7, work.account.keys[0].clone());
    assert!(check(&p, shape, &work).is_empty());
    work.roots[1][0] ^= 1;
    assert_eq!(check(&p, shape, &work), vec!["anchor", "absent.root"]);
    let mut forged = from(&l).run(0, 5, &[false]).pay(&spend(&a, 5)).0;
    only(&p, ONE, &Wit { simulate: Some(([1; 4], [2; 8])), ..forged.clone() }, "trapdoor");
    forged.sigs[1].rows[600].x[0] ^= 1;
    assert!(check(&p, ONE, &forged).contains(&"signature"));
}

#[test]
fn readings_and_approvals() {
    let (p, a) = (LOW, Keys::new([1; 4], 5, 0));
    let mut l = ledger(p, 5);
    let note = to(&a, 100_000, 0);
    let d = deposit(&mut l, 1, &[note]);
    let funded = |l| {
        let mut w = Prover::new(l, &a, &[0, 1], 64, 5, 0);
        w.claim(d, &note);
        w
    };
    only(&p, ONE, &funded(&l).pay(&Spend { cap: Some(99), ..spend(&a, 10) }).0, "fee.cap");
    only(&p, ONE, &funded(&l).pay(&Spend { expiry: Some(4), ..spend(&a, 10) }).0, "expiry");
    let mut w = funded(&l).pay(&spend(&a, 10)).0;
    w.x[0] ^= 1 << 28;
    only(&p, ONE, &w, "flag.back");
    // a second tag for one slot, from the key of another interval
    let (mut w, mk) = (funded(&l).pay(&spend(&a, 10)).0, a.mk_from(&l, 1, 5));
    w.x[12..16].copy_from_slice(&tag(&mk, 5, 0, 0));
    (w.x[3], w.keys[0]) = (10 ^ pad(&mk, 5, 0, 0, 10) | 1 << 48, 1);
    only(&p, ONE, &w, "key.interval");
    // a spend with four vouchers of 8,192, and a version of it that the miner cuts
    let mut w = funded(&l);
    let first = w.pay(&Spend { kcode: 1, ..spend(&a, 50_000) }).0;
    let (fact, small) = (w.f, funded(&l).pay(&spend(&a, 1)).0);
    let s = file(&mut l, 70, &[&first, &small], &[1]);
    unfiled(&mut l, at(s, 1), &small);
    let new = |l| Prover::new(l, &a, &[0, 1], 80, 5, 0);
    let from = |l| {
        let mut w = new(l);
        w.load(Some((Where::State, s)), [7; 4], &fact, Loaded, Loaded);
        w
    };
    let entries = l.batch(s).entries.clone();
    only(&p, ONE, &new(&l).claim(d, &note).read(false, at(s, 1), entries[1]).pay(&spend(&a, 90_000)).0, "hit.filed");
    let mut work = new(&l).read(false, s, Entry { aux: entries[0].aux ^ 1, ..entries[0] }).work();
    work.account.keys.resize(7, work.account.keys[0].clone());
    only(&p, Proof::Work { steps: 1 }, &work, "hit.nu");
    only(&p, ONE, &from(&l).pay(&Spend { child: Some(1), advance: Some(true), ..spend(&a, 5) }).0, "child.next");
    advance(&mut l, 6);
    let new = |l| Prover::new(l, &a, &[0, 1], 80, 5, 0);
    let from = |l| {
        let mut w = new(l);
        w.load(Some((Where::State, s)), [7; 4], &fact, Loaded, Loaded);
        w
    };
    only(&p, ONE, &from(&l).pay(&spend(&a, 5)).0, "main.slot");
    let mut w = new(&l).claim(d, &note).run(0, 5, &[false]).pay(&spend(&a, 90_000)).0;
    w.runs[0].steps[0].upper = true;
    only(&p, ONE, &w, "absent.low");
    // the same Miss, shown in the tree of the epoch before
    let step = &mut w.runs[0].steps[0];
    ((step.leaf, step.upper, step.path), step.record) = (l.gap(4, &[1; 4]), 5);
    only(&p, ONE, &w, "absent.record");
    // the vouchers refunded twice: keep the fresh hold over a walk in which they are already settled
    let settled = Fact { debit: [fact.debit[0] - 4 * 8_192, 0], hold: [5, 0, 4, 8_192, 4], ..fact };
    let mut w = from(&l);
    w.load(None, [7; 4], &settled, Loaded, Own);
    (w.w.long[1].new_hold, w.f.hold) = (false, fact.hold);
    only(&p, ONE, &w.run(1, 5, &[true, true, true, true, false]).pay(&spend(&a, 80_000)).0, "hold.rule");
}

/// Every word of every honest statement is bound, apart from the string back where it is not used, a port, and a fund part's
/// group digest.
#[test]
fn statements_are_bound() {
    for (p, cases) in [(LOW, payments(LOW, 20)), (LOW.with_swap(), swaps(LOW.with_swap()))] {
        for (name, shape, w) in cases {
            let free: Vec<usize> = (0..w.x.len())
                .filter(|&i| {
                    let mut v = w.clone();
                    v.x[i] ^= 1 << 33;
                    check(&p, shape, &v).is_empty()
                })
                .collect();
            let fund = matches!(shape, Proof::Fund { .. });
            // a fund part's group digest is signed by its transparent inputs, and a port is checked by the seal
            assert!(
                free.iter().all(|i| !fund && (*i == 2 || (20..24).contains(i)) || fund && (24..28).contains(i)),
                "{name}: {free:?}"
            );
        }
    }
}

#[test]
fn swaps_refused() {
    let p = LOW.with_swap();
    let (a, b) = (Keys::new([1; 4], 5, 7), Keys::new([2; 4], 5, 7));
    let notes = [to(&a, 60_000, 0), to(&b, 70_000, 7), to(&b, 500, 0)];
    let mut l = ledger(p, 5);
    let d = deposit(&mut l, 1, &notes);
    let q = |k: &Keys, s| chain(Q, &[k.a, s].concat());
    let words = cat(&[
        &l.branch,
        &l.epochs[5].beta,
        &a.tag(&l, 5, 0, 0),
        &q(&a, [1; 4]),
        &b.tag(&l, 5, 0, 0),
        &q(&b, [2; 4]),
        &[5, block_code(85), 0, 50_000, 7, 70_000],
    ]);
    let deal = |side| Deal { words: words.clone(), side };
    let leg = |l, k, side, salt, last| {
        let mut w = Prover::new(l, k, &[0, 0], 64, 5, 0);
        w.w.swap = swap::Wit { leg: Some(deal(side)), salt, last, ..Default::default() };
        w
    };
    let give = |amount, bit| Spend { amount, bit, level: 4, outs: vec![Out::Leg], bd: [1; 4], ..Default::default() };
    only(&p, ONE, &leg(&l, &a, false, [1; 4], false).claim(d, &notes[0]).pay(&give(49_999, 0)).0, "balance");
    let mut w = leg(&l, &a, false, [1; 4], false);
    w.w.swap.leg.as_mut().unwrap().words[8] ^= 1;
    only(&p, ONE, &w.claim(d, &notes[0]).pay(&give(50_000, 0)).0, "leg.place");
    let mut w = leg(&l, &a, false, [1; 4], false);
    let la = w.claim(d, &notes[0]).pay(&give(50_000, 0)).0;
    let (fact, la) = (w.f, file(&mut l, 70, &[&la], &[]));
    let leg = |l, k, side, salt, last| {
        let mut w = Prover::new(l, k, &[0, 0], 80, 5, 0);
        w.w.swap = swap::Wit { leg: Some(deal(side)), salt, last, ..Default::default() };
        w
    };
    only(
        &p,
        ONE,
        &leg(&l, &b, true, [2; 4], true).claim(at(d, 1), &notes[1]).pay(&Spend { last: Some(la), ..give(70_000, 1) }).0,
        "last.end",
    );
    let claim = |l: &Ledger, counted: (u64, u64), seen: swap::Wit| {
        let mut w = Prover::new(l, &a, &[0, 0], 200, 0, 0);
        w.load(Some((Where::State, la)), [7; 4], &fact, Loaded, Loaded)
            .skip()
            .skip()
            .leg_claim(la, [1; 4], counted, seen)
            .pay(&spend(&a, 5))
            .0
    };
    only(&p, ONE, &claim(&l, (0, 50_000), swap::Wit { claim: deal(false), ..Default::default() }), "claim.decided");
    // Bob's leg lands after the deadline, and then in time
    let lb = leg(&l, &b, true, [2; 4], false).claim(at(d, 1), &notes[1]).claim(at(d, 2), &notes[2]).pay(&give(70_000, 1)).0;
    for block in [86, 85] {
        let lb = file(&mut l, block, &[&lb], &[]);
        let batch = l.batch(lb);
        let seen = |partner, tree| swap::Wit {
            claim: deal(false),
            partner,
            sigma_index: cat(&[&batch.sigma, &[0]]),
            path: l.forest_path(tree, lb),
            first_word: batch.credits[0],
            lower: batch.credit_path(0),
            ..Default::default()
        };
        let (payout, refund) = (
            claim(&l, (7, 70_000), seen(Partner::True, Where::Credit)),
            claim(&l, (0, 50_000), seen(Partner::Failed, Where::Debit)),
        );
        if block == 86 {
            only(&p, ONE, &payout, "partner.deadline");
            assert!(check(&p, ONE, &refund).is_empty());
        } else {
            only(&p, ONE, &refund, "partner.differs");
            assert!(check(&p, ONE, &payout).is_empty());
        }
        l.epochs[5].blocks.remove(&block);
    }
    // Bob's leg lands in time, after a version of it that the miner cuts
    let two = file(&mut l, 85, &[&lb, &lb], &[0]);
    unfiled(&mut l, two, &lb);
    let batch = l.batch(two);
    let failed = |entry| swap::Wit {
        claim: deal(false),
        partner: Partner::Failed,
        sigma_index: cat(&[&batch.sigma, &[0]]),
        path: l.forest_path(Where::Debit, at(two, entry)),
        first_word: Z,
        lower: batch.credit_path(0),
        ..Default::default()
    };
    only(&p, ONE, &claim(&l, (0, 50_000), failed(0)), "partner.entry");
    only(&p, ONE, &claim(&l, (0, 50_000), failed(1)), "partner.index");
    // Bob's leg lands late, and he asks for the payout
    l.epochs[5].blocks.remove(&85);
    let late = file(&mut l, 86, &[&lb], &[]);
    let seen = swap::Wit {
        claim: deal(true),
        partner: Partner::True,
        sigma_index: cat(&[&l.batch(la).sigma, &[0]]),
        path: l.forest_path(Where::Credit, la),
        ..Default::default()
    };
    let bob = |l| Prover::new(l, &b, &[0, 0], 200, 5, 0);
    only(
        &p,
        ONE,
        &bob(&l)
            .filed(false)
            .claim(at(d, 1), &notes[1])
            .claim(at(d, 2), &notes[2])
            .leg_claim(late, [2; 4], (0, 50_000), seen)
            .pay(&spend(&b, 5))
            .0,
        "claim.own",
    );
    // the two assets are counted apart
    l.epochs[5].blocks.remove(&86);
    let bob = |l| Prover::new(l, &b, &[0, 0], 200, 5, 0);
    only(
        &p,
        ONE,
        &bob(&l)
            .claim(at(d, 1), &notes[1])
            .claim(at(d, 2), &notes[2])
            .pay(&Spend { bit: 1, outs: vec![Out::Note(to(&b, 70_001, 7), None)], ..spend(&b, 70_001) })
            .0,
        "afford.second",
    );
    let mut w = bob(&l);
    w.claim(at(d, 1), &notes[1]);
    (w.w.long[0].second_asset, w.f.credit) = (false, [70_000, 0]);
    only(&p, ONE, &w.pay(&spend(&b, 60_000)).0, "claim.asset");
}
