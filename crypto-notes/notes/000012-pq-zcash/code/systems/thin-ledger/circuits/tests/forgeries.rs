//! One forgery for each check that attacks.rs leaves out. Some need a ledger with planted data, or a hint that replaces
//! a value which the circuit code would derive.
use circuits::{
    hash::*,
    ledger::*,
    relation::*,
    rules::{Half::*, LongWit},
    sample::*,
    swap::{self, Deal, Partner},
    wallet::*,
    *,
};

fn hinted(p: &Params, shape: Proof, w: &Wit, name: &'static str, hints: &[(&'static str, Vec<u64>)]) {
    base::set_hints(hints.to_vec());
    only(p, shape, w, name);
    base::set_hints(vec![]);
}
fn spend(k: &Keys, amount: u64) -> Spend {
    Spend { amount, level: 1, outs: vec![Out::Note(to(k, amount, 0), None)], bd: [amount; 4], ..Default::default() }
}
fn with(w: &Wit, alter: impl FnOnce(&mut Wit)) -> Wit {
    let mut v = w.clone();
    alter(&mut v);
    v
}
/// Moves a witness to the anchor of another ledger.
fn anchor(w: &mut Wit, l: &Ledger) {
    w.roots = l.roots();
    let an = chain(AN, &cat(&[&w.roots.concat(), &[w.x[0] >> 32]]));
    w.x[8..12].copy_from_slice(&an);
}
fn state(w: &mut Wit, k: &Keys, f: &Fact) {
    let st = commit(&w.r, &f.words(&k.a));
    w.x[16..20].copy_from_slice(&st);
}
/// Files the record of an amount under the tag that an epoch key gives.
fn retag(w: &mut Wit, mk: &Dg, slot: (u64, u64, u64), amount: u64) {
    w.x[12..16].copy_from_slice(&tag(mk, slot.0, slot.1, slot.2));
    w.x[3] = amount ^ pad(mk, slot.0, slot.1, slot.2, w.x[32] & 0xffff_ffff) | 1 << 48;
}
/// Signs again after a change to a single part with one output; returns the effect digest.
fn sign(w: &mut Wit, k: &Keys, l: &Ledger, pt: u64, kind: u64, nonce: [u64; 2]) -> Dg {
    let o = &w.outs[0];
    let effect = cat(&[&w.x[36..40], &o.carrier, &[o.carrier_epoch | kind << 16]]);
    let eff = chain(EFF, &cat(&[&[w.x[0] & 0xff_ffff, pt, w.cap, w.expiry], &w.salt, &w.x[32..36], &effect]));
    let sig = k.signer.walk(&chain(MSG, &cat(&[&k.a, &eff, &Z, &l.branch, &nonce])));
    w.sigs = vec![sig.clone(), sig];
    eff
}
fn batch_mut(l: &mut Ledger, at: Place) -> &mut Batch {
    &mut l.epochs[at.0 as usize].blocks.get_mut(&at.1).unwrap()[at.2 as usize]
}
fn entry(mk: &Dg, e: u64, n: u64, amount: u64) -> Entry {
    Entry { tag: tag(mk, e, n, 0), rec: amount ^ pad(mk, e, n, 0, 0) | 1 << 54, aux: 0 }
}
fn work(p: &mut Prover) -> Wit {
    let mut w = p.work();
    w.account.keys.resize(7, w.account.keys[0].clone());
    w
}
const STEP: Proof = Proof::Work { steps: 0 };
const FUND1: Proof = Proof::Fund { outputs: 1 };

#[test]
fn statements() {
    let (p, a) = (LOW, Keys::new([1; 4], 5, 0));
    let mut l = ledger(p, 5);
    let note = to(&a, 100_000, 0);
    let d = deposit(&mut l, 1, &[note]);
    let new = || Prover::new(&l, &a, &[0, 1], 64, 5, 0);
    let w = new().claim(d, &note).pay(&spend(&a, 10)).0;
    for (i, bit, name) in [
        (0, 0, "bits"),
        (0, 26, "flag.fund"),
        (3, 54, "record.format"),
        (4, 0, "epoch"),
        (8, 0, "anchor"),
        (12, 0, "tag"),
        (16, 0, "state"),
        (28, 0, "group"),
        (40, 0, "received"),
        (44, 0, "statement.zero"),
    ] {
        only(&p, ONE, &with(&w, |v| v.x[i] ^= 1 << bit), name);
    }
    hinted(&p, ONE, &w, "public", &[("public", vec![1; 4])]);
    for i in 0..2 {
        let other = new().claim(d, &note).pay(&spend(&a, 11)).0.sigs[0].clone();
        let f = with(&w, |v| v.sigs[i] = other);
        assert!(check(&p, ONE, &f).contains(&"signature") && base::without(&["signature"], || check(&p, ONE, &f)).is_empty());
        assert!(!rows_hold(|c| drop(relation(c, &p, ONE, &Wit::default())), |c| drop(relation(c, &p, ONE, &f))));
    }
    let shown = with(&w, |v| {
        let eff = sign(v, &a, &l, 10, 0, [0, 0]);
        v.x[28..32].copy_from_slice(&eff);
    });
    hinted(&p, ONE, &shown, "group", &[("grouped", vec![1])]);
    let unit = new().claim(d, &note).pay(&Spend { unit: Some((vec![], vec![[3; 4]])), ..spend(&a, 10) }).0;
    only(&p, ONE, &with(&unit, |v| v.x[28] ^= 1), "effect");
    let step = work(&mut new());
    only(&p, STEP, &with(&step, |v| v.x[1] = 1), "statement.zero");
    only(&p, STEP, &with(&step, |v| v.x[16] ^= 1), "state");
    only(&p, STEP, &work(&mut Prover::new(&l, &a, &[0], 64, 5, 1 << 47)), "slot.range");
    let fund = |v: u64, public: u64| {
        new().fund(&Spend { public: public.wrapping_neg(), outs: vec![Out::Note(to(&a, v, 0), None)], ..Default::default() })
    };
    assert!(check(&p, FUND1, &fund(9, 9)).is_empty());
    only(&p, FUND1, &fund(9, 8), "balance");
    only(&p, FUND1, &fund(1 << 51, 1 << 51), "out.range");
    only(&p, FUND1, &with(&fund(9, 9), |v| v.x[28] ^= 1), "effect");
    only(&p, FUND1, &with(&fund(9, 9), |v| v.x[3] = 1), "statement.zero");
    // an account whose first epoch is no epoch, but is the slot (5, 1) when shifted in the field
    let odd = Keys::new([1; 4], prover::field::kmul(5 << 48 | 1, prover::field::kinv(1 << 48)), 0);
    let free = Spend { level: 0, ..spend(&odd, 0) };
    only(&p, ONE, &Prover::new(&l, &odd, &[0, 1], 64, 5, 1).pay(&free).0, "genesis");
}

#[test]
fn keys_and_outputs() {
    let (p, a, b) = (LOW, Keys::new([1; 4], 5, 0), Keys::new([2; 4], 5, 0));
    let mut l = ledger(p, 5);
    let (note, theirs, mark) = (to(&a, 100_000, 0), to(&b, 7_000, 0), to(&b, 1, 0));
    let d = deposit(&mut l, 1, &[note, theirs, mark]);
    let funded = |l| {
        let mut w = Prover::new(l, &a, &[0, 1], 64, 5, 0);
        w.claim(d, &note);
        w
    };
    let (w, beta) = (funded(&l).pay(&spend(&a, 10)).0, l.epochs[5].beta);
    // a second tag for one slot: from no key, from a key outside the tree, and from a child's code
    only(&p, ONE, &with(&w, |v| (retag(v, &epoch_key(&Z, &beta, 5), (5, 0, 0), 10), v.keys[0] = 3).1), "key.chosen");
    let mk = epoch_key(&chain(KAPPA, &[[8; 4], a.a].concat()), &beta, 5);
    only(&p, ONE, &with(&w, |v| (retag(v, &mk, (5, 0, 0), 10), v.account.keys[0].0 = [8; 4]).1), "key.root");
    let f = with(&w, |v| {
        retag(v, &a.mk_from(&l, 0, 5), (5, 0, 1), 10);
        sign(v, &a, &l, 10, 0, [0, 1]);
    });
    hinted(&p, ONE, &f, "child.off", &[("child", vec![1])]);
    only(&p, ONE, &with(&w, |v| v.runs[1].records[0].0 = 1 << 16), "tweak.range");
    // outputs
    let big = funded(&l).pay(&Spend { amount: 10, ..spend(&a, 5_000) }).0;
    only(&p, ONE, &with(&big, |v| v.outs[0].value = 10), "out.value");
    let port = |z| {
        let mut w = funded(&l);
        w.port = z;
        w.pay(&Spend { outs: vec![Out::Port], ..spend(&a, 10) }).0
    };
    only(&p, ONE, &port(Z), "port.nonzero");
    only(&p, ONE, &with(&port([4; 4]), |v| v.x[36..40].copy_from_slice(&note.cm())), "out.port");
    let rich = Fact { from: 5 << 48, e: 5, credit: [1 << 50, 0], ..Default::default() }.words(&a.a);
    let f = with(&funded(&l).pay(&Spend { outs: vec![Out::Fact([8; 4])], ..spend(&a, 10) }).0, |v| {
        v.x[36..40].copy_from_slice(&commit(&[8; 4], &rich))
    });
    hinted(&p, ONE, &f, "out.open", &[("out.open", cat(&[&Z, &[8; 4], &chain(FACT, &rich)]))]);
    // Bob's note claimed by Alice, with the chain of calls broken at each link
    let (bd, pk) = b.address();
    let theft = work(Prover::new(&l, &a, &[0], 64, 5, 0).claim(at(d, 1), &theirs));
    hinted(&p, STEP, &theft, "step.first", &[("step.first", cat(&[&Z, &bd, &b.a]))]);
    hinted(&p, STEP, &theft, "step.second", &[("step.second", cat(&[&Z, &theirs.rcm, &pk]))]);
    let half = hw(link(CM, 0, false), &cat(&[&Z, &theirs.rcm, &pk]));
    hinted(&p, STEP, &theft, "step.third", &[("step.third", cat(&[&half, &[7_000, 0, 0, 0], &Z]))]);
    // credits from a fact that no Load opened
    let mut w = Prover::new(&l, &a, &[0], 64, 5, 0);
    w.f.credit[0] = 1 << 40;
    let f = with(&work(&mut w), |v| v.long = vec![LongWit { credits: Loaded, ..Default::default() }]);
    hinted(&p, STEP, &f, "join.load", &[("step.second", cat(&[&Z, &[0, 0, 1 << 40, 0], &Z]))]);
    let mut w = Prover::new(&l, &a, &[0], 64, 5, 0);
    w.f.hold = [5, 0, 4, 8_192, 0];
    let f = with(&work(&mut w), |v| v.long = vec![LongWit { new_hold: true, ..Default::default() }]);
    hinted(&p, STEP, &f, "hold.rule", &[("step.first", cat(&[&Z, &Z, &[0, 0, 5 << 48, 8_192 | 4 << 48]]))]);
    // the carrier rule
    let paying = |l, c| funded(l).pay(&Spend { outs: vec![Out::Note(to(&b, 10, 0), Some(c))], ..spend(&a, 10) }).0;
    assert!(check(&p, ONE, &paying(&l, (mark.cm(), at(d, 2)))).is_empty());
    only(&p, ONE, &paying(&l, (Z, at(d, 2))), "carrier.off");
    only(&p, ONE, &paying(&l, ([3; 4], at(d, 2))), "path.root");
    let f = with(&paying(&l, ([3; 4], at(d, 2))), |v| {
        v.outs[0].carrier_epoch = 0;
        sign(v, &a, &l, 10, 0, [0, 0]);
    });
    hinted(&p, ONE, &f, "carrier.off", &[("carrier", vec![0])]);
    let f = with(&paying(&l, (mark.cm(), at(d, 2))), |v| {
        v.outs[0].carrier_epoch = 7;
        sign(v, &a, &l, 10, 0, [0, 0]);
    });
    only(&p, ONE, &f, "carrier.epoch");
    // words under a key other than their batch's
    let b0 = batch_mut(&mut l, d);
    (b0.credits[0], b0.credits[2]) = (word(&[2; 4], KIND_F, 0, &note.cm()), word(&[2; 4], KIND_F, 2, &mark.cm()));
    let mut w = Prover::new(&l, &a, &[0, 1], 64, 5, 0);
    only(&p, ONE, &with(&w.claim(d, &note).pay(&spend(&a, 10)).0, |v| v.long[0].fresh[3][..4].fill(2)), "word.key");
    let s = Spend { level: 0, outs: vec![Out::Note(to(&b, 0, 0), Some((mark.cm(), at(d, 2))))], ..spend(&a, 0) };
    only(&p, ONE, &with(&Prover::new(&l, &a, &[0, 1], 64, 5, 0).pay(&s).0, |v| v.outs[0].sigma_index[..4].fill(2)), "word.key");
}

#[test]
fn walks() {
    let (p, a) = (LOW, Keys::new([1; 4], 5, 0));
    let mut l = ledger(p, 5);
    let note = to(&a, 100_000, 0);
    let empty = ledger(p, 5);
    let d = deposit(&mut l, 1, &[note]);
    let mut w = Prover::new(&l, &a, &[0, 1], 64, 5, 0);
    only(&p, ONE, &with(&w.claim(d, &note).pay(&spend(&a, 10)).0, |v| anchor(v, &empty)), "path.root");
    let mut w = Prover::new(&l, &a, &[0, 1], 64, 5, 0);
    let first = w.claim(d, &note).pay(&Spend { kcode: 1, ..spend(&a, 50_000) }).0;
    let (fact, s) = (w.f, file(&mut l, 70, &[&first], &[]));
    let new = |l| Prover::new(l, &a, &[0, 1], 80, 5, 0);
    let port = |l, f: &Fact| {
        let mut w = new(l);
        w.load(None, [7; 4], f, Loaded, Loaded);
        w
    };
    only(&p, ONE, &with(&port(&l, &fact).pay(&spend(&a, 5)).0, |v| v.x[20] ^= 1), "load.port");
    let full = Fact { credit: [!0, 0], debit: [0; 2], p: [0; 2], ..fact };
    only(&p, ONE, &port(&l, &full).claim(d, &note).pay(&spend(&a, 5)).0, "overflow");
    let broke = Fact { debit: [0; 2], ..fact };
    only(&p, ONE, &port(&l, &broke).pay(&Spend { child: Some(0), ..spend(&a, 5) }).0, "underflow");
    let mut w = port(&l, &fact);
    let f = with(&w.pay(&Spend { child: Some(1), kcode: 1, ..spend(&a, 5) }).0, |v| (state(v, &a, &fact), v.new_hold = false).1);
    only(&p, ONE, &f, "child.plain");
    let mut w = port(&l, &fact);
    let (main, mut after) = (w.pay(&spend(&a, 5)).0, w.f);
    (after.debit[0], after.hold[4]) = (after.debit[0] - (8_192 - 105), 1);
    only(&p, ONE, &with(&main, |v| (state(v, &a, &after), v.advance = true).1), "child.off");
    // joins in the other order
    let (mut w, gap) = (Prover::new(&l, &a, &[0, 1], 80, 5, 1), Fact { from: 5 << 48, e: 5, ..Default::default() });
    only(&p, ONE, &w.load(None, [7; 4], &gap, LoadedFirst, Own).claim(d, &note).pay(&spend(&a, 90_000)).0, "join.ends");
    let mut w = port(&l, &fact);
    only(&p, ONE, &w.load(None, [7; 4], &fact, Own, LoadedFirst).pay(&spend(&a, 90_000)).0, "range.order");
    // a state word from a tree that is not the batch's
    let (rich, mut fake) = (Fact { credit: [1 << 40, 0], ..fact }, l.batch(s).clone());
    fake.state[0] = word(&fake.sigma, KIND_G, 0, &commit(&[7; 4], &rich.words(&a.a)));
    let mut w = new(&l);
    let f = with(&w.load(Some((Where::State, s)), [7; 4], &rich, Loaded, Loaded).pay(&spend(&a, 900_000)).0, |v| {
        v.long[0].path[..LOWER].clone_from_slice(&fake.g_tree().path(0, six))
    });
    only(&p, ONE, &f, "load.root");
    advance(&mut l, 6);
    let new = |l| Prover::new(l, &a, &[0, 1], 80, 5, 0);
    let port = |l, f: &Fact| {
        let mut w = new(l);
        w.load(None, [7; 4], f, Loaded, Loaded);
        w
    };
    only(&p, Proof::Work { steps: 1 }, &work(port(&l, &broke).absent(true)), "underflow");
    let mut w = port(&l, &broke);
    w.run(0, 5, &[true]).load(None, [7; 4], &broke, Loaded, Loaded).run(1, 5, &[false]);
    only(&p, ONE, &w.pay(&spend(&a, 5)).0, "underflow");
    // a Miss at a filed slot: in another epoch's tree, under another beacon, and with an unchecked key
    let (own, none) = (a.tag(&l, 5, 0, 0), l.record(4, 6).1);
    let miss = new(&l).claim(d, &note).run(0, 5, &[false]).pay(&spend(&a, 90_000)).0;
    let elsewhere = with(&miss, |v| {
        let step = &mut v.runs[0].steps[0];
        (step.leaf, step.upper, step.path) = l.gap(4, &own);
    });
    only(&p, ONE, &elsewhere, "absent.tree");
    only(&p, ONE, &with(&elsewhere, |v| v.runs[0].records[6].1 = none), "absent.root");
    hinted(&p, ONE, &with(&elsewhere, |v| v.runs[0].records[6].1 = none), "absent.record", &[("run", vec![0])]);
    let f = with(&miss, |v| {
        v.account.keys.swap(0, 1);
        v.keys = [1, 1];
        let r = &mut v.runs[0];
        r.records.iter_mut().for_each(|r| r.3 = None);
        (r.steps[0].leaf, r.steps[0].upper, r.steps[0].path) = l.gap(5, &tag(&a.mk_from(&l, 1, 5), 5, 0, 0));
    });
    only(&p, ONE, &f, "absent.record");
    let miss = work(new(&l).absent(false));
    let f = with(&miss, |v| {
        let (leaf, upper, path) = l.absence(4, &own);
        (v.long[0].free_leaf, v.long[0].upper) = (leaf, upper);
        v.long[0].path[..p.absent + 1].clone_from_slice(&path[..p.absent + 1]);
    });
    only(&p, STEP, &f, "absent.root");
    let kappa = chain(KAPPA, &[miss.account.keys[0].0, a.a].concat());
    let f = with(&miss, |v| {
        let w = &mut v.long[0];
        (w.free_leaf, w.upper, w.path) = l.absence(5, &tag(&epoch_key(&kappa, &[3; 4], 5), 5, 0, 0));
        w.fresh[0] = vec![3; 4];
    });
    only(&p, STEP, &f, "absent.beacon");
    // a Hit on a cheap entry that lies in another epoch
    let cheap = entry(&a.mk_from(&l, 0, 5), 5, 0, 1);
    let later = deposit(&mut l, 1, &[]);
    batch_mut(&mut l, later).entries.push(cheap);
    only(&p, STEP, &work(Prover::new(&l, &a, &[0], 80, 5, 0).read(false, later, cheap)), "hit.epoch");
    // the same with one beacon for both epochs, and then in the right epoch under another beacon
    let beta = std::mem::replace(&mut l.epochs[6].beta, Z);
    l.epochs[6].beta = l.epochs[5].beta;
    only(&p, STEP, &work(Prover::new(&l, &a, &[0], 80, 5, 0).read(false, later, cheap)), "hit.epoch");
    l.epochs[6].beta = beta;
    batch_mut(&mut l, d).entries.push(entry(&epoch_key(&kappa, &[3; 4], 5), 5, 0, 1));
    let mut w = Prover::new(&l, &a, &[0], 80, 5, 0);
    w.read(false, d, cheap);
    only(&p, STEP, &with(&work(&mut w), |v| v.long[0].fresh[0] = vec![3; 4]), "hit.epoch");
    // the cheap entry under a batch's key sigma, which the sealer chooses
    let lower = l.forest_path(Where::Debit, later)[..=LOWER].to_vec();
    let leaf = hw(app(DEBIT, 0), &[cheap.tag, lower[0].1[0], lower[0].1[1]].concat());
    let root = base::climb(DEBIT, leaf, &lower[1..LOWER].to_vec());
    batch_mut(&mut l, s).sigma = hw(app(BATCH3, 0), &[root, lower[LOWER].1[0], lower[LOWER].1[1]].concat());
    let f = with(&work(Prover::new(&l, &a, &[0], 80, 5, 0).read(false, s, cheap)), |v| {
        let (path, real) = (&mut v.long[0].path, l.batch(s).entries[0]);
        let leaf = hw(app(DEBIT, 0), &[real.tag, path[0].1[0], path[0].1[1]].concat());
        let root = base::climb(DEBIT, leaf, &path[1..LOWER].to_vec());
        let three = hw(app(BATCH3, 0), &[root, path[LOWER].1[0], path[LOWER].1[1]].concat());
        path[LOWER + 1] = (0, [three, path[LOWER + 1].1[1]]);
        path[..=LOWER].clone_from_slice(&lower);
    });
    only(&p, STEP, &f, "path.place");
    // a tag that equals the small fields of a leaf
    let (q, mk) = (p.with_swap(), a.mk_from(&l, 0, 5));
    let (n, t) = (0..).map(|n| (n, tag(&mk, 5, n, 0))).find(|x| x.1[0] >> 54 == 1).unwrap();
    let mut planted = ledger(q, 5);
    let at0 = deposit(&mut planted, 1, &[]);
    batch_mut(&mut planted, at0).entries = vec![Entry { tag: Z, rec: t[0], aux: t[1] }, Entry { tag: Z, rec: t[2], aux: t[3] }];
    let e0 = planted.batch(at0).entries[0];
    let f = with(&work(Prover::new(&planted, &a, &[0], 80, 5, n).read(false, at0, e0)), |v| v.long[0].path[0] = (2, [Z, Z]));
    only(&q, STEP, &f, "path.place");
    // a Miss under a beacon that is the root of an empty tree
    let mut l = ledger(p, 6);
    l.epochs[5].beta = none;
    let filed = entry(&a.mk_from(&l, 0, 5), 5, 0, 1);
    l.epochs[5].blocks.insert(1, vec![Batch { entries: vec![filed], ..Default::default() }]);
    let f = with(&work(Prover::new(&l, &a, &[0], 80, 5, 0).absent(false)), |v| {
        let (w, (leaf, upper, path)) = (&mut v.long[0], l.absence(4, &filed.tag));
        (w.free_leaf, w.upper) = (leaf, upper);
        w.path[..p.absent + 1].clone_from_slice(&path[..p.absent + 1]);
        w.path[p.absent + 1] = (2, [l.dir_chain(5, 6), l.record(5, 6).1]);
    });
    only(&p, STEP, &f, "path.place");
}

#[test]
fn swaps() {
    let p = LOW.with_swap();
    let (a, b, plain) = (Keys::new([1; 4], 5, 7), Keys::new([2; 4], 5, 7), Keys::new([3; 4], 5, 0));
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
        &[5, block_code(4095), 0, 50_000, 7, 70_000],
    ]);
    let deal = |side| Deal { words: words.clone(), side };
    let give = |amount, bit| Spend { amount, bit, level: 4, outs: vec![Out::Leg], bd: [1; 4], ..Default::default() };
    let alice = |l, alter: &dyn Fn(&mut Vec<u64>)| {
        let (mut w, mut deal) = (Prover::new(l, &a, &[0, 0], 64, 5, 0), deal(false));
        alter(&mut deal.words);
        w.w.swap = swap::Wit { leg: Some(deal), salt: [1; 4], ..Default::default() };
        w.claim(d, &notes[0]);
        w
    };
    for i in [0, 4, 24] {
        only(&p, ONE, &alice(&l, &|w| w[i] ^= 1).pay(&give(50_000, 0)).0, "leg.place");
    }
    only(&p, ONE, &alice(&l, &|w| w[26] = 7).pay(&give(50_000, 0)).0, "leg.owner");
    let f = with(&alice(&l, &|w| w[12] ^= 1).pay(&give(50_000, 0)).0, |v| {
        let z = hw(app(CO, 0), &cat(&[&Z, &chain(DEAL, &v.swap.leg.as_ref().unwrap().words), &words[12..16]]));
        v.x[36..40].copy_from_slice(&z);
        sign(v, &a, &l, 50_000, 3, [0, 0]);
    });
    only(&p, ONE, &f, "leg.owner");
    let (mut w, held) = (Prover::new(&l, &b, &[0, 0], 64, 5, 0), [5, 0, 4, 8_192, 0]);
    let rich = Fact { from: 5 << 48, e: 5, n: 1, hold: held, credit: [500, 9], ..Default::default() };
    let s = Spend { bit: 1, child: Some(1), outs: vec![Out::Note(to(&b, 9, 7), None)], ..spend(&b, 9) };
    let f = with(&w.load(None, [7; 4], &rich, Loaded, Loaded).pay(&s).0, |v| state(v, &b, &Fact { debit: [0, 9], ..rich }));
    only(&p, ONE, &f, "second.asset");
    only(&p, ONE, &alice(&l, &|w| w[28] = 9).pay(&give(50_000, 0)).0, "swap.asset");
    only(&p, ONE, &alice(&l, &|w| w[25] = 1 << 16).pay(&give(50_000, 0)).0, "leg.range");
    only(&p, ONE, &alice(&l, &|w| w[27] = 1).pay(&Spend { kcode: 1, ..give(1, 0) }).0, "leg.plain");
    // a note whose value cancels against the leg's
    let free = Spend { outs: vec![Out::Note(to(&a, 50_000, 0), None)], ..give(0, 0) };
    only(&p, ONE, &alice(&l, &|_| ()).pay(&free).0, "leg.gate");
    let none = Spend { level: 0, bit: 1, ..spend(&plain, 0) };
    only(&p, ONE, &Prover::new(&l, &plain, &[0, 0], 64, 5, 0).pay(&none).0, "second.asset");
    let out = Spend { level: 0, bit: 1, amount: 9, public: 9, outs: vec![Out::Note(to(&b, 0, 7), None)], ..Default::default() };
    only(&p, ONE, &Prover::new(&l, &b, &[0, 0], 64, 5, 0).claim(at(d, 1), &notes[1]).pay(&out).0, "second.asset");
    let far = [vec![0; 24], vec![1 << 16]].concat();
    only(&p, ONE, &with(&alice(&l, &|_| ()).pay(&give(50_000, 0)).0, |v| v.swap.claim.words = far), "tweak.range");
    // Last with no leg from Alice: a carrier switches the path off
    let bob = |l| {
        let mut w = Prover::new(l, &b, &[0, 0], 80, 5, 0);
        w.w.swap = swap::Wit { leg: Some(deal(true)), salt: [2; 4], last: true, ..Default::default() };
        w.claim(at(d, 1), &notes[1]);
        w
    };
    let f = with(&bob(&l).pay(&give(70_000, 1)).0, |v| {
        v.outs[0].carrier = [3; 4];
        sign(v, &b, &l, encode(70_000, 1, 0, 0), 3, [0, 0]);
    });
    only(&p, ONE, &f, "last.alone");
    // Last on a word from after the deadline
    let mut w = alice(&l, &|_| ());
    let leg = w.pay(&give(50_000, 0)).0;
    let (fact, closing, mut late) = (w.f, bob(&l).pay(&give(70_000, 1)).0, ledger(p, 5));
    deposit(&mut late, 1, &notes);
    advance(&mut late, 6);
    let la = file(&mut late, 70, &[&leg], &[]);
    let f = with(&closing, |v| {
        anchor(v, &late);
        v.long[0].path = late.forest_path(Where::Credit, at(d, 1));
        (v.outs[0].sigma_index, v.outs[0].path) = (cat(&[&late.batch(la).sigma, &[0]]), late.forest_path(Where::Credit, la));
    });
    only(&p, ONE, &f, "last.deadline");
    let off = [("leg", vec![0])];
    hinted(&p, ONE, &alice(&l, &|w| w[27] = 1 << 51).pay(&spend(&a, 5)).0, "leg.range", &off);
    let la = file(&mut l, 70, &[&leg], &[]);
    let mut w = Prover::new(&l, &b, &[0, 0], 80, 5, 0);
    w.w.swap = swap::Wit { leg: Some(deal(true)), last: true, ..Default::default() };
    let f = with(&w.claim(at(d, 2), &notes[2]).pay(&spend(&b, 5)).0, |v| {
        (v.outs[0].sigma_index, v.outs[0].path) = (cat(&[&l.batch(la).sigma, &[0]]), l.forest_path(Where::Credit, la));
    });
    hinted(&p, ONE, &f, "last.leg", &off);
    let mut w = Prover::new(&l, &a, &[0, 0], 200, 0, 0);
    w.load(Some((Where::State, la)), [7; 4], &fact, Loaded, Loaded).skip().skip();
    let open = swap::Wit { claim: deal(false), ..Default::default() };
    hinted(&p, ONE, &w.leg_claim(la, [1; 4], (0, 0), open).pay(&spend(&a, 5)).0, "claim.gate", &[("claiming", vec![0])]);
    // both legs land, and Alice asks for a refund
    let lb = file(&mut l, 90, &[&closing], &[]);
    let batch = l.batch(lb);
    let refund = |sigma: Dg, first_word, partner| {
        let mut seen = swap::Wit {
            claim: deal(false),
            partner,
            sigma_index: cat(&[&sigma, &[0]]),
            path: l.forest_path(Where::Debit, lb),
            first_word,
            lower: batch.credit_path(0),
            ..Default::default()
        };
        if partner == Partner::Absent {
            (seen.free_leaf, seen.upper, seen.path) = l.absence(4, &b.tag(&l, 5, 0, 0));
        }
        let mut w = Prover::new(&l, &a, &[0, 0], 200, 0, 0);
        w.load(Some((Where::State, la)), [7; 4], &fact, Loaded, Loaded).skip().skip();
        w.leg_claim(la, [1; 4], (0, 50_000), seen).pay(&spend(&a, 5)).0
    };
    only(&p, ONE, &refund(batch.sigma, [1; 4], Partner::Failed), "partner.word");
    only(&p, ONE, &refund([1; 4], batch.credits[0], Partner::Failed), "word.key");
    only(&p, ONE, &refund(Z, Z, Partner::Absent), "absent.root");
}

/// The rows of the small gadgets, against words that a prover could put in their place.
#[test]
fn gadgets() {
    use circuits::gadget::Gx;
    let holds = |gadget: &dyn Fn(&mut Gx), words: &[u64]| {
        rows_hold(
            |c| {
                let mut x = Gx::new(c);
                gadget(&mut x);
                x.finish();
            },
            |c| drop(Gx::new(c).words(words)),
        )
    };
    let bit = |x: &mut Gx| drop(x.bit(false));
    assert!(holds(&bit, &[1]) && !holds(&bit, &[2]));
    let trit = |x: &mut Gx| drop(x.trit(0));
    assert!(holds(&trit, &[0, 1]) && !holds(&trit, &[1, 1]));
    let mul = |x: &mut Gx| {
        let w = x.words(&[0, 0]);
        x.mul(&w[0], &w[1]);
    };
    assert!(holds(&mul, &[3, 3, 5]) && !holds(&mul, &[3, 3, 9]));
    // two bits of the code and two products; code 3 is out of range
    let choice = |x: &mut Gx| drop(x.choice(None, 2));
    assert!(holds(&choice, &[0, 1, 1, 0]) && !holds(&choice, &[1, 1, 0, 1]));
    let pick = |x: &mut Gx| {
        let w = x.words(&[0; 4]);
        x.pick(&w[..2], &[vec![w[2].clone()], vec![w[3].clone()]]);
    };
    assert!(holds(&pick, &[0, 1, 7, 8, 8]) && !holds(&pick, &[0, 1, 7, 8, 7]));
}
