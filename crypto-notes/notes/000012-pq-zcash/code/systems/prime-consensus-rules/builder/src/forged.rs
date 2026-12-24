//! Forgeries aimed at single conditions. The children are taken as given, the prover may write other words than an honest
//! one, and exactly one place in the code must refuse.

use crate::builder::divide;
use crate::edits::{alone, choices};
use crate::mux::{Swap, CHOICES, COINS, FAILED, OTHERWISE, SWAPS};
use crate::names::*;
use crate::prover::Prover;
use crate::steps::{Epoch, Read, Step, Walk};
use crate::toy::*;
use crate::wallet::*;
use prime_rows::auth::Link;
use prime_rows::gadgets::{cv, Cx, Dv, F, S};
use prime_rows::step::Wit;
use std::collections::BTreeSet;

fn swap(label: S, from: Dg, to: Dg) -> Swap {
    Swap { label, at: None, from, to }
}

fn refused(p: &Prover, why: &str, circuit: S, name: &str, kids: &[Dg], w: &Wit, swaps: &[Swap]) {
    SWAPS.set(swaps.to_vec());
    let root = p.relations.root(circuit, kids, w);
    SWAPS.take();
    let places: BTreeSet<_> = FAILED.with_borrow(|v| v.iter().copied().collect());
    assert!(root.is_none() && places.len() == 1, "{why}: refused at {places:?}");
    alone();
    println!("{name} refuses: {why}");
}

/// The witness with its inputs, and the roots of the children that hand them in.
fn given(p: &Prover, circuit: S, name: S, inputs: &[Hd], w: Step) -> (Vec<Dg>, Step) {
    let w = Step { name, inputs: std::array::from_fn(|i| inputs.get(i).copied().unwrap_or(NO)), ..w };
    let mut kids: Vec<Dg> = w.bag.map_or(inputs.iter().filter(|h| **h != NO).map(hroot).collect(), |b| vec![hroot(&b)]);
    kids.resize(p.program(circuit).kids, kids.first().copied().unwrap_or(Z));
    (kids, w)
}

fn step(p: &Prover, why: &str, circuit: S, name: S, inputs: &[Hd], w: Step, swaps: &[Swap]) {
    let (kids, w) = given(p, circuit, name, inputs, w);
    refused(p, why, circuit, name, &kids, &w, swaps);
}

const R0: Dg = [3, 5, 7, 9];
const FROM: Dg = [1, 1, 1, 1];
const TO: Dg = [2, 2, 2, 2];

/// A bank from FROM to TO that holds these words in the cells that their routes select.
fn bank(e: u64, depth: u64, bits: u64, words: &[Dg]) -> OpenBank {
    let cells = Cells::sort(&R0, depth, words).unwrap();
    OpenBank::new(hd(BANK, [e, depth, bits], [FROM, TO, R0, cells.name(), Z]), cells)
}

fn lists(a: &[Dg], b: &[Dg]) -> [List; 2] {
    [List::new(a.to_vec()), List::new(b.to_vec())]
}

fn absence(w: &World, x: &[Dg]) {
    let p = &w.prover;
    let open = |why, b: &OpenBank, x: Dg, cell: usize, swaps: &[Swap]| {
        step(p, why, "p", "ClearOpen", &[b.header], Step { word: x, cell: b.cell(cell), ..Default::default() }, swaps)
    };
    let low = *x.iter().find(|x| spell(route(&R0, x), 32, 1) == 0).unwrap();
    let deep = bank(2, 33, spell(route(&R0, &low), 0, 33), &[]);
    open("a bank of depth 33", &deep, low, deep.place(&low), &[]);
    let full = Cells(vec![x[..CELL].to_vec()]);
    open("the word 0, on a full cell", &OpenBank::new(hd(BANK, [2, 0, 0], [FROM, TO, R0, full.name(), Z]), full), Z, 0, &[]);
    let y = route(&R0, &x[0]);
    let long = bank(2, 2, y & 3 | 4, &x[..1]);
    open("a prefix longer than the depth, which turns to the next cell", &long, x[0], long.place(&x[0]) ^ 1, &[]);
    let held = bank(2, 0, 0, &x[..1]);
    open("a false route, to the next cell", &held, x[0], held.place(&x[0]) ^ 1, &[swap("route", x[0], nw(y ^ 1))]);
    for (why, b) in [("a bank of depth 33", bank(2, 33, 0, &[])), ("a prefix of 33 bits", bank(2, 0, 1 << 32, &[]))] {
        let tree = hd(TREE, [2, 0, 0], [FROM, TO, R0, bank_leaf(&b.header), Z]);
        step(p, why, "p", "TreeOpen", &[tree], Step { header: b.header, ..Default::default() }, &[]);
    }
    let seg = hd(SEG, [2, 3, 0], [FROM, TO, x[0], Z, Z]);
    let range = hd(RANGE, [0; 3], [Z, Z, hx(range_tag(TREE), &[&seg]), Z, Z]);
    let ty = swap(range_tag(TREE), [TREE, 2, 3, 0], [SEG, 2, 3, 0]);
    step(p, "a Seg under the tag of a Tree", "p", "RangeOpenTree", &[range], Step { header: seg, ..Default::default() }, &[ty]);
    let routed = hd(ROUTED, [3, 0, 0], [entry(&FROM, 2), TO, R0, eps(TG), Z]);
    let witness = Step { anchor: FROM, ..Default::default() };
    step(p, "the entry of another epoch", "st", "Store", &[routed], witness, &[swap("ep", nw(3), nw(2))]);
}

/// Words on the wrong side, with and without adders.
fn sides(w: &World) {
    let p = &w.prover;
    for (why, limb) in [("its low limbs 0", 3), ("its top limb 0", 0)] {
        let word = |t: u64| std::array::from_fn(|i| if i == limb { t } else { 0 });
        let x: Dg = (1..).map(word).find(|x| route(&R0, x) & 1 == 0).unwrap();
        let witness = Step { r0: R0, stamps: 1, left: lists(&[x], &[]), right: lists(&[], &[x]), ..Default::default() };
        let routed = hd(ROUTED, [2, 0, 0], [FROM, TO, R0, witness.left[0].name(TG), Z]);
        step(p, &format!("a word on the wrong side, {why}"), "p", "Halve", &[routed], witness.clone(), &[]);
        let lie = swap("route", x, nw(1));
        step(p, &format!("a false route, of a word with {why}"), "p", "Halve", &[routed], witness.clone(), &[lie]);
        if crate::circuits::own_shape() {
            let lie = swap("padding", x, Z);
            step(p, &format!("a word on the wrong side called padding, {why}"), "sr", "StampsHalve", &[], witness, &[lie]);
        }
    }
}

/// The challenges of N2 under a key.
fn coins(p: &Prover, circuit: S, key: &Dg, kids: &[Dg], w: &Step) -> [F; 2] {
    let mut c = Cx::native();
    let (key, kids): (Dv, Vec<Dv>) = (c.cd(key), kids.iter().map(|k| c.cd(k)).collect());
    p.program(circuit).lay_under(&mut c, key, &kids, w);
    COINS.take().unwrap()
}

/// A prover that knew the challenges before it fixed a list could change a word and keep its factor.
fn slips(w: &World, x: &[Dg]) {
    let p = &w.prover;
    let left = lists(&x[..20], &x[20..40]);
    let good = Step { name: "StampsHalve", r0: R0, stamps: 2, right: divide(&R0, 0, &left), left, ..Default::default() };
    assert!(p.relations.root("sr", &[], &good).is_some());
    let [a, b] = COINS.take().unwrap();
    let factor = |x: &Dg| F::ONE + a * F::at(x) + b.mulk(x[3]);
    for (i, why) in ["first stamp", "second stamp", "first half", "second half"].iter().enumerate() {
        let mut v = good.clone();
        let word = &mut (if i < 2 { &mut v.left } else { &mut v.right })[i % 2].words[0];
        let old = *word;
        let moved = |d: u64| {
            let lo = F::at(&old) + b.mulk(d) * a.inv();
            [lo.0[0], lo.0[1], lo.0[2], old[3] ^ d]
        };
        *word = (1..).map(moved).find(|y| (route(&R0, y) ^ route(&R0, &old)) & 1 == 0).unwrap();
        assert!(factor(word) == factor(&old));
        refused(p, &format!("a word of the {why} changed to one with the same factor"), "sr", v.name, &[], &v, &[]);
    }
    let base = coins(p, "sr", &Z, &[], &good);
    assert!(base != coins(p, "sr", &TO, &[], &good) && base != coins(p, "sr", &Z, &[], &Step { stamps: 1, ..good.clone() }));
    assert!(base != coins(p, "sr", &Z, &[], &Step { name: "StampsFlatten", ..good.clone() }));
    let halve = Step { name: "JoinHalve", ..good };
    let base = coins(p, "sp", &Z, &[Z, Z], &halve);
    assert!(base != coins(p, "sp", &Z, &[TO, Z], &halve) && base != coins(p, "sp", &Z, &[Z, TO], &halve));
    for i in 0..2 {
        let mut v = halve.clone();
        v.inputs[i][4] = 1;
        assert!(base != coins(p, "sp", &Z, &[Z, Z], &v));
    }
    let fee = |e| Step { name: "FeeJoin", fee: Fee { e, ..Default::default() }, ..Default::default() };
    assert!(coins(p, "p", &Z, &[Z, Z], &fee(0)) != coins(p, "p", &Z, &[Z, Z], &fee(1)), "the added root");
    println!("the challenges change with the proof key, the step, its switches, each child and each header");
}

fn notes(w: &World, x: &[Dg], note: &Note) {
    let (p, none) = (&w.prover, Step::default);
    let act = hd(ACTS, [0; 3], [Z, Z, canonical(ACT, &x[..1]), Z, Z]);
    let stretch = hd(STRETCH, [0; 3], [FROM, TO, canonical(ANC, &[TO]), Z, Z]);
    step(
        p,
        "the anchor 0, by a path to padding",
        "p",
        "ActExtend",
        &[act, stretch],
        Step { member: member(&[TO], 0, 1), ..none() },
        &[],
    );
    let secret = hd(SECRET, [2, 5, 0], [x[0], Z, x[1], x[2], Z]);
    step(
        p,
        "the commitment 0, by a path to padding",
        "p",
        "LiveOpen",
        &[secret],
        Step { member: member(&x[..1], 0, 1), ..none() },
        &[],
    );
    let b = bank(2, 0, 0, &x[..1]);
    let (clear, path) = (hd(CLEAR, [2, 3, 2], [FROM, TO, x[1], Z, Z]), Mem { at: 1, ..b.path(&x[0]).unwrap() });
    step(
        p,
        "the commitment 0, by a path to padding",
        "p",
        "OldLiveOpen",
        &[clear, b.header],
        Step { member: path, ..none() },
        &[],
    );
    let (live, clear) = (hd(LIVE, [2, 0, 0], [Z, x[0], x[1], Z, Z]), hd(CLEAR, [2, 3, 2], [FROM, entry(&TO, 3), x[1], x[2], Z]));
    step(p, "an anchor before the epoch's last", "p", "LiveCross", &[live, clear], none(), &[swap("ep", x[0], TO)]);
    let seg = hd(SEG, [2, 3, 0], [FROM, TO, sequence(7, &[note.nf(2)]), Z, Z]);
    let start = swap("s0", nw(2), nw(7));
    step(p, "a chain begun for another epoch", "p", "Bind", &[seg, note.secret()], Step { moves: 1, ..none() }, &[start]);
}

/// A Range that holds one Tree over these banks, and the evidence for each.
fn ranged(banks: [&OpenBank; 2], end: Dg) -> (Hd, [Epoch; 2]) {
    let [a, b] = banks.map(|b| bank_leaf(&b.header));
    let mut levels = vec![[a, b, a, a]];
    while levels.len() <= LV {
        levels.insert(0, [hx("bt", &[&levels[0].concat()]); 4]);
    }
    let tree = hd(TREE, [banks[0].header[1], 0, 0], [FROM, end, R0, levels.remove(0)[0], Z]);
    let evidence = |j: usize| {
        let levels = levels.iter().enumerate().map(|(i, l)| (*l, if i + 1 == LV { j } else { 0 })).collect();
        Epoch { tree, levels, bank: banks[j].header, ..Default::default() }
    };
    (hd(RANGE, [0; 3], [Z, Z, range_leaf(&tree), Z, Z]), [evidence(0), evidence(1)])
}

fn reads(w: &World, x: &[Dg], note: &Note) {
    let p = &w.prover;
    // x is looked up in the first bank, and the note's commitment in the second
    let read = |banks: [&OpenBank; 2], end: Dg, x: Dg| {
        let (range, [first, birth]) = ranged(banks, end);
        let epochs = vec![Epoch { cell: banks[0].cell(banks[0].place(&x)), word: x, ..first }];
        let member = banks[1].path(&note.cm()).unwrap_or_default();
        (range, Step { note: note.clone(), member, read: Read { epochs, birth, ..Default::default() }, ..Default::default() })
    };
    let refuse = |why, name, (range, witness): (Hd, Step), swaps: &[Swap]| step(p, why, "rd", name, &[range], witness, swaps);
    let (last, empty) = (bank(ELAST, 0, 0, &[]), bank(2, 0, 0, &[]));
    refuse("the last epoch", "ReadOpen", read([&last; 2], TO, x[0]), &[]);
    refuse("a bank that ends elsewhere than its tree", "ReadOpen", read([&empty; 2], x[1], x[0]), &[swap("bk", x[1], TO)]);
    let (cm, nf) = (note.cm(), note.nf(2));
    refuse("a birth in a bank of depth 33", "SyncOpen", read([&empty, &bank(2, 33, 0, &[cm])], TO, nf), &[]);
    refuse("a birth under a prefix of 33 bits", "SyncOpen", read([&empty, &bank(2, 0, 1 << 32, &[cm])], TO, nf), &[]);
    let spent = bank(2, 0, 0, &[cm, nf]);
    let other = hx("nf", &[&x[0], &nw(2)]);
    refuse("the nullifier of another key", "SyncOpen", read([&spent; 2], TO, other), &[swap("sq", note.mk(), x[0])]);
    let other = hx("sq", &[&note.mk(), &nw(2)]);
    refuse("a nullifier under another tag", "SyncOpen", read([&spent; 2], TO, other), &[swap("key", cv("nf"), cv("sq"))]);
    let end = entry(&x[0], 3);
    let closed = OpenBank::new(hd(BANK, [2, 0, 0], [FROM, end, R0, hw(&empty.header, 3), Z]), Cells::default());
    let (range, mut witness) = read([&closed; 2], end, nf);
    let live = hd(LIVE, [2, 0, 0], [Z, x[1], note.nid(), Z, Z]);
    (witness.read.cross, witness.bag) = (true, Some(hd(BAG, [0; 3], [hroot(&range), hroot(&live), Z, Z, Z])));
    step(p, "an anchor before the epoch's last", "rd", "SyncExtend", &[range, live], witness, &[swap("ep", x[1], x[0])]);
}

fn funds(w: &mut World, x: &[Dg], owned: &Owned) {
    let late = Owned { note: Note { e0: ELAST + 1, ..owned.note.clone() }, beta: owned.beta };
    let (plan, none) = (w.plan(&[&late], &[owned.note.v - FEEMAX], 3), Step::default);
    let p = &w.prover;
    let live = hd(LIVE, [3, 0, 0], [Z, TO, late.note.nid(), Z, Z]);
    step(p, "a note born after the last epoch", "p", "PayL", &[live], plan.pay(0..2, TO, &List::default(), true).0, &[]);
    let act = |net: u64, words: &[Dg]| hd(ACTS, [net, 0, 0], [Z, TO, List::new(words.to_vec()).name(ACT), Z, Z]);
    let keep = |words: &[Dg]| plan.pay(1..2, TO, &List::new(words.to_vec()), false).0;
    let tail = Swap { at: Some(11), ..swap("ch", Z, x[11]) };
    step(p, "the twelfth root of the child dropped", "p", "PayA", &[act(0, &x[..12])], keep(&x[..11]), &[tail]);
    let whole = swap("list", chunk(&x[..2]), chunk(&x[..3]));
    step(p, "a root of the child dropped", "p", "PayA", &[act(0, &x[..3])], keep(&x[..2]), &[whole]);
    let (kids, empty) = given(p, "p", "Pay", &[], none());
    assert!(p.relations.root("p", &kids, &empty).is_none());
    for (i, _) in CHOICES.take().iter().enumerate().filter(|free| !free.1) {
        OTHERWISE.set(Some((i, 1)));
        assert!(p.relations.root("p", &kids, &empty).is_none());
        OTHERWISE.set(None);
        alone();
    }
    println!("Pay refuses: an Act without actions");
    let join = |fee: Fee, root: Dg| Step { left: lists(&x[..1], &[]), right: lists(&[x[0], root], &[]), fee, ..none() };
    let large = Fee { feemax: 0, fee: 0, vbal: MAXV + 1, ..plan.fee.clone() };
    step(p, "a balance above MAX", "p", "FeeJoin", &[act(MAXV + 1, &x[..1])], join(large.clone(), large.root()), &[]);
    let other = swap("added", plan.fee.root(), x[1]);
    step(p, "another root than the fee's", "p", "FeeJoin", &[act(FEEMAX, &x[..1])], join(plan.fee.clone(), x[1]), &[other]);
    let sum = Step { left: lists(&x[..1], &x[1..2]), right: lists(&x[..3], &[]), ..none() };
    step(p, "a root from nowhere", "p", "ActSum", &[act(0, &x[..1]), act(0, &x[1..2])], sum, &[swap("added", Z, x[2])]);
    let stamp = |l: &List| hd(STAMP, [0; 3], [Z, TO, l.name(WD), Z, Z]);
    let [short, long] = lists(&x[..1], &x[..20]);
    let deep = List { depth: 3, ..short.clone() };
    let depth = [swap("list", [WD, 3, 0, 0], nw(WD)), swap("list", deep.root(), short.root())];
    let witness = Step { left: [deep, long.clone()], ..none() };
    step(p, "a list opened at a false depth", "p", "StackStamp", &[stamp(&short), stamp(&long)], witness, &depth);
    let (kids, witness) = given(p, "p", "StackStamp", &[stamp(&short), stamp(&long)], Step { left: [short, long], ..none() });
    assert!(p.relations.root("p", &kids, &witness).is_some());
    OTHERWISE.set(CHOICES.take().iter().position(|free| *free).map(|i| (i, DL - 1)));
    refused(p, "a depth below that of a list", "p", "StackStamp", &kids, &witness, &[]);
    OTHERWISE.set(None);
}

fn approvals(w: &mut World, owned: &Owned) {
    let [first, second] = [1, 2].map(|v| w.plan(&[owned], &[v], 3));
    let (p, alice, board) = (&w.prover, w.alice.policy.avk, w.board.policy.avk);
    let (a, b) = (first.approval(&w.alice), Approval::new(&alice, first.tx.sighash(), second.links.clone()));
    let au = |avk: &Dg, l: &Link| hx("ak", &[avk, &l.beta]);
    let word = |l: &Link| hx(["rk", "fcw"][l.kind as usize], &[&l.x, &au(&alice, l)]);
    let roots: Vec<Dg> = a.links.iter().map(|l| hx(["au", "af"][l.kind as usize], &[&word(l), &a.m])).collect();
    let walk = |walk: Walk, left: u64| {
        let state = hx("as", &[&walk.avk, &walk.m, &walk.top, &[1, left, 0, 0]]);
        let auths = hd(AUTHS, [0; 3], [Z, Z, eps(ACT), state, hx("on", &[&walk.avk, &walk.m])]);
        given(p, "p", "AuthWalk", &[NO, auths], Step { walk, right: lists(&roots, &[]), ..Default::default() })
    };
    let refuse = |why, (kids, witness): (Vec<Dg>, Step), swaps: &[Swap]| refused(p, why, "p", "AuthWalk", &kids, &witness, swaps);
    let good = w.alice.walk(&a, 0);
    refuse("a signature still missing", walk(good.clone(), 1), &[swap("as", nw(1), [1, 1, 0, 0])]);
    let theirs = Walk { avk: board, ..good.clone() };
    refuse("words of another account, by its avk", walk(theirs.clone(), 0), &[swap("ak", board, alice)]);
    let keys: Vec<Swap> = a.links.iter().map(|l| swap("rk", au(&board, l), au(&alice, l))).collect();
    refuse("words of another account, by its ak", walk(theirs, 0), &keys);
    let links = a.links.iter().zip(&b.links).map(|(x, y)| Link { below: y.below, ..x.clone() }).collect();
    let words: Vec<Swap> = a.links.iter().zip(&b.links).map(|(x, y)| swap("c", word(x), word(y))).collect();
    refuse("other words than the signed ones", walk(Walk { top: b.top, links, ..good.clone() }, 0), &words);
    refuse("an approval of another transaction", walk(Walk { m: TO, ..good.clone() }, 0), &[swap("au", TO, a.m)]);
    let (kids, witness) = walk(good, 0);
    choices(&p.relations, "p", &kids, &witness, &hroot(&crate::rules::output(&witness).unwrap()));
}

/// The node on four children.
fn node(w: &World, x: &[Dg]) {
    let p = &w.prover;
    let refuse = |why: &str, kids: [Hd; 4], claimed: [Hd; 4], swaps: &[Swap]| {
        refused(p, why, "t4", "the node on four children", &kids.map(|k| hroot(&k)), &claimed, swaps)
    };
    let (b, tree) = (bank(2, 0, 0, &[]).header, hd(TREE, [2, 0, 0], [FROM, TO, R0, x[0], Z]));
    let root = hx("bt", &[&[bank_leaf(&b), bank_leaf(&b), x[0], x[0]].concat()]);
    let good = [b, b, tree, tree];
    assert!(
        p.relations.root("t4", &good.map(|k| hroot(&k)), &good) == Some(hroot(&hd(TREE, [2, 0, 0], [FROM, TO, R0, root, Z])))
    );
    for (why, j) in [("epoch", 1), ("entry", 4), ("end", 8), ("routing word", 12)] {
        let mut other = good;
        other[3][j] ^= 1;
        refuse(&format!("a child with another {why}"), other, other, &[]);
    }
    let mut loose = good;
    loose[3][16] ^= 1;
    refuse("another header than the child's", good, loose, &[]);
    let flat = hd(FLAT, [2, 1, 0], [FROM, TO, R0, x[0], Z]);
    refuse("a Flat taken for a Tree", [flat; 4], [flat; 4], &[swap("hd", [TREE, 2, 1, 0], [FLAT, 2, 1, 0])]);
    refuse("a bank's name in place of its leaf", good, good, &[swap("bt", bank_leaf(&b), hw(&b, 3))]);
    refuse("another root in the output", good, good, &[swap("hd", root, x[1])]);
    let late = good.map(|mut h| {
        h[1] = ELAST + 1;
        h
    });
    refuse("an epoch after the last", late, late, &[]);
}

pub fn run(w: &mut World) {
    let x = w.words(CELL);
    let mut owned = w.alice.address(&mut w.g);
    (owned.note.v, owned.note.psi, owned.note.e0) = (100, w.g.dg(), 2);
    absence(w, &x);
    sides(w);
    slips(w, &x);
    notes(w, &x, &owned.note);
    reads(w, &x, &owned.note);
    funds(w, &x, &owned);
    approvals(w, &owned);
    if crate::circuits::own_shape() {
        node(w, &x);
    }
}
