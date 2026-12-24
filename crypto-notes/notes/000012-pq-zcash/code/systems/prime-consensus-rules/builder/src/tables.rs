//! Every step of the tables, run one at a time on the toy chain, with the service, the cursors and the merges.

use crate::builder::{self, divide};
use crate::chain::Item;
use crate::names::*;
use crate::prover::Object;
use crate::steps::{Read, Step, Walk};
use crate::toy::*;
use crate::wallet::*;

fn none() -> Step {
    Step::default()
}

fn lists(left: [&List; 2], right: &List) -> Step {
    Step { left: left.map(|l| l.clone()), right: [right.clone(), List::default()], ..none() }
}

/// Indexes a closed epoch of four small stamps by single steps, into two banks.
pub fn index_by_rows(w: &mut World, e: u64) -> [(Object, OpenBank); 2] {
    let r0 = w.g.dg();
    let (p, t) = (&w.prover, w.chain.ticks_of(e));
    let on = |i: usize| Step { anchor: t[i].before, epoch: e, word: t[i].list.name(TG), r0, ..none() };
    let heap = p.small("HeapAdd", &[&p.small("HeapStart", &[], on(0))], on(1));
    let first = p.small("HeapRoute", &[&heap], on(0));
    let second = p.small("RoutedJoin", &[&p.small("StampRoute", &[], on(2)), &p.small("StampRoute", &[], on(3))], none());
    let second = p.small("RoutedJoin", &[&second, &p.small("EmptyRoute", &[], Step { anchor: t[3].after, ..on(0) })], none());
    // the join with the empty set is two levels deep, so the builder starts again from the shallow join
    assert!(hw(&second.header, 4)[0] == 2);
    let second = p.small("RoutedJoin", &[&p.small("StampRoute", &[], on(2)), &p.small("StampRoute", &[], on(3))], none());
    let halves = [(first, 0), (second, 2)].map(|(o, i)| {
        let left = [t[i].list.clone(), t[i + 1].list.clone()];
        let right = divide(&r0, 0, &left);
        (p.small("Halve", &[&o], Step { left, right: right.clone(), ..none() }), right)
    });
    [false, true].map(|side| {
        let chosen = halves.each_ref().map(|h| p.small("Choose", &[&h.0], Step { sides: [side, false], ..none() }));
        let left = halves.each_ref().map(|h| h.1[side as usize].clone());
        let all = List::new([left[0].members(), left[1].members()].concat());
        let cells = Cells::sort(&r0, 1, &all.words).unwrap();
        // one side is stored from a join, the other from a Flat
        let (child, left) = if side {
            let flat = p.small("JoinFlatten", &[&chosen[0], &chosen[1]], lists([&left[0], &left[1]], &all));
            (p.small("Flatten", &[&flat], lists([&all, &List::default()], &all)), [all, List::default()])
        } else {
            (p.small("RoutedJoin", &[&chosen[0], &chosen[1]], none()), left)
        };
        let bank = p.step(
            "ss",
            "Store",
            &[&child],
            Step { anchor: w.chain.entries[e as usize].0, left, cells: cells.clone(), ..none() },
        );
        let open = OpenBank::new(bank.header, cells);
        (bank, open)
    })
}

/// The bank for x in epoch e, taken out of the Range by single steps.
pub fn open_bank(w: &World, h: &History, e: u64, x: &Dg) -> (Object, Cell) {
    let (p, y) = (&w.prover, h.evidence(e, x));
    let (side, sibling) = *y.up.last().unwrap();
    let below = y.up[..y.up.len() - 1].iter().fold(range_leaf(&y.tree), |x, s| {
        if s.0 == 1 {
            hx("rn", &[&s.1, &x])
        } else {
            hx("rn", &[&x, &s.1])
        }
    });
    let words = if side == 1 { vec![sibling, below] } else { vec![below, sibling] };
    let half = p.small("RangeSub", &[&h.range], Step { words, sides: [side == 1, false], ..none() });
    let mut tree = p.small("RangeOpenTree", &[&half], Step { header: y.tree, up: y.up[..y.up.len() - 1].to_vec(), ..none() });
    for levels in y.levels.chunks(LV) {
        tree = p.small("TreeDown", &[&tree], Step { levels: levels.to_vec(), ..none() });
    }
    (p.small("TreeOpen", &[&tree], Step { header: y.bank, ..none() }), y.cell)
}

/// A note of epoch 0 is brought to the entry of epoch 3 by single steps, cursors included.
pub fn live_by_rows(w: &World, h: &History, note: &Note) -> (Object, Object) {
    let p = &w.prover;
    let secret = p.small("NoteStart", &[], Step { note: note.clone(), ..none() });
    let abs = |e: u64| {
        let (bank, cell) = open_bank(w, h, e, &note.nf(e));
        (bank, Step { word: note.nf(e), cell, ..none() })
    };
    let segs = [0, 1, 2].map(|e| {
        let (bank, step) = abs(e);
        p.small("ClearOpen", &[&bank], step)
    });
    let (bank, step) = abs(2);
    let extended = p.small("ClearExtend", &[&segs[1], &bank], step);
    let joined = p.small("ClearJoin", &[&segs[1], &segs[2]], Step { words: vec![note.nf(2)], ..none() });
    let cursor = p.small("JoinStart", &[], Step { word: hw(&segs[1].header, 2), epoch: 2, ..none() });
    let cursor = p.small("JoinMove", &[&cursor], Step { words: vec![note.nf(2)], ..none() });
    let bag = p.small("Bag2", &[&segs[1], &cursor], Step { picks: [1, 6, 0, 0, 0], ..none() });
    let taken = Step { bag: Some(bag.header), inputs: [segs[1].header, segs[2].header, cursor.header], ..none() };
    let long = p.small("JoinEnd", &[&bag, &segs[2]], taken);
    assert!(extended.header == joined.header && joined.header == long.header);
    // the Seg goes through a Range, as a service would hand it over
    let range = p.small("RangeJoin", &[&p.small("RangeStartSeg", &[&long], none()), &p.small("RangeEmpty", &[], none())], none());
    let range = p.release("IdRange", &[&range], none());
    let long = p.small("RangeOpenSeg", &[&range], Step { header: long.header, up: vec![(0, Z)], ..none() });
    let rest = p.small("Bind", &[&long, &secret], Step { moves: 2, ..none() });
    let cursor = p.small("BindStart", &[&secret], Step { epoch: 1, ..none() });
    let moved = |c: &Object| p.small("BindMove", &[c], Step { header: secret.header, moves: 1, ..none() });
    let again = p.small("BindEnd", &[&long, &moved(&moved(&cursor))], Step { header: secret.header, ..none() });
    assert!(rest.header == again.header);
    let first = p.small("Bind", &[&segs[0], &secret], Step { moves: 1, ..none() });
    let home = open_bank(w, h, 0, &note.cm()).0;
    let index = &h.epochs[0];
    let member = index.banks[index.bank_of(&note.cm())].1.path(&note.cm()).unwrap();
    let live = p.small("OldLiveOpen", &[&first, &home], Step { member: member.clone(), ..none() });
    // the other way over the first boundary: open in the stamp, shift to the epoch's end, cross
    let ticks = w.chain.ticks_of(0);
    let at = ticks.iter().position(|t| t.list.words.contains(&note.cm())).unwrap();
    let born = Step { anchor: ticks[at].before, member: ticks[at].list.path(&note.cm()).unwrap(), ..none() };
    let young = p.small("LiveOpen", &[&secret], born);
    let (stretch, anchors) = builder::stretch(p, &ticks);
    let (kept, path) = builder::range(p, &[&stretch]);
    let stretch = p.small("RangeOpenStretch", &[&kept], Step { header: stretch.header, up: path[0].clone(), ..none() });
    let shifted =
        p.small("LiveShift", &[&young, &stretch], Step { member: anchors.path(ANC, &ticks[at].after).unwrap(), ..none() });
    let crossed = p.small("LiveCross", &[&shifted, &first], none());
    assert!(crossed.header == live.header);
    let mut fused = h.sync(note, 0..3);
    fused.read.cross = true;
    let bag = p.small("Bag2", &[&h.range, &shifted], Step { picks: [1, 6, 0, 0, 0], ..none() });
    let fused = p.step(
        "rd",
        "SyncExtend",
        &[&bag],
        Step { bag: Some(bag.header), inputs: [h.range.header, shifted.header, NO], ..fused },
    );
    let live = p.small("LiveExtend", &[&live, &rest], none());
    assert!(fused.header == live.header);
    (live, secret)
}

/// A service reads a list of words over the epochs from..to, in two steps.
pub fn serve(w: &World, h: &History, from: u64, words: &[Dg]) -> Object {
    let read = |a: usize, b: usize, into_bag| {
        let epochs = (a..b).map(|i| h.evidence(from + i as u64, &words[i])).collect();
        Step { read: Read { epochs, into_bag, ..Default::default() }, ..none() }
    };
    let bag = w.prover.step("rd", "ReadOpen", &[&h.range], read(0, 1, true));
    let tree = &h.epochs[from as usize].tree.header;
    let seg = hd(SEG, [from, from + 1, 0], [hw(tree, 0), hw(tree, 1), sequence(from, &words[..1]), Z, Z]);
    let taken = Step { bag: Some(bag.header), inputs: [h.range.header, seg, NO], ..read(1, words.len(), false) };
    w.prover.step("rd", "ReadExtend", &[&bag], taken)
}

/// One spend and one output by single steps, approved by Alice (the spend) and by the board (output and fee).
pub fn pay_by_rows(w: &mut World, from: &Owned, live: &Object, secret: &Object) -> (Plan, Object) {
    let (e, a) = (live.header[1], hw(&live.header, 1));
    let pay = w.to(&[from.note.v - FEEMAX]);
    let plan = Plan::new(&w.board, &[from], &pay, &[], e, &mut w.g);
    let (p, m) = (&w.prover, plan.tx.sighash());
    let (s, o) = (&plan.slots[0], &plan.slots[1]);
    let spend = Step { note: s.note.clone(), output: Output { theta: s.theta, ..Default::default() }, ..none() };
    let spend = p.small("SpendRoot", &[&p.small("SpendAttach", &[live, secret], none())], spend);
    let output = Output { theta: o.theta, rcm: o.note.rcm, pk: o.pk, v: o.note.v, au: o.note.ak };
    let attached = p.small("OutputAttach", &[], Step { output: output.clone(), ..none() });
    let made = p.small("OutputRoot", &[&attached], Step { output, anchor: a, ..none() });
    let [d0, d1] = [0, 1].map(|i| List::new(vec![plan.roots[i]]));
    let (both, empty) = (List::new(plan.roots.clone()), List::default());
    let act = p.release("IdAct", &[&p.small("ActSum", &[&spend, &made], lists([&d0, &d1], &both))], none());
    let claims = List::new(plan.body().claims(e));
    let bun = p.small("FeeJoin", &[&act], Step { fee: plan.fee.clone(), ..lists([&both, &empty], &claims) });
    let bun = p.release("IdBun", &[&bun], none());
    // Alice: one signature, then a walk fused with the join. The board: two signatures, two walks, a join.
    let hers = Approval::new(&w.alice.policy.avk, m, plan.links[..1].to_vec());
    let theirs = Approval::new(&w.board.policy.avk, m, plan.links[1..].to_vec());
    let root = |i: usize| {
        let l = &plan.links[i];
        let avk = if i == 0 { w.alice.policy.avk } else { w.board.policy.avk };
        let word = hx(["rk", "fcw"][l.kind as usize], &[&l.x, &hx("ak", &[&avk, &l.beta])]);
        hx(["au", "af"][l.kind as usize], &[&word, &m])
    };
    let signed = w.board.sign(p, &[0, 2], &theirs);
    let walk = Walk { links: theirs.links[..1].to_vec(), ..w.board.walk(&theirs, 2) };
    let (one, two) = (List::new(vec![root(2)]), List::new(vec![root(2), root(1)]));
    let walked = |child: &Object, walk, old: &List, new: &List| {
        p.small("AuthWalk", &[child], Step { inputs: [NO, child.header, NO], walk, ..lists([&empty, old], new) })
    };
    let half = walked(&signed, walk.clone(), &empty, &one);
    let walk = Walk { top: theirs.links[0].below, resumed: true, links: theirs.links[1..].to_vec(), ..walk };
    let board = p.release("IdAuths", &[&walked(&half, walk, &one, &two)], none());
    let alice = w.alice.sign(p, &[0], &hers);
    let all = plan.body().roots(&m, e);
    let order = |o: &Object| prime_rows::gadgets::le4(&hw(&o.header, 4));
    let closed = if order(&alice) < order(&board) {
        let part = List::new([claims.words.clone(), vec![root(0)]].concat());
        let bun = p.small("WalkJoin", &[&bun, &alice], Step { walk: w.alice.walk(&hers, 0), ..lists([&claims, &empty], &part) });
        let joined = p.small("AuthJoin", &[&bun, &board], lists([&part, &two], &all));
        let stamp = p.release("Close", &[&joined], none());
        assert!(stamp.header == p.release("JoinClose", &[&bun, &board], lists([&part, &two], &all)).header);
        stamp
    } else {
        let part = List::new([claims.words.clone(), two.words.clone()].concat());
        let bun = p.small("AuthJoin", &[&bun, &board], lists([&claims, &two], &part));
        let joined = p.small("WalkJoin", &[&bun, &alice], Step { walk: w.alice.walk(&hers, 0), ..lists([&part, &empty], &all) });
        let stamp = p.release("Close", &[&joined], none());
        let hers = (List::new(vec![root(0)]), w.alice.walk(&hers, 0));
        let apart = walked(&alice, hers.1, &empty, &hers.0);
        assert!(stamp.header == p.release("JoinClose", &[&bun, &apart], lists([&part, &hers.0], &all)).header);
        stamp
    };
    (plan, closed)
}

/// A bundle without actions.
pub fn empty_bundle(w: &mut World) -> (Plan, Object) {
    let plan = Plan::new(&w.alice, &[], &[], &[], w.chain.epoch(), &mut w.g);
    let bun = w.prover.small("FeeStart", &[], Step { fee: plan.fee.clone(), anchor: w.chain.anchor, ..none() });
    let stamp = w.approve(&plan, &bun, &List::new(vec![plan.fee.root()]));
    (plan, stamp)
}

/// Merges two stamps at one anchor, in the small or the large circuit.
pub fn gather(w: &World, circuit: &'static str, a: (&Object, &List), b: (&Object, &List)) -> (Object, List) {
    let all = List::canonical([a.1.members(), b.1.members()].concat());
    (w.prover.step(circuit, "Gather", &[a.0, b.0], lists([a.1, b.1], &all)), all)
}

/// Drops all words but those kept.
pub fn cut(w: &World, stamp: &Object, list: &List, kept: &[Dg]) -> Object {
    let dropped = List::new(list.members().into_iter().filter(|x| !kept.contains(x)).collect());
    let step = Step { left: [list.clone(), List::default()], right: [List::canonical(kept.to_vec()), dropped], ..none() };
    w.prover.release("Gather1", &[stamp], step)
}

/// Mines a stamp that covers its own bundle and a guest.
pub fn mine_with_guest(w: &mut World, host: &Plan, guest: &Plan, stamp: &Object) {
    let tx = host.stamped(w.prover.wrap(stamp), &[guest]);
    w.mine(vec![Item::Tx(guest.tx.clone()), Item::Tx(tx)]);
}
