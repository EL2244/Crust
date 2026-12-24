//! False statements: cheating builders and wallets, blocks that break a rule, and edits of every step.

use crate::builder::{self, divide, Index};
use crate::chain::{Body, Coin, Item, Tx};
use crate::honest::{self, After};
use crate::names::*;
use crate::prover::{Mode, Object};
use crate::schedule;
use crate::steps::Step;
use crate::toy::*;
use crate::wallet::*;
use prime_rows::gadgets::S;

fn step(w: &World, why: &str, circuit: S, name: S, kids: &[&Object], witness: Step) {
    assert!(w.prover.attempt(circuit, name, kids, witness, false).is_none(), "accepted: {why}");
    crate::edits::alone();
    println!("{name} refuses: {why}");
}

fn block(w: &World, why: &str, rule: &str, items: Vec<Item>) {
    assert!(w.chain.clone().block(&w.prover, &items) == Err(rule), "not refused by {rule}: {why}");
    println!("{rule} refuses: {why}");
}

fn without(l: &List, x: &Dg) -> List {
    List::new(l.members().into_iter().filter(|y| y != x).collect())
}

/// A builder tries to lose one word of the four stamps of epoch 2.
fn builders(w: &World) {
    let (p, t, r0) = (&w.prover, w.chain.ticks_of(2), nw(77));
    let start = |i: usize, r0: Dg| {
        let left = [t[i].list.clone(), List::default()];
        Step { anchor: t[i].before, epoch: 2, r0, stamps: 1, right: divide(&r0, 0, &left), left, ..Default::default() }
    };
    let good = start(0, r0);
    let x = good.right[0].words[0];
    let lost = [without(&good.right[0], &x), good.right[1].clone()];
    step(w, "a word dropped", "sr", "StampsHalve", &[], Step { right: lost.clone(), ..good.clone() });
    let moved = [lost[0].clone(), List::new([good.right[1].words.clone(), vec![x]].concat())];
    step(w, "a word on the wrong side", "sr", "StampsHalve", &[], Step { right: moved, ..good.clone() });
    step(w, "a stamp left out of the anchor", "sr", "StampsHalve", &[], Step { stamps: 0, ..good.clone() });
    step(w, "routing word 0", "sr", "StampsHalve", &[], start(0, Z));
    let part = |s: Step| (p.step("sr", "StampsHalve", &[], s.clone()), s.right);
    let parts = [0, 1, 2, 3].map(|i| part(start(i, r0)));
    let join = |a: &(Object, [List; 2]), b: &(Object, [List; 2]), sides: [bool; 2]| {
        let left = [a.1[sides[0] as usize].clone(), b.1[sides[1] as usize].clone()];
        Step {
            sides,
            right: [List::new([left[0].members(), left[1].members()].concat()), List::default()],
            left,
            ..Default::default()
        }
    };
    let refuse = |why, a: &(Object, [List; 2]), b: &(Object, [List; 2]), sides| {
        step(w, why, "sp", "JoinFlatten", &[&a.0, &b.0], join(a, b, sides))
    };
    refuse("a stamp skipped", &parts[0], &parts[2], [false; 2]);
    refuse("stamps out of order", &parts[1], &parts[0], [false; 2]);
    refuse("different prefixes", &parts[0], &parts[1], [false, true]);
    refuse("different routing words", &parts[0], &part(start(1, nw(78))), [false; 2]);
    refuse("different epochs", &parts[0], &part(Step { epoch: 3, ..start(1, r0) }), [false; 2]);
    let flat = |a: &(Object, [List; 2]), b: &(Object, [List; 2])| {
        let s = join(a, b, [false; 2]);
        (p.step("sp", "JoinFlatten", &[&a.0, &b.0], s.clone()), s.right)
    };
    let (front, back) = (flat(&parts[0], &parts[1]), flat(&parts[2], &parts[3]));
    let whole = flat(&front, &back);
    let store = |of: &(Object, [List; 2]), cells: Cells| Step {
        anchor: w.chain.entries[2].0,
        left: of.1.clone(),
        cells,
        ..Default::default()
    };
    let sort = |l: &List| Cells::sort(&r0, 1, &l.members()).unwrap();
    let bank = p.step("st", "Store", &[&whole.0], store(&whole, sort(&whole.1[0])));
    step(w, "a word dropped", "st", "Store", &[&whole.0], store(&whole, sort(&without(&whole.1[0], &x))));
    let mut cells = sort(&without(&whole.1[0], &x));
    cells.0[(spell(route(&r0, &x), 1, 8) ^ 1) as usize].push(x);
    step(w, "a word in another cell", "st", "Store", &[&whole.0], store(&whole, cells));
    let short = (whole.0.clone(), [without(&whole.1[0], &x), List::default()]);
    step(w, "a false opening of the set", "st", "Store", &[&whole.0], store(&short, sort(&short.1[0])));
    step(w, "a set that starts after the entry", "st", "Store", &[&back.0], store(&back, sort(&back.1[0])));
    let early = p.step("st", "Store", &[&front.0], store(&front, sort(&front.1[0])));
    step(w, "a bank that ends early, beside a whole one", "tr", "BankPair", &[&bank, &early], Step::default());
    step(w, "a Flat", "p", "RoutedJoin", &[&front.0, &back.0], Step::default());
    step(w, "a cursor", "p", "RangeStartTree", &[&front.0], Step::default());
}

/// A wallet tries to show that a spent note is unspent, or that a note exists that does not.
fn readers(a: &After) {
    let (w, h, note) = (&a.world, &a.history, &a.spent.note);
    let (nf, index) = (note.nf(0), &h.epochs[0]);
    let sync = |why, edit: &dyn Fn(&mut Step)| {
        let mut s = h.sync(note, 0..3);
        edit(&mut s);
        step(w, why, "rd", "SyncOpen", &[&h.range], s);
    };
    sync("the cell holds the nullifier", &|_| ());
    sync("the nullifier blanked in the cell", &|s| s.read.epochs[0].cell.words.retain(|x| *x != nf));
    let at = index.bank_of(&nf);
    let bank = &index.banks[at].1;
    sync("the next cell", &|s| s.read.epochs[0].cell = bank.cell(bank.place(&nf) ^ 1));
    let other = &index.banks[at ^ 1].1;
    sync("the bank of another prefix", &|s| {
        let y = &mut s.read.epochs[0];
        (y.levels, y.bank, y.cell) = (index.descent(at ^ 1), other.header, other.cell(other.place(&nf)));
    });
    sync("that bank under this prefix", &|s| {
        let y = &mut s.read.epochs[0];
        (y.levels, y.cell) = (index.descent(at ^ 1), other.cell(other.place(&nf)));
        y.bank[16..20].copy_from_slice(&other.header[16..20]);
    });
    sync("the empty bank of another epoch under this tree", &|s| {
        let y = h.evidence(1, &nf);
        s.read.epochs[0] = crate::steps::Epoch { tree: s.read.epochs[0].tree, up: s.read.epochs[0].up.clone(), ..y };
    });
    sync("the epoch of the spend skipped", &|s| drop(s.read.epochs.remove(0)));
    let good = &a.unspent.note;
    let refuse = |why, s: Step| step(w, why, "rd", "SyncOpen", &[&h.range], s);
    let mut gap = h.sync(good, 0..3);
    gap.read.epochs.remove(1);
    refuse("an epoch skipped in the middle", gap);
    refuse("a birth claimed in a later epoch", h.sync(&Note { e0: 1, ..good.clone() }, 1..3));
    let richer = Note { v: good.v + 1, ..good.clone() };
    refuse("a note that was never published", h.sync(&richer, 0..3));
    refuse("the path of another note", Step { member: h.sync(good, 0..3).member, ..h.sync(&richer, 0..3) });
    let tree = &index.tree;
    step(w, "a node taken for a leaf", "p", "TreeOpen", &[tree], Step { header: bank.header, ..Default::default() });
    let made_up = Step {
        header: hd(TREE, [0; 3], [hw(&tree.header, 0), hw(&tree.header, 1), nw(1), nw(2), Z]),
        up: h.paths[0].clone(),
        ..Default::default()
    };
    step(w, "a tree that the Range does not hold", "p", "RangeOpenTree", &[&h.range], made_up);
    step(
        w,
        "a Tree opened as a Seg",
        "p",
        "RangeOpenSeg",
        &[&h.range],
        Step { header: tree.header, up: h.paths[0].clone(), ..Default::default() },
    );
    let seg = crate::tables::serve(w, h, 1, &[good.nf(1), good.nf(2)]);
    let secret = w.prover.small("NoteStart", &[], Step { note: note.clone(), ..Default::default() });
    step(w, "a Seg of another note's nullifiers", "p", "Bind", &[&seg, &secret], Step { moves: 2, ..Default::default() });
}

/// A builder indexes a chain from which the spend is missing. Every step holds, and the validator refuses the anchor.
fn forged_history(a: &mut After) {
    let w = &mut a.world;
    let mut false_chain = w.chain.clone();
    false_chain.forget(&a.spent.note.nf(0));
    let epochs: Vec<Index> = (0..3).map(|e| Index::build(&w.prover, &false_chain, schedule::Plan::DIRECT, e, nw(5))).collect();
    let (range, paths) = builder::range(&w.prover, &epochs.iter().map(|x| &x.tree).collect::<Vec<_>>());
    let live = History { epochs, range, paths }.live(&w.prover, &a.spent.note, 3);
    let plan = w.plan(&[&a.spent], &[a.spent.note.v - FEEMAX], 3);
    let (s, list) = plan.pay(0..2, hw(&live.header, 1), &List::default(), true);
    let stamp = w.approve(&plan, &w.prover.small("PayL", &[&live], s), &list);
    block(w, "a second spend, over an index that lacks the first", "C3", vec![Item::Tx(w.tx(&plan, &stamp))]);
}

/// False payments and approvals, on two notes of the running epoch.
fn payers(a: &mut After) -> (Plan, Object) {
    let w = &mut a.world;
    let s = w.stretch();
    let mut plan = w.plan(&[&a.young[0], &a.young[1]], &[35, 25], 3);
    plan.locate(&w.chain, Some(&s.1));
    let (good, list) = plan.pay(0..4, hw(&s.0.header, 1), &List::default(), true);
    let good = Step { inputs: [NO, NO, s.0.header], ..good };
    let refuse = |why, edit: &dyn Fn(&mut Step)| {
        let mut v = good.clone();
        edit(&mut v);
        step(w, why, "p", "PayS", &[&s.0], v);
    };
    refuse("value created", &|v| v.fee.vbal += 1);
    refuse("a fee above its cap", &|v| v.fee.fee = FEEMAX + 1);
    refuse("an output whose psi is not its rk", &|v| v.slots[2].note.psi = nw(1));
    refuse("a note spent under another key", &|v| v.slots[0].note.ak = nw(1));
    refuse("a note dated to another epoch", &|v| v.slots[0].note.e0 = 2);
    refuse("a stamp that is not under the Stretch", &|v| v.slots[0].before = nw(1));
    refuse("a spend switched off, its value kept", &|v| v.slots[1].kind = Default::default());
    refuse("an anchor other than the Stretch's end", &|v| v.anchor = nw(1));
    let p = &w.prover;
    let bun = p.small("PayS", &[&s.0], good);
    let approval = plan.approval(&w.alice);
    let auths = w.alice.sign(p, &[0], &approval);
    let finish = plan.finish(&list, w.alice.walk(&approval, 0));
    let theirs = w.board.sign(p, &[0, 1], &Approval { ..approval.clone() });
    step(
        w,
        "another account's signatures",
        "p",
        "WalkJoinClose",
        &[&bun, &theirs],
        Step { walk: w.board.walk(&approval, 1), ..finish.clone() },
    );
    let one = w.board.sign(p, &[0], &approval);
    step(
        w,
        "one signature of two",
        "p",
        "WalkJoinClose",
        &[&bun, &one],
        Step { walk: w.board.walk(&approval, 0), ..finish.clone() },
    );
    let (again, header) = w.board.signature(0, &approval, Some((&one, 0, 1)));
    assert!(p.run("sg", &[&one], &again, header, false).is_none());
    println!("AuthSign refuses: one seat used twice");
    let (mut forged, header) = w.alice.signature(0, &approval, None);
    forged.sig[9] ^= 1;
    assert!(p.run("sg", &[], &forged, header, false).is_none());
    println!("AuthSign refuses: an altered signature");
    let mut short = finish.clone();
    short.walk.links.pop();
    let first = hx("au", &[&hx("rk", &[&plan.links[0].x, &plan.slots[0].note.ak]), &approval.m]);
    short.right[0] = without(&short.right[0], &first);
    step(w, "a walk that stops before the end", "p", "WalkJoinClose", &[&bun, &auths], short);
    step(
        w,
        "an approval that was not walked",
        "p",
        "JoinClose",
        &[&bun, &auths],
        Step { right: [list.clone(), List::default()], ..finish.clone() },
    );
    let joined = p.small("WalkJoin", &[&bun, &auths], finish.clone());
    let twice = List::new([finish.right[0].words.clone(), plan.body().approvals(&approval.m)].concat());
    let twice = Step { left: finish.right.clone(), right: [twice, List::default()], ..finish.clone() };
    step(w, "one account joined twice", "p", "WalkJoin", &[&joined, &auths], twice);
    let bag = p.release("Bag1", &[&bun], Step { picks: [1, 0, 0, 0, 0], ..Default::default() });
    assert!(p.run("wrap", &[&bag], &bag.header, bag.header, true).is_none());
    println!("wrap refuses: a cursor");
    step(w, "a cursor", "p", "IdBun", &[&bag], Step::default());
    let bare = p.release("Close", &[&bun], Step::default());
    block(w, "a bundle closed without approval", "C5", vec![Item::Tx(w.tx(&plan, &bare))]);
    let other = Approval::new(&w.alice.policy.avk, nw(9), plan.links.clone());
    let all = List::canonical([plan.body().claims(3), plan.body().approvals(&nw(9))].concat());
    let elsewhere = Step { right: [all, List::default()], walk: w.alice.walk(&other, 0), ..finish.clone() };
    let elsewhere = p.release("WalkJoinClose", &[&bun, &w.alice.sign(p, &[0], &other)], elsewhere);
    block(w, "an approval of another transaction", "C5", vec![Item::Tx(w.tx(&plan, &elsewhere))]);
    let stamp = p.release("WalkJoinClose", &[&bun, &auths], finish);
    (plan, stamp)
}

fn blocks(a: &mut After, plan: &Plan, stamp: &Object) {
    let w = &mut a.world;
    let good = w.tx(plan, stamp);
    let edited = |edit: &dyn Fn(&mut Tx)| {
        let mut t = good.clone();
        edit(&mut t);
        vec![Item::Tx(t)]
    };
    let body = |edit: &dyn Fn(&mut Body)| edited(&|t| edit(t.body.as_mut().unwrap()));
    block(w, "another branch", "C1", edited(&|t| t.branch = 2));
    block(w, "an expiry in the past", "C1", edited(&|t| t.expiry = 5));
    block(w, "rk out of order", "C1", body(&|b| b.rk.swap(0, 1)));
    block(w, "a pair missing", "C1", body(&|b| _ = b.pairs.pop()));
    block(w, "a tachygram 0", "C1", body(&|b| b.change = Z));
    block(w, "a fee out of range", "C1", body(&|b| b.fee = MAXV + 1));
    block(w, "a balance out of range", "C1", body(&|b| b.vbal = -(MAXV as i64) - 1));
    block(w, "a balance without actions", "C1", body(&|b| (b.rk, b.pairs, b.vbal) = (vec![], vec![], -1)));
    block(w, "a tachygram twice in a bundle", "C1", body(&|b| b.change = b.pairs[0][0]));
    block(w, "a stamp without a bundle", "C1", edited(&|t| t.body = None));
    block(w, "guests out of order", "C1", edited(&|t| t.stamp.as_mut().unwrap().guests = vec![nw(2), nw(1)]));
    let (fresh, many) = (w.words(14), [w.words(6300), w.words(6300)]);
    // the payment covers a guest made from it, whose words are new but for those that the edit puts back
    let hosted = |edit: &dyn Fn(&mut Body, &mut Body)| {
        let (mut host, mut guest) = (good.clone(), Tx { stamp: None, ..good.clone() });
        let b = guest.body.as_mut().unwrap();
        (b.rk, b.fcw, b.change) = (sorted(fresh[..4].to_vec()), fresh[4], fresh[5]);
        b.pairs = fresh[6..].chunks(2).map(|p| [p[0], p[1]]).collect();
        edit(host.body.as_mut().unwrap(), b);
        let words = [host.body.as_ref().unwrap().tachygrams(), b.tachygrams()].concat();
        let s = host.stamp.as_mut().unwrap();
        (s.guests, s.ct) = (vec![guest.txid()], canonical(TG, &words));
        vec![Item::Tx(host), Item::Tx(guest)]
    };
    block(w, "a guest that the proof does not cover", "C5", hosted(&|_, _| ()));
    block(w, "an rk twice under a stamp", "C4", hosted(&|a, b| b.rk = a.rk.clone()));
    block(w, "a fee-cap word and fee twice under a stamp", "C4", hosted(&|a, b| b.fcw = a.fcw));
    block(w, "a tachygram twice under a stamp", "C4", hosted(&|a, b| b.change = a.change));
    let grown = |b: &mut Body, v: &[Dg]| {
        (b.rk, b.pairs) = (sorted(v[..2100].to_vec()), v[2100..].chunks(2).map(|p| [p[0], p[1]]).collect())
    };
    block(w, "8,402 tachygrams under a stamp", "C4", hosted(&|a, b| [grown(a, &many[0]), grown(b, &many[1])][0]));
    let coin = w.coin();
    let paying = |inputs: Vec<Coin>, amount| Item::Tx(Tx { branch: 1, inputs, outputs: vec![(amount, Z)], ..Default::default() });
    assert!(w.chain.clone().block(&w.prover, &[paying(vec![coin], coin.amount)]).is_ok());
    block(w, "a coin that is not held", "Tr", vec![paying(vec![Coin { id: nw(1), ..coin }], 1)]);
    block(w, "a coin with another amount", "Tr", vec![paying(vec![Coin { amount: coin.amount + 1, ..coin }], 1)]);
    block(w, "a coin spent twice", "Tr", vec![paying(vec![coin], 1), paying(vec![coin], 2)]);
    block(w, "more paid than the coin holds", "Tr", vec![paying(vec![coin], coin.amount + 1)]);
    block(w, "one transaction twice", "C2", vec![Item::Tx(good.clone()), Item::Tx(good.clone())]);
    block(w, "a stripped transaction without a stamp", "C2", edited(&|t| t.stamp = None));
    block(w, "a guest that is not in the block", "C2", edited(&|t| t.stamp.as_mut().unwrap().guests = vec![nw(1)]));
    let inner = w.chain.ticks[w.chain.ticks.len() - 2].after;
    block(w, "an anchor inside a block", "C3", edited(&|t| t.stamp.as_mut().unwrap().anchor = inner));
    block(w, "a false name of the tachygrams", "C4", edited(&|t| t.stamp.as_mut().unwrap().ct = nw(1)));
    block(w, "another fee", "C5", body(&|b| b.fee += 1));
    block(w, "another balance", "C5", body(&|b| b.vbal -= 1));
    block(w, "another memo", "C5", body(&|b| b.memo = vec![1]));
    block(w, "another expiry", "C5", edited(&|t| t.expiry = 1 << 30));
    block(w, "a mergeable proof in a block", "C5", edited(&|t| t.stamp.as_mut().unwrap().proof = stamp.clone()));
    let earlier = w.chain.entries[3].1;
    block(w, "another allowed anchor", "C5", edited(&|t| t.stamp.as_mut().unwrap().anchor = earlier));
    let spent = Tx { outputs: vec![(0, Z)], ..Tx { branch: 1, ..Default::default() } };
    block(w, "a transparent output from nothing", "Tr", vec![Item::Tx(spent)]);
    block(w, "19 stamps", "size", (0..19).map(|_| Item::Tx(good.clone())).collect());
    block(
        w,
        "a tachygram that an earlier stamp of the block shows",
        "C6",
        vec![Item::Others(vec![plan.body().change]), Item::Tx(good.clone())],
    );
    let mut poor = w.chain.clone();
    poor.pool = 0;
    assert!(poor.block(&w.prover, &[Item::Tx(good.clone())]) == Err("C8"));
    println!("C8 refuses: more leaves the pool than it holds");
    w.mine(vec![Item::Tx(good.clone())]);
    block(w, "the same payment in the same epoch", "C6", vec![Item::Tx(good.clone())]);
    w.close_epoch();
    block(w, "the same payment in the next epoch", "C6", vec![Item::Tx(good.clone())]);
    w.close_epoch();
    block(w, "the same payment two epochs later", "C3", vec![Item::Tx(good)]);
    let old = &plan.made[0].note;
    w.mine(vec![Item::Others(vec![old.cm()])]);
    assert!(Note { e0: 5, ..old.clone() }.nf(5) != old.nf(5));
    println!("a commitment published again two epochs later is accepted, and its nullifiers are new");
}

pub fn main(mode: Mode) {
    let mut after = honest::run(mode, false);
    builders(&after.world);
    readers(&after);
    forged_history(&mut after);
    let (plan, stamp) = payers(&mut after);
    crate::forged::run(&mut after.world);
    blocks(&mut after, &plan, &stamp);
    println!("edits, as [refused, same output, another output that the table gives, refused though the table allows it]");
    for (circuit, t) in crate::edits::run(&after.world.prover, 100) {
        println!(
            "{circuit}: other step {:?}, switches {:?}, witness words {:?}, headers {:?}, hidden choices {:?}",
            t[0].0, t[1].0, t[2].0, t[3].0, t[4].0
        );
    }
    let sites = crate::edits::SITES.lock().unwrap();
    println!("conditions in the code: {}, of which {} were alone in refusing a false statement", sites[0].len(), sites[1].len());
    for s in sites[0].difference(&sites[1]) {
        eprintln!("{}:{}", s.0, s.1);
    }
}
