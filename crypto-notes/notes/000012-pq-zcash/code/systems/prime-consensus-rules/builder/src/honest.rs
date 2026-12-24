//! Honest runs on the toy chain, with their step counts.

use crate::builder;
use crate::chain::Item;
use crate::names::*;
use crate::prover::{Mode, Object};
use crate::schedule;
use crate::steps::{Step, STEPS};
use crate::tables::*;
use crate::toy::*;
use crate::wallet::*;
use prime_rows::large::Kw;

/// What the honest run leaves for the tests of false statements.
pub struct After {
    pub world: World,
    pub history: History,
    /// A note of epoch 0 spent in epoch 0, one that is unspent, and two of the running epoch.
    pub spent: Owned,
    pub unspent: Owned,
    pub young: [Owned; 2],
}

fn one(x: Dg) -> List {
    List::new(vec![x])
}

/// A payment whose inputs include children or words of a Bag.
fn pay(
    w: &mut World,
    name: &'static str,
    kids: &[&Object],
    inputs: [Hd; 3],
    notes: &[&Owned],
    s: Option<&(Object, Set)>,
) -> (Plan, Object) {
    let total: u64 = notes.iter().map(|n| n.note.v).sum();
    let mut plan = w.plan(notes, &[total - FEEMAX - 10, 10][..(4 - notes.len()).min(2)], w.chain.epoch());
    plan.locate(&w.chain, s.map(|s| &s.1));
    let anchor = s.map_or(hw(&inputs[0], 1), |s| hw(&s.0.header, 1));
    let (step, list) = plan.pay(0..plan.slots.len(), anchor, &List::default(), true);
    let bag = (kids[0].header[0] == BAG).then_some(kids[0].header);
    let bun = w.prover.small(name, kids, Step { inputs, bag, ..step });
    let stamp = w.approve(&plan, &bun, &list);
    (plan, stamp)
}

/// Forty outputs: large sums, and one long walk.
fn forty(w: &mut World) {
    let plan = w.plan(&[], &[7; 40], w.chain.epoch());
    let (p, a, empty) = (&w.prover, w.chain.anchor, List::default());
    let acts: Vec<(Object, List)> =
        (0..10).map(|i| plan.pay(4 * i..4 * i + 4, a, &empty, false)).map(|(s, l)| (p.small("Pay", &[], s), l)).collect();
    let sum = |circuit, x: &(Object, List), y: &(Object, List)| {
        let all = List::new([x.1.members(), y.1.members()].concat());
        (
            p.step(
                circuit,
                "ActSum",
                &[&x.0, &y.0],
                Step { left: [x.1.clone(), y.1.clone()], right: [all.clone(), List::default()], ..Default::default() },
            ),
            all,
        )
    };
    let halves = [&acts[..5], &acts[5..]].map(|h| builder::balanced(h, &|x, y| sum("p", x, y)));
    let act = sum("ga", &halves[0], &halves[1]);
    let claims = List::new(plan.body().claims(plan.fee.e));
    let step = Step {
        fee: plan.fee.clone(),
        left: [act.1, empty.clone()],
        right: [claims.clone(), empty.clone()],
        ..Default::default()
    };
    let bun = p.step("ga", "FeeJoin", &[&act.0], step);
    w.report("40 outputs, before approval");
    let approval = plan.approval(&w.alice);
    let (signed, avk) = (w.alice.sign(p, &[0], &approval), w.alice.policy.avk);
    let root = |l: &prime_rows::auth::Link| {
        let word = hx(["rk", "fcw"][l.kind as usize], &[&l.x, &hx("ak", &[&avk, &l.beta])]);
        hx(["au", "af"][l.kind as usize], &[&word, &approval.m])
    };
    let roots = List { words: approval.links.iter().map(root).collect(), depth: prime_rows::circuits::WALK };
    let walk = Kw {
        h: signed.header,
        q: [avk, approval.m, approval.top],
        p1: 1,
        done: 1,
        links: approval.links.clone(),
        ..Default::default()
    };
    let walked =
        p.run("wk", &[&signed], &walk, hd(AUTHS, [0; 3], [Z, Z, roots.name(ACT), Z, hw(&signed.header, 4)]), false).unwrap();
    let all = plan.body().roots(&approval.m, plan.fee.e);
    let bun =
        p.step("ga", "AuthJoin", &[&bun, &walked], Step { left: [claims, roots], right: [all, empty], ..Default::default() });
    let stamp = p.release("Close", &[&bun], Step::default());
    w.report("40 outputs, after approval");
    let tx = w.tx(&plan, &stamp);
    w.mine(vec![Item::Tx(tx)]);
}

pub fn run(mode: Mode, loud: bool) -> After {
    let mut w = World::new(mode, loud);
    let first = w.deposit(&[500, 400, 300, 200]);
    w.report("deposit of four outputs, with its block proof");
    let second = w.deposit(&[100; 15]);
    w.report("deposit of 15 outputs, with its block proof");
    let s = w.stretch();
    w.report("a Stretch over six stamps");
    let (plan, stamp) = w.pay_new(&first.made[0], &second.made[0], &[350, 220], &s);
    w.report("payment from new notes");
    let tx = w.tx(&plan, &stamp);
    w.mine(vec![Item::Tx(tx)]);
    w.prover.take_steps();
    forty(&mut w);
    for sizes in [&[8190, 3000][..], &[6000], &[8190, 500]] {
        w.others(sizes);
    }
    w.close_epoch();
    w.prover.take_steps();
    let direct = w.index(0, schedule::Plan::DIRECT);
    w.report(&format!("index of 26,076 words in {} banks, in the builders' shape", direct.banks.len()));
    let imported = w.index(0, schedule::Plan::IMPORTED);
    w.report(&format!("the same in {} banks, in the large shape by imports", imported.banks.len()));
    w.close_epoch();
    w.others(&[30, 20]);
    w.others(&[25, 40]);
    w.close_epoch();
    let [a, b] = index_by_rows(&mut w, 2).map(|x| x.0);
    let pair = w.prover.small("BankPair", &[&a, &b], Step::default());
    let tree = w.prover.small("TreeJoin", &[&pair, &pair], Step::default());
    let pair = w.prover.small("PairJoin", &[&tree, &tree], Step::default());
    assert!(
        w.prover.small("TreeJoin", &[&pair, &pair], Step::default()).header
            == w.prover.small("Raise", &[&tree], Step::default()).header
    );
    w.report("index of four small stamps, step by step");
    let history = w.history(vec![direct]);
    w.report("index of an empty epoch and a small one, and a Range");

    let (e, entry) = (w.chain.epoch(), w.chain.anchor);
    let live = |w: &World, n: &Owned| history.live(&w.prover, &n.note, e);
    let (a, b) = (&first.made[1], &plan.made[0]);
    let (la, lb) = (live(&w, a), live(&w, b));
    let old = pay(&mut w, "PayLL", &[&la, &lb], [la.header, lb.header, NO], &[a, b], None);
    w.report("payment from two notes aged 3 epochs");
    let (rows, secret) = live_by_rows(&w, &history, &first.made[2].note);
    assert!(rows.header == live(&w, &first.made[2]).header);
    let shared = pay_by_rows(&mut w, &first.made[2], &rows, &secret);
    w.report("a note synced in every way and spent, step by step, with two accounts");
    let words: Vec<Dg> = (1..e).map(|x| second.made[1].note.nf(x)).collect();
    let served = serve(&w, &history, 1, &words);
    assert!(hw(&served.header, 1) == entry && hw(&served.header, 2) == sequence(1, &words));
    w.report("a service reads two epochs in two steps");
    let (merged, list) = gather(&w, "p", (&old.1, &one(old.0.word())), (&shared.1, &one(shared.0.word())));
    let large = gather(&w, "ga", (&merged, &list), (&old.1, &one(old.0.word())));
    let dropped = Step { left: [large.1, List::default()], right: [list.clone(), one(old.0.word())], ..Default::default() };
    assert!(w.prover.step("ga", "Gather1", &[&large.0], dropped).header == merged.header);
    assert!(cut(&w, &merged, &list, &[old.0.word()]).header == old.1.header);
    let masked = w.prover.release("IdStamp", &[&merged], Step::default());
    mine_with_guest(&mut w, &old.0, &shared.0, &masked);
    let empty = empty_bundle(&mut w);
    let tx = w.tx(&empty.0, &empty.1);
    w.mine(vec![Item::Tx(tx)]);
    w.report("merges, cuts and a bundle without actions");

    // old and new notes together, and lifts
    let fresh = w.deposit(&[90, 80, 70, 60]);
    let s = w.stretch();
    w.prover.take_steps();
    let lc = live(&w, &second.made[2]);
    let mixed = pay(&mut w, "PayLS", &[&lc, &s.0], [lc.header, NO, s.0.header], &[&second.made[2], &fresh.made[0]], Some(&s));
    w.report("payment from a note aged 3 epochs and a new note");
    let (ld, le) = (live(&w, &second.made[3]), live(&w, &second.made[4]));
    let bag = w.prover.small("Bag2", &[&ld, &le], Step { picks: [1, 6, 0, 0, 0], ..Default::default() });
    let bag = w.prover.small("Bag1", &[&bag], Step { picks: [2, 1, 0, 0, 0], ..Default::default() });
    let notes = [&second.made[3], &second.made[4], &fresh.made[1]];
    let three = pay(&mut w, "PayLLS", &[&bag, &s.0], [ld.header, le.header, s.0.header], &notes, Some(&s));
    let lf = live(&w, &second.made[5]);
    let alone = pay(&mut w, "PayL", &[&lf], [lf.header, NO, NO], &[&second.made[5]], None);
    let none = Step::default;
    let lifted = w.prover.small("StampExtend", &[&alone.1, &s.0], none());
    let ticks = || Step { epoch: e, words: w.chain.ticks_of(e).iter().map(|t| t.list.name(TG)).collect(), ..none() };
    assert!(w.prover.small("TickStamp", &[&alone.1], ticks()).header == lifted.header);
    assert!(w.prover.small("TickLive", &[&lf], ticks()).header == w.prover.small("LiveShift", &[&lf, &s.0], none()).header);
    let stacked =
        w.prover.small("StackStamp", &[&mixed.1, &three.1], Step { left: [one(mixed.0.word()), one(three.0.word())], ..none() });
    let apart = List { words: [vec![mixed.0.word()], vec![Z; CH - 1], vec![three.0.word()]].concat(), depth: 1 };
    let higher = w.prover.small("StackStamp", &[&lifted, &stacked], Step { left: [one(alone.0.word()), apart], ..none() });
    assert!(higher.header[0] == STAMP);
    let (two, list) = gather(&w, "p", (&mixed.1, &one(mixed.0.word())), (&three.1, &one(three.0.word())));
    let all = List::canonical([list.members(), vec![alone.0.word()]].concat());
    let bag = w.prover.small("Bag2", &[&two, &alone.1], Step { picks: [1, 6, 0, 0, 0], ..none() });
    let step = Step { bag: Some(bag.header), inputs: [two.header, alone.1.header, s.0.header], ..none() };
    let fused = Step { left: [list.clone(), one(alone.0.word())], right: [all, List::default()], ..step };
    let fused = w.prover.release("LiftGather", &[&bag, &s.0], fused);
    assert!(fused.header == gather(&w, "p", (&two, &list), (&lifted, &one(alone.0.word()))).0.header);
    let tx = mixed.0.stamped(w.prover.wrap(&fused), &[&three.0, &alone.0]);
    w.mine(vec![Item::Tx(tx), Item::Tx(three.0.tx.clone()), Item::Tx(alone.0.tx.clone())]);
    chained(&mut w, &history, &second.made[6..9], &fresh.made[2]);
    w.report("Bags, lifts and longer payments");

    let young = w.deposit(&[50, 40]);
    let ran = w.prover.ran.borrow().keys().map(|k| k.1).collect::<Vec<_>>();
    let missed: Vec<_> = STEPS.iter().map(|s| s.0).filter(|n| !ran.contains(n)).collect();
    assert!(missed.is_empty() || !crate::circuits::own_shape(), "steps that did not run: {missed:?}");
    if loud {
        println!("all {} steps of the table ran; shielded value {}", STEPS.len(), w.chain.pool);
    }
    let (spent, unspent) = (first.made[0].clone(), first.made[3].clone());
    After { world: w, history, spent, unspent, young: [young.made[0].clone(), young.made[1].clone()] }
}

/// One payment in several fused steps: an Act from an old note, lifted, and extended by old and new notes.
fn chained(w: &mut World, h: &History, old: &[Owned], new: &Owned) {
    let (e, s) = (w.chain.epoch(), w.stretch());
    let mut plan = w.plan(&[&old[0], &old[1], &old[2], new], &[330], e);
    plan.locate(&w.chain, Some(&s.1));
    let (p, end) = (&w.prover, hw(&s.0.header, 1));
    let live: Vec<Object> = old.iter().map(|n| h.live(p, &n.note, e)).collect();
    let entry = hw(&live[0].header, 1);
    // a child Live on the right feeds the second slot
    let second = |(mut step, list): (Step, List)| {
        step.slots.swap(0, 1);
        let mut words = list.words;
        words.swap(0, 1);
        (step, List::new(words))
    };
    let (step, list) = plan.pay(0..1, entry, &List::default(), false);
    let act = p.small("PayL", &[&live[0]], step);
    let (step, list) = second(plan.pay(1..2, entry, &list, false));
    let act = p.small("PayAL", &[&act, &live[1]], step);
    let ticks = Step { epoch: e, words: w.chain.ticks_of(e).iter().map(|t| t.list.name(TG)).collect(), ..Default::default() };
    let ticked = p.small("TickAct", &[&act], ticks);
    p.small("StackAct", &[&act, &act], Step { left: [list.clone(), list.clone()], ..Default::default() });
    let act = p.small("ActExtend", &[&act, &s.0], Step::default());
    assert!(act.header == ticked.header);
    let bag = p.small("Bag2", &[&act, &live[2]], Step { picks: [1, 6, 0, 0, 0], ..Default::default() });
    let (step, list) = second(plan.pay(2..3, end, &list, false));
    let act = p.small(
        "PayALS",
        &[&bag, &s.0],
        Step { bag: Some(bag.header), inputs: [act.header, live[2].header, s.0.header], ..step },
    );
    let (step, list) = plan.pay(3..5, end, &list, true);
    let bun = p.small("PayAS", &[&act, &s.0], Step { inputs: [act.header, NO, s.0.header], ..step });
    w.others(&[5]);
    let next = builder::stretch(&w.prover, &w.chain.ticks_of(e).into_iter().rev().take(1).collect::<Vec<_>>());
    let tick = Step { epoch: e, words: vec![w.chain.ticks.last().unwrap().list.name(TG)], ..Default::default() };
    let ticked = w.prover.small("TickBun", &[&bun], tick);
    let bun = w.prover.small("BunExtend", &[&bun, &next.0], Step::default());
    assert!(bun.header == ticked.header);
    let tx = w.tx(&plan, &w.approve(&plan, &bun, &list));
    w.mine(vec![Item::Tx(tx)]);
}

pub fn main(mode: Mode) {
    let after = run(mode, true);
    for (k, v) in after.world.prover.tally.borrow_mut().iter_mut().filter(|_| mode == Mode::Proofs) {
        v.1.sort_by(f64::total_cmp);
        println!("# {k}: median {:.2} s, least {:.2} s, of {} steps", v.1[v.1.len() / 2], v.1[0], v.1.len());
    }
}
