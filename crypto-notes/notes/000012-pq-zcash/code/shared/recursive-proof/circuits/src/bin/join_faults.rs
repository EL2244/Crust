//! join_faults DIR: false Serve, Join and Derive steps (notes/sets/absence-proof-merging.md). Each witness states something false and
//! is otherwise consistent. The prover must stop on it, and the proof that it makes when forced to go on must be refused.
use circuits::host::{setting, System};
use inner::EpochTree;
use ledger::cache::{hs, Fact};
use ledger::chain::Anchor;
use ledger::join::*;
use ledger::net::tag;
use ledger::witness::{Vars, Witness};
use ledger::{Rng, W, Z};
use prover::node::{App, Inputs, Object, Provers};

fn glue(w: &mut Witness) -> &mut Vars {
    &mut w.parts[0].1
}

/// The number of the circuit's constraints that the step's table breaks.
fn broken(s: &System, children: &[&Object], wit: &Witness) -> usize {
    let (p, id) = (&s.proofs, wit.id as u64);
    let coins = vec![1; p.frames.dims(p.frames.spec(id).iota).coins()];
    let inp = Inputs { key: p.key, children, root: wit.out, trapdoor: None, coins: &coins };
    let (mut c, ports, _) = p.frames.witness(id, &inp, &mut *p.oracle());
    s.relations.filling(wit).fill(&mut c, &ports);
    p.narrow.iter().find(|x| x.circuit.id == id).unwrap().circuit.failures(&c.finish(id).0).len()
}

fn main() {
    let dir = &std::env::args().nth(1).unwrap();
    let (net, frames) = setting(dir);
    let (net, mut system, mut rng) = (&net, System::load(&net, dir, frames), Rng::seeded(7));
    // Twelve epochs. The note with key `spent` was spent in epoch 9. The other chain has the same words without its nullifier.
    let (keys, spent): ([W; 2], W) = ([rng.word(), rng.word()], rng.word());
    let words: Vec<Vec<W>> = (0..12).map(|_| (0..200).map(|_| rng.word()).collect()).collect();
    let trees = |with: bool| {
        let mut t: Vec<EpochTree> = vec![];
        for (e, w) in words.iter().enumerate() {
            let more = (with && e == 9).then(|| net.fin(&spent, 9));
            t.push(EpochTree::new(
                &net.chid,
                e as u64,
                w.iter().copied().chain(more).collect(),
                t.last().map_or(Z, |x| x.record),
            ));
        }
        t
    };
    let (epochs, other) = (trees(true), trees(false));
    let mut anchor = |e: usize| Anchor::new(net, e as u64, rng.word(), epochs[e - 1].record, rng.word());
    let (a, early) = (anchor(12), anchor(8));
    let values = |k: &W, lo, te| (lo..te).map(|e| net.fin(k, e)).collect::<Vec<W>>();
    let list = |k: &W, lo, te| digest(net, Z, &values(k, lo, te));
    let part = |k: &W, l, lo| Part { l, lo, before: list(k, l, lo), values: values(k, lo, 12) };
    let segment = |k: &W, lo, te| Fact { lo, te, key: list(k, lo, te), service: true };
    let unspent = |k: &W, lo, te| Fact { lo, te, key: *k, service: false };
    let page = |l: &[Slot]| -> [Slot; 8] { std::array::from_fn(|i| l.get(i).copied().unwrap_or(Slot::Drop)) };
    let lane = |start, steps, fold| Lane { start, steps, fold, write: true };
    let restate = |(mut w, mut s): (Witness, Store), i: usize, leaf: W| {
        s.leaves[i] = leaf;
        w.out = s.word(net);
        w
    };

    // True caches. served: segments from 8, 10 and 11, and a link from 6 at 8. own: unspent facts. promised: promises.
    let prove = |s: &System, kids: &[&Object], x: (Witness, Store)| (s.step(kids, &x.0).unwrap(), x.1);
    let parts = [part(&keys[0], 8, 8), part(&keys[1], 10, 10), part(&keys[0], 6, 8), part(&keys[1], 11, 11)];
    let serving = || serve(net, a.word, &[], &a, &parts, &epochs).unwrap();
    let served = prove(&system, &[], serving());
    let old = |at: &Anchor, l: &[(W, u64)]| hs(net, at.word, &[], at, l, &epochs).map(|(w, c)| (w, Store::of(net, &c))).unwrap();
    let own = prove(&system, &[], old(&a, &[(keys[0], 4), (keys[1], 4), (keys[0], 10)]));
    let before = prove(&system, &[], old(&early, &[(keys[0], 4), (keys[1], 4)]));
    let vows = [lane(Promise::fresh(8, 8, keys[0], Z), 4, false), lane(Promise::fresh(8, 8, spent, Z), 4, false)];
    let (w, s, p) = derive(net, &own.1, &vows);
    let promised = prove(&system, &[&own.0], (w, s));
    // A cache at early with facts that end at 8: segments from 4 and from 6, which a Join at anchor a would have carried up.
    let at8 = |l: u64| Part { l, lo: l, before: Z, values: values(&keys[0], l, 8) };
    let low = prove(&system, &[], serve(net, early.word, &[], &early, &[at8(4), at8(6)], &epochs).unwrap());
    let lift = [(early, (0..net.span_depth()).map(|_| (false, rng.word())).collect::<ledger::Path>())];
    let high = Anchor::new(net, 12, a.rt, a.hist, net.climb(tag::SPAN, early.word, &lift[0].1));
    let steps = [(high, lift[0].1.clone())];
    let lifting = || serve(net, early.word, &steps, &high, &parts, &epochs).unwrap();
    let lifted = prove(&system, &[], lifting());

    let mut cases: Vec<(&str, bool, Vec<&Object>, Witness)> = vec![];
    let joined = |new: &Store, old: &Store, l: &[Slot]| join(net, new, old, &page(l)).unwrap();
    let bind = |i: usize, k: &W| Slot::Bind(p[i].premise(net), unspent(k, 8, 12).word(net));
    let merge = |k: usize, lo| Slot::Unite(segment(&keys[0], 4, 8), segment(&keys[k], lo, 12));
    let extend = segment(&keys[0], 6, 12).word(net);
    cases.push(("Serve, with a lift", true, vec![], lifting().0));
    cases.push((
        "Join: merge and extend",
        true,
        vec![&lifted.0, &low.0],
        joined(&lifted.1, &low.1, &[merge(0, 8), Slot::Extend(extend)]).0,
    ));
    cases.push(("Join: bind", true, vec![&served.0, &promised.0], joined(&served.1, &promised.1, &[bind(0, &keys[0])]).0));
    let folding = |k: W, x, t| [lane(Promise::fresh(4, 4, keys[0], Z), 4, false), lane(Promise::fresh(x, t, k, Z), 2, true)];
    cases.push(("Derive, with a fold", true, vec![&own.0], derive(net, &own.1, &folding(keys[0], 8, 8)).0));

    // Serve
    let stolen = || serve(net, a.word, &[], &a, &[part(&spent, 8, 8)], &other).unwrap();
    cases.push(("Serve: a spent note's value, with paths in trees that lack it", false, vec![], stolen().0));
    let near = |side: u64| {
        let (mut w, g) = (stolen().0, values(&spent, 8, 12));
        let read = |i: usize| {
            let (t, mut x) = (&epochs[11 - i], g[3 - i]);
            t.read(&x).unwrap_or_else(|| {
                x[0] = x[0].wrapping_add(side);
                t.read(&x).unwrap()
            })
        };
        w.inner.as_mut().unwrap().reads[0] = (0..4).map(read).collect();
        w
    };
    let forged = near(1);
    cases.push(("Serve: the same, with the gap on one side of it in the true tree", false, vec![], forged.clone()));
    cases.push(("Serve: the same, with the gap on the other side", false, vec![], near(u64::MAX)));
    let short = Part { l: 8, lo: 8, before: Z, values: values(&spent, 10, 12) };
    cases.push((
        "Serve: a run that stops two epochs early",
        false,
        vec![],
        serve(net, a.word, &[], &a, &[short], &epochs).unwrap().0,
    ));
    let mut w = restate(serving(), 2, extend);
    glue(&mut w).b(13 + 24, false);
    cases.push(("Serve: a link written as a segment from the earlier start", false, vec![], w));
    cases.push(("Serve: a leaf for another list", false, vec![], restate(serving(), 0, segment(&spent, 8, 12).word(net))));
    cases.push((
        "Serve: a leaf in a slot that is not in use",
        false,
        vec![],
        restate(serving(), 7, unspent(&spent, 0, 12).word(net)),
    ));
    cases.push((
        "Serve: an earlier anchor with no lift",
        false,
        vec![],
        serve(net, early.word, &[], &a, &parts, &epochs).unwrap().0,
    ));
    let mut bent = steps.clone();
    bent[0].1[3].1[0] ^= 1;
    cases.push((
        "Serve: a lift along a false path",
        false,
        vec![],
        serve(net, early.word, &bent, &high, &parts, &epochs).unwrap().0,
    ));

    // Join
    cases.push(("Join: a merge across a gap", false, vec![&lifted.0, &low.0], joined(&lifted.1, &low.1, &[merge(1, 10)]).0));
    let risen = prove(&system, &[&lifted.0, &before.0], joined(&lifted.1, &before.1, &[Slot::Keep, Slot::Keep]));
    let fresh = prove(
        &system,
        &[],
        hs(net, high.word, &[], &high, &[(keys[0], 8), (keys[0], 10)], &epochs).map(|(w, c)| (w, Store::of(net, &c))).unwrap(),
    );
    let unite = |k: usize, lo| Slot::Unite(unspent(&keys[k], 4, 8), unspent(&keys[0], lo, 12));
    let both = vec![&fresh.0, &risen.0];
    cases.push(("Join: append", true, both.clone(), joined(&fresh.1, &risen.1, &[unite(0, 8)]).0));
    cases.push(("Join: an append across a gap", false, both.clone(), joined(&fresh.1, &risen.1, &[unite(0, 10)]).0));
    cases.push((
        "Join: an append of another key's fact",
        false,
        both.clone(),
        joined(&fresh.1, &risen.1, &[Slot::Drop, unite(1, 8)]).0,
    ));
    let wider = Slot::Unite(unspent(&keys[0], 0, 8), unspent(&keys[0], 8, 12));
    cases.push(("Join: an append that misreads the old leaf", false, both.clone(), joined(&fresh.1, &risen.1, &[wider]).0));
    let kind = Slot::Unite(segment(&keys[0], 4, 8), unspent(&keys[0], 8, 12));
    let carried = prove(&system, &[&lifted.0, &low.0], joined(&lifted.1, &low.1, &[Slot::Keep, Slot::Keep]));
    cases.push((
        "Join: a segment merged with an unspent fact",
        false,
        vec![&fresh.0, &carried.0],
        joined(&fresh.1, &carried.1, &[kind]).0,
    ));
    // A made-up leaf in a child: with the child's true opening, and with a false one.
    let with = |s: &Store, i: usize, leaf: W| {
        let mut t = s.clone();
        t.leaves[i] = leaf;
        t
    };
    let (lie, root) = (unspent(&spent, 0, 12).word(net), |s: &Store| net.root(tag::PAGE, 8, &s.leaves));
    let kids = vec![&served.0, &own.0];
    let taken = joined(&with(&served.1, 5, lie), &own.1, &[Slot::Take(lie)]).0;
    cases.push(("Join: a leaf taken from a cache other than the new child", false, kids.clone(), taken.clone()));
    let mut w = taken;
    glue(&mut w).w(3, root(&served.1));
    cases.push(("Join: a leaf taken along a false path", false, kids.clone(), w));
    let kept = joined(&served.1, &with(&own.1, 5, lie), &[Slot::Keep; 8]).0;
    cases.push(("Join: a leaf kept from a cache other than the old child", false, kids.clone(), kept.clone()));
    let mut w = kept;
    glue(&mut w).w(6, root(&own.1));
    cases.push(("Join: a leaf kept from a page that the old child lacks", false, kids.clone(), w));
    cases.push((
        "Join: anchors that do not meet",
        false,
        vec![&served.0, &before.0],
        joined(&served.1, &before.1, &[Slot::Keep]).0,
    ));
    let mut w = joined(&lifted.1, &with(&low.1, 0, low.1.leaves[1]), &[Slot::Extend(extend), Slot::Keep]);
    glue(&mut w.0).w(20, low.1.leaves[0]);
    glue(&mut w.0).w(6, root(&low.1));
    cases.push(("Join: a link applied to another segment", false, vec![&lifted.0, &low.0], w.0));
    let other_vow = Slot::Bind(p[0].premise(net), unspent(&spent, 8, 12).word(net));
    let kids = vec![&served.0, &promised.0];
    cases.push((
        "Join: a promise bound to another list's segment",
        false,
        kids.clone(),
        joined(&served.1, &promised.1, &[Slot::Drop, other_vow]).0,
    ));
    let mut w = joined(&with(&served.1, 0, p[1].premise(net)), &promised.1, &[Slot::Drop, bind(1, &spent)]).0;
    glue(&mut w).w(3, root(&served.1));
    glue(&mut w).b(20 + 16 + 1, false);
    cases.push(("Join: a promise bound without reading the new child", false, kids, w));

    // Derive
    let kid = vec![&own.0];
    let derived = |l: &[Lane]| derive(net, &own.1, l);
    let ahead = Promise { lo: 4, ..Promise::fresh(8, 8, spent, Z) };
    cases.push((
        "Derive: a load that claims earlier epochs without a leaf",
        false,
        kid.clone(),
        derived(&[lane(ahead, 2, false)]).0,
    ));
    let mut w = derived(&[lane(ahead, 2, false)]).0;
    glue(&mut w).b(21, true);
    cases.push(("Derive: a load from a leaf that the page lacks", false, kid.clone(), w));
    cases.push((
        "Derive: a list that starts after the load",
        false,
        kid.clone(),
        derived(&[lane(Promise::fresh(9, 8, spent, Z), 2, false)]).0,
    ));
    cases.push(("Derive: a fold of two keys", false, kid.clone(), derived(&folding(spent, 8, 8)).0));
    let (w, s, q) = derived(&folding(keys[0], 10, 10));
    cases.push(("Derive: a fold across a gap", true, kid.clone(), w.clone()));
    cases.push((
        "Derive: the same, keeping the earlier start",
        false,
        kid.clone(),
        restate((w, s), 1, Promise { lo: 4, ..q[1] }.word(net)),
    ));
    let (mut w, s, q) = derived(&[lane(Promise::fresh(8, 8, Z, Z), 2, false)]);
    let unset = Promise { x: 0, list: implies(net, Z, q[0].premise(net)), ..q[0] };
    glue(&mut w).b(23, true);
    cases.push(("Derive: a fold in the first lane", false, kid.clone(), restate((w, s), 0, unset.word(net))));
    let (w, s, q) = derived(&[lane(Promise::fresh(8, 8, spent, Z), 4, false)]);
    let skipped = digest(net, Z, &[values(&spent, 8, 9), values(&spent, 10, 12)].concat());
    cases.push((
        "Derive: a promise whose list skips a value",
        false,
        kid.clone(),
        restate((w, s), 0, Promise { list: skipped, ..q[0] }.word(net)),
    ));

    let mut wrong = 0;
    for (name, truth, kids, wit) in &cases {
        let stops = system.step(kids, wit).is_err();
        let broken = broken(&system, kids, wit);
        let forced = system.forced(kids, wit);
        let taken = system.proofs.check(&forced);
        wrong += (stops == *truth || taken != *truth) as usize;
        println!(
            "{}{name}: {broken} broken, prover {}, forced proof {}",
            if *truth { "(true) " } else { "" },
            ["goes on", "stops"][stops as usize],
            ["refused", "accepted"][taken as usize]
        );
    }
    // The forged segment, carried on: the bind itself is a true step, on a child that is not.
    let (bad, store) = (system.forced(&[], &forged), stolen().1);
    let parent = system.forced(&[&bad, &promised.0], &joined(&store, &promised.1, &[Slot::Drop, bind(1, &spent)]).0);
    let taken = system.proofs.check(&parent);
    println!(
        "Join: the spent note's promise bound to the forged segment: forced proof {}",
        ["refused", "accepted"][taken as usize]
    );
    println!("{} cases, {} with the wrong verdict", cases.len() + 1, wrong + taken as usize);
}
