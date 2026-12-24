//! Edited witnesses and headers. Whatever a circuit accepts, the tables must give too.

use crate::mux::{Loose, CHOICES, FAILED, OTHERWISE, TESTED, UNWIRED};
use crate::names::*;
use crate::prover::{Prover, Relations};
use crate::steps::{Epoch, Input, Step, Use, STEPS};
use prime_rows::gadgets::S;
use rayon::prelude::*;
use std::collections::BTreeSet;
use std::sync::Mutex;

type Words<'a> = Vec<&'a mut u64>;

fn path(up: &mut Up) -> Words<'_> {
    up.iter_mut().flat_map(|s| [&mut s.0, &mut s.1[2]]).collect()
}

fn member(m: &mut Mem) -> Words<'_> {
    m.ch.iter_mut().map(|x| &mut x[1]).chain(path(&mut m.up)).chain(path(&mut m.jn)).collect()
}

fn note(n: &mut Note) -> Words<'_> {
    vec![&mut n.ak[0], &mut n.nk[1], &mut n.rcm[2], &mut n.psi[3], &mut n.v, &mut n.e0]
}

fn cell(c: &mut Cell) -> Words<'_> {
    c.words.iter_mut().map(|x| &mut x[0]).chain(path(&mut c.up)).collect()
}

fn epoch(y: &mut Epoch) -> Words<'_> {
    let levels = y.levels.iter_mut().flat_map(|l| l.0.iter_mut().map(|x| &mut x[3]));
    y.tree
        .iter_mut()
        .chain(&mut y.bank)
        .chain(levels)
        .chain(path(&mut y.up))
        .chain(cell(&mut y.cell))
        .chain(&mut y.word)
        .collect()
}

/// The 64-bit words of a witness, the inputs' headers apart.
fn words(w: &mut Step) -> Words<'_> {
    let (o, f, k) = (&mut w.output, &mut w.fee, &mut w.walk);
    let mut v: Words = vec![
        &mut w.anchor[0],
        &mut w.epoch,
        &mut w.word[3],
        &mut w.r0[1],
        &mut o.v,
        &mut f.feemax,
        &mut f.fee,
        &mut f.vbal,
        &mut f.e,
        &mut k.seat,
    ];
    v.extend(
        [&mut o.theta, &mut o.rcm, &mut o.pk, &mut o.au, &mut f.pk, &mut f.rcm, &mut f.au, &mut k.avk, &mut k.m, &mut k.top]
            .map(|x| &mut x[1]),
    );
    v.extend(k.links.iter_mut().flat_map(|l| [&mut l.kind, &mut l.below[0], &mut l.x[1], &mut l.beta[2]]));
    v.extend(w.left.iter_mut().chain(&mut w.right).flat_map(|l| &mut l.words).chain(&mut w.words).map(|x| &mut x[3]));
    v.extend(w.cells.0.iter_mut().flatten().map(|x| &mut x[2]));
    v.extend(w.header.iter_mut().chain(w.levels.iter_mut().flat_map(|l| l.0.iter_mut().map(|x| &mut x[0]))));
    v.extend(path(&mut w.up).into_iter().chain(member(&mut w.member)).chain(cell(&mut w.cell)).chain(note(&mut w.note)));
    for s in &mut w.slots {
        v.extend(note(&mut s.note).into_iter().chain([&mut s.pk[0], &mut s.theta[0], &mut s.before[0]]));
        v.extend(member(&mut s.born).into_iter().chain(member(&mut s.lift)));
    }
    v.extend(w.read.epochs.iter_mut().chain([&mut w.read.birth]).flat_map(epoch));
    v
}

/// Edits of switches, counts, bounds and lengths.
fn switches(w: &Step) -> Vec<Step> {
    let mut edits: Vec<Box<dyn Fn(&mut Step)>> = vec![
        Box::new(|w| w.sides[0] ^= true),
        Box::new(|w| w.sides[1] ^= true),
        Box::new(|w| w.stamps = (w.stamps + 1) % 3),
        Box::new(|w| w.stamps = (w.stamps + 2) % 3),
        Box::new(|w| w.moves += 1),
        Box::new(|w| w.moves = w.moves.saturating_sub(1)),
        Box::new(|w| w.with_fee ^= true),
        Box::new(|w| w.walk.resumed ^= true),
        Box::new(|w| _ = w.walk.links.pop()),
        Box::new(|w| w.read.cross ^= true),
        Box::new(|w| w.read.into_bag ^= true),
        Box::new(|w| w.read.epochs.reverse()),
        Box::new(|w| w.read.epochs.truncate(1)),
        Box::new(|w| w.read.epochs.extend(w.read.epochs.last().cloned())),
        Box::new(|w| w.left.swap(0, 1)),
        Box::new(|w| w.right.swap(0, 1)),
        Box::new(|w| w.cells.0.reverse()),
        Box::new(|w| w.words.push(nw(1))),
        Box::new(|w| _ = w.words.pop()),
        Box::new(|w| _ = w.up.pop()),
        Box::new(|w| w.member.at ^= 1),
        Box::new(|w| _ = w.member.up.pop()),
        Box::new(|w| _ = w.member.jn.pop()),
        Box::new(|w| (w.epoch, w.fee.e, w.note.e0) = (ELAST + 1, ELAST + 1, ELAST + 1)),
        Box::new(|w| (w.output.v, w.note.v) = (MAXV + 1, MAXV + 1)),
        Box::new(|w| (w.r0, w.word) = (Z, Z)),
        Box::new(|w| w.word = eps(TG)),
        Box::new(|w| w.fee.fee = w.fee.feemax + 1),
        Box::new(|w| (w.fee.feemax, w.fee.vbal) = (MAXV + 1, w.fee.vbal.wrapping_add(w.fee.feemax).wrapping_sub(MAXV + 1))),
        Box::new(|w| w.words.iter_mut().take(1).for_each(|x| *x = eps(TG))),
    ];
    for i in 0..2 {
        edits.push(Box::new(move |w| w.left[i].depth = DL.min(w.left[i].depth + 1)));
        edits.push(Box::new(move |w| w.right[i].depth = DL.min(w.right[i].depth + 1)));
        edits.push(Box::new(move |w| w.right[i].depth = w.right[i].depth.saturating_sub(1)));
        edits.push(Box::new(move |w| _ = w.right[i].words.pop()));
        edits.push(Box::new(move |w| w.right[i].words.reverse()));
        edits.push(Box::new(move |w| {
            let moved = w.right[1 - i].words.pop();
            w.right[i].words.extend(moved);
        }));
        edits.push(Box::new(move |w| {
            let again = w.right[i].words.first().copied();
            w.right[i].words.extend(again);
        }));
    }
    for i in 0..5 {
        edits.push(Box::new(move |w| w.picks[i] = (w.picks[i] + 1) % 11));
        edits.push(Box::new(move |w| w.picks[i] = 7));
    }
    for i in 0..4 {
        for kind in [Use::Idle, Use::Spend, Use::Output] {
            edits.push(Box::new(move |w| w.slots[i].kind = kind));
        }
        edits.push(Box::new(move |w| w.slots[i].note.v = MAXV + 1));
        edits.push(Box::new(move |w| w.levels.iter_mut().skip(i).take(1).for_each(|l| l.1 = (l.1 + 1) % 4)));
    }
    let apply = |edit: &Box<dyn Fn(&mut Step)>| {
        let mut v = w.clone();
        edit(&mut v);
        v
    };
    edits.iter().map(apply).collect()
}

/// A child that claims another header: the edit is carried into its root, or into the Bag that holds it.
fn false_input(kids: &[Dg], w: &Step, i: usize, edit: &dyn Fn(&mut Hd)) -> (Vec<Dg>, Step) {
    let (mut kids, mut v) = (kids.to_vec(), w.clone());
    let old = hroot(&w.inputs[i]);
    edit(&mut v.inputs[i]);
    let new = hroot(&v.inputs[i]);
    if let Some(bag) = &mut v.bag {
        bag[4..].chunks_mut(4).filter(|x| **x == old).for_each(|x| x.copy_from_slice(&new));
        kids[0] = hroot(bag);
    }
    kids.iter_mut().filter(|k| **k == old).for_each(|k| *k = new);
    (kids, v)
}

/// Refused; accepted with the same output; accepted with another output; refused though the table allows it.
#[derive(Default, Clone, Copy)]
pub struct Tally(pub [usize; 4]);

/// The conditions that were tested, and those that were alone in refusing some false statement.
pub static SITES: Mutex<[BTreeSet<(&str, u32)>; 2]> = Mutex::new([BTreeSet::new(), BTreeSet::new()]);

/// Notes the condition that refused the last run, if there was only one.
pub fn alone() {
    let (failed, mut sites): (BTreeSet<_>, _) = (FAILED.take().into_iter().collect(), SITES.lock().unwrap());
    sites[0].extend(TESTED.take());
    sites[1].extend(failed.first().filter(|_| failed.len() == 1));
}

/// The class of the outcome, as a place in a tally.
fn judge(relations: &Relations, circuit: S, kids: &[Dg], w: &Step, honest: &Dg) -> usize {
    let table = crate::rules::output(w);
    let Some(root) = relations.root(circuit, kids, w) else {
        if table.is_none() {
            alone();
        }
        return 3 * table.is_some() as usize;
    };
    assert!(table.map(|h| hroot(&h)) == Some(root), "{circuit} accepts a {} that the table does not give", w.name);
    let bag = w.bag.filter(|b| b[0] == BAG && hroot(b) == kids[0]);
    for (h, asked) in w.inputs.iter().zip(STEPS.iter().find(|s| s.0 == w.name).unwrap().1) {
        let held = kids.contains(&hroot(h)) || bag.is_some_and(|b| b[4..].chunks(4).any(|x| x == hroot(h)));
        assert!(asked == Input::No || held, "{circuit} takes an input of {} from nowhere", w.name);
    }
    1 + (root != *honest) as usize
}

/// Makes each hidden choice of the prover otherwise. Only a free one may change the output.
/// Also unties, at each place in the code, one hash call from its wires, its tag or the block before it.
pub fn choices(relations: &Relations, circuit: S, kids: &[Dg], w: &Step, honest: &Dg) -> Vec<usize> {
    TESTED.take();
    relations.root(circuit, kids, w);
    let places = TESTED.take();
    let free = CHOICES.take();
    let jobs: Vec<(usize, usize)> = (0..free.len()).flat_map(|i| [(i, 1), (i, 5039)]).collect();
    let one = |job: &(usize, usize)| {
        OTHERWISE.set(Some(*job));
        let root = relations.root(circuit, kids, w);
        OTHERWISE.set(None);
        if root.is_none() && !free[job.0] {
            alone();
        }
        let class = root.map_or(0, |r| 1 + (r != *honest) as usize);
        assert!(class < 2 || free[job.0], "a hidden choice changes the output of {} in {circuit}", w.name);
        class
    };
    let unwired = |job: &((&'static str, u32), Loose)| {
        UNWIRED.set(Some((job.0, job.1, false)));
        let root = relations.root(circuit, kids, w);
        let reached = UNWIRED.take().unwrap().2;
        // a key that is wired into its call cannot be chosen, and the run is the honest one
        let kept = job.1 != Loose::Message && root == Some(*honest);
        assert!(!reached || root.is_none() || kept, "a hash call of {} in {circuit} is not tied to its wires", w.name);
        alone();
        reached.then_some(kept as usize)
    };
    let calls: Vec<_> = places.iter().flat_map(|p| [Loose::Message, Loose::Tag, Loose::Chain].map(|x| (*p, x))).collect();
    jobs.par_iter().map(one).chain(calls.par_iter().filter_map(unwired)).collect()
}

/// Edits of the inputs' headers.
fn false_inputs(kids: &[Dg], w: &Step) -> Vec<(Vec<Dg>, Step)> {
    let mut edits: Vec<Box<dyn Fn(&mut Hd)>> = vec![];
    for j in [0, 1, 2, 3, 4, 9, 14, 19, 20, 23] {
        edits.push(Box::new(move |h| h[j] ^= 1));
    }
    for (j, x) in
        [(1, ELAST), (1, ELAST + 1), (2, ELAST + 1), (3, ELAST + 1), (1, 20), (2, 20), (20, 20), (2, 32), (2, 33), (2, MAXV + 1)]
    {
        edits.push(Box::new(move |h| h[j] = x));
    }
    for ty in [ROUTED, HALVES, FLAT, BAG, STAMP, BUN] {
        edits.push(Box::new(move |h| h[0] = ty));
    }
    let mut all = vec![];
    for i in (0..3).filter(|i| w.inputs[*i] != [0; 24]) {
        all.extend(edits.iter().map(|edit| false_input(kids, w, i, edit)));
        let mut loose = w.clone();
        loose.inputs[i][5] ^= 1;
        all.push((kids.to_vec(), loose));
    }
    all
}

/// Edits the first run of each step in each circuit: another step, switches, nonzero witness words (at most "most"), headers.
pub fn run(prover: &Prover, most: usize) -> Vec<(S, [Tally; 5])> {
    let mut all: Vec<(S, [Tally; 5])> = vec![];
    let pool = rayon::ThreadPoolBuilder::new().stack_size(64 << 20).build().unwrap();
    for ((circuit, name), (kids, w)) in prover.ran.borrow().iter() {
        if all.last().is_none_or(|x| x.0 != *circuit) {
            all.push((circuit, Default::default()));
        }
        let mut kids = kids.clone();
        let filler = if prover.takes_null(circuit) { Z } else { kids.first().copied().unwrap_or(Z) };
        kids.resize(prover.program(circuit).kids, filler);
        let honest = hroot(&crate::rules::output(w).unwrap());
        let others = prover.program(circuit).steps.iter().filter(|s| *s != name).map(|s| Step { name: s, ..w.clone() });
        let used: Vec<usize> = words(&mut w.clone()).iter().enumerate().filter(|x| **x.1 != 0).map(|x| x.0).collect();
        let flip = |i: &usize| {
            let mut v = w.clone();
            *words(&mut v)[*i] ^= 1;
            v
        };
        let flips = used.iter().step_by(used.len().div_ceil(most).max(1)).map(flip);
        let same_kids = |v: Vec<Step>| v.into_iter().map(|v| (kids.clone(), v)).collect::<Vec<_>>();
        let jobs = [same_kids(others.collect()), same_kids(switches(w)), same_kids(flips.collect()), false_inputs(&kids, w)];
        let relations = &prover.relations;
        for (tally, jobs) in all.last_mut().unwrap().1.iter_mut().zip(jobs) {
            let classes: Vec<usize> =
                pool.install(|| jobs.par_iter().map(|j| judge(relations, circuit, &j.0, &j.1, &honest)).collect());
            classes.iter().for_each(|c| tally.0[*c] += 1);
        }
        for class in pool.install(|| choices(relations, circuit, &kids, w, &honest)) {
            all.last_mut().unwrap().1[4].0[class] += 1;
        }
    }
    all
}
