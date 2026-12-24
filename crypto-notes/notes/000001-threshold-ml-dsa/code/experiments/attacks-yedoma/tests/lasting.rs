//! A lasting wire that an open place reads.
#[path = "../../../seed-engine/tests/common/mod.rs"]
mod engine;
use attacks_yedoma::report;
use engine::{Moves, Play, Turn, batch, generated, honest, parties, terms};
use harness::Meter;
use harness::seed::Seeds;
use mldsa::ring;
use seed_engine::fq::{self, F};
use seed_engine::program::{Family, Form, Place, Plan, Program, Ring, Wire, members};
use seed_engine::run::Run;
use seed_engine::{Abort, wire};

const SEEDS: Seeds = Seeds::Fixed("plays");
const LANES: usize = 16;

/// A program and the steps of its callers.
struct Called<'a>(Plan, &'a (dyn Fn(usize, &mut Run) + Sync));

impl Play for Called<'_> {
    fn plan(&self) -> &Plan {
        &self.0
    }

    fn before(&self, me: usize, run: &mut Run) -> Result<(), Abort> {
        self.1(me, run);
        Ok(())
    }
}

/// A first batch makes a key K, a value x and the tag K x. A second batch keeps x again as y, and sends K y less the tag
/// at an open place, or at a loose place toward holder 0. The coordinator alone adds the shift to the reply for y, and
/// reads the next sum. It gives the passes and the values of K that stand in this sum, or in this sum plus the mask if
/// a judge adds it.
fn tested(n: usize, f: usize, open: bool, shift: u32, unmasked: bool) -> (usize, usize) {
    let (keys, all) = (generated(&mut Meter::new(n), &terms(n, f), SEEDS), (1 << n) - 1);
    let [mut one, mut two] = [0; 2].map(|_| Program::new(&keys[0].terms, parties(f, n, n)));
    let [key, x] = [0; 2].map(|_| one.source(Family::All, Ring::Residue, LANES));
    let tag = one.keep(Form::product(key, x, None), all, 0);
    [key, x, tag].iter().for_each(|&w| one.output(w));
    let first = Called(one.finish().unwrap(), &|_, _| {});
    let made = honest(&mut Meter::new(n), &keys, &first, SEEDS, 1).unwrap();
    let points = |j: usize, w: Wire| made.run(j).residues(w).to_vec();
    let stored: Vec<_> = (0..n).map(|j| [key, x, tag].map(|w| points(j, w))).collect();

    let [held, minus] = [0; 2].map(|_| two.given(Ring::Residue, LANES, 0, 0));
    let y = two.keep(Form::linear(held), all, 0);
    let lasting = open.then(|| two.given(Ring::Residue, LANES, 0, 0));
    let shown = lasting.map(|k| two.open(Form::product(k, y, Some(minus)), all, 0));
    let loose = (!open).then(|| two.loose(Ring::F, LANES, 0, all, 2));
    let plan = two.finish().unwrap();
    let last: Place = loose.map_or_else(|| plan.place_of_public(shown.unwrap()), |x| x.0);
    let call = |me: usize, run: &mut Run| {
        let [key, x, tag] = &stored[me];
        if run.done() == 0 {
            run.give_residues(held, x.clone());
            run.give_residues(minus, tag.iter().map(|&t| ring::sub(0, t)).collect());
            lasting.iter().for_each(|&k| run.give_residues(k, key.clone()));
        }
        if let (1, Some((place, _))) = (run.done(), loose) {
            let form = |i: usize| ring::sub(ring::mul(key[i], run.residues(y)[i]), tag[i]);
            let points = (0..LANES).map(|i| F::embed(form(i))).collect();
            run.hand_f(place, points);
        }
    };
    let (second, mut seen) = (Called(plan.clone(), &call), Vec::new());
    let mut lie = |turn: Turn| {
        if turn.step == 1 {
            for v in 0..n {
                let at = plan.reply_at(plan.place_of(y), v);
                let told = wire::take_residues(&turn.replies[v][at.clone()], LANES).unwrap();
                let mut bytes = Vec::new();
                wire::put_values(
                    &mut bytes,
                    &told.iter().map(|&e| ring::add(e, shift)).collect::<Vec<_>>(),
                    23,
                );
                turn.replies[v][at].copy_from_slice(&bytes);
            }
        }
        if turn.step == 2 {
            let sum = wire::take_ring(&turn.replies[0][plan.reply_at(last, 0)], !open, LANES).unwrap();
            seen = sum.iter().step_by(sum.len() / LANES).copied().collect();
            for j in (0..n).filter(|_| unmasked) {
                let (mask, weight) = (turn.run(j).f(loose.unwrap().1), fq::lagrange(all, j));
                (0..LANES).for_each(|i| seen[i] = ring::add(seen[i], ring::mul(weight, mask[i].0[0])));
            }
        }
    };
    let moves = Moves { rules: 0, enter: &|_, _| {}, alter: None, lie: &mut lie };
    let end = batch(&mut Meter::new(n), &keys, &second, SEEDS, 2, moves);
    let read = made.residues(key, all).iter().zip(&seen).filter(|x| x.0 == x.1).count();
    (end.passed(&members(all)), read)
}

#[test]
fn an_open_place_shows_a_lasting_wire() {
    for (n, f) in [(3, 1), (5, 2), (7, 3)] {
        let what = format!("{n} holders, the coordinator alone: passes and values of the key read of 16");
        report(
            &format!("{what}, an open place, one shifted reply"),
            tested(n, f, true, 1, false),
            (0, LANES),
        );
        report(
            &format!("control, {what}, a loose place, the same reply"),
            tested(n, f, false, 1, false),
            (0, 0),
        );
        report(
            &format!("{what}, the same with the mask taken off"),
            tested(n, f, false, 1, true),
            (0, LANES),
        );
        report(&format!("{what}, an open place, no lie"), tested(n, f, true, 0, false), (n, 0));
        report(&format!("{what}, a loose place, no lie"), tested(n, f, false, 0, false), (n, 0));
    }
}
