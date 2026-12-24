//! A signing layer gives a wire of bits in another slot than its own, among seven holders on three slots.
#[path = "../../../seed-engine/tests/common/mod.rs"]
mod engine;

use attacks_yedoma::report;
use engine::{Moves, Play, Turn, batch, generated};
use harness::{Meter, seed::Seeds};
use seed_engine::Abort;
use seed_engine::keys::{Long, Terms, sets};
use seed_engine::program::{Family, Form, Parties, Plan, Program, Ring, Wire};
use seed_engine::run::Run;

struct Given(Plan, Wire, Wire);

impl Play for Given {
    fn plan(&self) -> &Plan {
        &self.0
    }

    fn before(&self, _: usize, run: &mut Run) -> Result<(), Abort> {
        if run.done() == 0 {
            run.give_bits(self.2, run.bits(self.1).to_vec());
        }
        Ok(())
    }
}

/// Bits lie in slot 1, and a kept place reads them in the given slot. Lane 8 b + i lies in coefficient b of point i of the
/// bundle, and coefficients with no lane have no mask. The coordinator reads the bundles at this slot, and two cheaters
/// try both values of each bit on their own points. For each pair of cheaters the bits that one value alone fits and the
/// true ones among them, and the holders that pass.
fn read(slot: usize, lanes: usize, number: u64) -> (Vec<(usize, usize)>, usize) {
    let (t, seeds) = (Terms { n: 7, f: 2, holders: [0; 64], long: Long::Aes, slots: 3 }, Seeds::Run(number));
    let keys = generated(&mut Meter::new(7), &t, seeds);
    let t = keys[0].terms;
    let mut program =
        Program::new(&t, Parties { preparers: 127, outsiders: 0, wide: 127, narrow: 7, folds: false });
    program.turn_to(1);
    let x = program.source(Family::All, Ring::Bit, lanes);
    program.output(x);
    program.turn_to(slot);
    let again = program.given(Ring::Bit, lanes, 0, 0);
    program.keep(Form::linear(again), 127, 0);
    let (p, mut sent, mut held) = (Given(program.finish().unwrap(), x, again), Vec::new(), Vec::new());
    let mut keep = |turn: Turn| {
        if turn.step == 1 {
            (sent, held) = (turn.sent.to_vec(), (0..7).map(|j| turn.run(j).bits(x).to_vec()).collect());
        }
    };
    let moves = Moves { rules: 0, enter: &|_, _| {}, alter: None, lie: &mut keep };
    let passed = batch(&mut Meter::new(7), &keys, &p, seeds, 0, moves).ends.iter().flatten().count();
    let (e, rows) = (t.small(), lanes / 8);
    let own = |j: usize, l: usize| (0..4).fold(0, |y, c| y | ((held[j][c] >> l & 1) as u8) << c);
    let bundle = |j: usize, i: usize| (0..4).fold(0, |y, c| y | (sent[j][c] >> i & 1) << c);
    let through = |set: u32, a, of: &dyn Fn(usize) -> u8| {
        (0..7).filter(|j| set >> j & 1 == 1).fold(0, |y, j| y ^ e.mul(e.lagrange_at(set, j, a), of(j)))
    };
    let pair = |cheaters: u32| {
        let (third, mut fixed, mut right) = (cheaters.trailing_ones() as usize, 0, 0);
        // A point at a third holder completes the points of the cheaters to one polynomial of degree two.
        let with =
            |l, y: u8, a| through(cheaters | 1 << third, a, &|j| if j == third { y } else { own(j, l) });
        let there = |l, bit| with(l, (0..16).find(|&y| with(l, y, t.slot(1)) == bit).unwrap(), t.slot(slot));
        for i in 0..8 {
            let shown = through(127, t.slot(slot), &|j| bundle(j, i));
            let sum = |bits: u8| (0..rows).fold(0, |y, b| y ^ e.mul(1 << b, there(8 * b + i, bits >> b & 1)));
            let fit: Vec<u8> = (0..1 << rows).filter(|&bits| (sum(bits) ^ shown) >> rows == 0).collect();
            for b in (0..rows).filter(|b| fit.iter().all(|y| (y ^ fit[0]) >> b & 1 == 0)) {
                fixed += 1;
                right += (fit[0] >> b & 1 == through(0b111, t.slot(1), &|j| own(j, 8 * b + i))) as usize;
            }
        }
        (fixed, right)
    };
    (sets(7, 2, 0).into_iter().map(pair).collect(), passed)
}

/// For some pairs both values of a bit differ in masked coefficients only. At 32 lanes no coefficient is left to compare.
#[test]
fn a_wire_in_another_slot_shows_at_once() {
    let plays = [
        (0, 8, [21, 0, 0, 0]),
        (2, 8, [18, 3, 0, 0]),
        (0, 16, [14, 2, 0, 0]),
        (0, 24, [0, 12, 0, 0]),
        (1, 8, [0, 21, 0, 56]),
    ];
    for (slot, lanes, want) in plays {
        let runs: Vec<_> = (0..8).map(|k| read(slot, lanes, k)).collect();
        let pairs = |end| (0..21).filter(|&c| runs.iter().all(|r| r.0[c] == end)).count();
        let wrong = runs.iter().flat_map(|r| &r.0).map(|x| x.0 - x.1).sum();
        let end = [pairs((lanes, lanes)), pairs((0, 0)), wrong, runs.iter().map(|r| r.1).sum()];
        let counts =
            "pairs that read all bits, pairs that read none, false readings, passes in eight batches";
        report(&format!("{lanes} lanes of slot 1 in slot {slot}: {counts}"), end, want);
    }
}
