//! Both backends on short programs, with corrupt parties.
#![no_main]

#[path = "../../crates/tf-mpc/src/testing/program.rs"]
#[expect(dead_code)]
mod program;

use program::{Op, Program};
use std::sync::Arc;
use tf_core::{BitMatrix, Prg};
use tf_fuzz::cheaters::{Plot, Steps, coalition};
use tf_mpc::{Abb, Field, Input, Product, Result, Security::Malicious128, Shared, clear, sboxes};
use tf_net::Net;
use tf_shamir::Randomness::{Dealt, Seeded};
use tf_shamir::{Shamir, Tuning};

/// The number of parties, the settings of Shamir sharing, and whether every step is verified at once.
const BACKENDS: [(usize, Option<(tf_shamir::Randomness, usize)>, bool); 8] = [
    (3, None, false),
    (3, None, true),
    (3, Some((Dealt, 0)), false),
    (4, Some((Dealt, 256)), true),
    (5, Some((Seeded, usize::MAX)), false),
    (5, Some((Seeded, 0)), true),
    (6, Some((Seeded, 0)), false),
    (7, Some((Dealt, 0)), false),
];
/// Every opening includes this many bytes, which tells its shares from the shorter messages of a check.
const BALLAST: usize = 1 << 16;
const FAILED: usize = usize::MAX;

fn start(net: Net, backend: usize) -> Result<Box<dyn Abb>> {
    let (_, shamir, eager) = BACKENDS[backend];
    let limit = if eager { 0 } else { usize::MAX };
    let Some((randomness, direct_bytes)) = shamir else {
        let mut abb = tf_rep3::Rep3::new(net, Malicious128)?;
        abb.set_transcript_limit(limit);
        return Ok(Box::new(abb));
    };
    let tuning = Tuning { randomness, direct_bytes, record_bytes: limit };
    Ok(Box::new(Shamir::with_tuning(net, Malicious128, tuning)?))
}

/// Inputs, up to three calls and an opening of everything.
fn program(input: &mut tf_fuzz::Input, parties: usize) -> Program {
    let (mut program, coins) = (Program::default(), &mut Prg::from_os());
    let mut ballast = Vec::new();
    let mut open = |program: &mut Program| {
        let new = program.tile(&[0], BALLAST / 64, 512);
        program.push(Op::Open(program.all().into_iter().filter(|value| !ballast.contains(value)).collect()));
        ballast.push(new);
    };
    program.push(Op::Input((0..parties).map(|owner| (owner, coins.matrix(2, 70))).collect()));
    // Whether the results so far can be predicted from what has been opened.
    let mut known = false;
    for _ in 0..1 + input.below(3) {
        let (choice, rows, lanes) = (input.below(10), 1 + input.below(5), 1 + input.length(1100));
        let sources = [(); 4].map(|()| program.all().len() - 1 - input.below(program.all().len()));
        let mut operand =
            |side: usize, rows, lanes| program.scramble(&sources[2 * side..][..2], rows, lanes, coins);
        let op = match choice {
            0..3 => {
                let field = [Field::Gf2, Field::Gf4, Field::Gf16][choice];
                let (x, y) = (operand(0, field.degree(), lanes), operand(1, rows * field.degree(), lanes));
                Op::Mul(vec![(field, x, y), (Field::Gf2, operand(1, 1, 70), operand(0, rows, 70))])
            }
            3 => Op::Gf256Inverse(operand(0, 8, lanes)),
            4 => Op::MaskedInverses(operand(0, 8, 1 + lanes % 70)),
            5 => Op::Chi(operand(0, 5, lanes)),
            6 => Op::Gf128Mul(operand(0, rows, 128), operand(1, rows, 128)),
            7 => Op::Random(rows, lanes),
            8 => Op::Input(vec![(sources[0] % parties, coins.matrix(rows, lanes))]),
            _ if known => Op::OpenTo(lanes % parties, operand(0, BALLAST / 64, 512)),
            _ => {
                open(&mut program);
                known = true;
                continue;
            }
        };
        known &= !matches!(op, Op::Random(..) | Op::Input(_));
        program.push(op);
    }
    open(&mut program);
    program
}

fn is_local(op: &Op) -> bool {
    matches!(op, Op::Tile(..))
}

/// What a party has opened, and whether it finished. Step 0 sets up the box, and local operations do not count.
fn play(net: Net, steps: &Steps, backend: usize, program: &Program) -> (program::Opened, bool) {
    let (mut registers, mut opened, mut step) = (Vec::new(), Vec::new(), 0);
    let Ok(mut abb) = start(net, backend) else { return (opened, false) };
    for op in &program.ops {
        step += usize::from(!is_local(op));
        steps.enter(step);
        if op.execute(&mut *abb, &mut registers, &mut opened).is_err() {
            steps.enter(FAILED);
            let zero = &abb.constant(&BitMatrix::zero(1, 128));
            let product = Product { field: Field::Gf2, scalar: zero, vector: zero };
            assert!(abb.random(1, 1).is_err() && abb.mul(&[product]).is_err() && abb.open(&[zero]).is_err());
            return (opened, false);
        }
    }
    (opened, true)
}

libfuzzer_sys::fuzz_target!(|data: &[u8]| {
    let input = &mut tf_fuzz::Input(data);
    // Larger groups take longer and are drawn less often.
    let backend = [0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 0, 2][input.below(14)];
    let (parties, _, eager) = BACKENDS[backend];
    let corrupt = coalition(input, parties, (parties - 1) / 2);
    // The program is read from the end of the input.
    let program = program(&mut tf_fuzz::Input(&Vec::from_iter(data.iter().copied().rev())), parties);
    let calls: Vec<_> = program.ops.iter().filter(|op| !is_local(op)).collect();
    let run = |plot: &Arc<Plot>| plot.run(parties, 0, |net, steps| play(net, steps, backend, &program));
    let earlier = Plot::rehearsal();
    assert!(run(&earlier).honest.iter().all(|(_, (_, finished))| *finished));
    let plot = Plot::read(input, backend, corrupt, &earlier);
    let run = run(&plot);

    let opened = run.honest.iter().flat_map(|(_, (opened, _))| opened.clone()).collect();
    assert_eq!(program.first_wrong(&opened, &plot.corrupt), None, "a wrong value was accepted");
    let mut sent = run.log.messages.iter().filter(|sent| !plot.corrupt.contains(&sent.from));
    assert!(sent.clone().all(|sent| sent.step != FAILED), "a message was sent after a failure");
    if run.honest.iter().any(|(_, (_, finished))| !finished) {
        let changed = plot.changed();
        let last = *changed.iter().max().expect("a run failed in which nothing was changed");
        let is_gate = |step: usize| {
            !matches!(calls[step - 1], Op::Input(_) | Op::Random(..) | Op::Open(_) | Op::OpenTo(..))
        };
        // With early checks, a lie within a check can stop one party after the others have verified the gates.
        if !eager && changed.iter().all(|&step| (1..FAILED).contains(&step) && is_gate(step)) {
            let leak =
                sent.find(|sent| sent.step > last && !is_gate(sent.step) && sent.length >= BALLAST / 4);
            assert!(leak.is_none(), "a share of an output was sent after a wrong gate");
        }
    }
});

libfuzzer_sys::fuzz_mutator!(|data: &mut [u8], size: usize, most: usize, seed: u32| {
    tf_fuzz::cheaters::redraw(data, seed).unwrap_or_else(|| libfuzzer_sys::fuzzer_mutate(data, size, most))
});
