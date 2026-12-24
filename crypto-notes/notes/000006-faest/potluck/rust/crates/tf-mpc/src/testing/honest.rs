//! Tests in which everyone follows the protocol.

use super::Backend;
use super::program::{Op, Program, Register};
use crate::Field;
use std::collections::HashSet;
use tf_core::{BitMatrix, Prg, bits};
use tf_net::Net;
use tf_net::adversary::{Attack, Log, draw, simulate};

/// Widths on and around the sizes of a byte, a word and a vector register.
const LANES: [usize; 16] = [1, 2, 7, 8, 9, 63, 64, 65, 127, 128, 257, 511, 512, 513, 1000, 2304];
pub(super) const FIELDS: [Field; 3] = [Field::Gf2, Field::Gf4, Field::Gf16];

fn pick<T: Copy>(choices: &[T], coins: &mut Prg) -> T {
    choices[draw(coins) % choices.len()]
}

fn operand(program: &mut Program, rows: usize, lanes: usize, coins: &mut Prg) -> Register {
    let sources = [pick(&program.all(), coins), pick(&program.all(), coins)];
    program.scramble(&sources, rows, lanes, coins)
}

fn product(
    program: &mut Program,
    field: Field,
    length: usize,
    lanes: usize,
    coins: &mut Prg,
) -> (Field, Register, Register) {
    let k = field.degree();
    (field, operand(program, k, lanes, coins), operand(program, length * k, lanes, coins))
}

impl Backend {
    /// Compares the backend with [`Clear`](crate::clear::Clear) on random programs with awkward
    /// shapes, on empty calls and on wide layers.
    pub fn conformance(&self) {
        for seed in 0..8 {
            self.run_honestly(&self.random_program(&mut Prg::new([seed; 32])));
        }
        let coins = &mut Prg::new([0xff; 32]);
        let mut program = Program::default();
        for op in [Op::Open(vec![]), Op::Mul(vec![]), Op::Input(vec![]), Op::Random(3, 4099)] {
            program.push(op);
        }
        for length in [1, 2] {
            let layer = FIELDS.map(|field| product(&mut program, field, length, 70_001, coins));
            program.push(Op::Mul(layer.into()));
        }
        program.push(Op::Open(program.all()));
        self.run_honestly(&program);
        self.shares_its_channels(self.random_program(coins));
    }

    /// Otherwise the caller would take one of the backend's messages for its own, such as a secret key.
    fn shares_its_channels(&self, mut program: Program) {
        for receiver in 0..self.parties {
            program.push(Op::OpenTo(receiver, 0));
        }
        simulate(self.parties, &Attack::default(), |net, _| {
            let (mut abb, mut registers) = ((self.connect)(net).unwrap(), Vec::new());
            assert_nothing_is_unread(abb.net());
            for op in &program.ops {
                op.execute(&mut *abb, &mut registers, &mut Vec::new()).unwrap();
                if matches!(op, Op::Open(_) | Op::OpenTo(..)) {
                    assert_nothing_is_unread(abb.net());
                }
            }
        });
    }

    fn random_program(&self, coins: &mut Prg) -> Program {
        let mut program = Program::default();
        program.push(Op::Input(vec![(draw(coins) % self.parties, coins.matrix(5, 301))]));
        for _ in 0..24 {
            let (rows, lanes, count) = (1 + draw(coins) % 9, pick(&LANES, coins), 1 + draw(coins) % 4);
            let op = match draw(coins) % 11 {
                0 => {
                    let input = |_| {
                        let (owner, lanes) = (draw(coins) % self.parties, pick(&LANES, coins));
                        (owner, coins.matrix(rows, lanes))
                    };
                    Op::Input((0..count).map(input).collect())
                }
                1 => Op::Random(rows, lanes),
                2 => Op::Open((0..count).map(|_| pick(&program.all(), coins)).collect()),
                3 => Op::OpenTo(draw(coins) % self.parties, pick(&program.all(), coins)),
                8 => Op::Gf256Inverse(operand(&mut program, 8, lanes, coins)),
                9 => Op::Chi(operand(&mut program, 5, lanes, coins)),
                10 => Op::Gf128Mul(
                    operand(&mut program, rows, 128, coins),
                    operand(&mut program, rows, 128, coins),
                ),
                _ => {
                    let layer = (0..count).map(|_| {
                        let (field, length, lanes) =
                            (pick(&FIELDS, coins), pick(&[1, 1, 2, 2, 3, 5, 17], coins), pick(&LANES, coins));
                        product(&mut program, field, length, lanes, coins)
                    });
                    Op::Mul(layer.collect())
                }
            };
            program.push(op);
        }
        program.push(Op::Open(program.all()));
        program
    }

    /// Looks for gross leaks: shares that are biased or that linearly determine a secret, traffic
    /// whose shape depends on the secrets, and randomness that repeats within or between sessions.
    pub fn privacy(&self) {
        const WIDTH: usize = 16384;
        let program = |secret: &mut dyn FnMut() -> BitMatrix| {
            let mut program = Program::default();
            let x = program.push(Op::Input(vec![(0, secret()), (0, secret())]));
            program.push(Op::Random(1, WIDTH));
            program.push(Op::Random(1, WIDTH));
            program.push(Op::Mul(vec![(Field::Gf4, x[0], x[1]); 2]));
            program.push(Op::Mul(vec![(Field::Gf2, 2, 3); 2]));
            program.push(Op::Open(program.all()));
            program
        };
        let coins = &mut Prg::from_os();
        let runs = [program(&mut || coins.matrix(2, WIDTH)), program(&mut || BitMatrix::zero(2, WIDTH))]
            .map(|program| self.run_honestly(&program));
        assert_eq!(traffic(&runs[0].log), traffic(&runs[1].log), "message lengths depend on the secrets");

        // Party 0 owns the inputs, so only the others are examined.
        for party in 1..self.parties {
            let mut seen = HashSet::new();
            for (register, share) in
                runs.iter().flat_map(|run| run.honest[party].1.registers.iter().enumerate())
            {
                let rows =
                    share.planes().iter().flat_map(|plane| (0..plane.rows()).map(|row| plane.row(row)));
                for row in rows.filter(|row| weight(row) != 0).collect::<HashSet<_>>() {
                    // Eight standard deviations.
                    assert!(
                        weight(row).abs_diff(WIDTH / 2) < 4 * WIDTH.isqrt(),
                        "party {party}'s share of register {register} is biased"
                    );
                    assert!(
                        seen.insert(row),
                        "party {party}'s share of register {register} repeats an earlier one"
                    );
                }
            }
        }
        let views = &runs[0].honest;
        for coalition in views[1..].windows(self.corruptions) {
            let mut span = Span::default();
            for plane in
                coalition.iter().flat_map(|(_, view)| &view.registers).flat_map(|share| share.planes())
            {
                (0..plane.rows()).for_each(|row| span.insert(plane.row(row)));
            }
            for (register, secret) in &views[0].1.opened {
                let known = (0..secret.rows()).any(|row| weight(&span.reduce(secret.row(row))) == 0);
                assert!(!known, "a coalition's shares determine register {register}");
            }
        }
    }
}

fn assert_nothing_is_unread(net: &mut Net) {
    const MARKER: &[u8] = b"the caller's own message";
    let received = net.exchange(MARKER).is_ok_and(|all| all.iter().all(|message| message == MARKER));
    assert!(received, "the backend left a message unread");
}

/// Who sent how much to whom, independent of scheduling.
fn traffic(log: &Log) -> Vec<(usize, (usize, usize), usize)> {
    let mut messages: Vec<_> = log.messages.iter().map(|sent| (sent.from, sent.slot, sent.length)).collect();
    messages.sort_unstable();
    messages
}

fn weight(row: &[u64]) -> usize {
    row.iter().map(|word| word.count_ones() as usize).sum()
}

/// A subspace of bit strings in echelon form: each basis vector with its pivot.
#[derive(Default)]
struct Span(Vec<(usize, Vec<u64>)>);

impl Span {
    fn reduce(&self, row: &[u64]) -> Vec<u64> {
        let mut rest = row.to_vec();
        for (pivot, vector) in &self.0 {
            if rest[pivot / 64] >> (pivot % 64) & 1 == 1 {
                bits::xor_into(&mut rest, vector);
            }
        }
        rest
    }

    fn insert(&mut self, row: &[u64]) {
        let rest = self.reduce(row);
        if let Some(word) = rest.iter().position(|&word| word != 0) {
            self.0.push((64 * word + rest[word].trailing_zeros() as usize, rest));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::tests::clear;
    use super::*;

    #[test]
    fn a_span_holds_exactly_the_sums_of_its_rows() {
        let rows = [[0, 0, 6], [0, 1 << 40, 3], [8, 1 << 40, 0], [8, 0, 5]];
        let mut span = Span::default();
        rows.iter().for_each(|row| span.insert(row));
        assert_eq!(span.0.iter().map(|entry| entry.0).collect::<Vec<_>>(), [129, 104, 3]);
        assert!(rows.iter().all(|row| span.reduce(row) == [0; 3]));
        assert_eq!(span.reduce(&[9, 0, 0]), [1, 0, 5]);
    }

    #[test]
    fn random_programs_use_every_call_party_and_size() {
        let (mut kinds, mut receivers, mut counts) = (HashSet::new(), HashSet::new(), HashSet::new());
        for seed in 0..8 {
            for op in &clear(3, 1).random_program(&mut Prg::new([seed; 32])).ops[1..] {
                kinds.insert(std::mem::discriminant(op));
                match op {
                    Op::OpenTo(receiver, _) => _ = receivers.insert(*receiver),
                    Op::Mul(layer) => _ = counts.insert(layer.len()),
                    Op::Open(sources) if sources.len() < 5 => _ = counts.insert(10),
                    _ => {}
                }
            }
        }
        assert_eq!((kinds.len(), receivers, counts), (9, [0, 1, 2].into(), [1, 2, 3, 4, 10].into()));
    }
}
