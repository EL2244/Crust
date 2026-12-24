//! Straight-line programs for the black box, and their meaning in the clear.

use crate::clear::Clear;
use crate::{Abb, Field, Input, Product, Result, Shared};
use tf_core::{BitMatrix, Prg};

/// Values are numbered in order of creation.
pub(super) type Register = usize;

/// One call of the box.
#[derive(Clone, Debug)]
pub(super) enum Op {
    Input(Vec<(usize, BitMatrix)>),
    Random(usize, usize),
    Mul(Vec<(Field, Register, Register)>),
    Gf256Inverse(Register),
    /// Inversions by masked products: a single layer, a pair of layers, and two more single ones.
    MaskedInverses(Register),
    Chi(Register),
    Gf128Mul(Register, Register),
    /// The bits of the registers, interleaved and repeated to fill the shape of the matrix, plus it.
    Tile(Vec<Register>, BitMatrix),
    Xor(Register, Register),
    Open(Vec<Register>),
    OpenTo(usize, Register),
}

/// The values that a party has learnt.
pub(super) type Opened = Vec<(Register, BitMatrix)>;

impl Op {
    pub(super) fn execute(
        &self,
        abb: &mut dyn Abb,
        registers: &mut Vec<Shared>,
        opened: &mut Opened,
    ) -> Result<()> {
        let me = abb.net().me();
        let created = match self {
            Self::Input(values) => {
                let inputs = values.iter().map(|(owner, value)| Input {
                    owner: *owner,
                    shape: (value.rows(), value.lanes()),
                    value: (*owner == me).then_some(value),
                });
                abb.input(&inputs.collect::<Vec<_>>())?
            }
            Self::Random(rows, lanes) => vec![abb.random(*rows, *lanes)?],
            Self::Mul(products) => {
                let products = products.iter().map(|&(field, x, y)| Product {
                    field,
                    scalar: &registers[x],
                    vector: &registers[y],
                });
                abb.mul(&products.collect::<Vec<_>>())?
            }
            Self::Gf256Inverse(x) => vec![abb.gf256_inverse(&registers[*x])?],
            Self::MaskedInverses(x) => {
                let mut value = registers[*x].clone();
                crate::sboxes::masked(abb, usize::MAX, &mut value, |sboxes, value| {
                    *value ^= &sboxes.invert(value)?;
                    *value ^= &sboxes.invert_before(value, &|inverses| value.clone() ^ inverses)?;
                    (0..2).try_for_each(|_| sboxes.invert(value).map(|inverses| *value ^= &inverses))
                })?;
                vec![value]
            }
            Self::Chi(x) => vec![abb.chi(&registers[*x])?],
            Self::Gf128Mul(x, y) => vec![abb.gf128_mul(&registers[*x], &registers[*y])?],
            Self::Tile(sources, offset) => {
                let sources: Vec<_> = sources.iter().map(|&source| &registers[source]).collect();
                let mut value =
                    Shared::combine(&sources, |planes| tile(planes, offset.rows(), offset.lanes()));
                abb.add_public(&mut value, offset);
                vec![value]
            }
            Self::Xor(x, y) => vec![registers[*x].clone() ^ &registers[*y]],
            Self::Open(sources) => {
                let values =
                    abb.open(&sources.iter().map(|&source| &registers[source]).collect::<Vec<_>>())?;
                assert_eq!(values.len(), sources.len());
                opened.extend(sources.iter().copied().zip(values));
                vec![]
            }
            Self::OpenTo(receiver, source) => {
                let value = abb.open_to(*receiver, &registers[*source])?;
                assert_eq!(value.is_some(), *receiver == me);
                opened.extend(value.map(|value| (*source, value)));
                vec![]
            }
        };
        assert_eq!(created.len(), self.outputs());
        for value in &created {
            assert_eq!(value.planes().len(), abb.one().len());
            assert!(value.planes().iter().all(padding_is_clear), "padding bits are set in a share");
        }
        registers.extend(created);
        Ok(())
    }

    fn outputs(&self) -> usize {
        match self {
            Self::Input(values) => values.len(),
            Self::Mul(products) => products.len(),
            Self::Open(_) | Self::OpenTo(..) => 0,
            _ => 1,
        }
    }

    /// The registers that the backend is handed.
    pub(super) fn operands(&self) -> Vec<Register> {
        match self {
            Self::Input(_) | Self::Random(..) | Self::Tile(..) | Self::Xor(..) => vec![],
            Self::Mul(products) => products.iter().flat_map(|&(_, x, y)| [x, y]).collect(),
            Self::Gf256Inverse(x) | Self::MaskedInverses(x) | Self::Chi(x) | Self::OpenTo(_, x) => vec![*x],
            Self::Gf128Mul(x, y) => vec![*x, *y],
            Self::Open(sources) => sources.clone(),
        }
    }
}

fn padding_is_clear(plane: &BitMatrix) -> bool {
    let used = plane.lanes() % 64;
    used == 0 || (0..plane.rows()).all(|row| plane.row(row)[plane.stride() - 1] >> used == 0)
}

fn tile(sources: &[&BitMatrix], rows: usize, lanes: usize) -> BitMatrix {
    let mut out = BitMatrix::zero(rows, lanes);
    let mut piece = 0;
    for row in 0..rows {
        let mut at = 0;
        while at < lanes {
            let source = sources[piece % sources.len()];
            let count = source.lanes().min(lanes - at);
            tf_core::bits::xor_bits(
                out.row_mut(row),
                at,
                source.row(piece / sources.len() % source.rows()),
                0..count,
            );
            (at, piece) = (at + count, piece + 1);
        }
    }
    out
}

/// A program. It must open its random values, and any input that a cheater may own, to everyone
/// no later than anything that depends on them; the expected results are computed from these.
#[derive(Default)]
pub(super) struct Program {
    pub(super) ops: Vec<Op>,
    registers: usize,
}

impl Program {
    /// Appends `op` and returns the registers that it creates.
    pub(super) fn push(&mut self, op: Op) -> Vec<Register> {
        let first = self.registers;
        self.registers += op.outputs();
        self.ops.push(op);
        (first..self.registers).collect()
    }

    /// A value of the given shape made from the bits of `sources`.
    pub(super) fn tile(&mut self, sources: &[Register], rows: usize, lanes: usize) -> Register {
        self.push(Op::Tile(sources.to_vec(), BitMatrix::zero(rows, lanes)))[0]
    }

    /// [`tile`](Self::tile) plus a random public constant.
    pub(super) fn scramble(
        &mut self,
        sources: &[Register],
        rows: usize,
        lanes: usize,
        coins: &mut Prg,
    ) -> Register {
        self.push(Op::Tile(sources.to_vec(), coins.matrix(rows, lanes)))[0]
    }

    /// Every register so far.
    pub(super) fn all(&self) -> Vec<Register> {
        (0..self.registers).collect()
    }

    /// The first value in `opened` that no choice of randomness and corrupt inputs explains.
    pub(super) fn first_wrong(&self, opened: &Opened, corrupt: &[usize]) -> Option<Register> {
        let mut clear = Clear::alone([0; 32]);
        let mut registers = Vec::new();
        let as_opened = |register, default: &BitMatrix| {
            let mut value =
                opened.iter().find(|entry| entry.0 == register).map_or(default, |entry| &entry.1).clone();
            assert_eq!((value.rows(), value.lanes()), (default.rows(), default.lanes()));
            value.clear_padding();
            value
        };
        for op in &self.ops {
            match op {
                Op::Input(values) => {
                    for (owner, value) in values {
                        let value = if corrupt.contains(owner) {
                            as_opened(registers.len(), value)
                        } else {
                            value.clone()
                        };
                        registers.push(clear.constant(&value));
                    }
                }
                Op::Random(rows, lanes) => {
                    registers
                        .push(clear.constant(&as_opened(registers.len(), &BitMatrix::zero(*rows, *lanes))));
                }
                Op::Open(_) | Op::OpenTo(..) => {}
                _ => op.execute(&mut clear, &mut registers, &mut Vec::new()).expect("nobody to fail"),
            }
        }
        opened
            .iter()
            .find(|(register, value)| registers[*register].planes()[0] != *value)
            .map(|entry| entry.0)
    }
}

#[cfg(test)]
#[test]
fn tiles_take_rows_from_each_source_in_turn() {
    let mut coins = Prg::new([1; 32]);
    let (a, b) = (coins.matrix(2, 30), coins.matrix(3, 50));
    let piece = |source: &BitMatrix, row, lanes| source.select_rows([row]).slice_lanes(0..lanes);
    let first = BitMatrix::concat(&[&piece(&a, 0, 30), &piece(&b, 0, 50), &piece(&a, 1, 20)]);
    let second = BitMatrix::concat(&[&piece(&b, 1, 50), &piece(&a, 0, 30), &piece(&b, 2, 20)]);
    assert_eq!(tile(&[&a, &b], 2, 100), BitMatrix::stack(&[&first, &second]));
}
