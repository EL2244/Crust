//! AES-128 of many secret blocks under public keys.
//!
//! A lane is one block. Each of the ten rounds inverts one *layer*: eight rows that hold, side by
//! side in *slots*, every S-box input of that round. The keys under which one block is encrypted
//! differ in two bytes only, so many S-boxes of the first two rounds coincide and get one slot.

use std::array::from_fn;
use tf_core::aes::Aes128;
use tf_core::sliced::{self, Wide, Window};
use tf_core::{BitMatrix, Gf128, ct};
use tf_mpc::sboxes::Sboxes;
use tf_mpc::{Result, Shared};

const ROUNDS: usize = 10;

/// The constant that the S-box adds after [`sbox_matrix`].
const SBOX_CONSTANT: u8 = 0x63;

/// Encrypts each row of `blocks` `N` times. The rows come in groups of equal size, a power of two,
/// and `keys[i]` has the key of the `i`-th encryption for each group.
pub fn encrypt<const N: usize>(
    sboxes: &mut dyn Sboxes,
    blocks: &Shared,
    keys: [Vec<Gf128>; N],
) -> Result<[Shared; N]> {
    let (count, group) = (blocks.rows(), blocks.rows() / keys[0].len());
    assert!(group.is_power_of_two() && keys.iter().all(|keys| keys.len() * group == count));
    // A large batch is taken in turns, to bound the size of a layer.
    let width = count.div_ceil((16 * N * count).div_ceil(sboxes.widest())).next_multiple_of(group);
    let mut turns = Vec::new();
    for first in (0..count).step_by(width) {
        let rows = first..count.min(first + width);
        let wiring = Wiring::new(group, keys.iter().map(|keys| &keys[first / group..rows.end / group]));
        turns.push(wiring.evaluate(sboxes, &blocks.select_rows(rows).transpose())?);
    }
    Ok(from_fn(|i| Shared::stack(&turns.iter().map(|turn| &turn[i]).collect::<Vec<_>>())))
}

/// A byte of the state just after a round key is added.
#[derive(PartialEq)]
struct Wire<T> {
    /// What the public byte is added to.
    source: T,
    /// For each group, the byte of the round key, plus the constant of the S-boxes before it.
    key: Vec<u8>,
}

/// The distinct S-box inputs of every round, in slot order. It depends only on public values.
struct Wiring {
    group: usize,
    /// The source is a byte of the block.
    first: Vec<Wire<usize>>,
    /// The source is the slots of the round before that MixColumns multiplies by 2, 3, 1 and 1.
    later: [Vec<Wire<[usize; 4]>>; ROUNDS - 1],
    /// The bytes of each ciphertext. The source is a slot of the last round.
    outputs: Vec<Wire<usize>>,
}

fn find_or_push<T: PartialEq>(list: &mut Vec<T>, item: T) -> usize {
    list.iter().position(|other| *other == item).unwrap_or_else(|| {
        list.push(item);
        list.len() - 1
    })
}

/// The byte that ShiftRows moves to `position`.
fn shifted(position: usize) -> usize {
    5 * position % 16
}

impl Wiring {
    fn new<'a>(group: usize, keys: impl Iterator<Item = &'a [Gf128]>) -> Self {
        let mut wiring = Self { group, first: Vec::new(), later: Default::default(), outputs: Vec::new() };
        for keys in keys {
            let schedules: Vec<_> =
                keys.iter().map(|&key| Aes128::new(key).round_keys().map(Gf128::to_bytes)).collect();
            // MixColumns maps a column of the S-box's constant to itself.
            let key = |round: usize, position: usize| {
                let constant = if round == 0 { 0 } else { SBOX_CONSTANT };
                schedules.iter().map(|schedule| schedule[round][position] ^ constant).collect()
            };
            let mut slots: [usize; 16] =
                from_fn(|p| find_or_push(&mut wiring.first, Wire { source: p, key: key(0, p) }));
            for round in 1..ROUNDS {
                slots = from_fn(|p| {
                    let source = from_fn(|rows| slots[shifted(p - p % 4 + (p + rows) % 4)]);
                    find_or_push(&mut wiring.later[round - 1], Wire { source, key: key(round, p) })
                });
            }
            wiring.outputs.extend((0..16).map(|p| Wire { source: slots[shifted(p)], key: key(ROUNDS, p) }));
        }
        wiring
    }

    /// Runs all rounds on `blocks`, which has one row per bit, and returns the ciphertexts under each key.
    fn evaluate(&self, sboxes: &mut dyn Sboxes, blocks: &Shared) -> Result<Vec<Shared>> {
        let shape = Shape { one: sboxes.one().to_vec(), lanes: blocks.lanes(), group: self.group };
        let bytes: [_; 16] = from_fn(|p| blocks.select_rows(8 * p..8 * p + 8));
        let padded = shape.layer(&self.first, |plane, window, p| window.load(&bytes[p].planes()[plane]));
        let mut layer = respace(padded, shape.padded(), shape.lanes);
        drop(bytes);
        for wires in &self.later {
            let inverses = sboxes.invert_before(&layer, &|inverses| shape.mix(wires, inverses.clone()))?;
            drop(layer);
            layer = shape.mix(wires, inverses);
        }
        let inverses = respace(sboxes.invert(&layer)?, shape.lanes, shape.padded());
        drop(layer);
        let ciphertext = |wires| {
            let bytes = shape
                .layer(wires, |plane, window, slot| sbox_matrix(shape.load(&inverses, plane, window, slot)));
            bytes.map(|plane| {
                let mut bits = BitMatrix::zero(128, shape.lanes);
                let stride = bits.stride();
                (0..128).for_each(|i| {
                    bits.row_mut(i).copy_from_slice(&plane.row(i % 8)[i / 8 * stride..][..stride])
                });
                bits.clear_padding();
                bits.transpose()
            })
        };
        Ok(self.outputs.chunks(16).map(ciphertext).collect())
    }
}

/// What all layers of one evaluation have in common.
struct Shape {
    one: Vec<bool>,
    lanes: usize,
    group: usize,
}

impl Shape {
    /// The words in one row of a slot that is padded to whole words.
    fn stride(&self) -> usize {
        self.lanes.div_ceil(64)
    }

    fn padded(&self) -> usize {
        64 * self.stride()
    }

    #[inline(always)]
    fn load(&self, layer: &Shared, plane: usize, window: Window, slot: usize) -> Byte {
        window.shifted(slot * self.stride()).load(&layer.planes()[plane])
    }

    /// The public byte of every lane, given that of every group.
    fn spread(&self, key: &[u8]) -> BitMatrix {
        let mut out = BitMatrix::zero(8, self.lanes);
        let ones = u64::MAX >> 64usize.saturating_sub(self.group);
        for bit in 0..8 {
            let row = out.row_mut(bit);
            for (index, _) in key.iter().enumerate().filter(|(_, byte)| *byte >> bit & 1 == 1) {
                let first = index * self.group;
                row[first / 64..][..self.group.div_ceil(64)]
                    .iter_mut()
                    .for_each(|w| *w |= ones << (first % 64));
            }
        }
        out
    }

    /// A layer with one padded slot for each wire, which holds `byte` of the source plus the key.
    fn layer<T: Copy>(&self, wires: &[Wire<T>], byte: impl Fn(usize, Window, T) -> Byte) -> Shared {
        let mut layer = Shared::zero(self.one.len(), 8, wires.len() * self.padded());
        for (slot, wire) in wires.iter().enumerate() {
            let key = self.spread(&wire.key);
            for (plane, target) in layer.planes_mut().iter_mut().enumerate() {
                let one = Wide::splat(ct::mask(self.one[plane]));
                for window in sliced::windows(self.stride()) {
                    let value =
                        add(byte(plane, window, wire.source), window.load(&key).map(|bits| bits & one));
                    window.shifted(slot * self.stride()).store(target, value);
                }
            }
        }
        layer
    }

    /// Finishes the S-boxes of one round, and computes the inputs of the next.
    fn mix(&self, wires: &[Wire<[usize; 4]>], inverses: Shared) -> Shared {
        let inverses = respace(inverses, self.lanes, self.padded());
        let layer = self.layer(wires, |plane, window, [a, b, c, d]| {
            let load = |slot| self.load(&inverses, plane, window, slot);
            let [a, b, c, d] = [load(a), load(b), load(c), load(d)];
            add(times_x(sbox_matrix(add(a, b))), sbox_matrix(add(b, add(c, d))))
        });
        respace(layer, self.padded(), self.lanes)
    }
}

/// Changes the width of every slot of `layer`, by dropping or adding lanes at its end.
fn respace(layer: Shared, from: usize, to: usize) -> Shared {
    if from == to {
        return layer;
    }
    let slots = layer.lanes() / from;
    layer.map(|plane| {
        let mut out = BitMatrix::zero(8, slots * to);
        (0..slots).for_each(|slot| out.xor_lanes(slot * to, plane, slot * from..slot * from + from.min(to)));
        out
    })
}

type Byte = [Wide; 8];

#[inline(always)]
fn add(a: Byte, b: Byte) -> Byte {
    from_fn(|i| a[i] ^ b[i])
}

/// The linear part of the S-box's affine map.
#[inline(always)]
fn sbox_matrix(x: Byte) -> Byte {
    from_fn(|i| x[i] ^ x[(i + 4) % 8] ^ x[(i + 5) % 8] ^ x[(i + 6) % 8] ^ x[(i + 7) % 8])
}

#[inline(always)]
fn times_x(x: Byte) -> Byte {
    [x[7], x[0] ^ x[7], x[1], x[2] ^ x[7], x[3] ^ x[7], x[4], x[5], x[6]]
}

#[cfg(test)]
mod tests {
    use super::*;
    use tf_core::Prg;
    use tf_mpc::{Abb, clear::Clear, sboxes::Direct};

    /// Makes [`encrypt`] take its batch in turns.
    struct Narrow<'a>(Direct<'a>, usize);

    impl Sboxes for Narrow<'_> {
        fn one(&self) -> &[bool] {
            self.0.one()
        }
        fn invert(&mut self, bytes: &Shared) -> Result<Shared> {
            self.0.invert(bytes)
        }
        fn widest(&self) -> usize {
            self.1
        }
        fn meter(&mut self) -> &mut tf_net::Meter {
            self.0.meter()
        }
    }

    #[test]
    fn matches_the_cipher() {
        let mut coins = Prg::new([1; 32]);
        let shapes = [(1, 1), (17, 2), (5, 64), (3, 256)];
        for ((groups, group), widest) in shapes.into_iter().flat_map(|s| [(s, usize::MAX), (s, 500)]) {
            let blocks = coins.matrix(groups * group, 128);
            let first: Vec<_> = (0..groups).map(|_| coins.gf128()).collect();
            let keys = [0, 1, 256].map(|tweak| first.iter().map(|&k| k ^ Gf128::new(tweak << 112)).collect());
            let mut abb = Clear::alone([0; 32]);
            let shared = abb.constant(&blocks);
            let outputs = encrypt(&mut Narrow(Direct(&mut abb), widest), &shared, keys.clone()).unwrap();
            for (keys, output) in keys.iter().zip(outputs) {
                let encrypt = |(i, block)| Aes128::new(Vec::as_slice(keys)[i / group]).encrypt([block])[0];
                let expected: Vec<_> = blocks.to_elements().into_iter().enumerate().map(encrypt).collect();
                assert_eq!(output.planes()[0].to_elements(), expected);
            }
        }
    }
}
