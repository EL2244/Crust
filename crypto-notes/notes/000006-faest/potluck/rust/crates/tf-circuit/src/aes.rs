//! FAEST's PRG, which is AES-128 in counter mode, under many secret keys at once.
//!
//! A lane is one key. Each of the ten rounds is one call to [`Sboxes::invert`] on a *layer*:
//! eight rows that hold, side by side in *slots*, every S-box input of that round, for all blocks
//! and the key schedule. Blocks under one key differ in a few public bytes, so most S-boxes of
//! their first two rounds coincide and get one slot.

use crate::aes_steps::{SBOX_CONSTANT, shifted};
use faest::hash::Iv;
use faest::tree::prg_input;
use std::array::from_fn;
use tf_core::aes::RCON;
use tf_core::sliced::{self, Wide, Window};
use tf_core::{BitMatrix, ct};
use tf_mpc::sboxes::Sboxes;
use tf_mpc::{Result, Shared};

const ROUNDS: usize = 10;

/// One PRG output per key.
pub struct Stream<'a> {
    /// The IV and the tweak for each key.
    pub inputs: Vec<(&'a Iv, u32)>,
    /// The length of the output.
    pub bits: usize,
}

/// Expands each row of `keys`, of which there is at least one, into one row of every stream.
pub fn prg<const N: usize>(
    sboxes: &mut dyn Sboxes,
    keys: &Shared,
    streams: [Stream; N],
) -> Result<[Shared; N]> {
    let widest = sboxes.widest();
    prg_within(sboxes, keys, &streams, widest)
}

/// Takes the keys in turns, so that a layer has about `widest` lanes at most.
fn prg_within<const N: usize>(
    sboxes: &mut dyn Sboxes,
    keys: &Shared,
    streams: &[Stream; N],
    widest: usize,
) -> Result<[Shared; N]> {
    let (count, planes) = (keys.rows(), keys.planes().len());
    let slots = 4 + streams.iter().map(|stream| 16 * stream.bits.div_ceil(128)).sum::<usize>();
    let turns = (count * slots).div_ceil(widest);
    let width = count.div_ceil(turns).next_multiple_of(64);
    let mut outputs = streams.each_ref().map(|stream| Shared::zero(planes, count, stream.bits));
    for first in (0..count).step_by(width) {
        let rows = first..count.min(first + width);
        let mut wiring = Wiring::default();
        let wires = streams.each_ref().map(|stream| wiring.stream(&stream.inputs[rows.clone()], stream.bits));
        let last = wiring.evaluate(sboxes, &keys.select_rows(rows).transpose())?;
        for (output, wires) in outputs.iter_mut().zip(&wires) {
            for (plane, target) in output.planes_mut().iter_mut().enumerate() {
                let part = last.output(plane, sboxes.one()[plane], wires).transpose();
                target.words_mut()[first * part.stride()..][..part.words().len()]
                    .copy_from_slice(part.words());
                target.clear_padding();
            }
        }
    }
    Ok(outputs)
}

/// A byte of the state just after AddRoundKey.
#[derive(PartialEq)]
struct Wire<T> {
    /// Its place in the block, and so its byte of the round key.
    position: usize,
    /// What the key byte is added to.
    source: T,
}

/// The distinct S-box inputs of every round, in slot order. It depends only on public values.
#[derive(Default)]
struct Wiring {
    /// The source is a plaintext byte for each lane, with one row per bit.
    first: Vec<Wire<BitMatrix>>,
    /// The source is the slots of the round before that MixColumns multiplies by 2, 3, 1 and 1.
    later: [Vec<Wire<[usize; 4]>>; ROUNDS - 1],
}

/// The slots given so far to one block, by round and position.
type Assigned = [[Option<usize>; 16]; ROUNDS];

fn push<T>(list: &mut Vec<T>, item: T) -> usize {
    list.push(item);
    list.len() - 1
}

fn find_or_push<T: PartialEq>(list: &mut Vec<T>, item: T) -> usize {
    list.iter().position(|other| *other == item).unwrap_or_else(|| push(list, item))
}

impl Wiring {
    /// Adds the S-boxes that a stream needs. Returns its bytes, with slots of the last round as sources.
    fn stream(&mut self, inputs: &[(&Iv, u32)], bits: usize) -> Vec<Wire<usize>> {
        let mut wires = Vec::new();
        for counter in 0..bits.div_ceil(128) {
            let block: Vec<_> =
                inputs.iter().map(|&(iv, tweak)| prg_input(iv, tweak, counter as u32)).collect();
            let block = BitMatrix::from_elements(&block).transpose();
            let mut assigned = Assigned::default();
            for position in 0..(bits.div_ceil(8) - 16 * counter).min(16) {
                let source = self.slot(&block, &mut assigned, ROUNDS - 1, shifted(position));
                wires.push(Wire { position, source });
            }
        }
        wires
    }

    /// The slot of one S-box of `block`, added along with those it depends on unless already there.
    fn slot(&mut self, block: &BitMatrix, assigned: &mut Assigned, round: usize, position: usize) -> usize {
        if let Some(slot) = assigned[round][position] {
            return slot;
        }
        let slot = if round == 0 {
            let source = block.select_rows(8 * position..8 * position + 8);
            find_or_push(&mut self.first, Wire { position, source })
        } else {
            let below = |rows| position - position % 4 + (position + rows) % 4;
            let source = from_fn(|rows| self.slot(block, assigned, round - 1, shifted(below(rows))));
            // From the third round on, every byte depends on the whole block, so none can be shared.
            let add = if round == 1 { find_or_push } else { push };
            add(&mut self.later[round - 1], Wire { position, source })
        };
        *assigned[round][position].insert(slot)
    }

    /// Runs all rounds under `keys`, which has one row per key bit, and returns the last.
    fn evaluate(&self, sboxes: &mut dyn Sboxes, keys: &Shared) -> Result<Round> {
        let key = from_fn(|position| keys.select_rows(8 * position..8 * position + 8));
        let mut round = Round { key, inverses: Shared::zero(keys.planes().len(), 8, 0) };
        let one = &sboxes.one().to_vec();
        let mut layer = round.layer(one, self.first.len(), |at, slot| {
            let plaintext = at.window.load(&self.first[slot].source).map(|bits| bits & at.one);
            add(round.key_byte(at, self.first[slot].position), plaintext)
        });
        for (wires, rcon) in self.later.iter().zip(RCON) {
            let step = |round: &mut Round, inverses| {
                round.advance(one, inverses, rcon);
                let layer = round.layer(one, wires.len(), |at, slot| round.mix(at, &wires[slot]));
                // This frees the old layer before the backend allocates.
                round.inverses = Shared::zero(one.len(), 8, 0);
                layer
            };
            let inverses =
                sboxes.invert_before(&layer, &|inverses| step(&mut round.clone(), inverses.clone()))?;
            drop(layer);
            layer = step(&mut round, inverses);
        }
        round.advance(one, sboxes.invert(&layer)?, RCON[ROUNDS - 1]);
        Ok(round)
    }
}

/// Up to 512 lanes of one plane.
#[derive(Clone, Copy)]
struct Place {
    plane: usize,
    window: Window,
    /// This plane's share of 1, in every lane.
    one: Wide,
}

impl Place {
    /// The places that cover `lanes` lanes of one plane.
    #[inline(always)]
    fn all(plane: usize, one: bool, lanes: usize) -> impl Iterator<Item = Self> {
        let one = Wide::splat(ct::mask(one));
        sliced::windows(lanes.div_ceil(64)).map(move |window| Self { plane, window, one })
    }

    /// The share of a public byte.
    #[inline(always)]
    fn constant(self, value: u8) -> Byte {
        from_fn(|bit| if value >> bit & 1 == 1 { self.one } else { Wide::ZERO })
    }
}

/// The result of one round.
#[derive(Clone)]
struct Round {
    /// The bytes of the round key.
    key: [Shared; 16],
    /// The inverted layer, with each slot padded to whole words.
    inverses: Shared,
}

impl Round {
    fn lanes(&self) -> usize {
        self.key[0].lanes()
    }

    /// The words in one row of a padded slot.
    fn stride(&self) -> usize {
        self.lanes().div_ceil(64)
    }

    #[inline(always)]
    fn key_byte(&self, at: Place, position: usize) -> Byte {
        at.window.load(&self.key[position].planes()[at.plane])
    }

    #[inline(always)]
    fn inverse(&self, at: Place, slot: usize) -> Byte {
        at.window.shifted(slot * self.stride()).load(&self.inverses.planes()[at.plane])
    }

    /// The next layer: `slots` slots given by `byte`, then the rotated last word of the round key.
    fn layer(&self, one: &[bool], slots: usize, byte: impl Fn(Place, usize) -> Byte) -> Shared {
        let build = |(plane, &one)| {
            let mut layer = BitMatrix::zero(8, (slots + 4) * 64 * self.stride());
            for slot in 0..slots + 4 {
                for at in Place::all(plane, one, self.lanes()) {
                    let value = if slot < slots {
                        byte(at, slot)
                    } else {
                        self.key_byte(at, [13, 14, 15, 12][slot - slots])
                    };
                    at.window.shifted(slot * self.stride()).store(&mut layer, value);
                }
            }
            layer
        };
        respace(
            Shared::from_planes(one.iter().enumerate().map(build).collect()),
            64 * self.stride(),
            self.lanes(),
        )
    }

    /// Takes the inverted layer, and one step of the key schedule.
    fn advance(&mut self, one: &[bool], inverses: Shared, rcon: u8) {
        let lanes = self.lanes();
        let first_key_slot = inverses.lanes() / lanes - 4;
        self.inverses = respace(inverses, lanes, 64 * self.stride());
        for (position, constant) in [rcon, 0, 0, 0].into_iter().enumerate() {
            for (plane, &one) in one.iter().enumerate() {
                for at in Place::all(plane, one, lanes) {
                    let byte =
                        add(self.finish(at, first_key_slot + position, position), at.constant(constant));
                    at.window.store(&mut self.key[position].planes_mut()[plane], byte);
                }
                self.key[position].planes_mut()[plane].clear_padding();
            }
        }
        for position in 4..16 {
            let (done, rest) = self.key.split_at_mut(position);
            rest[0] ^= &done[position - 4];
        }
    }

    /// Finishes one S-box and adds a byte of the round key.
    #[inline(always)]
    fn finish(&self, at: Place, slot: usize, position: usize) -> Byte {
        let substituted = add(sbox_matrix(self.inverse(at, slot)), at.constant(SBOX_CONSTANT));
        add(substituted, self.key_byte(at, position))
    }

    /// Finishes four S-boxes, then computes one byte of MixColumns and AddRoundKey.
    #[inline(always)]
    fn mix(&self, at: Place, wire: &Wire<[usize; 4]>) -> Byte {
        let [a, b, c, d] = wire.source;
        let [a, b, c, d] =
            [self.inverse(at, a), self.inverse(at, b), self.inverse(at, c), self.inverse(at, d)];
        let mixed = add(times_x(sbox_matrix(add(a, b))), sbox_matrix(add(b, add(c, d))));
        // MixColumns maps a column of the S-box's constant to itself.
        add(add(mixed, at.constant(SBOX_CONSTANT)), self.key_byte(at, wire.position))
    }

    /// One plane of a stream, from the last round, with one row per output bit.
    fn output(&self, plane: usize, one: bool, wires: &[Wire<usize>]) -> BitMatrix {
        let mut output = BitMatrix::zero(8 * wires.len(), self.lanes());
        let mut byte = BitMatrix::zero(8, self.lanes());
        for (wire, rows) in wires.iter().zip(output.words_mut().chunks_exact_mut(8 * self.stride())) {
            for at in Place::all(plane, one, self.lanes()) {
                at.window.store(&mut byte, self.finish(at, wire.source, wire.position));
            }
            rows.copy_from_slice(byte.words());
        }
        output.clear_padding();
        output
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

    #[test]
    fn matches_counter_mode() {
        let mut coins = Prg::new([1; 32]);
        // A typical IV, one whose counter and tweak carry into the next byte, and one where both wrap.
        for iv in [[0x11; 16], [0xfe; 16], [0xff; 16]] {
            for (count, widest) in [(1, usize::MAX), (7, usize::MAX), (576, usize::MAX), (300, 1 << 14)] {
                let keys = coins.matrix(count, 128);
                let streams = [(0, 256), (1 << 31, 750), (77, 9)].map(|(tweak, bits)| Stream {
                    inputs: (0..count as u32).map(|i| (&iv, tweak + i)).collect(),
                    bits,
                });
                let mut abb = Clear::alone([0; 32]);
                let shared = abb.constant(&keys);
                let outputs = prg_within(&mut Direct(&mut abb), &shared, &streams, widest).unwrap();
                for (stream, output) in streams.iter().zip(outputs) {
                    let encrypt = |(key, &(iv, tweak))| faest::tree::prg::<6>(key, iv, tweak);
                    let blocks: Vec<_> =
                        keys.to_elements().into_iter().zip(&stream.inputs).flat_map(encrypt).collect();
                    let expected =
                        BitMatrix::from_elements(&blocks).reshape(count, 768).slice_lanes(0..stream.bits);
                    assert_eq!(output.planes()[0], expected);
                }
            }
        }
    }

    /// Counts layers.
    struct Layers<'a>(Direct<'a>, usize);

    impl Sboxes for Layers<'_> {
        fn one(&self) -> &[bool] {
            self.0.one()
        }

        fn invert(&mut self, bytes: &Shared) -> Result<Shared> {
            self.1 += 1;
            self.0.invert(bytes)
        }

        fn meter(&mut self) -> &mut tf_net::Meter {
            self.0.meter()
        }
    }

    #[test]
    fn keys_take_as_few_turns_as_the_width_allows() {
        // Two blocks and the key schedule have 36 S-boxes.
        for (widest, turns) in [(256 * 36, 1), (256 * 36 - 1, 2), (128 * 36, 2), (64 * 36, 4)] {
            let (mut abb, iv) = (Clear::alone([0; 32]), [0; 16]);
            let (keys, mut layers) = (abb.random(256, 128).unwrap(), Layers(Direct(&mut abb), 0));
            prg_within(&mut layers, &keys, &[Stream { inputs: vec![(&iv, 0); 256], bits: 256 }], widest)
                .unwrap();
            assert_eq!(layers.1, ROUNDS * turns);
        }
    }
}
