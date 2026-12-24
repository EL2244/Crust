//! Halves of images: what each place sends, how the coordinator adds the parts, and how a sum opens.
use crate::Abort;
use crate::digits;
use crate::pack::Bits;
use crate::pack::bits_at;
use crate::params::CELL;
use crate::params::Form;
use crate::params::HALF_W;
use crate::params::K2;
use crate::params::Row;
use crate::wipe::Wiped;
use mldsa::Poly;
use mldsa::Q;
use mldsa::Stream;
use mldsa::ring;

/// Whether the modulus is a power of two, and its bits in this case.
fn even(row: &Row) -> bool {
    row.modulus().is_power_of_two()
}
fn width(row: &Row) -> usize {
    row.modulus().trailing_zeros() as usize
}
/// Bytes of half an image.
pub(crate) fn half_len(row: &Row) -> usize {
    if even(row) { HALF_W * width(row) / 8 } else { digits::len(row.grid) }
}
/// Appends half an image, whose values lie below the modulus. They leave the party, or are public already.
pub(crate) fn put_half(row: &Row, v: &[u16], out: &mut Vec<u8>) {
    ct::open_slice(v);
    if !even(row) {
        return digits::put(row.grid, v, out);
    }
    let mut bits = Bits::new(HALF_W * width(row));
    for p in 0..HALF_W {
        bits.put(u64::from(v[p]), width(row));
    }
    out.extend_from_slice(&bits.bytes.0);
}
/// The values of a string, if it is their one encoding.
pub(crate) fn take_half(row: &Row, b: &[u8]) -> Result<Vec<u16>, Abort> {
    if !even(row) {
        return digits::take(row.grid, b);
    }
    if b.len() != half_len(row) {
        return Err(Abort::Malformed);
    }
    let mut out = Vec::with_capacity(HALF_W);
    for p in 0..HALF_W {
        out.push(bits_at(b, width(row) * p, width(row)) as u16);
    }
    Ok(out)
}
/// The pad of one half where the modulus is a power of two.
fn even_pad(row: &Row, stream: &mut Stream, out: &mut [u16]) {
    let mut bytes = Wiped::new(vec![0u8; half_len(row)]);
    stream.squeeze(&mut bytes.0);
    for p in 0..HALF_W {
        out[p] = bits_at(&bytes.0, width(row) * p, width(row)) as u16;
    }
}
/// The pads of count halves from a stream, or None if it runs out.
pub(crate) fn pads(row: &Row, stream: &mut Stream, count: usize) -> Option<Wiped<Vec<u16>>> {
    let (mut out, mut fine) = (Wiped::new(vec![0u16; HALF_W * count]), true);
    for j in 0..count {
        let half = &mut out.0[HALF_W * j..HALF_W * (j + 1)];
        if even(row) {
            even_pad(row, stream, half);
        } else {
            fine &= digits::pad(row.grid, stream, half);
        }
    }
    if fine { Some(out) } else { None }
}

/// x - m if x is at least m, for x below 2 m.
fn fold(x: u32, m: u32) -> u32 {
    let less = x.wrapping_sub(m);
    less.wrapping_add(m & 0u32.wrapping_sub(less >> 31))
}
/// a + b and a - b modulo m, for values below m.
pub(crate) fn add(a: u32, b: u32, m: u32) -> u32 {
    fold(a.wrapping_add(b), m)
}
pub(crate) fn sub(a: u32, b: u32, m: u32) -> u32 {
    fold(a.wrapping_add(m).wrapping_sub(b), m)
}
/// The bracket: the cell of a value mod q, or the number of a point as it is.
fn bracket(row: &Row, x: u32) -> u32 {
    if row.grid == 0 { x.wrapping_add(x >> 10) >> 13 } else { x }
}
/// The bracket of a sum.
fn both(row: &Row, a: u32, b: u32) -> u32 {
    if row.grid == 0 { bracket(row, ring::add(a, b)) } else { add(a, b, row.modulus()) }
}
fn value(w: &[Poly], p: usize) -> u32 {
    w[p / 256][p % 256]
}
/// What place at sends of an attempt, before its pad. led is the image of the group that it leads, or of its pair,
/// and held that of the group that it holds, which only three signers read.
pub(crate) fn code(row: &Row, form: Form, at: usize, led: &[Poly], held: &[Poly], out: &mut [u16]) {
    let m = row.modulus();
    for p in 0..HALF_W {
        let q = p + HALF_W;
        let x = if form != Form::Three {
            bracket(row, value(led, p + HALF_W * (at % 2)))
        } else if at == 0 {
            sub(both(row, value(led, p), value(held, p)), bracket(row, value(held, q)), m)
        } else if at == 1 {
            sub(both(row, value(held, q), value(led, q)), bracket(row, value(led, p)), m)
        } else {
            add(bracket(row, value(held, p)), bracket(row, value(led, q)), m)
        };
        out[p] = x as u16;
    }
}
/// The places whose parts add up to the first and to the second half of a sum.
pub(crate) fn sources(form: Form) -> [[usize; 2]; 2] {
    if form == Form::Three { [[0, 2], [1, 2]] } else { [[0, 2], [1, 3]] }
}
/// The opened sum of an attempt, from the 1,536 values of its sum less the pads.
pub(crate) fn open(row: &Row, x: &[u16]) -> Vec<Poly> {
    let (mut w, step) = (vec![[0u32; 256]; K2], CELL / row.grid.max(1));
    for p in 0..2 * HALF_W {
        let v = u64::from(x[p]);
        w[p / 256][p % 256] = if row.grid == 0 {
            ((((2 * v + 2) * u64::from(Q)) >> 11) % u64::from(Q)) as u32
        } else {
            v as u32 * step
        };
    }
    w
}
