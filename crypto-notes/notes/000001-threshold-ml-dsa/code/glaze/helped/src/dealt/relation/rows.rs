//! Random sums that show that values are short. A first call, on the fixed parts of a proof and then the 96 masked row
//! masks as one part (10 bytes each), gives h_0 in 64 bytes and then the matrix, row by row: an entry is the residue
//! modulo 5, less 2, of the next byte below 255. A sum z travels as z + 23 b_0 in the bits of its scale. A second call,
//! on h_0 and the packed sums, gives the digest that starts the folding and then the weights in K.
use crate::Abort;
use crate::dealt::fp;
use crate::dealt::fp::Ext;
use crate::dealt::fp::Fp;
use core::hint::black_box;
use glaze::draw::Draw;
use mldsa::keccak::Stream;
use mldsa::keccak::Xof;
use pingo::hash;
use pingo::hash::Digest;
use pingo::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Rows.
pub const ROWS: usize = 96;
/// The most draws of the row masks.
const TRIES: usize = 1 << 13;
const BLOCK: usize = 136;

/// The bound b_0, and the bits of a mask and of a sum.
#[derive(Clone, Copy)]
pub struct Scale {
    /// b_0.
    pub b0: i64,
    /// The bits.
    pub bits: u32,
}

impl Scale {
    /// Bytes of the sums.
    pub const fn len(self) -> usize {
        ROWS * self.bits as usize / 8
    }

    /// Reads the sums, each at most 23 b_0 in size.
    pub fn read(self, bytes: &[u8]) -> Result<Vec<i64>, Abort> {
        let values = wire::unpack(bytes, self.bits, ROWS)?;
        let (mut out, mut fine) = (Vec::with_capacity(ROWS), true);
        for t in 0..ROWS {
            fine &= values[t] as i64 <= 46 * self.b0;
            out.push(values[t] as i64 - 23 * self.b0);
        }
        if fine { Ok(out) } else { Err(Abort::Test) }
    }

    /// A mask, uniform from -24 b_0 to 24 b_0. The count of tries is opened.
    fn mask(self, d: &mut Draw) -> i64 {
        loop {
            let mut b = Zeroizing::new([0u8; 4]);
            d.fill(&mut b[..]);
            let y = (u32::from_le_bytes(*b) & ((1 << self.bits) - 1)) as i64;
            if ct::open(black_box((48 * self.b0).wrapping_sub(y)) >= 0) {
                return y.wrapping_sub(24 * self.b0);
            }
        }
    }
}

/// The entries of a matrix, as they come from a stream.
struct Entries {
    s: Stream,
    block: [u8; BLOCK],
    at: usize,
}

impl Drop for Entries {
    fn drop(&mut self) {
        self.block.zeroize();
    }
}

impl Entries {
    /// Ends the first call, and gives h_0.
    fn new(fixed: &Xof, masked: &[u8]) -> (Digest, Entries) {
        let (mut x, mut h) = (fixed.clone(), [0u8; 64]);
        x.absorb_string(masked);
        let mut s = x.finish();
        s.squeeze(&mut h);
        (h, Entries { s, block: [0; BLOCK], at: BLOCK })
    }

    /// Fills one row. The places of refused bytes are opened.
    fn row(&mut self, out: &mut [i32]) {
        let mut i = 0;
        while i < out.len() {
            if self.at == BLOCK {
                self.s.squeeze(&mut self.block);
                self.at = 0;
            }
            let b = self.block[self.at] as i32;
            self.at += 1;
            out[i] = b.wrapping_sub((b.wrapping_mul(205) >> 10).wrapping_mul(5)).wrapping_sub(2);
            i += ct::open((b.wrapping_sub(255) >> 31) & 1) as usize;
        }
    }
}

/// A draw that has passed.
pub struct Drawn {
    /// The masked row masks, as sent.
    pub masked: Vec<u8>,
    /// The sums, as sent.
    pub sums: Vec<u8>,
    /// h_0.
    pub h: Digest,
}

/// The sums plus 23 b_0, up to the first row that fails, and whether all pass. The place of this row is opened.
fn sums(scale: Scale, e: &mut Entries, x: &[i64], y: &[i64], out: &mut [u32]) -> bool {
    let (mut row, mut t, mut pass) = (Zeroizing::new(vec![0i32; x.len()]), 0, true);
    while pass && t < ROWS {
        e.row(&mut row);
        let mut z = y[t].wrapping_add(23 * scale.b0);
        for i in 0..x.len() {
            z = z.wrapping_add((row[i] as i64).wrapping_mul(x[i]));
        }
        pass = ct::open(black_box(z | (46 * scale.b0).wrapping_sub(z)) >= 0);
        out[t] = z as u32;
        t += 1;
    }
    pass
}

/// Draws row masks until all sums fit. x holds values below 2^50 in size, and zero the field masks of the row masks.
pub fn draw(scale: Scale, fixed: &Xof, x: &[i64], zero: &[Fp], d: &mut Draw) -> Result<Drawn, Abort> {
    let mut y = Zeroizing::new(vec![0i64; ROWS]);
    let mut masked = Zeroizing::new(Vec::with_capacity(fp::BYTES * ROWS));
    let (mut z, mut tries) = (Zeroizing::new(vec![0u32; ROWS]), 0);
    let (mut h, mut pass) = (Zeroizing::new([0u8; 64]), false);
    while !pass && tries < TRIES {
        masked.clear();
        for t in 0..ROWS {
            y[t] = scale.mask(d);
            (Fp::signed(y[t] as i128) - zero[t]).encode(&mut masked);
        }
        let (first, mut e) = Entries::new(fixed, &masked);
        *h = first;
        pass = sums(scale, &mut e, x, &y, &mut z);
        tries += 1;
    }
    if !pass {
        return Err(Abort::Own);
    }
    ct::open_slice(&z);
    ct::open_slice(&masked);
    let mut sums = Vec::with_capacity(scale.len());
    wire::pack(&z, scale.bits, &mut sums);
    Ok(Drawn { masked: masked.to_vec(), sums, h: ct::open(*h) })
}

/// The second call: the digest and the weights.
pub fn weights(label: &str, h: &Digest, sums: &[u8], count: usize) -> (Digest, Vec<Ext>) {
    let (mut s, mut next) = (hash::xof(label, &[h, sums]), [0u8; 64]);
    s.squeeze(&mut next);
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(Ext::draw(&mut s));
    }
    (next, out)
}

/// Residues in two halves of 40 bits, so that sums of small multiples fit 64 bits.
pub struct Halves(Vec<i64>, Vec<i64>);

impl Drop for Halves {
    fn drop(&mut self) {
        self.0.zeroize();
        self.1.zeroize();
    }
}

impl Halves {
    /// Of fewer than 2^21 residues.
    pub fn new(x: &[Fp]) -> Halves {
        let mut out = Halves(Vec::with_capacity(x.len()), Vec::with_capacity(x.len()));
        for i in 0..x.len() {
            out.0.push((x[i].value() as u64 & ((1 << 40) - 1)) as i64);
            out.1.push((x[i].value() >> 40) as i64);
        }
        out
    }

    /// The sum with weights from -2 to 2.
    pub fn sum(&self, row: &[i32]) -> Fp {
        let (x, y, mut low, mut high) = (&self.0[..row.len()], &self.1[..row.len()], 0i64, 0i64);
        for i in 0..row.len() {
            low = low.wrapping_add((row[i] as i64).wrapping_mul(x[i]));
            high = high.wrapping_add((row[i] as i64).wrapping_mul(y[i]));
        }
        Fp::signed(((high as i128) << 40).wrapping_add(low as i128))
    }
}

/// For a checker: h_0, and its points of y_t + <R_t, x> - z_t.
pub fn gaps(fixed: &Xof, masked: &[u8], x: &[Fp], y: &[Fp], z: &[i64]) -> (Digest, Zeroizing<Vec<Fp>>) {
    let ((h, mut e), halves) = (Entries::new(fixed, masked), Halves::new(x));
    let (mut row, mut out) = (vec![0i32; x.len()], Zeroizing::new(Vec::with_capacity(ROWS)));
    for t in 0..ROWS {
        e.row(&mut row);
        out.push(y[t] + halves.sum(&row) - Fp::signed(z[t] as i128));
    }
    (h, out)
}

/// Sums of zero under masks of zero, for a prover whose checkers leave the rows out.
#[cfg(any(test, feature = "lab"))]
pub fn none(scale: Scale, fixed: &Xof, zero: &[Fp]) -> Drawn {
    let (mut masked, mut sums) = (Vec::new(), Vec::new());
    zero[..ROWS].iter().for_each(|&r| (-r).encode(&mut masked));
    wire::pack(&[23 * scale.b0 as u32; ROWS], scale.bits, &mut sums);
    Drawn { h: Entries::new(fixed, &masked).0, masked, sums }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn entries_are_residues_of_bytes_below_255() {
        let fixed = Xof::labelled(b"pingo/test");
        let (mut row, mut bytes) = (vec![0; 3000], vec![0u8; 4000]);
        Entries::new(&fixed, b"x").1.row(&mut row);
        Entries::new(&fixed, b"x").1.s.squeeze(&mut bytes);
        let want: Vec<i32> =
            bytes.iter().filter(|&&b| b < 255).map(|&b| b as i32 % 5 - 2).take(3000).collect();
        assert!(row == want && bytes[..3000].contains(&255));
    }

    /// A prover whose rows never fit draws its masks 2^13 times.
    #[test]
    fn a_long_vector_takes_all_draws() {
        let (scale, start) = (Scale { b0: 1 << 24, bits: 30 }, || Draw::new("pingo/test", &[b"tries"]));
        let (mut used, mut counted, fixed) = (start(), start(), Xof::labelled(b"pingo/test"));
        assert!(draw(scale, &fixed, &[1 << 40; 64], &[Fp::ZERO; ROWS], &mut used).is_err());
        for _ in 0..8192 * ROWS {
            scale.mask(&mut counted);
        }
        assert_eq!(used.key(), counted.key());
    }

    #[test]
    fn sums_past_the_bound_are_refused() {
        let scale = Scale { b0: 1 << 24, bits: 30 };
        for (top, fine) in [(46 << 24, true), ((46 << 24) + 1, false)] {
            let (mut z, mut bytes) = ([0u32; ROWS], Vec::new());
            z[95] = top;
            wire::pack(&z, 30, &mut bytes);
            assert_eq!(scale.read(&bytes).is_ok(), fine);
            assert!(scale.read(&bytes[1..]).is_err());
        }
    }
}
