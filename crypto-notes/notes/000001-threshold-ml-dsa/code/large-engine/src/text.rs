//! Strings of bits. A message packs all its values with no fill between them, and the bits past the last one are zero.
use crate::Abort;
use crate::base::Base;
use crate::base::Bit;
use crate::base::Planes;
use crate::base::Ring;
use crate::base::mask;
use crate::base::words_of;

/// A string that grows, or that is read from its start.
#[derive(Default)]
pub(crate) struct Text {
    words: Vec<u64>,
    /// The bits written, or all bits of the string.
    len: usize,
    /// The bits read.
    at: usize,
}

impl Text {
    /// Appends count public values of a plane, each modulo 2^bits.
    pub fn put<B: Base>(&mut self, x: &[B::Word], count: usize, bits: usize) {
        self.words.resize((self.len + count * bits) / 64 + 2, 0);
        if B::RING == Ring::Bit {
            for i in 0..count.div_ceil(64) {
                let here = 64.min(count - 64 * i);
                self.add(B::word(x, i) & mask(here), here);
            }
        } else {
            for i in 0..count {
                self.add(B::get(x, i) & mask(bits.min(64)), bits.min(64));
                if bits > 64 {
                    self.add(B::high(x, i) & mask(bits - 64), bits - 64);
                }
            }
        }
    }

    fn add(&mut self, value: u64, bits: usize) {
        let (w, s) = (self.len / 64, self.len % 64);
        self.words[w] |= value << s;
        self.words[w + 1] |= (value >> 1) >> (63 - s);
        self.len += bits;
    }

    /// Appends all planes.
    pub fn put_all<B: Base>(&mut self, x: &Planes<B>, bits: usize) {
        for c in 0..x.planes {
            self.put::<B>(x.plane(c), x.count, bits);
        }
    }

    /// Appends the bytes of the string, which it marks as public.
    pub fn end(self, out: &mut Vec<u8>) {
        ct::open_slice(&self.words);
        out.reserve(self.len.div_ceil(8));
        for i in 0..self.len.div_ceil(8) {
            out.push((self.words[i / 8] >> (8 * (i % 8))) as u8);
        }
    }

    /// A string to read.
    pub fn of(b: &[u8]) -> Text {
        let mut words = vec![0u64; b.len() / 8 + 2];
        let whole = b.len() / 8;
        words_of(&mut words[..whole], b.as_chunks::<8>().0);
        for i in 0..b.len() % 8 {
            words[whole] |= (b[8 * whole + i] as u64) << (8 * i);
        }
        Text { words, len: 8 * b.len(), at: 0 }
    }

    fn next(&mut self, bits: usize) -> u64 {
        let (w, s) = (self.at / 64, self.at % 64);
        self.at += bits;
        (self.words[w] >> s | (self.words[w + 1] << 1) << (63 - s)) & mask(bits)
    }

    /// Adds the next count values to the lanes of a plane from lane to on.
    pub fn take<B: Base>(
        &mut self,
        out: &mut [B::Word],
        to: usize,
        count: usize,
        bits: usize,
    ) -> Result<(), Abort> {
        if self.at + count * bits > self.len {
            return Err(Abort::Malformed);
        }
        if B::RING == Ring::Bit {
            B::add_bits(out, to, &self.words, self.at, count);
            self.at += count;
            return Ok(());
        }
        let mut over = false;
        for i in 0..count {
            let value = self.next(bits.min(64));
            over |= B::RING == Ring::Q && value >= mldsa::Q as u64;
            B::put(out, to + i, value);
            if bits > 64 {
                B::put_high(out, to + i, self.next(bits - 64));
            }
        }
        if over { Err(Abort::Malformed) } else { Ok(()) }
    }

    /// The next planes.
    pub fn take_all<B: Base>(
        &mut self,
        planes: usize,
        count: usize,
        bits: usize,
    ) -> Result<Planes<B>, Abort> {
        let (mut out, mut read) = (Planes::new(planes, count), Ok(()));
        for c in 0..planes {
            if read.is_ok() {
                read = self.take::<B>(out.plane_mut(c), 0, count, bits);
            }
        }
        read?;
        Ok(out)
    }

    /// Malformed unless all has been read but for under eight bits, which are zero.
    pub fn done(&self) -> Result<(), Abort> {
        let mut rest = [0u64];
        let left = self.len - self.at;
        if left < 8 {
            Bit::add_lanes(&mut rest, 0, &self.words, self.at, left);
        }
        if left < 8 && rest[0] == 0 { Ok(()) } else { Err(Abort::Malformed) }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lanes_past_the_count_stay_out() {
        let (mut text, mut out) = (Text::default(), Vec::new());
        text.put::<Bit>(&[0xfd], 3, 1);
        text.put::<Bit>(&[0], 5, 1);
        text.end(&mut out);
        assert_eq!(out, [5]);
    }

    #[test]
    fn a_residue_out_of_range_in_an_early_plane_is_refused() {
        for (first, good) in [(mldsa::Q as u64 - 1, true), (mldsa::Q as u64, false)] {
            let (mut text, mut out) = (Text::default(), Vec::new());
            text.put::<crate::base::Wide>(&[first, 1, 2], 3, 23);
            text.end(&mut out);
            assert_eq!(Text::of(&out).take_all::<crate::base::Q>(3, 1, 23).is_ok(), good);
        }
    }
}
