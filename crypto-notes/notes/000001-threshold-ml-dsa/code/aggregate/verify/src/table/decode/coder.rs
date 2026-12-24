//! The range decoder, and the reader of integers.

use crate::table::decode::*;

pub(crate) const CHANNELS: usize = 34;

/// A source of bytes, each with its channel and its place in its integer.
pub(crate) trait Src {
    fn byte(&mut self, ch: usize, place: usize) -> Result<u8, Error>;
    /// The bytes not yet read.
    fn left(&self) -> usize;
}

pub(crate) struct Plain<'a> {
    pub(crate) b: &'a [u8],
    pub(crate) i: usize,
}

impl<'a> Src for Plain<'a> {
    fn byte(&mut self, _: usize, _: usize) -> Result<u8, Error> {
        let v = *self.b.get(self.i).ok_or(BAD)?;
        self.i += 1;
        Ok(v)
    }
    fn left(&self) -> usize {
        self.b.len() - self.i
    }
}

/// The range decoder, with a tree of probabilities for each channel and place. Places from 2 on share one.
pub(crate) struct Coded<'a> {
    pub(crate) body: &'a [u8],
    pub(crate) pos: usize,
    pub(crate) offset: u32,
    pub(crate) width: u32,
    pub(crate) probs: Vec<u16>,
    pub(crate) n: usize,
    pub(crate) done: usize,
    pub(crate) out: Option<Vec<u8>>,
}

impl<'a> Coded<'a> {
    pub(crate) fn next(&mut self) -> Result<u32, Error> {
        let v = *self.body.get(self.pos).ok_or(BAD)?;
        self.pos += 1;
        Ok(v as u32)
    }
    /// Takes one more byte into the window once the top byte of its width is zero.
    fn widen(&mut self) -> Result<(), Error> {
        if self.width >= 1 << 24 {
            return Ok(());
        }
        let low = self.next()?;
        self.width *= 256;
        self.offset = (self.offset % (1 << 24) * 256) | low;
        Ok(())
    }
    /// The weight of a zero, out of 2048, moved a 32nd of the way towards the side that came.
    fn moved(weight: u16, one: bool) -> u16 {
        if one {
            return weight - weight / 32;
        }
        weight + (2048 - weight) / 32
    }
    /// One decision. The weight at `node` cuts the window in two, and the offset lies in one of the parts:
    /// the lower one stands for a zero, the upper one for a one.
    fn decide(&mut self, node: usize) -> Result<bool, Error> {
        self.widen()?;
        let weight = self.probs[node];
        let lower = self.width / 2048 * weight as u32;
        let one = self.offset >= lower;
        self.offset -= if one { lower } else { 0 };
        self.width = if one { self.width - lower } else { lower };
        self.probs[node] = Self::moved(weight, one);
        Ok(one)
    }
}

impl<'a> Src for Coded<'a> {
    fn byte(&mut self, ch: usize, place: usize) -> Result<u8, Error> {
        if self.done >= self.n || ch >= CHANNELS {
            return Err(BAD);
        }
        let ctx = 3 * ch + place.min(2);
        let mut b = 0u8;
        for depth in 0..8usize {
            let one = self.decide(256 * ctx + (1 << depth) + b as usize)?;
            b = 2 * b + one as u8;
        }
        self.done += 1;
        if let Some(o) = &mut self.out {
            o.push(b)
        }
        Ok(b)
    }
    fn left(&self) -> usize {
        self.n - self.done
    }
}

pub(crate) struct Rd<S: Src> {
    pub(crate) s: S,
}

impl<S: Src> Rd<S> {
    /// An integer of at most 64 bits.
    pub(crate) fn v(&mut self, ch: usize) -> Result<u64, Error> {
        let mut x = 0u64;
        let mut k = 0;
        loop {
            let c = self.s.byte(ch, k)?;
            let part = (c & 0x7f) as u64;
            if k == 9 && c > 1 {
                return Err(BAD);
            }
            x |= part << (7 * k);
            if c & 0x80 == 0 {
                return Ok(x);
            }
            k += 1;
        }
    }
    /// A signed integer in zigzag form.
    pub(crate) fn z(&mut self, ch: usize) -> Result<i64, Error> {
        let u = self.v(ch)?;
        let half = (u >> 1) as i64;
        Ok(if u & 1 == 0 { half } else { -half - 1 })
    }
    pub(crate) fn u32(&mut self, ch: usize) -> Result<u32, Error> {
        let x = self.v(ch)?;
        if x > u32::MAX as u64 {
            return Err(BAD);
        }
        Ok(x as u32)
    }
    /// A count of items, each of which takes at least one byte.
    pub(crate) fn count(&mut self, ch: usize) -> Result<usize, Error> {
        let n = self.v(ch)?;
        if n as u128 > self.s.left() as u128 {
            return Err(BAD);
        }
        ix(n)
    }
}
