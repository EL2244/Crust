//! Byte encodings. Words are little-endian, and a reader accepts only canonical field elements.

use crate::field::{L, P};

pub type Res<T> = Result<T, &'static str>;

/// Plain words without padding, whose memory is their encoding.
pub trait Words: Copy {}
impl Words for u8 {}
impl Words for u32 {}
impl Words for u64 {}
impl Words for L {}
impl<T: Words, const N: usize> Words for [T; N] {}

pub fn bytes<T: Words>(v: &[T]) -> &[u8] {
    unsafe { std::slice::from_raw_parts(v.as_ptr() as *const u8, std::mem::size_of_val(v)) }
}

/// The bits of a set of slots.
pub fn bitmap(n: usize, set: &[usize]) -> Vec<u8> {
    let mut b = vec![0; n.div_ceil(8)];
    set.iter().for_each(|&i| b[i / 8] |= 1 << (i % 8));
    b
}

pub struct Reader<'a> {
    data: &'a [u8],
    pub at: usize,
}

impl<'a> Reader<'a> {
    pub fn new(data: &'a [u8]) -> Reader<'a> {
        Reader { data, at: 0 }
    }
    pub fn raw(&mut self, n: usize) -> Res<&'a [u8]> {
        let r = self.data.get(self.at..self.at + n).ok_or("too short")?;
        self.at += n;
        Ok(r)
    }
    /// An integer of n <= 8 bytes.
    pub fn int(&mut self, n: usize) -> Res<u64> {
        let mut t = [0u8; 8];
        t[..n].copy_from_slice(self.raw(n)?);
        Ok(u64::from_le_bytes(t))
    }
    pub fn words<const M: usize>(&mut self) -> Res<[u64; M]> {
        let mut o = [0; M];
        for x in o.iter_mut() {
            *x = self.int(8)?;
        }
        Ok(o)
    }
    pub fn digests(&mut self, n: usize) -> Res<Vec<[u64; 4]>> {
        (0..n).map(|_| self.words()).collect()
    }
    pub fn fps(&mut self, n: usize) -> Res<Vec<u64>> {
        (0..n).map(|_| self.int(8).and_then(|x| if x < P { Ok(x) } else { Err("not canonical") })).collect()
    }
    pub fn exts(&mut self, n: usize) -> Res<Vec<L>> {
        Ok(self.fps(2 * n)?.chunks(2).map(|c| L(c[0], c[1])).collect())
    }
    pub fn finish(&self) -> Res<()> {
        if self.at == self.data.len() { Ok(()) } else { Err("too long") }
    }
}
