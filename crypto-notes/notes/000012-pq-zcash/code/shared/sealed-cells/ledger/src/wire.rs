//! Byte readers and writers.
use base::{bytes, words, Dg};

pub fn by(d: &Dg) -> Vec<u8> { bytes(d) }
pub fn dg(b: &[u8]) -> Dg { words(b).try_into().unwrap() }
/// A 32-byte slot of up to four words.
pub fn slot(w: &[u64]) -> Dg { std::array::from_fn(|i| *w.get(i).unwrap_or(&0)) }
pub fn xor(a: &[u8], b: &[u8]) -> Vec<u8> { a.iter().zip(b).map(|(x, y)| x ^ y).collect() }

pub fn put_size(o: &mut Vec<u8>, n: usize) {
    match n {
        0..=252 => o.push(n as u8),
        253..=0xffff => { o.push(253); o.extend((n as u16).to_le_bytes()) }
        _ => { o.push(254); o.extend((n as u32).to_le_bytes()) }
    }
}

pub struct Reader<'a> { b: &'a [u8] }
impl<'a> Reader<'a> {
    pub fn new(b: &'a [u8]) -> Self { Reader { b } }
    pub fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        if n > self.b.len() { return None; }
        let (x, r) = self.b.split_at(n);
        self.b = r;
        Some(x)
    }
    pub fn vec(&mut self, n: usize) -> Option<Vec<u8>> { self.take(n).map(|x| x.to_vec()) }
    pub fn u8(&mut self) -> Option<u8> { Some(self.take(1)?[0]) }
    pub fn u32(&mut self) -> Option<u32> { Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?)) }
    pub fn u64(&mut self) -> Option<u64> { Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?)) }
    pub fn dg(&mut self) -> Option<Dg> { Some(dg(self.take(32)?)) }
    /// Any of the three widths is read; the caller's test that re-encoding gives the same bytes refuses the longer forms.
    pub fn size(&mut self) -> Option<usize> {
        Some(match self.u8()? {
            253 => u16::from_le_bytes(self.take(2)?.try_into().ok()?) as usize,
            254 => self.u32()? as usize,
            255 => return None,
            n => n as usize,
        })
    }
    pub fn rest(&self) -> usize { self.b.len() }
}
