//! A challenge: the stream rho(prefix, j), j = 0, 1, .., read in order. A raw seed stands at its head.
use crate::{
    field::{El, Gf},
    sha::Midstate,
};
#[derive(Clone)]
pub struct Stream {
    mid: Midstate,
    buf: Vec<u8>,
    at: usize,
    pub raw: Option<Vec<u8>>,
}
impl Stream {
    /// the prefix, whose first bytes fix its length, is padded with zeros to whole blocks
    pub fn new(prefix: &[u8]) -> Stream {
        let mut b = prefix.to_vec();
        b.resize(b.len().next_multiple_of(64), 0);
        Stream { mid: Midstate::new(&b), buf: vec![], at: 0, raw: None }
    }
    pub fn bytes(&mut self, n: usize) -> &[u8] {
        if self.at + n > self.buf.len() {
            self.buf = self.mid.stream((self.at + n).max(2 * self.buf.len()).next_multiple_of(32));
        }
        self.at += n;
        &self.buf[self.at - n..self.at]
    }
    pub fn u64(&mut self) -> u64 {
        u64::from_le_bytes(self.bytes(8).try_into().unwrap())
    }
    /// uniform below n, by rejection
    pub fn below(&mut self, n: u64) -> u64 {
        let m = u64::MAX >> (n - 1).leading_zeros().min(63);
        loop {
            let x = self.u64() & m;
            if x < n {
                return x;
            }
        }
    }
    pub fn el(&mut self, f: &Gf) -> El {
        u128::from_le_bytes(self.bytes(16).try_into().unwrap()) & f.mask
    }
    pub fn els(&mut self, f: &Gf, n: usize) -> Vec<El> {
        let m = f.mask;
        self.bytes(16 * n).chunks(16).map(|c| u128::from_le_bytes(c.try_into().unwrap()) & m).collect()
    }
    pub fn smalls(&mut self, l: u32, n: usize) -> Vec<u32> {
        self.bytes(4 * n).chunks(4).map(|c| u32::from_le_bytes(c.try_into().unwrap()) & ((1 << l) - 1)).collect()
    }
}
