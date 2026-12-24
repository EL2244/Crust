//! Bit strings for the wire and for messages, least significant bit first.
#[derive(Default, Clone)]
pub struct BitWriter {
    pub bytes: Vec<u8>,
    pub len: usize,
}
impl BitWriter {
    pub fn put(&mut self, mut x: u128, mut n: u32) {
        while n > 0 {
            let o = (self.len % 8) as u32;
            if o == 0 {
                self.bytes.push(0);
            }
            let t = (8 - o).min(n);
            *self.bytes.last_mut().unwrap() |= (x as u8 & (255u32 >> (8 - t)) as u8) << o;
            x >>= t;
            n -= t;
            self.len += t as usize;
        }
    }
    pub fn put_bytes(&mut self, b: &[u8]) {
        for x in b {
            self.put(*x as u128, 8);
        }
    }
    /// the first n bits of a message
    pub fn put_bits(&mut self, b: &[u8], n: usize) {
        self.put_bytes(&b[..n / 8]);
        if n % 8 > 0 {
            self.put(b[n / 8] as u128, n as u32 % 8);
        }
    }
    pub fn put_all<T: Copy + Into<u128>>(&mut self, x: &[T], n: u32) {
        for y in x {
            self.put((*y).into(), n);
        }
    }
    /// the low k bits, then the rest in unary
    pub fn put_rice(&mut self, x: u64, k: u32) {
        self.put(x as u128, k);
        for _ in 0..x >> k {
            self.put(1, 1);
        }
        self.put(0, 1);
    }
}
pub struct BitReader<'a> {
    pub bytes: &'a [u8],
    pub at: usize,
}
impl<'a> BitReader<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        BitReader { bytes, at: 0 }
    }
    pub fn get(&mut self, n: u32) -> Option<u128> {
        if self.at + n as usize > 8 * self.bytes.len() {
            return None;
        }
        let (mut x, mut i) = (0u128, 0);
        while i < n {
            let (o, b) = ((self.at % 8) as u32, self.bytes[self.at / 8]);
            let t = (8 - o).min(n - i);
            x |= ((b >> o) as u128 & ((1 << t) - 1)) << i;
            i += t;
            self.at += t as usize;
        }
        Some(x)
    }
    pub fn get_bytes(&mut self, n: usize) -> Option<Vec<u8>> {
        (0..n).map(|_| self.get(8).map(|x| x as u8)).collect()
    }
    /// n bits as a message
    pub fn get_bits(&mut self, n: usize) -> Option<Vec<u8>> {
        let mut b = self.get_bytes(n / 8)?;
        if n % 8 > 0 {
            b.push(self.get(n as u32 % 8)? as u8);
        }
        Some(b)
    }
    pub fn els(&mut self, count: usize, n: u32) -> Option<Vec<u128>> {
        (0..count).map(|_| self.get(n)).collect()
    }
    pub fn smalls(&mut self, count: usize, n: u32) -> Option<Vec<u32>> {
        (0..count).map(|_| self.get(n).map(|x| x as u32)).collect()
    }
    /// refuses a unary part above 'max'
    pub fn get_rice(&mut self, k: u32, max: u64) -> Option<u64> {
        let lo = self.get(k)? as u64;
        let mut hi = 0;
        while self.get(1)? == 1 {
            hi += 1;
            if hi > max {
                return None;
            }
        }
        Some(hi << k | lo)
    }
    /// nothing is left but zero bits in the last byte
    pub fn done(&mut self) -> bool {
        let n = 8 * self.bytes.len() - self.at;
        n < 8 && self.get(n as u32) == Some(0)
    }
}
pub fn pack<T: Copy + Into<u128>>(x: &[T], n: u32) -> Vec<u8> {
    let mut w = BitWriter::default();
    w.put_all(x, n);
    w.bytes
}
/// bits from..from + n of a bit vector, n <= 128; zero past its end
pub fn slice(w: &[u64], from: usize, n: u32) -> u128 {
    let (i, o) = (from / 64, from % 64);
    let g = |i: usize| *w.get(i).unwrap_or(&0) as u128;
    let x = (g(i) | g(i + 1) << 64) >> o | if o > 0 { g(i + 2) << (128 - o) } else { 0 };
    x & u128::MAX >> (128 - n)
}
