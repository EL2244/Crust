//! The inner hash of the shared tools, section 2: Keccak-p[1600, 12] as a hash of words and as a transcript.
use crate::constants::DOM_TRANSCRIPT;
use crate::field::{E4, K};
use crate::{Reader, Refusal};

/// The offsets of rho, by lane x + 5 y (FIPS 202, Algorithm 2).
pub const RHO: [usize; 25] =
    [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];

/// The round constants of Keccak-f (FIPS 202, Algorithms 5 and 6).
#[rustfmt::skip]
pub const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, 0x000000000000808b,
    0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008a, 0x0000000000000088,
    0x0000000080008009, 0x000000008000000a, 0x000000008000808b, 0x800000000000008b, 0x8000000000008089,
    0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

/// Keccak-p[1600, 12]: rounds 12 to 23 of Keccak-f.
pub fn p12(s: &mut [u64; 25]) {
    mldsa::keccak::keccak_p(s, 12);
}

/// The seven words sg_0 to sg_6 that salt the inner hash; the low five bits of sg_5 are zero.
pub type SaltWords = [u64; 7];

/// An initial state: sg_0 to sg_5 in lanes 17 to 22, tag + 2^16 dom + 2^40 len in lane 23, and sg_6 in lane 24.
pub fn initial(salt: &SaltWords, tag: u64, dom: u64, len: u64) -> [u64; 25] {
    let mut s = [0u64; 25];
    for i in 0..6 {
        s[17 + i] = salt[i];
    }
    s[23] = tag.wrapping_add(dom << 16).wrapping_add(len << 40);
    s[24] = salt[6];
    s
}

/// Call(s, ws): lanes 0 to 16 take ws then zeros, and p12 runs.
fn call(s: &mut [u64; 25], ws: &[u64]) {
    for l in 0..17 {
        s[l] = if l < ws.len() { ws[l] } else { 0 };
    }
    p12(s);
}

/// Hash(ws, dom, tag): one call for each 16 words (at least one), with no padding, then lanes 0 to 6.
pub fn hash(salt: &SaltWords, ws: &[u64], dom: u64, tag: u64) -> [u64; 7] {
    calls(initial(salt, tag, dom, ws.len() as u64), ws)
}

/// HashCounted(ws, dom, tag): Hash on (|ws|) || ws, from an initial state with len = 0.
pub fn hash_counted(salt: &SaltWords, ws: &[u64], dom: u64, tag: u64) -> [u64; 7] {
    calls(initial(salt, tag, dom, 0), &[&[ws.len() as u64], ws].concat())
}

/// The calls of a hash from a state, then lanes 0 to 6.
fn calls(mut s: [u64; 25], ws: &[u64]) -> [u64; 7] {
    let n = if ws.is_empty() { 1 } else { ws.len().div_ceil(16) };
    for i in 0..n {
        let end = if 16 * i + 16 < ws.len() { 16 * i + 16 } else { ws.len() };
        call(&mut s, &ws[16 * i..end]);
    }
    let mut d = [0u64; 7];
    d.copy_from_slice(&s[..7]);
    d
}

/// The transcript of an inner proof or of the fold, reading proof words as it goes.
pub struct Transcript<'a> {
    /// The chaining state.
    cv: [u64; 25],
    /// Words absorbed since the last call, at most 16.
    pending: Vec<u64>,
    /// The input of the last call, from which later blocks of output are drawn.
    inp: [u64; 25],
    /// The block of output being read, with sq words taken.
    buf: [u64; 25],
    sq: usize,
    /// The counter of extra output blocks.
    j: u64,
    /// Whether any call has been made.
    called: bool,
    /// The proof's words.
    pub proof: Reader<'a>,
}

impl<'a> Transcript<'a> {
    /// Init(tag) under a salt: dom 0x2c and len 0.
    pub fn new(salt: &SaltWords, tag: u64, proof: &'a [u64]) -> Self {
        let cv = initial(salt, tag, DOM_TRANSCRIPT, 0);
        Transcript {
            cv,
            pending: Vec::new(),
            inp: [0; 25],
            buf: [0; 25],
            sq: 0,
            j: 0,
            called: false,
            proof: Reader::new(proof),
        }
    }
    /// Flush: the pending words and the chaining state make one call.
    fn flush(&mut self) {
        let mut inp = self.cv;
        for l in 0..17 {
            inp[l] = if l < self.pending.len() { self.pending[l] } else { 0 };
        }
        self.inp = inp;
        p12(&mut inp);
        self.cv = inp;
        self.buf = inp;
        self.sq = 0;
        self.j = 0;
        self.pending.clear();
        self.called = true;
    }
    /// Absorb(w).
    pub fn absorb(&mut self, w: u64) {
        if self.pending.len() == 16 {
            self.flush();
        }
        self.pending.push(w);
    }
    /// Boundary: a call if a word is pending.
    pub fn boundary(&mut self) {
        if !self.pending.is_empty() {
            self.flush();
        }
    }
    /// Squeeze(n), n <= 7.
    fn squeeze(&mut self, n: usize) -> Result<&[u64], Refusal> {
        if !self.pending.is_empty() || !self.called {
            self.flush();
        } else if self.sq + n > 7 {
            if self.j >= 31 {
                return Err(Refusal::Proof("a transcript drew too long"));
            }
            self.j += 1;
            let mut s = self.inp;
            s[22] ^= self.j;
            p12(&mut s);
            self.buf = s;
            self.sq = 0;
        }
        self.sq += n;
        #[cfg(test)]
        self.buf[self.sq - n..self.sq].iter_mut().for_each(|w| *w = crate::plant::word(*w));
        Ok(&self.buf[self.sq - n..self.sq])
    }
    /// ReadK: one proof word, absorbed.
    pub fn read_k(&mut self) -> Result<u64, Refusal> {
        let w = self.proof.take(1)?[0];
        self.absorb(w);
        Ok(w)
    }
    /// Hint(n): n proof words, not absorbed.
    pub fn hint(&mut self, n: usize) -> Result<&'a [u64], Refusal> {
        self.proof.take(n)
    }
    /// ReadE: four proof words as an element of E4, never split across calls.
    pub fn read_e(&mut self) -> Result<E4, Refusal> {
        if self.pending.len() + 4 > 16 {
            self.flush();
        }
        let w = self.proof.take(4)?;
        for i in 0..4 {
            self.absorb(w[i]);
        }
        Ok(E4::from_words(w))
    }
    /// n ReadE in turn.
    pub fn read_es(&mut self, n: usize) -> Result<Vec<E4>, Refusal> {
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(self.read_e()?);
        }
        Ok(v)
    }
    /// ReadList(n): 4 n words, limb-major, each limb absorbed 16 words a call.
    pub fn read_list(&mut self, n: usize) -> Result<Vec<E4>, Refusal> {
        let w = self.proof.take(4 * n)?;
        self.boundary();
        for l in 0..4 {
            let limb = &w[l * n..(l + 1) * n];
            for run in limb.chunks(16) {
                self.pending.extend_from_slice(run);
                self.flush();
            }
        }
        let mut v = Vec::with_capacity(n);
        for i in 0..n {
            v.push(E4([K(w[i]), K(w[n + i]), K(w[2 * n + i]), K(w[3 * n + i])]));
        }
        Ok(v)
    }
    /// ReadDigests(n): 7 n words, two digests a call.
    pub fn read_digests(&mut self, n: usize) -> Result<Vec<[u64; 7]>, Refusal> {
        let w = self.proof.take(7 * n)?;
        self.boundary();
        for run in w.chunks(14) {
            self.pending.extend_from_slice(run);
            self.flush();
        }
        let mut v = Vec::with_capacity(n);
        for i in 0..n {
            let mut d = [0u64; 7];
            d.copy_from_slice(&w[7 * i..7 * i + 7]);
            v.push(d);
        }
        Ok(v)
    }
    /// ChalE: four drawn words as an element of E4.
    pub fn chal_e(&mut self) -> Result<E4, Refusal> {
        Ok(E4::from_words(self.squeeze(4)?))
    }
    /// n ChalE in turn.
    pub fn chal_es(&mut self, n: usize) -> Result<Vec<E4>, Refusal> {
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(self.chal_e()?);
        }
        Ok(v)
    }
    /// ChalW: one drawn word.
    pub fn chal_w(&mut self) -> Result<u64, Refusal> {
        Ok(self.squeeze(1)?[0])
    }
    /// ChalF: nine drawn words (Squeeze(7), then Squeeze(2)), kept as words.
    pub fn chal_f(&mut self) -> Result<[u64; 9], Refusal> {
        let mut f = [0u64; 9];
        f[..7].copy_from_slice(self.squeeze(7)?);
        f[7..].copy_from_slice(self.squeeze(2)?);
        Ok(f)
    }
    /// ReadF: five ReadK, a value in F_hf kept as words.
    pub fn read_f(&mut self) -> Result<[u64; 5], Refusal> {
        let mut f = [0u64; 5];
        for i in 0..5 {
            f[i] = self.read_k()?;
        }
        Ok(f)
    }
    /// Grind(g): a nonce word is absorbed, and the next drawn word must have g low zero bits.
    pub fn grind(&mut self, g: u32) -> Result<(), Refusal> {
        self.read_k()?;
        let w = self.chal_w()?;
        if w & ((1u64 << g) - 1) != 0 {
            return Err(Refusal::Proof("grinding"));
        }
        Ok(())
    }
}
