//! The transcript of the outer proof (shared tools, section 3): rounds of the outer oracle, and the block of nonces.
use crate::constants::THR;
use crate::field::{E2, E4, K};
use crate::oracle::{Key, RoundOutput, round};
use crate::{Reader, Refusal};

/// The transcript of the outer proof: rounds under the proof's key, and the block of nonces.
pub struct Rounds<'a> {
    /// The proof's key st.
    key: Key,
    /// The chaining value, eight words; zero before round 0.
    cv: [u64; 8],
    /// The open message.
    msg: Vec<u64>,
    /// The number of the next round.
    round: u16,
    /// The system byte, which every round's call holds.
    system: u8,
    /// The output of the last round, which the draws read.
    out: Option<RoundOutput>,
    /// The nonce block and the number of its bits used.
    block: &'a [u64],
    used: usize,
    /// The proof's words after the block.
    pub proof: Reader<'a>,
}

impl<'a> Rounds<'a> {
    /// Takes the nonce block of block_words words from the front of the proof, for a proof under key.
    pub fn new(system: u8, key: Key, proof: &'a [u64], block_words: usize) -> Result<Self, Refusal> {
        let mut r = Reader::new(proof);
        let block = r.take(block_words)?;
        Ok(Rounds { key, cv: [0; 8], msg: Vec::new(), round: 0, system, out: None, block, used: 0, proof: r })
    }
    /// Absorb: appends words to the open message.
    pub fn absorb(&mut self, ws: &[u64]) {
        self.msg.extend_from_slice(ws);
    }
    /// The next drawn word; new words first make the next round's call.
    pub fn draw(&mut self) -> u64 {
        if !self.msg.is_empty() || self.out.is_none() {
            let o = round(&self.key, self.system, self.round, &self.cv, &self.msg);
            self.cv = o.cv;
            self.out = Some(o);
            self.msg.clear();
            self.round = self.round.wrapping_add(1);
        }
        let w = match self.out.as_mut() {
            Some(o) => o.word(),
            None => 0,
        };
        #[cfg(test)]
        let w = crate::plant::word(w);
        w
    }
    /// Read: two proof words as an element of E2, absorbed.
    pub fn read(&mut self) -> Result<E2, Refusal> {
        let w = self.proof.take(2)?;
        self.absorb(w);
        Ok(E2::from_words(w))
    }
    /// n Read in turn.
    pub fn reads(&mut self, n: usize) -> Result<Vec<E2>, Refusal> {
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(self.read()?);
        }
        Ok(v)
    }
    /// Read4: four proof words as an element of E4, absorbed.
    pub fn read4(&mut self) -> Result<E4, Refusal> {
        let w = self.proof.take(4)?;
        self.absorb(w);
        Ok(E4::from_words(w))
    }
    /// ReadList(n): 2 n words, limb-major, absorbed.
    pub fn read_list(&mut self, n: usize) -> Result<Vec<E2>, Refusal> {
        let w = self.proof.take(2 * n)?;
        self.absorb(w);
        let mut v = Vec::with_capacity(n);
        for i in 0..n {
            v.push(E2([K(w[i]), K(w[n + i])]));
        }
        Ok(v)
    }
    /// ReadRoot: four words, absorbed.
    pub fn read_root(&mut self) -> Result<[u64; 4], Refusal> {
        let w = self.proof.take(4)?;
        self.absorb(w);
        Ok([w[0], w[1], w[2], w[3]])
    }
    /// Chal: two drawn words as an element of E2.
    pub fn chal(&mut self) -> E2 {
        let a = self.draw();
        let b = self.draw();
        E2([K(a), K(b)])
    }
    /// n Chal in turn.
    pub fn chals(&mut self, n: usize) -> Vec<E2> {
        let mut v = Vec::with_capacity(n);
        for _ in 0..n {
            v.push(self.chal());
        }
        v
    }
    /// Hint(n): n proof words, not absorbed.
    pub fn hint(&mut self, n: usize) -> Result<&'a [u64], Refusal> {
        self.proof.take(n)
    }
    /// The next width bits of the nonce block, from bit 0 up.
    fn block_bits(&mut self, width: usize) -> Result<u64, Refusal> {
        let mut v = 0u64;
        for i in 0..width {
            let b = self.used + i;
            if b / 64 >= self.block.len() {
                return Err(Refusal::Proof("nonce block"));
            }
            v |= ((self.block[b / 64] >> (b % 64)) & 1) << i;
        }
        self.used += width;
        Ok(v)
    }
    /// Nonce(g + 64 e): passes with chance 2^-g thr_e / 256.
    pub fn nonce(&mut self, ge: u32) -> Result<(), Refusal> {
        let (g, e) = (ge % 64, (ge / 64) as usize);
        let val = self.block_bits(nonce_width(ge))?;
        self.absorb(&[val]);
        let w = self.draw();
        if w & ((1u64 << g) - 1) != 0 || (w >> g) & 255 >= THR[e] {
            return Err(Refusal::Proof("grinding"));
        }
        Ok(())
    }
    /// Pow(deg) = Nonce(ceil(log2 deg) + 14).
    pub fn pow(&mut self, deg: u64) -> Result<(), Refusal> {
        self.nonce(ceil_log2(deg) + 14)
    }
    /// Whether the bits of the block after the last one used are zero.
    pub fn block_rest_zero(&self) -> bool {
        let mut ok = true;
        for b in self.used..64 * self.block.len() {
            ok &= (self.block[b / 64] >> (b % 64)) & 1 == 0;
        }
        ok
    }
}

/// The bits of the block that Nonce(g + 64 e) takes: g + 5 if e = 0, else g + 6.
pub fn nonce_width(ge: u32) -> usize {
    (ge % 64 + if ge / 64 == 0 { 5 } else { 6 }) as usize
}

/// ceil(log2 x), with 0 for x <= 1.
pub fn ceil_log2(x: u64) -> u32 {
    if x <= 1 { 0 } else { 64 - (x - 1).leading_zeros() }
}
