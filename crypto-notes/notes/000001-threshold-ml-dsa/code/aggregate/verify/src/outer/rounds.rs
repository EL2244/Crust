//! The transcript of an outer proof: rounds, nonces and trees (outer proof, section 3).

use crate::Check;
use crate::E;
use crate::Error;
use crate::check;
use crate::inner_hash::passes;
use crate::oracle::Chain;
use crate::outer::keccak_layers::FrontTx;
use crate::outer::params::nonce_width;
use crate::outer::params::pow_grind;
use crate::subfield::S2;
use aggregate_hash::frame::OUTER_DIGEST;
use aggregate_hash::frame::outer_tree;
use alloc::vec::Vec;

/// A digest of the trees.
pub(crate) type Digest = [u64; OUTER_DIGEST];

/// The transcript over a proof.
pub(crate) struct Rounds<'a> {
    chain: Chain,
    /// The block of nonces.
    block: &'a [u64],
    block_bits: usize,
    taken: usize,
    /// The words not yet read.
    rest: &'a [u64],
}
impl<'a> Rounds<'a> {
    /// Splits off the block of nonces and tests its unused bits.
    pub(crate) fn keyed(
        key: &[u64; 8],
        class: u8,
        nonce_bits: usize,
        proof: &'a [u64],
    ) -> Result<Self, Error> {
        let (block, rest) = proof.split_at_checked(nonce_bits.div_ceil(64)).ok_or(Error::Length)?;
        let used = nonce_bits % 64;
        let spare = if used == 0 { 0 } else { block[block.len() - 1] >> used };
        check(spare == 0, Check::NonceBlock)?;
        Ok(Self { chain: Chain::keyed(key, class), block, block_bits: nonce_bits, taken: 0, rest })
    }
    pub(crate) fn absorb(&mut self, w: &[u64]) {
        self.chain.absorb_words(w)
    }
    /// n words, not absorbed.
    pub(crate) fn hint(&mut self, n: usize) -> Result<&'a [u64], Error> {
        let (w, rest) = self.rest.split_at_checked(n).ok_or(Error::Length)?;
        self.rest = rest;
        Ok(w)
    }
    /// n words, absorbed.
    pub(crate) fn words(&mut self, n: usize) -> Result<&'a [u64], Error> {
        let w = self.hint(n)?;
        self.absorb(w);
        Ok(w)
    }
    fn array<const N: usize>(&mut self) -> Result<[u64; N], Error> {
        self.words(N)?.try_into().map_err(|_| Error::Length)
    }
    pub(crate) fn digest(&mut self) -> Result<Digest, Error> {
        self.array()
    }
    /// N elements of E2.
    pub(crate) fn read<const N: usize>(&mut self) -> Result<[S2; N], Error> {
        let w = self.words(2 * N)?;
        let mut out = [S2([0; 2]); N];
        for i in 0..N {
            out[i] = S2([w[2 * i], w[2 * i + 1]])
        }
        Ok(out)
    }
    /// n elements of E2, one after another.
    pub(crate) fn read_n(&mut self, n: usize) -> Result<Vec<S2>, Error> {
        let w = self.hint(n.checked_mul(2).ok_or(Error::Length)?)?;
        self.absorb(w);
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            out.push(S2([w[2 * i], w[2 * i + 1]]))
        }
        Ok(out)
    }
    /// ReadList.
    pub(crate) fn list(&mut self, n: usize) -> Result<Vec<S2>, Error> {
        let w = self.words(n.checked_mul(2).ok_or(Error::Length)?)?;
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            out.push(S2([w[i], w[n + i]]))
        }
        Ok(out)
    }
    pub(crate) fn read4(&mut self) -> Result<E<4>, Error> {
        Ok(E(self.array()?))
    }
    /// A drawn word.
    pub(crate) fn word(&mut self) -> u64 {
        self.chain.squeeze()
    }
    pub(crate) fn chal(&mut self) -> S2 {
        S2([self.word(), self.word()])
    }
    pub(crate) fn chals(&mut self, n: usize) -> Vec<S2> {
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            out.push(self.chal())
        }
        out
    }
    /// Word i of the block, and zero past its end.
    fn block_word(&self, i: usize) -> u128 {
        if i < self.block.len() { u128::from(self.block[i]) } else { 0 }
    }
    /// Whether the block still holds a nonce for this grinding value.
    pub(crate) fn holds_nonce(&self, grind: u32) -> bool {
        self.taken + nonce_width(grind) as usize <= 64 * self.block.len()
    }
    /// Nonce.
    pub(crate) fn nonce(&mut self, grind: u32) -> Result<(), Error> {
        let (width, at) = (nonce_width(grind), self.taken);
        self.taken += width as usize;
        if self.taken > 64 * self.block.len() {
            return Err(Error::Encoding);
        }
        let both = self.block_word(at / 64) | self.block_word(at / 64 + 1) << 64;
        let nonce = (both >> (at % 64)) as u64 & (u64::MAX >> (64 - width));
        self.chain.absorb(nonce);
        let w = [self.word()];
        check(passes(w[0], grind), Check::Grinding)
    }
    pub(crate) fn pow(&mut self, deg: u32) -> Result<(), Error> {
        self.nonce(pow_grind(deg))
    }
    /// Hashes the rows at the rising, distinct places xs and climbs to the root.
    pub(crate) fn climb(
        &mut self,
        (level, depth): (usize, usize),
        xs: &[u64],
        (rows, words): (&[u64], usize),
        root: &Digest,
    ) -> Result<(), Error> {
        let tree = outer_tree(level);
        let mut at = xs.to_vec();
        let mut known = self.chain.placed((tree, 0), words, &at, rows);
        for height in 1..depth + 1 {
            let (above, pairs) = self.paired(&at, &known)?;
            at = above;
            known = self.chain.placed((tree, height as u8), 2 * OUTER_DIGEST, &at, &pairs)
        }
        let top = known.as_flattened().to_vec();
        check(top[..] == root[..], Check::Merkle)
    }
    /// The places and words of the nodes above, with each open sibling taken from the proof.
    fn paired(&mut self, at: &[u64], known: &[Digest]) -> Result<(Vec<u64>, Vec<u64>), Error> {
        let mut above = Vec::with_capacity(at.len());
        let mut pairs = Vec::with_capacity(2 * OUTER_DIGEST * at.len());
        let mut i = 0;
        while i < at.len() {
            let j = at[i];
            let both = j & 1 == 0 && i + 1 < at.len() && at[i + 1] == j + 1;
            let other = if both { &known[i + 1][..] } else { self.hint(OUTER_DIGEST)? };
            above.push(j >> 1);
            if j & 1 == 0 {
                pairs.extend_from_slice(&known[i]);
                pairs.extend_from_slice(other)
            } else {
                pairs.extend_from_slice(other);
                pairs.extend_from_slice(&known[i])
            }
            i += 1 + both as usize
        }
        Ok((above, pairs))
    }
    /// Refuses a proof with words or nonces left.
    pub(crate) fn finish(&self) -> Result<(), Error> {
        if self.taken != self.block_bits {
            Err(Error::Encoding)
        } else if self.rest.is_empty() {
            Ok(())
        } else {
            Err(Error::Length)
        }
    }
}

impl FrontTx<S2> for Rounds<'_> {
    fn read(&mut self) -> Result<S2, Error> {
        Ok(S2(self.array()?))
    }
    fn chal(&mut self) -> Result<S2, Error> {
        Ok(Rounds::chal(self))
    }
    fn pow(&mut self, deg: u32) -> Result<(), Error> {
        Rounds::pow(self, deg)
    }
    fn read_list(&mut self, n: usize) -> Result<Vec<S2>, Error> {
        self.list(n)
    }
}
