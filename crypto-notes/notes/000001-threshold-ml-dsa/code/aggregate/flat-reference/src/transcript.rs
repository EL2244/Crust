//! The transcript: rounds, reads, draws, nonces and paths (tools 3; flat 2).
use crate::binary::E;
use crate::hash::{Call, Family, Node, Output, Trees, statement_key};
use crate::prime::{Field, P};
use crate::{Check, Checked, Checks, Refusal, field};

/// thr of tools 3.
const THRESHOLDS: [u64; 8] = [256, 234, 215, 197, 181, 165, 152, 139];

/// The bits of the block that Nonce(g + 64 e) takes.
pub fn nonce_width(value: usize) -> usize {
    value % 64 + if value < 64 { 5 } else { 6 }
}

/// Whether a drawn word passes the test of Nonce(g + 64 e).
pub fn passes(word: u64, value: usize) -> bool {
    let (g, e) = (value % 64, value / 64);
    word.is_multiple_of(1 << g) && (word >> g) % 256 < THRESHOLDS[e]
}

/// The grinding value of Pow(degree).
pub fn pow_value(degree: usize) -> usize {
    degree.next_power_of_two().ilog2() as usize + 14
}

/// The rounds of one proof, with its words and the calls for its trees.
pub struct Transcript<'a> {
    /// The call for rounds after B0, and the system byte.
    first: Call,
    system: u8,
    /// cv, the open message and the number of the next round.
    cv: Output,
    message: Vec<u64>,
    round: u64,
    /// The last round's call before j, the number of its last block and the words of that block not yet drawn.
    last: Call,
    block: u32,
    drawn: Vec<u64>,
    /// The proof's words not yet read.
    proof: &'a [u64],
    /// The nonce block and the count of its bits that were taken.
    nonces: &'a [u64],
    taken: usize,
    /// Rows and nodes under st.
    pub trees: Trees,
    checks: &'a mut Checks,
}

impl<'a> Transcript<'a> {
    /// Computes st from the known words, and absorbs them.
    pub fn new(family: &Family, system: u8, known: &[u64], proof: &'a [u64], checks: &'a mut Checks) -> Self {
        let st = statement_key(family, system, known);
        let first = Call::new(family.round, &st);
        Transcript {
            last: first.clone(),
            first,
            system,
            cv: [0; 8],
            message: known.to_vec(),
            round: 0,
            block: 0,
            drawn: Vec::new(),
            proof,
            nonces: &[],
            taken: 0,
            trees: Trees::new(family.tree, &st, family.digest_words),
            checks,
        }
    }
    /// Refuses unless the test holds.
    pub fn require(&mut self, holds: bool, check: Check) -> Checked<()> {
        self.checks.require(holds, check)
    }
    /// Absorb.
    pub fn absorb(&mut self, words: &[u64]) {
        self.message.extend_from_slice(words);
    }
    /// Hint(n): n proof words that are not absorbed.
    pub fn hint(&mut self, n: usize) -> Checked<&'a [u64]> {
        let (words, rest) = self.proof.split_at_checked(n).ok_or(Refusal::Proof(Check::End))?;
        self.proof = rest;
        Ok(words)
    }
    /// n ReadK.
    pub fn read_k(&mut self, n: usize) -> Checked<&'a [u64]> {
        let words = self.hint(n)?;
        self.absorb(words);
        Ok(words)
    }
    /// ChalW: the next drawn word. The first draw after new words starts the next round.
    pub fn chal_w(&mut self) -> u64 {
        if !self.message.is_empty() {
            let m = self.message.len();
            let zeros = match (9 + m) % 16 {
                14 => 3,
                15 => 2,
                0 => 1,
                _ => 0,
            };
            let head = m as u64 | self.round << 32 | u64::from(self.system) << 48;
            let call = self.first.clone().words(&[head]).words(&self.cv).words(&[0; 3][..zeros]);
            self.last = call.words(&self.message);
            self.cv = self.last.clone().bytes(&[0; 4]).end();
            (self.round, self.block) = (self.round + 1, 0);
            self.message.clear();
            self.drawn.clear();
        }
        if self.drawn.is_empty() {
            self.block += 1;
            self.drawn.extend(self.last.clone().bytes(&self.block.to_le_bytes()).end().iter().rev());
        }
        self.drawn.pop().unwrap_or(0)
    }
    /// n ChalW.
    pub fn chal_ws(&mut self, n: usize) -> Vec<u64> {
        (0..n).map(|_| self.chal_w()).collect()
    }
    /// Whether words were absorbed since the last draw.
    pub fn has_new_words(&self) -> bool {
        !self.message.is_empty()
    }
    /// D proof words as an element: ReadE, and Read or Read4 in flat 7.
    pub fn read<const D: usize>(&mut self) -> Checked<E<D>> {
        Ok(E::from_words(self.read_k(D)?))
    }
    /// n such reads.
    pub fn reads<const D: usize>(&mut self, n: usize) -> Checked<Vec<E<D>>> {
        (0..n).map(|_| self.read()).collect()
    }
    /// ReadList(n): D n words, limb by limb.
    pub fn read_list<const D: usize>(&mut self, n: usize) -> Checked<Vec<E<D>>> {
        let words = self.read_k(D * n)?;
        Ok((0..n).map(|i| E::from_words(&core::array::from_fn::<_, D, _>(|l| words[l * n + i]))).collect())
    }
    /// D drawn words as an element: ChalE, and Chal or Chal4 in flat 7.
    pub fn chal<const D: usize>(&mut self) -> E<D> {
        E::from_words(&self.chal_ws(D))
    }
    /// n such draws.
    pub fn chals<const D: usize>(&mut self, n: usize) -> Vec<E<D>> {
        (0..n).map(|_| self.chal()).collect()
    }
    /// ReadRoot.
    pub fn read_root(&mut self) -> Checked<Node> {
        let words = self.read_k(self.trees.digest_words)?;
        Ok(self.trees.digest(words))
    }
    /// ReadF, with two limbs of 23 bits to a word, or ReadF', with one word a coordinate.
    pub fn read_f<F: Field>(&mut self) -> Checked<F> {
        if F::MODULUS == P {
            return Ok(F::new(self.read_k(F::DEGREE)?));
        }
        let words = self.read_k(F::DEGREE.div_ceil(2))?;
        let limbs: Vec<u64> = (0..F::DEGREE).map(|i| field(words, 32 * i, 23) as u64).collect();
        Ok(F::new(&limbs))
    }
    /// ChalF or ChalF'.
    pub fn chal_f<F: Field>(&mut self) -> F {
        let limbs = |w: u64| (w & 0x7f_ffff) + 8191 * ((w >> 32) & 0x7f_ffff);
        let words = self.chal_ws(F::DEGREE);
        if F::MODULUS == P {
            F::new(&words)
        } else {
            F::new(&words.into_iter().map(limbs).collect::<Vec<_>>())
        }
    }
    /// n such draws.
    pub fn chal_fs<F: Field>(&mut self, n: usize) -> Vec<F> {
        (0..n).map(|_| self.chal_f()).collect()
    }
    /// GRIND(g).
    pub fn grind(&mut self, g: usize, check: Check) -> Checked<()> {
        if g == 0 {
            return Ok(());
        }
        self.read_k(1)?;
        let word = self.chal_w();
        self.require(word.is_multiple_of(1 << g), check)
    }
    /// Takes the nonce block of nb bits, whose later bits must be zero.
    pub fn take_nonce_block(&mut self, nb: usize) -> Checked<()> {
        self.nonces = self.hint(nb.div_ceil(64))?;
        let rest = 64 * self.nonces.len() - nb;
        self.require(field(self.nonces, nb, rest) == 0, Check::NonceBlock)
    }
    /// Nonce(g + 64 e).
    pub fn nonce(&mut self, value: usize, check: Check) -> Checked<()> {
        let width = nonce_width(value);
        if self.taken + width > 64 * self.nonces.len() {
            return Err(Refusal::Proof(Check::NonceCount));
        }
        self.absorb(&[field(self.nonces, self.taken, width) as u64]);
        self.taken += width;
        let word = self.chal_w();
        self.require(passes(word, value), check)
    }
    /// Pow(degree).
    pub fn pow(&mut self, degree: usize) -> Checked<()> {
        self.nonce(pow_value(degree), Check::OpeningNonce)
    }
    /// Climbs from the digests of rows, by rising index, to the top of a tree. Siblings come height by height.
    pub fn climb(&mut self, trees: &Trees, tree: u8, depth: usize, rows: Vec<(u64, Node)>) -> Checked<Node> {
        let mut known = rows;
        for height in 1..=depth {
            let (mut above, mut rest) = (Vec::new(), &known[..]);
            while let [(x, digest), tail @ ..] = rest {
                rest = tail;
                let sibling = match tail {
                    [(y, other), more @ ..] if *y == x ^ 1 => {
                        rest = more;
                        *other
                    }
                    _ => trees.digest(self.hint(trees.digest_words)?),
                };
                let (left, right) = if x % 2 == 0 { (digest, &sibling) } else { (&sibling, digest) };
                above.push((x / 2, trees.node(tree, height, x / 2, left, right)));
            }
            known = above;
        }
        Ok(known[0].1)
    }
    /// The last tests: all nb bits of the nonce block were taken, and no word is left.
    pub fn end(&mut self, nb: usize) -> Checked<()> {
        self.require(self.taken == nb, Check::NonceCount)?;
        self.require(self.proof.is_empty(), Check::WordLeft)
    }
}

/// Query h of t, from ceil(t / 2) drawn words, in a tree of this depth.
pub fn position(drawn: &[u64], h: usize, depth: usize) -> u64 {
    (drawn[h % drawn.len()] >> (32 * (h / drawn.len()))) % (1 << depth)
}

/// The distinct positions, rising.
pub fn distinct(positions: &[u64]) -> Vec<u64> {
    let mut sorted = positions.to_vec();
    sorted.sort();
    sorted.dedup();
    sorted
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hash::OUTER;

    /// The known answer of tools 11 on blocks 0 and 1 of round 0.
    #[test]
    fn the_first_round() {
        let (words, mut checks) = ((1..=18).collect::<Vec<u64>>(), Checks::default());
        let mut t = Transcript::new(&OUTER, 24, &words, &[], &mut checks);
        assert_eq!([t.chal_w(), t.cv[0]].map(u64::swap_bytes), [0x23ae629269acc7fa, 0x7e2f8224f9e949e3]);
    }

    /// A nonce passes exactly if the drawn word has g low zeros and the next byte lies under 256 2^(-e/8).
    #[test]
    fn nonces_at_the_edge() {
        for e in 0..8 {
            assert_eq!(THRESHOLDS[e], (256.0 * 2f64.powf(-(e as f64) / 8.0)) as u64);
            let mut seen = [0; 3];
            for value in 0..128 {
                let (block, mut checks) = ([value], Checks::default());
                let mut t = Transcript::new(&OUTER, 0, &[7], &[], &mut checks);
                t.absorb(&block);
                let word = t.chal_w();
                let mut t = Transcript::new(&OUTER, 0, &[7], &block, &mut checks);
                t.nonces = t.hint(1).unwrap();
                let kind = usize::from(word & 3 == 0)
                    + usize::from(word % 1024 / 4 < THRESHOLDS[e] && word & 3 == 0);
                assert_eq!(t.nonce(2 + 64 * e, Check::RoundNonce).is_ok(), kind == 2);
                let mut t = Transcript::new(&OUTER, 0, &[7], &block, &mut checks);
                assert_eq!(t.grind(2, Check::KeyNonce).is_ok(), kind > 0);
                seen[kind] += 1
            }
            assert!(seen[0] > 0 && seen[2] > 0 && (seen[1] > 0 || e == 0))
        }
    }
}
