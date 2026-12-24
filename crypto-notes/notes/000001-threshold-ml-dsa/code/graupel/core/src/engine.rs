//! The homomorphic evaluation, as the protocol sees it. Every party runs it by itself on public values, so no party
//! ever decrypts a ciphertext that another one made.
use crate::assembled::{Assembled, Circuit};
use crate::gate::CELLS;
use crate::hash::{self, Digest};
use crate::sharing;
use graupel_fhe::lock::{LOCK_KEYS, Lock};
use graupel_fhe::opening::{Ciphertext, DEGREE, Fractions, LIMBS, ROW, Ring};
use graupel_fhe::table::Source;
use graupel_fhe::{DERIVED_ROWS, Evaluator, OUTPUTS, STEPS};

/// The identifier of a block.
pub type BlockId = [u8; 48];

/// The integers of the nonce x in one attempt: 1,280 for y and then 1,536 for y'.
pub const NONCE: usize = 11 * ROW;

/// An evaluator of blocks. Each call is a deterministic function of its inputs, and only nonce_shares reads a secret.
pub trait Engine {
    /// Encryptions under the opening key for seven attempts: the nonce x, its product u with the signing key, E + r,
    /// and the mask's cell in one-hot form.
    type Block;
    /// What one attempt keeps of its block once the nonce is converted.
    type Attempt;

    /// Expands the encrypted seed on a block's public vectors.
    fn evaluate(&self, vectors: &[u16]) -> Self::Block;
    /// The certified bounds on the noise of the block's ciphertexts, as gate::bounds_pass reads them.
    fn bounds(&self, block: &Self::Block) -> Vec<u8>;
    /// The digest of the block: its ciphertexts and its bounds.
    fn digest(&self, block: &Self::Block) -> Digest;
    /// A party's additive shares of the scaled nonces modulo 1, attempt after attempt, from its weighted key share.
    fn nonce_shares(&self, block: &Self::Block, share: &[u32], first: bool) -> Fractions;
    /// Moves attempt k out of a block. Each attempt is taken once.
    fn attempt(&self, block: &mut Self::Block, k: usize) -> Self::Attempt;
    /// An encryption of v/p^4 at coefficient 0, where v = E + r - 40 <c, u> - <e, Gamma>. The phase holds unrelated
    /// secret values at the other powers of X^16.
    fn statistic(&self, attempt: &Self::Attempt, c: &[i64; ROW], e: &[i64; ROW / 2]) -> Ciphertext;
    /// An encryption of 1/p if the mask's cell is refused and of 0 otherwise, in the same form.
    fn reject_bit(&self, attempt: &Self::Attempt, refused: &[bool; CELLS]) -> Ciphertext;
    /// The products of the first phase with the lock keys 0 to 3, and of the second with key 4. The halves c0 are
    /// empty unless first is set, since the least signer alone reads them.
    fn lock_products(&self, delta: &Ciphertext, reject: &Ciphertext, first: bool) -> [Ciphertext; LOCK_KEYS];
}

/// The hash of a ciphertext, by coefficient.
pub fn ciphertext_hash(ring: &Ring, ciphertext: &Ciphertext) -> Digest {
    let c0 = sharing::write(&ring.residues(&ciphertext.c0, DEGREE));
    hash::ciphertext(&c0, &sharing::write(&ring.residues(&ciphertext.c1, DEGREE)))
}

/// LockHash: the statistic's hash and the hashes of the second halves of the five products of the lock, which every
/// signer holds (the first halves only the least signer forms, and they add a public value alone).
pub fn lock_hash(ring: &Ring, statistic: &Digest, products: &[Ciphertext; LOCK_KEYS]) -> Digest {
    let mut halves = [[0; 64]; 5];
    for j in 0..LOCK_KEYS {
        halves[j] = hash::ciphertext_half(&sharing::write(&ring.residues(&products[j].c1, DEGREE)));
    }
    hash::lock_ciphertexts(statistic, &halves)
}

/// The public vectors of a block.
pub fn public_vectors(id: &BlockId) -> Vec<u16> {
    hash::streams(id, OUTPUTS, STEPS, DERIVED_ROWS)
}

/// The engine on BGV ciphertexts.
pub type Fhe = Assembled<Evaluator>;

impl Fhe {
    /// The evaluator, for protocols that read its public samples.
    pub fn evaluator(&self) -> &Evaluator {
        self.circuit()
    }

    /// Reads the lock's rows and then the rows of the main ring.
    pub fn load(rows: Source) -> Option<Self> {
        let lock = Lock::load(rows)?;
        Some(Self::new(Evaluator::load(rows)?, lock))
    }
}

impl Circuit for Evaluator {
    type Block = graupel_fhe::Block;
    type Attempt = graupel_fhe::Attempt;

    fn evaluate(&self, vectors: &[u16]) -> Self::Block {
        self.evaluate(vectors)
    }

    fn bounds(&self, block: &Self::Block) -> Vec<u8> {
        block.bounds().as_flattened().iter().flat_map(|bound| bound.to_le_bytes()).collect()
    }

    fn digest(&self, block: &Self::Block) -> Digest {
        block_hash(|nonce, into| self.words(block, nonce, into), &Circuit::bounds(self, block))
    }

    fn nonces<'a>(&self, block: &'a Self::Block) -> &'a [u32] {
        block.nonces()
    }

    fn attempt(&self, block: &mut Self::Block, k: usize) -> Self::Attempt {
        block.take(k).expect("each attempt is taken once")
    }

    fn statistic(&self, attempt: &Self::Attempt, c: &[i64; ROW], e: &[i64; ROW / 2]) -> Ciphertext {
        self.statistic(attempt, c, e)
    }

    fn reject_bit(&self, attempt: &Self::Attempt, refused: &[bool; CELLS]) -> Ciphertext {
        self.reject_bit(attempt, refused)
    }
}

/// BlockHash: the hashes of the nonce ciphertexts, then those of the others, and the bounds. The first argument gives
/// the ciphertexts of one of the two kinds, as [Evaluator::words] does.
pub fn block_hash(words: impl Fn(bool, &mut dyn FnMut(&[u32])), bounds: &[u8]) -> Digest {
    let mut hashes = Vec::new();
    let mut add = |words: &[u32]| {
        let (c0, c1) = words.split_at(LIMBS * DEGREE);
        hashes.extend(hash::ciphertext(&sharing::write(c0), &sharing::write(c1)));
    };
    words(true, &mut add);
    words(false, &mut add);
    hash::ciphertexts(&hashes, bounds)
}
