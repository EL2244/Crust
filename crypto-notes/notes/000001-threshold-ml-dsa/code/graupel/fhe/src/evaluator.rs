//! The evaluator: it loads a table, evaluates blocks, and serves the public steps of each attempt.
use crate::bgv::Ciphertext;
use crate::circuit::{BOTTOM, Circuit, Outputs, STREAM_LEN, STREAMS};
use crate::extract::{Strands, inner_product_terms, power_of_x};
use crate::generator::{ATTEMPTS, POLYS, nonce_place};
use crate::kernel::{ROW, invm};
use crate::keys::derive;
use crate::nonce::NonceReader;
use crate::opening::public::PublicRing;
use crate::opening::{self, STRIDE, Words};
use crate::parallel::*;
use crate::plaintext::{DEGREE, P, PART};
use crate::readout::Readouts;
use crate::table::{RowKind, Source, main_rows};
use std::array::from_fn;
use std::sync::Arc;

/// The cells of a mask. In the ciphertexts that all attempts of a block share, attempt k starts at X^(32 k).
pub const MASK_CELLS: usize = 32;

/// The certified bounds on the noise of one attempt, as fractions of Q: the Euclidean norm for u, the size
/// for E + r, the norm for the one-hot vector, and the norm for each of the eleven polynomials of the nonce.
/// They hold before the extraction of coefficients, whose added noise has a fixed worst case.
pub type Bounds = [f64; 3 + POLYS];

/// What all attempts of a block share, under the opening key.
struct Shared {
    /// The one-hot vectors, in strands.
    one_hot: Strands,
    /// E + r of attempt k, less the constant part of the mask, at X^(32 k).
    exponentials: opening::Ciphertext,
}

/// The ciphertexts of seven attempts under the opening key, with their noise bounds. All of it is public.
#[derive(Clone)]
pub struct Block {
    /// 40 u in strands, for each attempt that has not been taken.
    products: [Option<Arc<Strands>>; ATTEMPTS],
    shared: Arc<Shared>,
    /// The limbs of the two ciphertexts of the main ring that hold all nonces, by ciphertext, half and prime.
    pub(crate) nonces: Vec<u32>,
    bounds: [Bounds; ATTEMPTS],
}

/// What one attempt needs once its challenge is known.
#[derive(Clone)]
pub struct Attempt {
    k: usize,
    product: Arc<Strands>,
    shared: Arc<Shared>,
}

impl Block {
    /// The certified bounds of each attempt.
    pub fn bounds(&self) -> [Bounds; ATTEMPTS] {
        self.bounds
    }

    /// The limbs of the two nonce ciphertexts in slots, as [NonceReader::shares] reads them.
    pub fn nonces(&self) -> &[u32] {
        &self.nonces
    }

    /// Moves attempt k out of the block, or gives None if it has left.
    pub fn take(&mut self, k: usize) -> Option<Attempt> {
        Some(Attempt { k, product: self.products.get_mut(k)?.take()?, shared: self.shared.clone() })
    }
}

/// The evaluation keys and the encrypted secrets of one table.
pub struct Evaluator {
    pub(crate) circuit: Circuit,
    pub(crate) public: PublicRing,
    ring: opening::Ring,
    read: Readouts,
    pub(crate) nonces: NonceReader,
    /// Gamma under the opening key, in strands.
    gamma: Strands,
}

impl Evaluator {
    /// All that needs no row of a table.
    fn without_rows() -> Self {
        let circuit = Circuit::new();
        let read = Readouts::new();
        let (public, ring, nonces) = (PublicRing::new(), opening::Ring::new(), NonceReader::new());
        Self { circuit, public, ring, read, nonces, gamma: vec![] }
    }

    /// Reads the rows of [main_rows] in order and derives the other keys and the rotations of the seed. It
    /// gives None if a row is missing, has another length or holds a value out of range.
    pub fn load(source: Source) -> Option<Self> {
        let mut this = Self::without_rows();
        let mut seed = Vec::new();
        for row in main_rows() {
            let circuit = &mut this.circuit;
            let c = circuit.in_slots(&row, source(&row).filter(|halves| row.holds(halves))?);
            if let Some(key) = row.kind.key() {
                circuit.cx.put_row(&mut circuit.keys[key], row.number, c);
            } else if row.kind == RowKind::Seed {
                seed.push(c);
            } else if row.kind == RowKind::ConjugateKey {
                circuit.conjugate_key.push(circuit.lower_conjugate(c));
            } else {
                // Gamma is the last row, and its extraction needs the derived keys.
                circuit.derive_seed(std::mem::take(&mut seed));
                derive(&circuit.cx, &mut circuit.keys);
                this.gamma = this.extract(&c, &this.read.gamma);
            }
        }
        Some(this)
    }

    /// The block of these public vectors: [STREAMS] streams of [STREAM_LEN] residues below 769. It panics on
    /// others.
    pub fn evaluate(&self, vectors: &[u16]) -> Block {
        assert!(vectors.len() == STREAMS * STREAM_LEN && vectors.iter().all(|&x| u64::from(x) < P));
        self.finish(self.circuit.evaluate(vectors))
    }

    /// Reads off the bounds, and moves the outputs to the small ring.
    pub(crate) fn finish(&self, out: Outputs) -> Block {
        let read = &self.read;
        let bounds = |k: usize| {
            from_fn(|i| match i {
                0 => read.product.noise(&out.products[k])[0],
                1 => read.exponential[k].noise(&out.exponentials[k])[1],
                2 => read.one_hot[k].noise(&out.one_hot)[0],
                _ => read.nonce[POLYS * k + i - 3].noise(&out.nonces[nonce_place(k, i - 3).ciphertext])[0],
            })
        };
        let bounds: Vec<Bounds> = (0..ATTEMPTS).into_par_iter().map(bounds).collect();
        let product = |u: &Ciphertext| Arc::new(self.extract(&u.c, &read.product));
        let (products, (one_hot, exponentials)): (Vec<_>, _) = join(
            || out.products.par_iter().map(product).collect(),
            || {
                join(
                    || self.extract_spaced(&out.one_hot.c, &read.one_hot),
                    || self.pack_constants(&out.exponentials, &read.exponential),
                )
            },
        );
        let mut products = products.into_iter();
        Block {
            products: from_fn(|_| products.next()),
            shared: Arc::new(Shared { one_hot, exponentials }),
            nonces: out
                .nonces
                .iter()
                .flat_map(|ct| &ct.c)
                .flat_map(|half| half.iter())
                .flatten()
                .copied()
                .collect(),
            bounds: from_fn(|k| bounds[k]),
        }
    }

    /// Gives the ciphertexts of a block as residues for hashing, each as six limbs of c0 and then six of c1.
    /// These words are the same on each processor. With nonce set, it gives the two nonce ciphertexts by
    /// coefficient, in four parts each. Otherwise it gives all other ciphertexts by slot, apart from those of
    /// attempts that have left.
    pub fn words(&self, block: &Block, nonce: bool, into: &mut dyn FnMut(&[u32])) {
        if nonce {
            for ct in block.nonces.chunks(2 * BOTTOM * DEGREE) {
                let mut words = ct.to_vec();
                for (limb, kernel) in
                    words.chunks_mut(DEGREE).zip(self.circuit.cx.kernels[..BOTTOM].iter().cycle())
                {
                    kernel.intt(limb, invm(kernel.r(), kernel.p()));
                }
                for part in 0..4 {
                    into(&Vec::from_iter(words.chunks(PART).skip(part).step_by(4)).concat());
                }
            }
        } else {
            let products = block.products.iter().flatten().flat_map(|strands| strands.iter());
            for ct in products.chain(&block.shared.one_hot).chain([&block.shared.exponentials]) {
                into(&self.by_slot(ct));
            }
        }
    }

    /// Gives the 16 strands of Gamma, which each statistic reads, by slot in the same form.
    pub fn gamma_words(&self, into: &mut dyn FnMut(&[u32])) {
        for ct in &self.gamma {
            into(&self.by_slot(ct));
        }
    }

    fn by_slot(&self, ct: &opening::Ciphertext) -> Vec<u32> {
        [&self.ring.plain(&ct.c0)[..], &self.ring.plain(&ct.c1)].concat()
    }

    /// A party's shares of the scaled nonces of all attempts in turn, as residues modulo Q, limb after limb.
    /// share is its additive share of the opening key in slots (six limbs of 15,360 words), and one party,
    /// the first, also adds the halves c0. The sum of all shares over Q is k x / p^4 plus noise, for the
    /// scales k of [crate::NONCE_SCALE].
    pub fn nonce_shares(&self, block: &Block, share: &[u32], first: bool) -> Words {
        self.nonces.shares(&block.nonces, share, first)
    }

    /// An encryption of E + r - 40 <c, u> - <e, Gamma> over p^4, less the constant part of the mask, for the
    /// challenge c and e = (1, (c c*)_1, ..., (c c*)_127). Here E leaves out its offset E0 = 7,661,000,000, so the
    /// caller adds E1 = E0 + the mask's offset to reach the specification's value. The value stands at X^0 of each
    /// row of the phase. The powers X^16, X^32 and so on hold other sums of secrets, so a share of the phase may be
    /// read at its value alone, X^0 of the first row.
    pub fn statistic(&self, attempt: &Attempt, c: &[i64; ROW], e: &[i64; ROW / 2]) -> opening::Ciphertext {
        let mut terms = vec![(power_of_x(MASK_CELLS * attempt.k), &attempt.shared.exponentials)];
        terms.extend(inner_product_terms(-1, 0, c, &attempt.product));
        terms.extend(inner_product_terms(-1, 0, e, &self.gamma));
        self.public.conjugate_dot(terms)
    }

    /// An encryption of fails[cell] over p, for the cell of the attempt's mask, in the same layout.
    pub fn reject_bit(&self, attempt: &Attempt, fails: &[bool; MASK_CELLS]) -> opening::Ciphertext {
        let one_hot = &attempt.shared.one_hot[..STRIDE];
        self.public.conjugate_dot(inner_product_terms(
            1,
            MASK_CELLS * attempt.k,
            &fails.map(i64::from),
            one_hot,
        ))
    }
}

#[cfg(test)]
mod listed;
#[cfg(test)]
mod tests;
