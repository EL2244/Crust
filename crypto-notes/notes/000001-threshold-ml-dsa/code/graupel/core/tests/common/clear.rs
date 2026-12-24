//! An engine in the clear, for tests that cannot wait for the homomorphic one. Its table holds the secrets, so it
//! protects nothing. It gives the homomorphic engine's plaintexts as true ciphertexts under the opening key, fixed by
//! the block's identifier and the inputs, and it uses the real lock.
use graupel::dealer::{Secrets, correlate};
use graupel::engine::{BlockId, Engine, NONCE, ciphertext_hash};
use graupel::gate::{CELLS, EXPONENTIAL_OFFSET, P, P4};
use graupel::hash::{self, Digest};
use graupel::sharing;
use graupel::table::Reader;
use graupel::wire::Parts;
use graupel_fhe::lock::{LOCK_KEYS, Lock};
use graupel_fhe::model::{Clear as Plain, Model};
use graupel_fhe::opening::{Ciphertext, DEGREE, Fractions, LIMBS, PRIMES, ROW, Ring, Words};
use graupel_fhe::{ATTEMPTS, MASK_OFFSET, RATIO};
use mldsa::{Stream, Xof};
use std::array::from_fn;
use zeroize::Zeroizing;

/// The scale of the nonce, RATIO times larger on y, and the weight of the product with the key.
const SCALE: i64 = 32_876;
const WEIGHT: i64 = 40;
/// A value and its unrelated terms stand at the 16 powers of X^16.
const POWERS: usize = 16;
/// The noise of each ciphertext is uniform below 2^bits, in units of 1/Q: on x, on v, on the reject bit, and what the
/// extraction adds.
const NOISE: [u8; 4] = [30, 50, 34, 22];
/// The bounds that each attempt reports, near those of the homomorphic engine on honest keys.
const BOUNDS: [f64; 14] = {
    let mut bounds = [5.8e-38; 14];
    (bounds[0], bounds[1], bounds[2]) = (2.4e-32, 1.3e-37, 6.6e-38);
    bounds
};

/// The engine's secrets in the clear.
pub struct Clear {
    key: [u8; 32],
    model: Model,
    s: Vec<i64>,
    gamma: Vec<i64>,
    opening: Words,
    ring: Ring,
    lock: Lock,
    /// The mask's cell of each attempt that was taken, in order, which a test reads to know the gate's verdict.
    pub cells: std::sync::Mutex<Vec<usize>>,
    /// A factor on the reported bounds, so that a test can make a block's noise too large.
    loose: f64,
    /// Whether one output of Switch is off by one at one coefficient, as in a build that rounds in another way.
    skewed: bool,
}

#[derive(Clone)]
pub struct Block {
    id: BlockId,
    attempts: Vec<Plain>,
    pub x: [Ciphertext; 2],
}

pub struct Attempt {
    id: BlockId,
    number: usize,
    plain: Plain,
    /// What the homomorphic engine's packed constants and one-hot cells hold, with attempt k at X^(32 k).
    heads: [i64; ROW],
    onehot: [i64; ROW],
}

fn noise(stream: &mut Stream, bits: u8) -> i128 {
    let mut bytes = [0; 16];
    stream.squeeze(&mut bytes);
    i128::from_le_bytes(bytes) >> (127 - bits)
}

/// A stream of the test's own, under a key and a label.
fn stream(key: &[u8], label: &[u8], parts: &[&[u8]]) -> Stream {
    let mut encoded = Parts::new();
    for part in parts {
        encoded.part(part);
    }
    Xof::kmac256(key, label).with(encoded.bytes()).finish_kmac_xof()
}

fn reduce(x: i128, p: u64) -> u32 {
    x.rem_euclid(p as i128) as u32
}

/// The bytes that the dealer writes after the lock's rows: the key of the engine's streams, which is the start of the
/// table's seed, then s, Gamma and the opening key in 8 bytes a value, and the seed rows' values in 2 bytes each.
pub fn part(secrets: &Secrets) -> Vec<u8> {
    let mut out = secrets.table_seed[..32].to_vec();
    for x in secrets.signing.iter().chain(&secrets.gamma).chain(&secrets.opening) {
        out.extend_from_slice(&x.to_le_bytes());
    }
    for w in &secrets.seed_values {
        out.extend(w.iter().flat_map(|&x| (x as i16).to_le_bytes()));
    }
    out
}

impl Clear {
    /// The same engine, with the last product of the lock off by one at X^0 of its second half.
    pub fn skewed(mut self) -> Self {
        self.skewed = true;
        self
    }

    /// The same engine, reporting bounds that are larger by this factor.
    pub fn loose(mut self, factor: f64) -> Self {
        self.loose = factor;
        self
    }

    pub fn load(reader: &mut Reader) -> Option<Self> {
        let lock = Lock::load(&mut |row| reader.row(row))?;
        let key: [u8; 32] = reader.bytes(32)?.try_into().ok()?;
        let count = NONCE + ROW / 2 + DEGREE;
        let integers: Vec<i64> =
            reader.bytes(8 * count)?.chunks(8).map(|x| i64::from_le_bytes(x.try_into().unwrap())).collect();
        let seeds: Vec<Vec<i64>> = (0..graupel_fhe::SEED_ROWS)
            .map(|_| {
                let bytes = reader.bytes(2 * graupel_fhe::DEGREE).unwrap();
                bytes.chunks(2).map(|x| i16::from_le_bytes([x[0], x[1]]) as i64).collect()
            })
            .collect();
        let ring = Ring::new();
        Some(Self {
            key,
            model: Model::new(&seeds),
            s: integers[..NONCE].to_vec(),
            gamma: integers[NONCE..NONCE + ROW / 2].to_vec(),
            opening: ring.from_integers(&integers[NONCE + ROW / 2..]),
            ring,
            lock,
            cells: std::sync::Mutex::new(Vec::new()),
            loose: 1.0,
            skewed: false,
        })
    }

    /// A ciphertext whose phase has these residues plus noise of this many bits.
    fn encrypt(&self, stream: &mut Stream, mut phase: Words, bits: u8) -> Ciphertext {
        let mut small = vec![0u32; LIMBS * DEGREE];
        for k in 0..DEGREE {
            let e = noise(stream, bits);
            for i in 0..LIMBS {
                small[i * DEGREE + k] = reduce(e, PRIMES[i]);
            }
        }
        self.ring.add(&mut phase, &small);
        let c1 = self.ring.from_residues(&sharing::draw(DEGREE, stream));
        let mut c0 = self.ring.from_residues(&phase);
        self.ring.subtract(&mut c0, &self.ring.mul(&c1, &self.opening));
        Ciphertext { c0, c1 }
    }

    /// The residues of round(Q m / p^4) for each m, padded with zeros.
    fn scaled(&self, values: &[i64]) -> Words {
        let mut out = Zeroizing::new(vec![0u32; LIMBS * DEGREE]);
        for (at, &m) in values.iter().enumerate() {
            let scaled = self.ring.scaled(m.rem_euclid(P4 as i64) as u64, P4);
            for i in 0..LIMBS {
                out[i * DEGREE + at] = scaled[i] as u32;
            }
        }
        out
    }

    /// A ciphertext of the sum of (values[n]/modulus + noise) X^(16 n), with the same coefficient in each of the 60 rows,
    /// as the extraction gives it.
    fn with_terms(
        &self,
        attempt: &Attempt,
        input: &[u8],
        values: [u64; POWERS],
        modulus: u64,
        bits: u8,
    ) -> Ciphertext {
        let number = (attempt.number as u16).to_le_bytes();
        let mut stream = stream(&self.key, b"test/clear-dot", &[&attempt.id, &number, input]);
        let mut phase = Zeroizing::new(vec![0u32; LIMBS * DEGREE]);
        for n in 0..POWERS {
            let (scaled, e) = (self.ring.scaled(values[n], modulus), noise(&mut stream, bits));
            for row in 0..DEGREE / ROW {
                for i in 0..LIMBS {
                    phase[i * DEGREE + row * ROW + POWERS * n] = reduce(scaled[i] as i128 + e, PRIMES[i]);
                }
            }
        }
        self.encrypt(&mut stream, phase, NOISE[3])
    }

    /// v and then the unrelated terms at the powers of X^16.
    fn v_terms(&self, attempt: &Attempt, c: &[i64; ROW], e: &[i64; ROW / 2]) -> [u64; POWERS] {
        let filled = |x: &[i64]| [x, &[0; ROW / 2]].concat();
        let at = from_fn::<_, ROW, _>(|i| (i == CELLS * attempt.number) as i64);
        let heads = correlate(&attempt.heads, &at, 1);
        let u = correlate(&correlate_all(&attempt.plain.x, &self.s), c, 1);
        let gamma = correlate(&filled(&self.gamma), &filled(e), 1);
        let constant = |n: usize| if n == 0 { EXPONENTIAL_OFFSET as i64 } else { 0 };
        from_fn(|n| {
            let at = POWERS * n;
            (heads[at] - WEIGHT * u[at] - gamma[at] + constant(n)).rem_euclid(P4 as i64) as u64
        })
    }
}

/// The product x s* of the nonce and the key, with the weight RATIO on the part of s2.
fn correlate_all(x: &[i64], s: &[i64]) -> Vec<i64> {
    correlate(x, s, RATIO).to_vec()
}

impl Engine for Clear {
    type Block = Block;
    type Attempt = Attempt;

    fn evaluate(&self, vectors: &[u16]) -> Block {
        let attempts = self.model.block(vectors).to_vec();
        let mut id: BlockId = [0; 48];
        let bytes: Vec<u8> = vectors.iter().flat_map(|x| x.to_le_bytes()).collect();
        Xof::shake256().with(&bytes).finish().squeeze(&mut id);
        let mut values = Vec::with_capacity(ATTEMPTS * NONCE);
        for plain in &attempts {
            for (i, &x) in plain.x.iter().enumerate() {
                values.push(x * SCALE * if i < 5 * ROW { RATIO } else { 1 });
            }
        }
        let mut stream = stream(&self.key, b"test/clear-x", &[&id]);
        let (first, second) = values.split_at(DEGREE);
        let x = [first, second].map(|values| self.encrypt(&mut stream, self.scaled(values), NOISE[0]));
        Block { id, attempts, x }
    }

    fn bounds(&self, _: &Block) -> Vec<u8> {
        BOUNDS.map(|b| (b * self.loose).to_le_bytes()).as_flattened().repeat(ATTEMPTS)
    }

    fn digest(&self, block: &Block) -> Digest {
        let hashes = [ciphertext_hash(&self.ring, &block.x[0]), ciphertext_hash(&self.ring, &block.x[1])];
        hash::ciphertexts(hashes.as_flattened(), &self.bounds(block))
    }

    fn nonce_shares(&self, block: &Block, share: &[u32], first: bool) -> Fractions {
        let mut out = Zeroizing::new(Vec::with_capacity(2 * DEGREE));
        for ct in &block.x {
            let mut phase = self.ring.mul(&ct.c1, share);
            if first {
                self.ring.add(&mut phase, &ct.c0);
            }
            out.extend_from_slice(&self.ring.fractions(&phase, DEGREE));
        }
        out.truncate(ATTEMPTS * NONCE);
        out
    }

    fn attempt(&self, block: &mut Block, k: usize) -> Attempt {
        let mut junk = stream(&self.key, b"test/clear-heads", &[&block.id]);
        let heads: [i64; ROW] = from_fn(|i| match (i % 32, block.attempts.get(i / 32)) {
            (0, Some(plain)) => plain.masked_exponential - MASK_OFFSET as i64,
            (16, _) => {
                let mut word = [0; 8];
                junk.squeeze(&mut word);
                (u64::from_le_bytes(word) % P4) as i64
            }
            _ => 0,
        });
        let onehot = from_fn(|i| block.attempts.get(i / 32).is_some_and(|plain| plain.cell == i % 32) as i64);
        self.cells.lock().unwrap().push(block.attempts[k].cell);
        Attempt { id: block.id, number: k, plain: block.attempts[k].clone(), heads, onehot }
    }

    fn statistic(&self, attempt: &Attempt, c: &[i64; ROW], e: &[i64; ROW / 2]) -> Ciphertext {
        let input: Vec<u8> = c.iter().chain(e).flat_map(|x| x.to_le_bytes()).collect();
        let v = self.v_terms(attempt, c, e);
        let mut ct = self.with_terms(attempt, &input, v, P4, NOISE[1]);
        // The homomorphic engine adds MASK_OFFSET to the masked exponential less it.
        self.ring.add_constant(&mut ct, MASK_OFFSET % P4, P4);
        ct
    }

    fn reject_bit(&self, attempt: &Attempt, refused: &[bool; CELLS]) -> Ciphertext {
        let at: [i64; ROW] = from_fn(|i| (i / 32 == attempt.number && refused[i % 32]) as i64);
        let all = correlate(&attempt.onehot, &at, 1);
        let values = from_fn(|n| all[POWERS * n].rem_euclid(P as i64) as u64);
        self.with_terms(attempt, &refused.map(u8::from), values, P, NOISE[2])
    }

    fn lock_products(&self, delta: &Ciphertext, reject: &Ciphertext, first: bool) -> [Ciphertext; LOCK_KEYS] {
        let mut products = self.lock.products(delta, reject, first);
        if self.skewed {
            let mut one = vec![0; DEGREE];
            one[0] = 1;
            self.ring.add(&mut products[LOCK_KEYS - 1].c1, &self.ring.from_integers(&one));
        }
        products
    }
}
