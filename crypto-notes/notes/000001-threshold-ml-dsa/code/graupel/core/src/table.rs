//! The public table: evaluation keys, and encryptions of the seed, of the signing key and of the lock keys.
//!
//! A row is an RLWE pair (c0, c1) modulo a list of primes. The table stores c0 alone, since each limb of c1 comes from
//! the oracle on the table's public seed. The bytes are the seed and then the rows: the row on s1, three encryptions
//! of zero, the 20 rows of the lock, and the rows of the main ring.
use crate::Abort;
use crate::engine::Fhe;
use crate::hash::{self, Digest};
use crate::wire;
use graupel_fhe::opening::{Ciphertext, Ring};
use graupel_fhe::table::{Row, RowKind, small_row};

/// The bytes of the table's seed.
pub const SEED: usize = 32;
/// The encryptions of zero under the opening key, which let anyone test a claimed share of it.
pub const ZERO_ROWS: usize = 3;

/// A loaded table. Only the loader makes one, so its hash is that of the bytes that its rows came from.
pub struct Table<E> {
    /// The hash of the table's bytes.
    pub(crate) hash: Digest,
    /// The evaluator on the table's rows.
    pub(crate) engine: E,
    /// The arithmetic under the opening key.
    pub(crate) ring: Ring,
    /// An encryption of s1/q.
    pub(crate) signing_row: Ciphertext,
    /// Encryptions of zero.
    pub(crate) zero_rows: [Ciphertext; ZERO_ROWS],
}

/// The hash of a table's bytes.
pub fn table_hash(bytes: &[u8]) -> Digest {
    hash::table(bytes)
}

/// The half c1 of a row. Each limb has an oracle input of its own.
pub fn uniform_half(seed: &[u8], row: &Row) -> Vec<u32> {
    let mut half = Vec::with_capacity(row.primes.len() * row.count);
    for i in 0..row.primes.len() {
        let p = row.primes[i];
        let values = hash::uniform_half(seed, row.kind.label().as_bytes(), row.number, p, row.count);
        for k in 0..row.count {
            half.push(values[k] as u32);
        }
    }
    half
}

/// Appends the half c0 of a row, limb after limb.
pub fn write_row(out: &mut Vec<u8>, row: &Row, c0: &[u32]) {
    for (limb, &p) in c0.chunks(row.count).zip(&row.primes) {
        wire::write(out, &Vec::from_iter(limb.iter().map(|&x| x as u64)), p);
    }
}

/// The bytes of a table that are still unread, as an engine reads its rows.
pub struct Reader<'a> {
    seed: &'a [u8],
    rest: &'a [u8],
}

impl Reader<'_> {
    /// Both halves of the next row: c0 from the bytes, c1 from the seed.
    pub fn row(&mut self, row: &Row) -> Option<[Vec<u32>; 2]> {
        let mut c0 = Vec::with_capacity(row.primes.len() * row.count);
        for &p in &row.primes {
            let limb = self.rest.split_off(..wire::length(row.count, p))?;
            c0.extend(wire::read(limb, row.count, p).ok()?.iter().map(|&x| x as u32));
        }
        Some([c0, uniform_half(self.seed, row)])
    }

    /// The next bytes as they stand.
    pub fn bytes(&mut self, count: usize) -> Option<&[u8]> {
        self.rest.split_off(..count)
    }

    fn small(&mut self, ring: &Ring, kind: RowKind, number: usize) -> Result<Ciphertext, Abort> {
        let [c0, c1] = self.row(&small_row(kind, number)).ok_or(Abort::Malformed)?;
        Ok(Ciphertext { c0: ring.from_residues(&c0), c1: ring.from_residues(&c1) })
    }
}

/// Whether at each evaluation point some encryption of zero has a half c1 that is not 0, so that the three rows bind
/// a share at every point. Uniform halves fail with chance 2^-66.9.
pub fn zero_rows_bind(rows: &[Ciphertext; ZERO_ROWS]) -> bool {
    let mut bind = true;
    for slot in 0..rows[0].c1.len() {
        bind = bind && (rows[0].c1[slot] != 0 || rows[1].c1[slot] != 0 || rows[2].c1[slot] != 0);
    }
    bind
}

impl Table<Fhe> {
    /// Tests the form of the bytes, expands the uniform halves and derives the evaluation keys that the table leaves
    /// out. Nothing here can test what a row encrypts. Each later call compares the hash with the key's.
    pub fn load(bytes: &[u8]) -> Result<Self, Abort> {
        Self::load_with(bytes, |reader| Fhe::load(&mut |row| reader.row(row)))
    }
}

impl<E> Table<E> {
    /// The hash of the table's bytes.
    pub fn hash(&self) -> &Digest {
        &self.hash
    }

    /// The evaluator on the table's rows.
    pub fn engine(&self) -> &E {
        &self.engine
    }

    /// The arithmetic under the opening key.
    pub fn ring(&self) -> &Ring {
        &self.ring
    }

    /// An encryption of s1/q.
    pub fn signing_row(&self) -> &Ciphertext {
        &self.signing_row
    }

    /// Encryptions of zero.
    pub fn zero_rows(&self) -> &[Ciphertext; ZERO_ROWS] {
        &self.zero_rows
    }

    /// The same for any engine, which reads its rows after the encryptions of zero.
    pub fn load_with(bytes: &[u8], engine: impl FnOnce(&mut Reader) -> Option<E>) -> Result<Self, Abort> {
        let (seed, rest) = bytes.split_at_checked(SEED).ok_or(Abort::Malformed)?;
        let (mut reader, ring) = (Reader { seed, rest }, Ring::new());
        let signing_row = reader.small(&ring, RowKind::SigningKey, 0)?;
        let zero_rows = [
            reader.small(&ring, RowKind::Zero, 0)?,
            reader.small(&ring, RowKind::Zero, 1)?,
            reader.small(&ring, RowKind::Zero, 2)?,
        ];
        let engine = engine(&mut reader).ok_or(Abort::Malformed)?;
        if !reader.rest.is_empty() || !zero_rows_bind(&zero_rows) {
            return Err(Abort::Malformed);
        }
        Ok(Self { hash: table_hash(bytes), engine, ring, signing_row, zero_rows })
    }
}
