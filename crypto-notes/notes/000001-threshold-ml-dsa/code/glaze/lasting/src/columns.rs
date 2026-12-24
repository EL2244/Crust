//! Columns on punctured seeds, for one ordered pair: a prover commits to rows and covers toward a verifier, and opens
//! weighted sums of them. For each row and column, key = digit * value - tag.
use crate::code::{self, Columns, Table};
use crate::lanes::Prefix;
use crate::params::{COLUMNS, FREE};
use crate::trees::{self, Names, Punctured};
use crate::zq::{self, Zq};
use mldsa::keccak::Xof;
use moulin_core::secret::Secret;
use zeroize::Zeroizing;

/// The label of the leaves' streams in a session.
pub fn session_label(store: &[u8; 64], sid: &[u8; 64], prover: usize, verifier: usize) -> Prefix {
    Prefix::new("glaze-lasting/session-leaf", &[store, sid, &[prover as u8, verifier as u8]])
}

/// The same in the set-up.
pub fn setup_label(sid: &[u8; 64], prover: usize, verifier: usize) -> Prefix {
    Prefix::new("glaze-lasting/setup-leaf", &[sid, &[prover as u8, verifier as u8]])
}

/// What lasts at a prover toward one verifier.
pub struct Prover {
    /// The names of the trees.
    pub names: Names,
    /// The depth.
    pub depth: usize,
    /// 31 roots of 32 bytes.
    pub roots: Secret<Vec<u8>>,
    /// The tags on the lasting rows.
    pub tags: Table,
}

/// What lasts at a verifier on one prover.
pub struct Verifier {
    /// The names of the trees.
    pub names: Names,
    /// The depth.
    pub depth: usize,
    /// Digits and paths.
    pub held: Punctured,
    /// The keys on the lasting rows.
    pub keys: Table,
}

/// The places of one label at a prover. A place holds u until a row or cover is put there, and each serves once.
pub struct Fresh {
    /// The values.
    pub values: Table,
    /// The tags.
    pub tags: Table,
}

/// The same at a verifier. A place holds its key once the differences have come.
pub struct Keys {
    /// The keys.
    pub keys: Table,
}

impl Prover {
    /// Expands count places under a label.
    pub fn draw(&self, label: &Prefix, count: usize) -> Fresh {
        let mut roots = Zeroizing::new(vec![[0u8; 32]; COLUMNS]);
        for c in 0..COLUMNS {
            roots[c].copy_from_slice(&self.roots[32 * c..32 * (c + 1)]);
        }
        let mut sums = trees::grower_sums(&self.names, label, self.depth, &roots, count);
        let values = core::mem::replace(&mut sums[0], Secret::new(Vec::new()));
        let tags = core::mem::replace(&mut sums[1], Secret::new(Vec::new()));
        Fresh { values: Table { rows: count, data: values }, tags: Table { rows: count, data: tags } }
    }
}

impl Fresh {
    /// Puts values at a place, and appends their differences from column first on.
    fn put(&mut self, place: usize, values: &Columns, first: usize, out: &mut Vec<Zq>) {
        for c in first..COLUMNS {
            let at = c * self.values.rows + place;
            out.push(values[c] - self.values.data[at]);
            self.values.data[at] = values[c];
        }
    }

    /// Puts rows at the places from first on, and appends 31 differences for each, row by row.
    pub fn put_rows(&mut self, first: usize, rows: &Table, out: &mut Vec<Zq>) {
        for r in 0..rows.rows {
            self.put(first + r, &Secret::new(rows.row(r)), 0, out);
        }
    }

    /// Puts a cover with this sum at a place, and appends its 9 differences.
    pub fn put_cover(&mut self, place: usize, total: Zq, out: &mut Vec<Zq>) {
        let drawn = Secret::new(self.values.row(place));
        self.put(place, &Secret::new(code::complete(&drawn[..FREE], total)), FREE, out);
    }
}

impl Verifier {
    /// Expands count places under a label.
    pub fn draw(&self, label: &Prefix, count: usize) -> Keys {
        let data = trees::holder_sums(&self.names, label, self.depth, &self.held, count);
        Keys { keys: Table { rows: count, data } }
    }

    fn digit(&self, c: usize) -> Zq {
        Zq::from_u64(self.held.digits[c] as u64)
    }

    /// Adds digit times difference to the keys of a place, from column first on.
    fn take(&self, keys: &mut Keys, place: usize, first: usize, differences: &[Zq]) {
        for c in first..COLUMNS {
            let at = c * keys.keys.rows + place;
            keys.keys.data[at] += self.digit(c) * differences[c - first];
        }
    }

    /// Takes the differences of rows from place first on.
    pub fn take_rows(&self, keys: &mut Keys, first: usize, differences: &[Zq]) {
        for r in 0..differences.len() / COLUMNS {
            self.take(keys, first + r, 0, &differences[COLUMNS * r..COLUMNS * (r + 1)]);
        }
    }

    /// Takes the 9 differences of a cover.
    pub fn take_cover(&self, keys: &mut Keys, place: usize, differences: &[Zq]) {
        self.take(keys, place, FREE, differences);
    }

    /// digit R - keys at each column, which equals the prover's sum of tags if R is true.
    pub fn expected(&self, r: &Columns, keys: &Columns) -> Columns {
        let mut out = [Zq::ZERO; COLUMNS];
        for c in 0..COLUMNS {
            out[c] = self.digit(c) * r[c] - keys[c];
        }
        out
    }
}

/// The hash of the sums of tags of one message, on a context that names run and step, prover and verifier.
pub fn hash(context: &[u8], prover: usize, verifier: usize, sums: &[Columns]) -> [u8; 64] {
    let mut x = Xof::labelled(b"glaze-lasting/sums");
    x.absorb_string(context);
    x.absorb_string(&[prover as u8, verifier as u8]);
    for i in 0..sums.len() {
        let mut bytes = Zeroizing::new(Vec::with_capacity(zq::bytes(COLUMNS)));
        zq::pack(&sums[i], &mut bytes);
        x.absorb_string(&bytes);
    }
    x.digest64()
}

/// 0 just if the two hashes agree, in fixed time. A session keeps it secret until the marks are written.
pub fn differ(a: &[u8; 64], b: &[u8]) -> u64 {
    if b.len() != 64 {
        return 1;
    }
    let mut off = 0;
    for i in 0..64 {
        off |= a[i] ^ b[i];
    }
    core::hint::black_box(off as u64)
}
