//! The key table of the inner proofs whose slots hold their own keys (unregistered-keys.md, sections 2 and
//! 5): a table of pairs alone, one for each offset, and the keys that a proof's slots bring.

use super::*;
use crate::lattice::inner::ring_digest::RING;
use aggregate_verify::prover::base_from_pairs;

impl KeyTable {
    /// The table of pairs under sigma's salt. Offset x takes the table's own stream on sigma and x, and the
    /// offsets of the spare slots, which must add nothing to the digest, take zero pairs. Err(x) names an
    /// offset whose pair is short.
    pub fn table(p: &KeyTableParams, sigma: &[u64; 7]) -> Result<KeyTable, usize> {
        let spare = super::super::digest::SPARE;
        let offsets: Vec<u64> = (spare as u64..1 << p.log_keys).collect();
        let pairs = aggregate_verify::prover::table_pairs(sigma, &offsets, &Pool).map_err(|i| spare + i)?;
        Ok(KeyTable::table_of(
            p,
            &crate::outer::hash::cleared(*sigma),
            [vec![0; 2 * RING * spare], pairs].concat(),
        )
        .expect("a pair below P for each offset"))
    }
    /// The table of these pairs, offset after offset. It refuses parameters that are not valid or that name
    /// keys, a list of another length, and a pair at the offset of a spare slot that is not zero.
    pub(crate) fn table_of(
        p: &KeyTableParams,
        salt: &Salt,
        pairs: Vec<u64>,
    ) -> Result<KeyTable, &'static str> {
        if !(p.keyless && p.valid()) || pairs.len() != (2 * RING) << p.log_keys {
            return Err("a table with a pair for each offset");
        }
        let spare = &pairs[..2 * RING * super::super::digest::SPARE];
        if spare.iter().any(|x| *x != 0) {
            return Err("a pair at the offset of a spare slot");
        }
        let pairs = MatrixRows::new(p.log_keys, pairs)?;
        let made = base_from_pairs::<PROFILE>(&p.words(), salt, [&pairs.rows[0], &pairs.rows[1]], &Pool);
        let inner = Buf::<u32>::zeroed((NP * 256) << p.log_keys);
        let made = made.map_err(|_| "a row value at or above its prime")?;
        Ok(KeyTable::with_tree(p, vec![], inner, salt, pairs, made))
    }
}
/// What the ring check reads of an inner proof whose slots hold their own keys: the table's pairs, and key j
/// for the slot of rank j after the spare ones. No equation reads tr, so the keys' last rows are zero.
pub struct OwnKeys<'a> {
    /// The table of pairs.
    pub table: &'a KeyTable,
    /// The slots' keys, in the order of the slots after the spare ones.
    pub keys: Vec<super::super::ring_check::KeyRows>,
}
impl<'a> OwnKeys<'a> {
    /// The keys of these public keys, over the table.
    pub fn new(table: &'a KeyTable, pks: &[&[u8; crate::lattice::set::PK_BYTES]]) -> Self {
        let key = |pk: &&[u8; crate::lattice::set::PK_BYTES]| {
            let mut k = super::super::ring_check::KeyRows::from_pk(pk);
            k.p[NP - 1] = ZERO_ROW;
            k
        };
        Self { table, keys: pks.par_iter().map(key).collect() }
    }
}
impl super::super::ring_check::KeySource for OwnKeys<'_> {
    fn params(&self) -> &KeyTableParams {
        &self.table.p
    }
    fn row(&self, key: usize, half: usize, c: usize) -> &[u32; 256] {
        self.table.row(key, half, c)
    }
    fn key_at(&self, key: usize) -> &super::super::ring_check::KeyRows {
        &self.keys[key - super::super::digest::SPARE]
    }
    fn open(&self, qs: &[(usize, usize)]) -> Vec<Vec<u64>> {
        self.table.open(qs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_spare_offsets_take_zero_pairs_alone() {
        let p = crate::lattice::inner::pins::any(6).par().with_pairs_alone();
        let with = |at: usize| {
            let mut pairs = vec![0; (2 * RING) << 6];
            pairs[at] = 1;
            KeyTable::table_of(&p, &[0; 7], pairs).err()
        };
        let first = 2 * RING * crate::lattice::inner::digest::SPARE;
        assert_eq!((with(first - 1), with(first)), (Some("a pair at the offset of a spare slot"), None))
    }
}
