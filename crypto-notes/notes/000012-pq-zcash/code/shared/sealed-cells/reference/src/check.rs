//! Check, on any processor: the form of an object, its statement, its proof and its accumulator (sealed-cell A.1).
use crate::{blake::*, block, field::*, matrices::Matrices, shape::Shape, verify::{self, Keys}, wide};

/// One row of the registry. format holds the numbers of variables for rows, blocks and ids in its accumulator.
pub struct Row { pub id: usize, pub shape: Shape, pub band: (u64, u64), pub format: Option<(usize, usize, usize)>, pub matrices: Matrices }
pub struct Table { pub reg: Digest, pub rows: Vec<Row>, /** from the shape's dom and the rank */ pub keys: Box<dyn Fn(u64, u64) -> Keys + Send + Sync> }

impl Table {
    /// Mx at a point (rows, blocks, words, matrix, id), summed entry by entry. Id 0 holds the two kinds of block.
    pub fn mx(&self, (ng, nb, ib): (usize, usize, usize), p: &[F]) -> F {
        let (er, eb, ew, es) = (eq_table(&p[..ng]), eq_table(&p[ng..ng + nb]), eq_table(&p[ng + nb..ng + nb + 8]), eq_table(&p[ng + nb + 8..]));
        let mut s = F::ZERO;
        for (r, forms) in block::constraints().iter().enumerate() {
            for (k, f) in forms.iter().enumerate() { s += es[k] * er[r] * f.iter().map(|y| ew[*y as usize % 256] * eb[*y as usize / 256]).sum::<F>(); }
        }
        for (k, v) in wide::carry_block(&|word, bit| ew[word] * eb[bit]).iter().enumerate() {
            for (g, x) in v.iter().enumerate() { s += es[3 + k] * er[g >> 6 | (g & 63) << 8] * *x; }
        }
        s + self.rows.iter().filter(|r| r.id < 1 << ib).map(|r| r.matrices.glue_at(&es[32 * r.id..], &er, &ew, &eb)).sum::<F>()
    }
    /// Bytes: id (1), rank (2), accumulator, proof.
    pub fn check(&self, b: &[u8], root: &Digest) -> bool {
        let Some(row) = b.first().and_then(|i| self.rows.iter().find(|r| r.id == *i as usize)) else { return false };
        let n = row.format.map_or(0, |f| 3 * (f.0 + f.1 + 13 + f.2 + 1));
        if b.len() != 3 + 8 * (n + verify::length(&row.shape)) { return false; }
        let rank = b[1] as u64 | (b[2] as u64) << 8;
        if rank < row.band.0 || rank > row.band.1 { return false; }
        let w: Vec<u64> = b[3..].chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
        let statement = [&[row.id as u64, rank], &self.reg[..], root, &w[..n]].concat();
        let st = keyed(&derive_key("pq shielded testagg", &[]).digest(), &statement).digest();
        let acc: Vec<F> = w[..n].chunks(3).map(F::at).collect();
        verify::verify(&row.shape, (self.keys)(row.shape.dom, rank), &[st[0], st[1], st[2], st[3], row.id as u64, rank, 0], &w[n..], &row.matrices)
            && row.format.is_none_or(|f| self.mx(f, &acc[..n / 3 - 1]) == acc[n / 3 - 1])
    }
}
