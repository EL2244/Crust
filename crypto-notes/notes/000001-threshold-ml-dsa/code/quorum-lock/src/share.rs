//! Dealing, and the lock that a party makes from its share.
use crate::field::{BYTES, Elem, decode, encode, eval, mul_add, point};
use crate::{Abort, K, Params, Vote, hash};
use zeroize::Zeroize;

/// The rows and columns of one party for one instance. A lock consumes it.
pub struct Share {
    params: Params,
    instance: [u8; 32],
    index: usize,
    /// For each polynomial, the f + 1 coefficients of Φ_k(i, Y).
    rows: Vec<Elem>,
    /// For each polynomial, the T coefficients of Φ_k(X, i).
    columns: Vec<Elem>,
}

impl Drop for Share {
    fn drop(&mut self) {
        self.rows.zeroize();
        self.columns.zeroize();
    }
}

/// Whether all bytes are zero, as a wipe leaves them. Only the verdict shows.
pub(crate) fn erased(seed: &[u8; 32]) -> bool {
    let mut all = 0;
    for k in 0..32 {
        all |= seed[k];
    }
    ct::open(all == 0)
}

/// The rows at x. The coefficient of X^l Y^e in Φ_k stands at the place (k T + l)(f + 1) + e.
fn rows_at(p: &Params, c: &[Elem], x: u32) -> Vec<Elem> {
    let width = p.f + 1;
    let mut rows = Vec::with_capacity((p.terms + 1) * width);
    for m in 0..(p.terms + 1) * width {
        rows.push(eval(c, m / width * p.t() * width + m % width, width, p.t(), x));
    }
    rows
}

/// The columns at y.
fn columns_at(p: &Params, c: &[Elem], y: u32) -> Vec<Elem> {
    let width = p.f + 1;
    let mut columns = Vec::with_capacity((p.terms + 1) * p.t());
    for m in 0..(p.terms + 1) * p.t() {
        columns.push(eval(c, m * width, 1, width, y));
    }
    columns
}

/// The trusted dealer draws the polynomials of one instance from its seed, and gives the share of each party.
pub(crate) fn deal(p: &Params, instance: &[u8; 32], seed: &[u8; 32]) -> Vec<Share> {
    let mut c = hash::coefficients(seed, instance, (p.terms + 1) * p.t() * (p.f + 1));
    let mut shares = Vec::with_capacity(p.n);
    for index in 0..p.n {
        let rows = rows_at(p, &c, point(index));
        let columns = columns_at(p, &c, point(index));
        shares.push(Share { params: *p, instance: *instance, index, rows, columns });
    }
    c.zeroize();
    shares
}

/// The coefficient m of Φ_0 + α_1 Φ_1 + ..., for polynomials of len coefficients each.
fn mix_one(polys: &[Elem], len: usize, m: usize, alpha: &[Elem; K], terms: usize) -> Elem {
    let mut sum = polys[m];
    for k in 0..terms {
        sum = mul_add(&polys[(k + 1) * len + m], &alpha[k], &sum);
    }
    sum
}

fn mix(polys: &[Elem], len: usize, alpha: &[Elem; K], terms: usize) -> Vec<Elem> {
    let mut out = Vec::with_capacity(len);
    for m in 0..len {
        out.push(mix_one(polys, len, m, alpha, terms));
    }
    out
}

impl Share {
    /// Locks the payload on the message. The seed is the party's secret, and may serve all instances. A payload of
    /// another length is refused, and so is a seed of zeros, under which the salt would test guesses of the payload.
    /// The share is then lost with nothing sent.
    pub fn vote(self, message: &[u8], payload: &[u8], seed: &[u8; 32]) -> Result<Vote, Abort> {
        ct::wiped!(16384, {
            let p = self.params;
            if payload.len() != p.payload || erased(seed) {
                return Err(Abort::Malformed);
            }
            let i = self.index as u8 + 1;
            let digest = hash::digest(&self.instance, message);
            let alpha = hash::multipliers(&digest);
            let row = mix(&self.rows, p.f + 1, &alpha, p.terms);
            let mut column = mix(&self.columns, p.t(), &alpha, p.terms);
            let salt = hash::salt(seed, i, &digest, payload);
            let mut tags = Vec::with_capacity(p.tag * p.n);
            for j in 0..p.n {
                let value = eval(&column, 0, 1, p.t(), point(j));
                tags.extend_from_slice(&hash::tag(&digest, &salt, i, j as u8 + 1, &value, p.tag));
            }
            let check = hash::check(&digest, &salt, i, &column[0]);
            let ciphertext = crate::vote::xor(hash::pad(&digest, &salt, i, &column[0], p.payload), payload);
            column.zeroize();
            Ok(Vote { salt, check, row, tags, ciphertext })
        })
    }

    /// The vote as bytes.
    pub fn lock(self, message: &[u8], payload: &[u8], seed: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(16384, { Ok(self.vote(message, payload, seed)?.encode()) })
    }

    /// The rows, then the columns.
    pub(crate) fn store(self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.params.share_len());
        for m in 0..self.rows.len() {
            encode(&self.rows[m], &mut out);
        }
        for m in 0..self.columns.len() {
            encode(&self.columns[m], &mut out);
        }
        out
    }

    /// Reads rows and columns, under any instance and party.
    pub(crate) fn load(p: &Params, instance: &[u8; 32], index: usize, bytes: &[u8]) -> Result<Share, Abort> {
        if index >= p.n || bytes.len() != p.share_len() {
            return Err(Abort::Malformed);
        }
        let count = (p.terms + 1) * (p.f + 1);
        let Some(mut rows) = decode(bytes, 0, count) else { return Err(Abort::Malformed) };
        let Some(columns) = decode(bytes, BYTES * count, (p.terms + 1) * p.t()) else {
            rows.zeroize();
            return Err(Abort::Malformed);
        };
        Ok(Share { params: *p, instance: *instance, index, rows, columns })
    }
}
