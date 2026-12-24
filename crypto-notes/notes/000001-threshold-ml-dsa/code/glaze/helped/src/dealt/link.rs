//! The link of a pool: a signer shows 160 parities of its m twins b, each under a twin nu, proves them modulo p with
//! rows on kappa, and all signers keep their points of both check values.
//!
//! The call pingo/dealt-tests on tr and the party gives the matrix of the tests, row by row, in ceil(m / 8) bytes a row,
//! low bit first, of which m bits serve. A message body is the parities (20 bytes, low bit first), the 160 h masked bits
//! of the halves (test by test, low bit first), the 96 masked row masks (10 bytes each), the 96 sums (26 bits each) and
//! 2 n_L + 1 elements of K. The masks of its deal stand in the same order, with three for each element of K. The first
//! call has the label pingo/dealt-link-rows and the parts tr, party, root, the masked values of the pool's deal, the
//! parities and the masked halves. The call pingo/dealt-link-sums gives a weight for each bit (b, nu, halves), each
//! parity and each row, and the chain of the folding has the label pingo/dealt-link-fold. The places are these bits, in
//! this order, and the last place.
use super::fold;
use super::fold::Claim;
use super::fp;
use super::fp::Ext;
use super::fp::Fp;
use super::gf::Big;
use super::relation;
use super::relation::rows;
use super::relation::rows::Drawn;
use super::relation::rows::Halves;
use super::relation::rows::ROWS;
use super::relation::rows::Scale;
use crate::Abort;
use glaze::draw::Draw;
use mldsa::keccak::Stream;
use mldsa::keccak::Xof;
use pingo::hash;
use pingo::hash::Digest;
use pingo::hash::number;
use pingo::params::KAPPA;
use pingo::tree::depth;
use pingo::wire::Reader;
use zeroize::Zeroizing;

/// Tests, and twins nu.
pub const TESTS: usize = 160;
const SCALE: Scale = Scale { b0: 1_100_000, bits: 26 };
const FOLDING: &str = "pingo/dealt-link-fold";

/// h = ceil(log2(m / 2 + 1)), the bits of a half.
pub fn width(m: usize) -> usize {
    depth(m + 2) - 1
}

/// The bits that the proof tests.
fn bits(m: usize) -> usize {
    m + TESTS + TESTS * width(m)
}

/// n_L, the levels of the folding.
pub fn levels(m: usize) -> usize {
    depth(bits(m) + 1)
}

/// The masked entries: halves and row masks.
fn entries(m: usize) -> usize {
    TESTS * width(m) + ROWS
}

/// Sharings that the deal of a link holds.
pub fn sharings(m: usize) -> usize {
    entries(m) + 3 * (2 * levels(m) + 1)
}

/// Bytes of a body.
pub fn body_len(m: usize) -> usize {
    TESTS / 8 + fp::BYTES * sharings(m) + SCALE.len()
}

/// What prover and checkers know of one link.
#[derive(Clone, Copy)]
pub struct Statement<'a> {
    /// The toss.
    pub tr: &'a Digest,
    /// The prover's number.
    pub party: usize,
    /// The root of the link's deal.
    pub root: &'a Digest,
    /// The masked kappa and twins, as sent in Roots.
    pub pool: &'a [u8],
}

/// The rows of the matrix of tests, one after the other.
struct Tests(Stream, Vec<u8>);

impl Tests {
    fn new(tr: &Digest, party: usize, m: usize) -> Tests {
        Tests(hash::xof("pingo/dealt-tests", &[tr, &number(party)]), vec![0; m.div_ceil(8)])
    }

    fn row(&mut self, out: &mut [i32]) {
        self.0.squeeze(&mut self.1);
        for s in 0..out.len() {
            out[s] = (self.1[s / 8] >> (s % 8)) as i32 & 1;
        }
    }
}

/// The first call, up to the row masks.
fn opening(st: Statement, parities: &[u8], halves: &[u8]) -> Xof {
    let mut x = Xof::labelled(b"pingo/dealt-link-rows");
    x.absorb_string(st.tr);
    x.absorb_string(&number(st.party));
    x.absorb_string(st.root);
    x.absorb_string(st.pool);
    x.absorb_string(parities);
    x.absorb_string(halves);
    x
}

fn weights(m: usize, h: &Digest, sums: &[u8]) -> (Digest, Vec<Ext>) {
    rows::weights("pingo/dealt-link-sums", h, sums, bits(m) + TESTS + ROWS)
}

/// The claim that all listed values are bits. last hides the last value.
fn claim(m: usize, b: &[Ext], twins: &[Fp], halves: &[Fp], last: Ext) -> Claim {
    let mut c = Claim::new(levels(m));
    for i in 0..twins.len() {
        relation::bit(b[i], twins[i], &mut c);
    }
    for i in 0..halves.len() {
        relation::bit(b[twins.len() + i], halves[i], &mut c);
    }
    c.close(last);
    c
}

/// The parities and the bits of the halves, for m twins b and then 160 twins nu.
fn split(st: Statement, bits: &[u8]) -> (Zeroizing<Vec<u8>>, Zeroizing<Vec<Fp>>) {
    let m = bits.len() - TESTS;
    let (mut tests, mut row) = (Tests::new(st.tr, st.party, m), vec![0; m]);
    let mut parities = Zeroizing::new(vec![0u8; TESTS / 8]);
    let mut halves = Zeroizing::new(Vec::with_capacity(TESTS * width(m)));
    for t in 0..TESTS {
        tests.row(&mut row);
        let mut sum = bits[m + t] as u32;
        for s in 0..m {
            sum = sum.wrapping_add(row[s] as u32 & bits[s] as u32);
        }
        parities[t / 8] |= (sum as u8 & 1) << (t % 8);
        for u in 0..width(m) {
            halves.push(Fp::small((sum >> (u + 1)) as u64 & 1));
        }
    }
    (parities, halves)
}

/// Bits as residues.
fn lift(bits: &[u8]) -> Zeroizing<Vec<Fp>> {
    let mut out = Zeroizing::new(Vec::with_capacity(bits.len()));
    for i in 0..bits.len() {
        out.push(Fp::small(bits[i] as u64));
    }
    out
}

/// Appends row masks, sums and folding.
fn close(m: usize, c: Claim, h: Digest, drawn: &Drawn, zero: &[Fp], out: &mut Vec<u8>) {
    out.extend_from_slice(&drawn.masked);
    out.extend_from_slice(&drawn.sums);
    fold::put(&fold::prove(FOLDING, levels(m), c, h, &zero[entries(m)..]), out);
}

/// The body, for m twins b and then 160 twins nu (each 0 or 1), under the values r(0) of the link's deal. It gives Own
/// if the rows run out.
pub fn prove(
    st: Statement,
    kappa: &[i64; KAPPA],
    bits: &[u8],
    zero: &[Fp],
    d: &mut Draw,
) -> Result<Vec<u8>, Abort> {
    let m = bits.len() - TESTS;
    let (parities, halves) = split(st, bits);
    let mut out = Zeroizing::new(Vec::with_capacity(body_len(m)));
    out.extend_from_slice(&parities);
    relation::mask(&halves, zero, &mut out);
    let fixed = opening(st, &out[..TESTS / 8], &out[TESTS / 8..]);
    let drawn = rows::draw(SCALE, &fixed, kappa, &zero[halves.len()..], d)?;
    ct::open_slice(&out);
    let (h, b) = weights(m, &drawn.h, &drawn.sums);
    let c = claim(m, &b, &lift(bits), &halves, Ext::at(zero, sharings(m) - 3));
    close(m, c, h, &drawn, zero, &mut out);
    Ok(out.to_vec())
}

/// A body that has passed the tests on its form.
pub struct Body {
    m: usize,
    bytes: Vec<u8>,
    masked: Vec<Fp>,
    sums: Vec<i64>,
    folding: Vec<Ext>,
}

/// Reads a body for m twins, and tests lengths, residues and the bound on the sums.
pub fn read(m: usize, bytes: &[u8]) -> Result<Body, Abort> {
    let mut r = Reader::new(bytes);
    r.take(TESTS / 8)?;
    let masked = relation::residues(&mut r, entries(m))?;
    let sums = r.take(SCALE.len())?;
    let folding = relation::elements(&mut r, 2 * levels(m) + 1)?;
    r.done()?;
    Ok(Body { m, bytes: bytes.to_vec(), masked, sums: SCALE.read(sums)?, folding })
}

impl Body {
    fn parity(&self, t: usize) -> u8 {
        (self.bytes[t / 8] >> (t % 8)) & 1
    }

    /// The points of nu_t + <R_t, b> - pi_t - 2 (half t).
    fn gaps(&self, st: Statement, bits: &[Fp], halves: &[Fp]) -> Zeroizing<Vec<Fp>> {
        let (m, h) = (self.m, width(self.m));
        let (mut tests, mut row, twins) =
            (Tests::new(st.tr, st.party, m), vec![0; m], Halves::new(&bits[..m]));
        let mut out = Zeroizing::new(Vec::with_capacity(TESTS));
        for t in 0..TESTS {
            tests.row(&mut row);
            let mut gap = bits[m + t] + twins.sum(&row) - Fp::small(self.parity(t) as u64);
            for u in 0..h {
                gap = gap - Fp::small(2 << u) * halves[t * h + u];
            }
            out.push(gap);
        }
        out
    }

    /// The points of the entries, h_0 and the points of the gaps of the rows.
    fn points(
        &self,
        st: Statement,
        masks: &[Fp],
        kappa: &[Fp],
    ) -> (Zeroizing<Vec<Fp>>, Digest, Zeroizing<Vec<Fp>>) {
        let (count, from) = (entries(self.m), TESTS / 8);
        let mut x = Zeroizing::new(Vec::with_capacity(count));
        for i in 0..count {
            x.push(self.masked[i] + masks[i]);
        }
        let (cut, end) = (from + fp::BYTES * (count - ROWS), from + fp::BYTES * count);
        let fixed = opening(st, &self.bytes[..from], &self.bytes[from..cut]);
        let (h, gaps) = rows::gaps(&fixed, &self.bytes[cut..end], kappa, &x[count - ROWS..], &self.sums);
        (x, h, gaps)
    }

    fn sums(&self) -> &[u8] {
        let from = TESTS / 8 + fp::BYTES * entries(self.m);
        &self.bytes[from..from + SCALE.len()]
    }

    /// The point of the check value under the weights b.
    fn fold(
        &self,
        st: Statement,
        h: Digest,
        b: &[Ext],
        x: &[Fp],
        rows: &[Fp],
        masks: &[Fp],
        twins: &[Fp],
    ) -> Ext {
        let (m, halves) = (self.m, &x[..x.len() - ROWS]);
        let mut c = claim(m, b, twins, halves, Ext::at(masks, sharings(m) - 3));
        relation::less(&mut c, &b[bits(m)..], &self.gaps(st, twins, halves));
        relation::less(&mut c, &b[bits(m) + TESTS..], rows);
        fold::point(FOLDING, levels(m), &c, h, &self.folding, &masks[entries(m)..])
    }
}

/// A checker's point of the check value, from its points r(j) of the link's deal, its 128 points of kappa and its points
/// of the m + 160 twins.
pub fn point(st: Statement, body: &Body, masks: &[Fp], kappa: &[Fp], twins: &[Fp]) -> Ext {
    let (x, h, rows) = body.points(st, masks, kappa);
    let (h, b) = weights(body.m, &h, body.sums());
    body.fold(st, h, &b, &x, &rows, masks, twins)
}

/// A checker's point of the prover's part of the pool value in L, from its points in B of the m + 160 twins. It reads
/// 160 weights from the stream in turn.
pub fn small(tr: &Digest, party: usize, body: &Body, twins: &[u8], weights: &mut Stream) -> Big {
    let m = body.m;
    let (mut tests, mut row, mut out) = (Tests::new(tr, party, m), vec![0; m], Big::ZERO);
    for t in 0..TESTS {
        tests.row(&mut row);
        let mut gap = twins[m + t] ^ body.parity(t);
        for s in 0..m {
            gap ^= twins[s] & (row[s] as u8).wrapping_neg();
        }
        out = out.plus(&Big::draw(weights).times_small(gap));
    }
    out
}

/// Prover and checker with rules left out, for tests of soundness.
#[cfg(any(test, feature = "lab"))]
pub mod lab {
    use super::*;

    /// The rules that are left out.
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
    pub struct Dropped {
        /// That all listed values are bits.
        pub bits: bool,
        /// The parities.
        pub parities: bool,
        /// The rows on kappa.
        pub rows: bool,
    }

    fn weights(m: usize, h: &Digest, sums: &[u8], off: Dropped) -> (Digest, Vec<Ext>) {
        let (h, mut b) = super::weights(m, h, sums);
        let out = |&i: &usize| {
            if i < bits(m) {
                off.bits
            } else if i < bits(m) + TESTS {
                off.parities
            } else {
                off.rows
            }
        };
        (0..b.len()).filter(out).for_each(|i| b[i] = Ext::ZERO);
        (h, b)
    }

    /// The parities and halves of true bits.
    pub fn split(st: Statement, bits: &[u8]) -> (Vec<u8>, Vec<Fp>) {
        let (parities, halves) = super::split(st, bits);
        (parities.to_vec(), halves.to_vec())
    }

    /// The body for any twins, parities and halves.
    pub fn prove(
        st: Statement,
        kappa: &[i64; KAPPA],
        twins: &[Fp],
        (parities, halves): (&[u8], &[Fp]),
        zero: &[Fp],
        d: &mut Draw,
        off: Dropped,
    ) -> Result<Vec<u8>, Abort> {
        let (m, mut out) = (twins.len() - TESTS, parities.to_vec());
        relation::mask(halves, zero, &mut out);
        let (fixed, masks) = (opening(st, parities, &out[TESTS / 8..]), &zero[halves.len()..]);
        let drawn = if off.rows {
            rows::none(SCALE, &fixed, masks)
        } else {
            rows::draw(SCALE, &fixed, kappa, masks, d)?
        };
        let (h, b) = weights(m, &drawn.h, &drawn.sums, off);
        close(m, claim(m, &b, twins, halves, Ext::at(zero, sharings(m) - 3)), h, &drawn, zero, &mut out);
        Ok(out)
    }

    /// A checker's point of the check value.
    pub fn point(st: Statement, body: &Body, masks: &[Fp], kappa: &[Fp], twins: &[Fp], off: Dropped) -> Ext {
        let (x, h, rows) = body.points(st, masks, kappa);
        let (h, b) = weights(body.m, &h, body.sums(), off);
        body.fold(st, h, &b, &x, &rows, masks, twins)
    }
}

#[cfg(test)]
mod tests;
