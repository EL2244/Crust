//! Steps 6 to 10: trees and rows, the two tosses, the claims and the tie.
use super::shape::{HASHED, Shape};
use super::transfers::twins;
use crate::code::{self, Columns, Table};
use crate::columns::{self, Keys, Prover, Verifier};
use crate::draws::{Draws, near};
use crate::error::{Abort, check};
use crate::pairs::{Digest, Pairs, draw_p};
use crate::params::{COLUMNS, FREE, OPENED, TIE, TIE_BITS, TIE_LANES, WIDTH};
use crate::trees::{self, Names, Node};
use crate::zq::{self, Sum, Zq};
use mldsa::keccak::{Stream, Xof};
use moulin_core::field::{F3, Fp};
use moulin_core::secret::Secret;
use moulin_mpc::mac::{Opening, Rows};
use zeroize::Zeroizing;

/// Half the range of a weight of toss A.
const HALF: u64 = 1 << (TIE_BITS - 1);

fn empty() -> Table {
    Table { rows: 0, data: Secret::new(Vec::new()) }
}

/// The first rows of a table.
fn head(table: &Table, rows: usize) -> Table {
    let mut data = Secret::new(Vec::with_capacity(COLUMNS * rows));
    for c in 0..COLUMNS {
        data.extend_from_slice(&table.data[c * table.rows..c * table.rows + rows]);
    }
    Table { rows, data }
}

/// What a prover commits to, alike toward all verifiers.
pub struct Own {
    /// Y.
    pub y: Secret<Vec<Zq>>,
    /// The rows of sk and Y, M_0 and M, at the columns.
    pub rows: Table,
}

impl Own {
    /// Draws Y, M_0 and M. The digest is that after step 2.
    pub fn new(shape: &Shape, pairs: &Pairs, draws: &Draws, digest: &Digest, tied: &[Zq], row: &Rows) -> Own {
        let (g, n) = (draws.chain("g", 0, TIE, TIE_LANES), shape.form.keyed());
        let mut y = Secret::new(Vec::with_capacity(TIE_LANES));
        for l in 0..TIE_LANES {
            y.push(Zq::from_big(near(g[l], row.mask(0, n + l))));
        }
        let mut values = Secret::new(vec![Zq::ZERO; WIDTH * (shape.form.rows() + 2)]);
        let at = WIDTH * shape.form.rows();
        values[..n].copy_from_slice(tied);
        values[at..at + WIDTH].copy_from_slice(&y);
        values[at + WIDTH..].copy_from_slice(&draws.uniform_q("M0", 0, WIDTH));
        let mut total = Zeroizing::new([Zq::ZERO]);
        pairs.add_zero_q("glaze-lasting/mask-pad", &[digest], &mut total[..]);
        let m = Zeroizing::new(code::complete(&draws.uniform_q("M", 0, FREE), total[0]));
        let (low, count) = (code::encode(&values), shape.places());
        let mut data = Secret::new(Vec::with_capacity(COLUMNS * count));
        for c in 0..COLUMNS {
            data.extend_from_slice(&low.data[c * low.rows..(c + 1) * low.rows]);
            data.push(m[c]);
        }
        Own { y, rows: Table { rows: count, data } }
    }

    /// Step 6 toward verifier h, on both strings of the transfers. The prover holds the tags of all places.
    pub fn commit(
        &self,
        shape: &Shape,
        sid: &Digest,
        draws: &Draws,
        [own, h]: [usize; 2],
        strings: &[u8],
        out: &mut Vec<u8>,
    ) -> Prover {
        let (names, depth) = (Names::new(sid, own, h, 0), shape.form.digit());
        let mut roots = Secret::new(vec![0u8; 32 * COLUMNS]);
        draws.bytes("root", h, &mut roots);
        let mut nodes = Zeroizing::new(vec![[0u8; 32]; COLUMNS]);
        for c in 0..COLUMNS {
            nodes[c].copy_from_slice(&roots[32 * c..32 * (c + 1)]);
        }
        let both = twins(strings, shape.transfers());
        out.extend_from_slice(&trees::grow(&names, depth, &nodes, &both));
        let mut prover = Prover { names, depth, roots, tags: empty() };
        let mut fresh = prover.draw(&columns::setup_label(sid, own, h), shape.places());
        let mut differences = Zeroizing::new(Vec::with_capacity(COLUMNS * shape.places()));
        fresh.put_rows(0, &self.rows, &mut differences);
        zq::pack(&differences, out);
        prover.tags = fresh.tags;
        prover
    }
}

/// Step 6 at a verifier, on its choices and strings. The verifier holds the keys of all places.
pub fn hold(
    shape: &Shape,
    sid: &Digest,
    [j, own]: [usize; 2],
    choices: &[u8],
    strings: &[u8],
    message: &[u8],
) -> Result<Verifier, Abort> {
    let (names, depth, cut) = (Names::new(sid, j, own, 0), shape.form.digit(), shape.trees());
    let (differences, off) = zq::unpack_masked(&message[cut..], COLUMNS * shape.places());
    let differences = Zeroizing::new(differences);
    check(Abort::Form, off == 0)?;
    let mut nodes: Zeroizing<Vec<Node>> = Zeroizing::new(vec![[0u8; 32]; shape.transfers()]);
    for x in 0..nodes.len() {
        nodes[x].copy_from_slice(&strings[32 * x..32 * (x + 1)]);
    }
    let (held, off) = trees::puncture(&names, depth, &message[..cut], choices, &nodes);
    check(Abort::Transfer, off == 0)?;
    let mut verifier = Verifier { names, depth, held, keys: empty() };
    let mut keys: Keys = verifier.draw(&columns::setup_label(sid, j, own), shape.places());
    verifier.take_rows(&mut keys, 0, &differences);
    verifier.keys = keys.keys;
    Ok(verifier)
}

/// Cuts tags and keys to the lasting rows.
pub fn lasting(shape: &Shape, provers: &mut [Prover], verifiers: &mut [Verifier]) {
    for x in 0..provers.len() {
        provers[x].tags = head(&provers[x].tags, shape.form.rows());
        verifiers[x].keys = head(&verifiers[x].keys, shape.form.rows());
    }
}

fn tossed(label: &[u8], digest: &Digest, total: &[u8; 64]) -> Stream {
    let mut x = Xof::labelled(label);
    x.absorb_string(digest);
    x.absorb_string(total);
    x.finish()
}

fn residues(s: &mut Stream, count: usize) -> Vec<Zq> {
    let mut out = vec![Zq::ZERO; count];
    Zq::fill(s, &mut out);
    out
}

/// What toss A gives.
pub struct First {
    /// beta_r on the rows of sk and Y, and 1 on M_0.
    beta: Table,
    /// omega_l plus 2^23, lane by lane.
    omega: Vec<u32>,
}

impl First {
    /// The weights, from the digest after the echo and the total.
    pub fn new(shape: &Shape, digest: &Digest, total: &[u8; 64]) -> First {
        let (mut s, rows) = (tossed(b"glaze-lasting/toss-a", digest, total), shape.form.rows() + 2);
        let (mut beta, mut data) =
            (residues(&mut s, rows - 1), Secret::new(Vec::with_capacity(COLUMNS * rows)));
        beta.push(Zq::ONE);
        for _ in 0..COLUMNS {
            data.extend_from_slice(&beta);
        }
        let (count, range) = (TIE_LANES * shape.form.keyed(), 2 * HALF as u32 + 1);
        let (mut omega, mut b) = (Vec::with_capacity(count), [0u8; 4]);
        while omega.len() < count {
            s.squeeze(&mut b);
            if u32::from_le_bytes(b) < 255 * range {
                omega.push(u32::from_le_bytes(b) % range);
            }
        }
        First { beta: Table { rows, data }, omega }
    }

    /// The sum of step 8 on values, tags or keys.
    pub fn sum(&self, table: &Table) -> Columns {
        code::dot(&self.beta, table, 0)
    }

    /// The claims with their pad, on the digest after the toss.
    pub fn claims(&self, pairs: &Pairs, digest: &Digest, tied: &[Zq], y: &[Zq]) -> Secret<Vec<Zq>> {
        let (lambda, mut all) = (zq::lagrange(&pairs.set, pairs.place, 0), Zeroizing::new(Sum::ZERO));
        for x in 0..tied.len() {
            all.add_small(&tied[x], HALF);
        }
        let mut out = Secret::new(Vec::with_capacity(TIE_LANES));
        for l in 0..TIE_LANES {
            let mut sum = Zeroizing::new(Sum::ZERO);
            for x in 0..tied.len() {
                sum.add_small(&tied[x], self.omega[l * tied.len() + x] as u64);
            }
            out.push(lambda * (sum.reduce() - all.reduce()) + y[l]);
        }
        pairs.add_zero_q("glaze-lasting/claim-pad", &[digest], &mut out);
        out
    }
}

/// The centred W_l from the sums of the three limbs of each claim, if they lie within b_W.
pub fn lanes(shape: &Shape, limbs: &[u64]) -> Result<Vec<i64>, Abort> {
    let (mut out, mut off) = (Vec::with_capacity(TIE_LANES), 0);
    for l in 0..TIE_LANES {
        let high = Zq::from_words(limbs[3 * l + 1] as u128 + ((limbs[3 * l + 2] as u128) << 44), 0);
        let w = (Zq::from_u64(limbs[3 * l]) + high * Zq::from_u64(1 << 44)).centred();
        off |= w.above(moulin_mpc::ring::I192::from_i128(shape.bound()));
        out.push(w.low_i64());
    }
    check(Abort::LaneBound, off == 0)?;
    Ok(out)
}

/// What toss B gives.
pub struct Second {
    chi: Vec<Zq>,
    /// The rows of the sum of chi_l omega_l, of omega_0 and of chi.
    lanes: Table,
    zero: Table,
    masks: Table,
    /// lambda_j and c_j by party.
    factors: Vec<[Zq; 2]>,
    mac: Vec<F3>,
}

impl Second {
    /// The weights, from the digest after the echo and the total.
    pub fn new(shape: &Shape, first: &First, set: &[usize], digest: &Digest, total: &[u8; 64]) -> Second {
        let (mut s, n) = (tossed(b"glaze-lasting/toss-b", digest, total), shape.form.keyed());
        let (chi, zero) = (residues(&mut s, TIE_LANES), residues(&mut s, n));
        let (gamma, mut mac) = (residues(&mut s, shape.parties - shape.threshold), Vec::new());
        for _ in 0..TIE_LANES {
            mac.push(F3([draw_p(&mut s), draw_p(&mut s), draw_p(&mut s)]));
        }
        let (mut all, mut joined) = (Sum::ZERO, Vec::with_capacity(n));
        for l in 0..TIE_LANES {
            all.add_small(&chi[l], HALF);
        }
        for x in 0..n {
            let mut sum = Sum::ZERO;
            for l in 0..TIE_LANES {
                sum.add_small(&chi[l], first.omega[l * n + x] as u64);
            }
            joined.push(sum.reduce() - all.reduce());
        }
        let mut factors = Vec::with_capacity(set.len());
        for j in 0..set.len() {
            let (lambda, point, mut at) = (zq::lagrange(set, j, 0), Zq::from_u64(j as u64 + 1), Zq::ZERO);
            for e in 0..gamma.len() {
                at = at * point + gamma[gamma.len() - 1 - e];
            }
            factors.push([lambda, lambda * point * at]);
        }
        let (lanes, zero, masks) = (code::encode(&joined), code::encode(&zero), code::encode(&chi));
        Second { chi, lanes, zero, masks, factors, mac }
    }

    /// The sum of step 10 for prover j on values, tags or keys.
    pub fn sum(&self, j: usize, table: &Table) -> Columns {
        let (a, b) = (
            Zeroizing::new(code::dot(&self.lanes, table, 0)),
            Zeroizing::new(code::dot(&self.zero, table, 0)),
        );
        let (mut out, m) =
            (code::dot(&self.masks, table, self.lanes.rows), Zeroizing::new(table.row(table.rows - 1)));
        for c in 0..COLUMNS {
            out[c] += self.factors[j][0] * a[c] + self.factors[j][1] * b[c] + m[c];
        }
        out
    }

    /// The test on the sums of all R_j.
    pub fn ties(&self, polynomials: &[Vec<Zq>], w: &[i64]) -> Result<(), Abort> {
        let mut sum = Zq::ZERO;
        for j in 0..polynomials.len() {
            sum += code::total(&polynomials[j]);
        }
        for l in 0..TIE_LANES {
            sum -= self.chi[l] * Zq::from_i64(w[l]);
        }
        check(Abort::Tie, sum.any() == 0)
    }

    /// The element that AssertZero tests.
    pub fn element(&self, first: &First, row: Rows, w: &[i64]) -> Opening {
        let (n, mut constant) = (first.omega.len() / TIE_LANES, F3::ZERO);
        let mut factors = vec![F3::ZERO; n];
        for l in 0..TIE_LANES {
            for x in 0..n {
                let omega = Fp::from_i64(first.omega[l * n + x] as i64 - HALF as i64);
                factors[x] = factors[x] + self.mac[l].scale(omega);
            }
            constant = constant - self.mac[l].scale(Fp::from_i64(w[l]));
        }
        factors.extend_from_slice(&self.mac);
        row.combine(factors, &[constant])
    }
}

/// The place of the k-th partner.
pub fn partner(own: usize, k: usize) -> usize {
    k + (k >= own) as usize
}

/// The hash of the sums of tags for each verifier, under its tag.
pub fn hashes(pairs: &Pairs, step: u8, digest: &Digest, sums: &[Columns]) -> Vec<u8> {
    let mut out = Vec::with_capacity(HASHED * sums.len());
    for k in 0..sums.len() {
        let h = partner(pairs.place, k);
        pairs.hand(h, step, digest, &columns::hash(digest, pairs.place, h, &sums[k..k + 1]), &mut out);
    }
    out
}

/// The listed polynomials of so many residues each.
pub fn listed(bytes: &[u8], parties: usize, count: usize) -> Result<Vec<Vec<Zq>>, Abort> {
    let (size, mut out, mut fits) = (zq::bytes(count), Vec::with_capacity(parties), true);
    for j in 0..parties {
        match zq::unpack(&bytes[size * j..size * (j + 1)], count) {
            Some(values) => out.push(values),
            None => fits = false,
        }
    }
    check(Abort::Form, fits)?;
    Ok(out)
}

/// All tags, and then the column tests of all partners, on their polynomials and the like sums of keys.
pub fn test(
    pairs: &Pairs,
    step: u8,
    digest: &Digest,
    handed: &[u8],
    verifiers: &[Verifier],
    polynomials: &[Vec<Zq>],
    keys: &[Columns],
) -> Result<(), Abort> {
    let (mut tagged, mut off) = (true, 0);
    for k in 0..verifiers.len() {
        let bytes = &handed[HASHED * k..HASHED * (k + 1)];
        tagged &= pairs.handed(partner(pairs.place, k), step, digest, bytes).is_some();
    }
    check(Abort::Tag, tagged)?;
    for k in 0..verifiers.len() {
        let j = partner(pairs.place, k);
        let p = &polynomials[j];
        let at = if p.len() == OPENED { code::extend(p) } else { code::extend_row(p) };
        let due = Zeroizing::new([verifiers[k].expected(&at, &keys[k])]);
        off |= columns::differ(
            &columns::hash(digest, j, pairs.place, &due[..]),
            &handed[HASHED * k..HASHED * k + 64],
        );
    }
    check(Abort::Column, off == 0)
}
