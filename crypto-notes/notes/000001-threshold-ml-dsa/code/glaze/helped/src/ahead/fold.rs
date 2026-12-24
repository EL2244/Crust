//! The relation with series bits, both foldings, and the check as a linear form. A checker applies the form to values
//! at the places of masks and to the value at the place of 1, which are its own products or the sums of deposits.
use mldsa::keccak::Stream;
use pingo::field::Fe;
use pingo::hash;
use pingo::hash::Digest;
use pingo::hash::number;
use pingo::params::DIM;
use pingo::params::Derived;
use pingo::params::ENTRIES;
use pingo::params::FOLD;
use pingo::params::KAPPA;
use pingo::params::SCORE_BITS;
use pingo::params::SHELLS;
use pingo::params::centre;
use pingo::relation;
use pingo::relation::Claim;
use pingo::relation::EQUATIONS;
use pingo::relation::Statement;
use pingo::relation::rule;
use zeroize::Zeroizing;

const LABEL: &str = "pingo/fold";
/// Columns of the first level.
pub const WIDE: usize = 16;
/// Its rows, and those that hold the direction.
const ROWS: usize = 29;
pub const ROWS_OF_A: usize = 17;
/// Values of G that a prover sends.
pub const POINTS: usize = 30;
/// Values of a second part.
pub const SECOND: usize = 11;
/// The place of the first series bit in X, after direction, kappa, pad, 19 squares and shells, and the places of X but
/// the last.
const BITS: usize = DIM + KAPPA + 1 + 19 + SHELLS;
const PLACES: usize = BITS + SCORE_BITS + 2;
/// The first bytes of the last call of a folding, as in the base, and of the call that starts a second part.
const LAST: u8 = 10;
const START: u8 = 11;

/// The stream of the first call.
fn begun(st: Statement, masked: &[i128]) -> Stream {
    hash::xof(LABEL, &[&[0], st.name, &st.sent.to_le_bytes(), &relation::as_bytes(masked)])
}

/// The first call: h_0 and a weight for each equation. The name holds series and chi.
pub fn first(st: Statement, masked: &[i128]) -> (Digest, Vec<Fe>) {
    let mut s = begun(st, masked);
    let (mut h, mut b) = ([0u8; 64], Vec::with_capacity(EQUATIONS));
    s.squeeze(&mut h);
    for _ in 0..EQUATIONS {
        b.push(hash::field(&mut s));
    }
    (h, b)
}

/// The claim of the base on the series bits, where the score reads each bit plus chi modulo 2.
pub fn claim(
    d: &Derived,
    st: Statement,
    b: &[Fe],
    chi: u16,
    x: &[Fe],
    kappa: &[Fe],
    sums: &[Fe],
    x0: Fe,
) -> Claim {
    let mut c = relation::claim(d, st, b, x, kappa, sums, x0);
    let mut moved = Fe::ZERO;
    for l in 0..SCORE_BITS {
        if (chi >> l) & 1 == 1 {
            moved = moved + Fe::small(1 << l) * (Fe::ONE - c.x[BITS + l] - c.x[BITS + l]);
        }
    }
    c.z = c.z - b[rule::GAP] * Fe::small(1 << 63) * moved;
    c
}

/// The same with each constant times one.
fn scaled(
    d: &Derived,
    st: Statement,
    b: &[Fe],
    chi: u16,
    x: &[Fe],
    kappa: &[Fe],
    sums: &[Fe],
    x0: Fe,
    one: Fe,
) -> Claim {
    let zeros = [Fe::ZERO; ENTRIES];
    let fixed = claim(d, st, b, chi, &zeros, &zeros[..KAPPA], &zeros[..SCORE_BITS], Fe::ZERO);
    let (mut c, more) = (claim(d, st, b, chi, x, kappa, sums, x0), one - Fe::ONE);
    for i in 0..c.x.len() {
        c.x[i] = c.x[i] + more * fixed.x[i];
        c.y[i] = c.y[i] + more * fixed.y[i];
    }
    c.z = c.z + more * fixed.z;
    c
}

/// The call of level l, from 0: it moves h on and gives the coin.
fn level(l: usize, h: &mut Digest, low: Fe, high: Fe) -> Fe {
    let mut s = hash::xof(LABEL, &[&[l as u8 + 1], &h[..], &low.encode(), &high.encode()]);
    s.squeeze(h);
    hash::field(&mut s)
}

/// The prover's halvings of a claim: two masked values for each level, then x. masks holds those of the levels.
pub fn halve(mut c: Claim, mut h: Digest, masks: &[Fe]) -> Vec<Fe> {
    let levels = masks.len() / 2;
    let (width, mut out) = (1 << levels, Vec::with_capacity(masks.len() + 1));
    c.x.resize(width, Fe::ZERO);
    c.y.resize(width, Fe::ZERO);
    for l in 0..levels {
        let m = width >> (l + 1);
        let (mut at0, mut at2) = (Fe::ZERO, Fe::ZERO);
        for i in 0..m {
            let (dx, dy) = (c.x[m + i] - c.x[i], c.y[m + i] - c.y[i]);
            at0 = at0 + c.x[i] * c.y[i];
            at2 = at2 + (c.x[m + i] + dx) * (c.y[m + i] + dy);
            c.x[m + i] = dx;
            c.y[m + i] = dy;
        }
        out.push(ct::open(at0 - masks[2 * l]));
        out.push(ct::open(at2 - masks[2 * l + 1]));
        let coin = level(l, &mut h, out[2 * l], out[2 * l + 1]);
        for i in 0..m {
            c.x[i] = c.x[i] + coin * c.x[m + i];
            c.y[i] = c.y[i] + coin * c.y[m + i];
        }
    }
    out.push(ct::open(c.x[0]));
    out
}

/// The check value of halvings as sent, on the values at the places of their masks and of 1.
fn check(c: &Claim, mut h: Digest, sent: &[Fe], masks: &[Fe], one: Fe) -> Fe {
    let half = Fe::small(2).inverse();
    let levels = masks.len() / 2;
    let (mut coins, mut z) = (Vec::with_capacity(levels), c.z);
    for l in 0..levels {
        let t = level(l, &mut h, sent[2 * l], sent[2 * l + 1]);
        let (at0, at2) = (sent[2 * l] * one + masks[2 * l], sent[2 * l + 1] * one + masks[2 * l + 1]);
        let (t1, t2) = (t - Fe::ONE, t - Fe::small(2));
        z = t1 * t2 * half * at0 - t * t2 * (z - at0) + t * t1 * half * at2;
        coins.push(t);
    }
    let mut weights = vec![Fe::ONE; 1 << levels];
    for j in 0..levels {
        let m = 1 << j;
        for i in 0..m {
            weights[m + i] = weights[i] * coins[levels - 1 - j];
            weights[i] = weights[i] - weights[m + i];
        }
    }
    let (mut x, mut y) = (Fe::ZERO, Fe::ZERO);
    for p in 0..c.x.len() {
        x = x + weights[p] * c.x[p];
        y = y + weights[p] * c.y[p];
    }
    let last = sent[2 * levels];
    let gamma = hash::field(&mut hash::xof(LABEL, &[&[LAST], &h, &last.encode()]));
    gamma * (x - last * one) + last * y - z
}

/// The entries times one, less the values at the places of their masks, which begin with the entry from.
fn unmasked(masked: &[i128], from: usize, values: &[Fe], one: Fe) -> Zeroizing<Vec<Fe>> {
    let mut x = Zeroizing::new(Vec::with_capacity(ENTRIES));
    for i in 0..ENTRIES {
        let sent = Fe::signed(masked[i] + centre(i)) * one;
        x.push(if i < from { sent } else { sent - values[i - from] });
    }
    x
}

/// What all checkers read of one proof.
#[derive(Clone, Copy)]
pub struct Shown<'a> {
    /// The statement.
    pub st: Statement<'a>,
    /// The masked entries.
    pub masked: &'a [i128],
    /// chi.
    pub chi: u16,
    /// The values of the folding, or of G.
    pub folding: &'a [Fe],
    /// One bit for each equation that a test leaves out.
    #[cfg(feature = "lab")]
    pub off: u64,
}

/// The first call on a proof.
pub fn opening(p: Shown) -> (Digest, Vec<Fe>) {
    let out = first(p.st, p.masked);
    #[cfg(feature = "lab")]
    let out = super::lab::without(out, p.off);
    out
}

/// The linear form of the plain folding on the 343 values of a prover. kappa is already of this form.
pub fn plain(d: &Derived, p: Shown, values: &[Fe], kappa: &[Fe], one: Fe) -> Fe {
    let (h, b) = opening(p);
    let (x, masks) = (unmasked(p.masked, 0, values, one), &values[ENTRIES..ENTRIES + FOLD]);
    let c = scaled(d, p.st, &b, p.chi, &x, kappa, &values[ENTRIES + FOLD..], masks[FOLD - 1], one);
    check(&c, h, p.folding, &masks[..FOLD - 1], one)
}

/// The coefficients, from the lowest, of the polynomial with the value 1 at the node i and 0 at the other nodes below n.
fn node(i: usize, n: usize) -> Vec<Fe> {
    let (mut out, mut below) = (vec![Fe::ZERO; n], Fe::ONE);
    out[0] = Fe::ONE;
    for l in 0..n {
        if l != i {
            for j in 1..n {
                out[n - j] = out[n - j - 1] - out[n - j] * Fe::small(l as u64);
            }
            out[0] = -(out[0] * Fe::small(l as u64));
            below = below * Fe::signed(i as i128 - l as i128);
        }
    }
    let weight = below.inverse();
    for j in 0..n {
        out[j] = out[j] * weight;
    }
    out
}

/// The powers 0 to 30 of a public value.
pub fn powers(z: Fe) -> Vec<Fe> {
    let mut out = vec![Fe::ONE; POINTS + 1];
    for u in 1..POINTS + 1 {
        out[u] = out[u - 1] * z;
    }
    out
}

/// The place of a claim at a row and column, if it is not free.
fn place(row: usize, column: usize) -> Option<usize> {
    let at = WIDE * row + column;
    if row < ROWS_OF_A {
        if at < DIM { Some(at) } else { None }
    } else if at - WIDE * ROWS_OF_A + DIM < PLACES {
        Some(at - WIDE * ROWS_OF_A + DIM)
    } else {
        None
    }
}

/// The values of the rows on weights of the columns.
fn rows(v: &[Fe], weights: &[Fe]) -> Vec<Fe> {
    let mut out = Vec::with_capacity(32);
    for row in 0..ROWS {
        let mut sum = Fe::ZERO;
        for column in 0..WIDE {
            if let Some(at) = place(row, column) {
                sum = sum + weights[column] * v[at];
            }
        }
        out.push(sum);
    }
    out
}

/// The polynomials of the first level: the weight of each column, of each sent value of G, and of Z.
pub struct Basis(Vec<Vec<Fe>>);

impl Basis {
    /// With no polynomial in the plain form.
    pub fn new(coin: bool) -> Basis {
        let mut out = Vec::new();
        if coin {
            let last = node(WIDE - 1, POINTS + 1);
            for i in 0..WIDE {
                out.push(node(i, WIDE));
            }
            for m in 0..POINTS {
                let mut w = node(if m < WIDE - 1 { m } else { m + 1 }, POINTS + 1);
                for u in 0..w.len() {
                    w[u] = if m < WIDE - 1 { w[u] - last[u] } else { w[u] };
                }
                out.push(w);
            }
            out.push(last);
        }
        Basis(out)
    }

    /// All polynomials on 31 powers, or on points of lambda times powers.
    pub fn at(&self, powers: &[Fe]) -> Zeroizing<Vec<Fe>> {
        let mut out = Zeroizing::new(Vec::with_capacity(self.0.len()));
        for i in 0..self.0.len() {
            let mut sum = Fe::ZERO;
            for u in 0..self.0[i].len() {
                sum = sum + self.0[i][u] * powers[u];
            }
            out.push(sum);
        }
        out
    }

    /// The prover's values of G at the points 0 to 30 but 15, less their masks.
    pub fn values(&self, c: &Claim, masks: &[Fe]) -> Vec<Fe> {
        let mut out = Vec::with_capacity(POINTS);
        for m in 0..POINTS {
            let weights = self.at(&powers(Fe::small(if m < WIDE - 1 { m } else { m + 1 } as u64)));
            let (x, y) = (Zeroizing::new(rows(&c.x, &weights)), Zeroizing::new(rows(&c.y, &weights)));
            let mut sum = Fe::ZERO;
            for row in 0..ROWS {
                sum = sum + x[row] * y[row];
            }
            out.push(ct::open(sum - masks[m]));
        }
        out
    }

    /// The claim on 30 places at a coin, with Z left to the caller.
    fn folded(c: &Claim, weights: &[Fe]) -> Claim {
        let mut out = Claim { x: rows(&c.x, weights), y: rows(&c.y, weights), z: Fe::ZERO };
        out.x.push(c.x[PLACES]);
        out.y.push(Fe::ZERO);
        out
    }

    /// The second part, on the ten masks of its levels.
    pub fn second(&self, c: &Claim, z: Fe, h: Digest, masks: &[Fe]) -> Vec<Fe> {
        halve(Basis::folded(c, &self.at(&powers(z))), h, masks)
    }

    /// The linear form under the secret coin, on the 96 values of a prover.
    pub fn check(
        &self,
        d: &Derived,
        p: Shown,
        z: Fe,
        h: Digest,
        second: &[Fe],
        values: &[Fe],
        kappa: &[Fe],
        one: Fe,
    ) -> Fe {
        let (b, at) = (opening(p).1, ROWS_OF_A + ENTRIES - DIM);
        let (x, later) =
            (unmasked(p.masked, DIM, &values[ROWS_OF_A..], one), &values[at + 1..at + 1 + SECOND]);
        let c = scaled(d, p.st, &b, p.chi, &x, kappa, &values[at + 1 + SECOND..], later[SECOND - 1], one);
        let weights = self.at(&powers(z));
        let mut next = Basis::folded(&c, &weights);
        let norm = Fe::small(4) * b[rule::NORM];
        for row in 0..ROWS_OF_A {
            next.x[row] = next.x[row] - values[row];
            next.y[row] = next.y[row] - norm * values[row];
        }
        let mut sent = Fe::ZERO;
        for m in 0..POINTS {
            sent = sent + weights[WIDE + m] * p.folding[m];
        }
        next.z = sent * one + values[at] + weights[WIDE + POINTS] * c.z;
        check(&next, h, second, &later[..SECOND - 1], one)
    }
}

/// The digest that starts the five levels of a party.
pub fn start(first: &Digest, z: &Fe, party: usize) -> Digest {
    hash::digest(LABEL, &[&[START], first, &z.encode(), &number(party)])
}

impl Basis {
    /// The bytes of the polynomials, with their list.
    pub(super) fn stored(&self) -> usize {
        let mut out = size_of::<Vec<Fe>>() * self.0.capacity();
        for i in 0..self.0.len() {
            out += 32 * self.0[i].capacity();
        }
        out
    }
}
