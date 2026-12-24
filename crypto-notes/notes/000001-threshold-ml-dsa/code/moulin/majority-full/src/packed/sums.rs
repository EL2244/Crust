//! Deal by corrections, Algorithm 1 of the packed form: the corrections that a dealer sends, the sums of them
//! that the coordinator forms for each open receiver and output, and a receiver's own shares. It also sums
//! the corrections of full-degree masks (Algorithm 2).
//!
//! In each dealing of the working and output deals, a dealer fixes its polynomial by the stream values of
//! degree + 1 other receivers: all that are not open, and also the first open one when the dealer is itself a
//! receiver that is not open. For each other open receiver that did not fix it, the dealer sends the
//! coordinator its value there less the stream value, its correction. The coordinator sends each open
//! receiver, for each output r, the sum over dealers i of i^r times their corrections for it. The receiver
//! adds the sums of i^r times the values that it holds: its own value and the stream values of all other
//! dealers. The open set rotates with the dealing number, so each receiver is open in some dealings and reads
//! its streams in the others.
//!
//! For full-degree masks no receiver is open: a dealer's stream values at the m - 1 other parties and its
//! target at slot 0 fix its mask, and it sends the coordinator the mask less its target at the other slots.
//! The coordinator only sums these.
//!
//! A `Layout` covers one field of one deal of the specification, and numbers its dealings from 0. All values
//! come in as slices, so the streams and the keys under them stay with the caller.
use crate::field::Scalar;
use crate::secret::Secret;
use crate::shamir::{lagrange, mix, numbers, powers};

/// Whether the list holds the party.
fn has(list: &[u8], party: u8) -> bool {
    let mut found = false;
    for k in 0..list.len() {
        if list[k] == party {
            found = true;
        }
    }
    found
}

/// The place of the party in the list, or the length of the list if it does not hold the party.
fn place(list: &[u8], party: u8) -> usize {
    let mut at = list.len();
    for k in 0..list.len() {
        if list[k] == party {
            at = k;
        }
    }
    at
}

/// The count of receivers that are open in each dealing: those beyond the degree + 1 that fix a polynomial,
/// or 0 if there are none.
fn open_count(parties: &[u8], degree: usize) -> usize {
    if parties.len() > degree + 1 { parties.len() - degree - 1 } else { 0 }
}

/// The receivers that are open in dealing `g`: all receivers beyond degree + 1, taken from place `g` of the
/// list on, cyclically.
pub fn opened(parties: &[u8], degree: usize, g: usize) -> Vec<u8> {
    let count = open_count(parties, degree);
    let mut out = Vec::with_capacity(count);
    for j in 0..count {
        out.push(parties[(g + j) % parties.len()]);
    }
    out
}

/// The receivers that the dealer corrects in dealing `g`. A dealer that is no receiver corrects all open
/// receivers, an open dealer the other open receivers, and any other dealer all open receivers but the first.
/// So exactly degree + 1 other receivers fix each polynomial by their stream values.
pub fn told(parties: &[u8], degree: usize, dealer: u8, g: usize) -> Vec<u8> {
    let open = opened(parties, degree, g);
    if !has(parties, dealer) {
        return open;
    }
    let mut out = Vec::with_capacity(open.len());
    if has(&open, dealer) {
        for k in 0..open.len() {
            if open[k] != dealer {
                out.push(open[k]);
            }
        }
    } else {
        for k in 1..open.len() {
            out.push(open[k]);
        }
    }
    out
}

/// The public weights of one turn of a dealer's dealings. Dealings whose numbers agree modulo the count of
/// receivers have the same open receivers, so they share these weights.
struct Turn<F: Scalar> {
    /// The places, in the list of other receivers, of those that fix the polynomial.
    fixing: Vec<usize>,
    /// The places of the corrected receivers, among all receivers and among the other receivers.
    parties_at: Vec<usize>,
    told_at: Vec<usize>,
    /// The Lagrange weights of the fixing values at the dealer's own point, at each corrected receiver and at
    /// each point that the caller named.
    to_own: Vec<F>,
    to_told: Vec<Vec<F>>,
    to_at: Vec<Vec<F>>,
}

impl<F: Scalar> Turn<F> {
    fn new(
        parties: &[u8],
        others: &[u8],
        degree: usize,
        dealer: u8,
        g0: usize,
        own_point: F,
        at: &[F],
    ) -> Self {
        let tells = told(parties, degree, dealer, g0);
        let (mut fixing, mut fixed) = (Vec::with_capacity(degree + 1), Vec::with_capacity(degree + 1));
        for k in 0..others.len() {
            if !has(&tells, others[k]) {
                fixing.push(k);
                fixed.push(others[k]);
            }
        }
        let points = numbers::<F>(&fixed);
        let (mut to_told, mut parties_at, mut told_at) = (
            Vec::with_capacity(tells.len()),
            Vec::with_capacity(tells.len()),
            Vec::with_capacity(tells.len()),
        );
        for t in 0..tells.len() {
            to_told.push(lagrange(&points, F::small(tells[t] as i64)));
            parties_at.push(place(parties, tells[t]));
            told_at.push(place(others, tells[t]));
        }
        let mut to_at = Vec::with_capacity(at.len());
        for p in 0..at.len() {
            to_at.push(lagrange(&points, at[p]));
        }
        Self { fixing, parties_at, told_at, to_own: lagrange(&points, own_point), to_told, to_at }
    }
}

/// One field of one deal, as the public lists that the coordinator and all parties share.
#[derive(Clone)]
pub struct Layout {
    /// The dealers, S, by rising index.
    dealers: Vec<u8>,
    /// The receivers by rising index: S for the working deal and the full-degree masks, the signers W for the
    /// output deal.
    parties: Vec<u8>,
    /// The degree of each dealer's polynomial.
    degree: usize,
    /// The outputs of one dealing: the count of dealers less f.
    width: usize,
    /// The count of values of the deal in this field. Outputs at and past this count serve nothing.
    count: usize,
    /// Whether dealer i corrects receiver j in the dealings of turn g0, those whose number is g0 modulo the
    /// count of receivers, at place (dealers * g0 + i) * receivers + j.
    telling: Vec<bool>,
    /// The place of dealer i's first correction for receiver j among the corrections of all dealers one after
    /// another, at place (receivers + 1) * i + j. The place past its last correction stands at j = receivers.
    starts: Vec<usize>,
}

/// What a dealer forms in one field of a deal.
pub struct Dealt<F: Scalar> {
    /// The value of each of its polynomials at its own point, or at 0 if it is no receiver.
    pub own: Secret<Vec<F>>,
    /// Its corrections for the coordinator: for each receiver by rising index, and each dealing in which it
    /// corrects that receiver by rising number, its value there less the receiver's stream value.
    pub entries: Vec<F>,
    /// The values of its polynomials at the points that the caller named, dealing by dealing: value p of
    /// dealing g at place points * g + p.
    pub at: Secret<Vec<F>>,
}

impl Layout {
    pub fn new(dealers: &[u8], parties: &[u8], degree: usize, width: usize, count: usize) -> Self {
        let (d, r) = (dealers.len(), parties.len());
        let mut layout = Self {
            dealers: dealers.to_vec(),
            parties: parties.to_vec(),
            degree,
            width,
            count,
            telling: vec![false; r * d * r],
            starts: Vec::with_capacity((r + 1) * d),
        };
        for g0 in 0..r {
            for i in 0..d {
                let tells = told(parties, degree, dealers[i], g0);
                for t in 0..tells.len() {
                    layout.telling[(d * g0 + i) * r + place(parties, tells[t])] = true;
                }
            }
        }
        let mut total = 0;
        for i in 0..d {
            for j in 0..r {
                layout.starts.push(total);
                for g0 in 0..r {
                    if layout.telling[(d * g0 + i) * r + j] {
                        total += layout.turns(g0);
                    }
                }
            }
            layout.starts.push(total);
        }
        layout
    }

    /// The count of dealings: enough that their outputs cover the count of values.
    pub fn dealings(&self) -> usize {
        if self.width == 0 { 0 } else { self.count.div_ceil(self.width) }
    }

    /// How many dealings turn g0 has: dealings g0, g0 + receivers, and so on, below the count of dealings.
    fn turns(&self, g0: usize) -> usize {
        let (r, dealings) = (self.parties.len(), self.dealings());
        if g0 >= dealings { 0 } else { (dealings - g0).div_ceil(r) }
    }

    /// The count of outputs of dealing g that serve a value.
    fn served(&self, g: usize) -> usize {
        let first = g * self.width;
        if self.count <= first {
            0
        } else if self.count - first < self.width {
            self.count - first
        } else {
            self.width
        }
    }

    /// The dealings in which the party is open, by rising number.
    pub fn open_dealings(&self, party: u8) -> Vec<usize> {
        let mut out = Vec::new();
        let (r, at) = (self.parties.len(), place(&self.parties, party));
        if at == r {
            return out;
        }
        let open = open_count(&self.parties, self.degree);
        for g in 0..self.dealings() {
            if (at + r - g % r) % r < open {
                out.push(g);
            }
        }
        out
    }

    /// The count of values of the deal in this field.
    pub fn count(&self) -> usize {
        self.count
    }

    /// Whether the party is a receiver of the deal.
    pub fn receives(&self, party: u8) -> bool {
        has(&self.parties, party)
    }

    /// The count of the coordinator's sums for the party: one for each value whose dealing has the party
    /// open.
    pub fn sum_count(&self, party: u8) -> usize {
        let open = self.open_dealings(party);
        let mut total = 0;
        for k in 0..open.len() {
            total += self.served(open[k]);
        }
        total
    }

    /// The count of corrections that the dealer sends the coordinator, and 0 for a party that does not deal.
    pub fn entries(&self, dealer: u8) -> usize {
        let (i, r) = (place(&self.dealers, dealer), self.parties.len());
        if i == self.dealers.len() { 0 } else { self.starts[(r + 1) * i + r] - self.starts[(r + 1) * i] }
    }

    /// The weights i^r of each dealer i, one list for each output r.
    fn output_weights<F: Scalar>(&self) -> Vec<Vec<F>> {
        let points = numbers::<F>(&self.dealers);
        let mut table = Vec::with_capacity(points.len());
        for i in 0..points.len() {
            table.push(powers(points[i], self.width));
        }
        let mut weights = Vec::with_capacity(self.width);
        for r in 0..self.width {
            let mut row = Vec::with_capacity(points.len());
            for i in 0..points.len() {
                row.push(table[i][r]);
            }
            weights.push(row);
        }
        weights
    }

    /// Step 2 of Deal by corrections in one field. It fixes the dealer's polynomials, one for each dealing,
    /// by the stream values of the other receivers (`streams` holds all dealings of the first other receiver
    /// by rising number, then all of the next), and gives its own values, its corrections and its values at
    /// the points `at`. A party that does not deal gets empty lists.
    pub fn tell<F: Scalar>(&self, dealer: u8, streams: &[F], at: &[F]) -> Dealt<F> {
        let (dealings, r, i) = (self.dealings(), self.parties.len(), place(&self.dealers, dealer));
        if i == self.dealers.len() {
            return Dealt { own: Secret::new(Vec::new()), entries: Vec::new(), at: Secret::new(Vec::new()) };
        }
        let mut others = Vec::with_capacity(r);
        for k in 0..r {
            if self.parties[k] != dealer {
                others.push(self.parties[k]);
            }
        }
        let own_point = if has(&self.parties, dealer) { F::small(dealer as i64) } else { F::ZERO };
        let first = if dealings < r { dealings } else { r };
        let mut turns = Vec::with_capacity(first);
        for g0 in 0..first {
            turns.push(Turn::new(&self.parties, &others, self.degree, dealer, g0, own_point, at));
        }
        let base = self.starts[(r + 1) * i];
        let mut entries = vec![F::ZERO; self.starts[(r + 1) * i + r] - base];
        let mut next = Vec::with_capacity(r);
        for j in 0..r {
            next.push(self.starts[(r + 1) * i + j] - base);
        }
        let mut own = Secret::new(vec![F::ZERO; dealings]);
        let mut values = Secret::new(vec![F::ZERO; dealings * at.len()]);
        let mut column = Secret::new(vec![F::ZERO; self.degree + 1]);
        for g in 0..dealings {
            let turn = &turns[g % r];
            for a in 0..turn.fixing.len() {
                column[a] = streams[dealings * turn.fixing[a] + g];
            }
            own[g] = F::dot(&turn.to_own, &column);
            for t in 0..turn.parties_at.len() {
                let (party, other) = (turn.parties_at[t], turn.told_at[t]);
                entries[next[party]] = F::dot(&turn.to_told[t], &column) - streams[dealings * other + g];
                next[party] += 1;
            }
            for p in 0..at.len() {
                values[at.len() * g + p] = F::dot(&turn.to_at[p], &column);
            }
        }
        Dealt { own, entries, at: values }
    }

    /// Step 3 of Deal by corrections, at the coordinator: the sums for one receiver, from the corrections of
    /// all dealers one after another in the order of the dealers. For each dealing in which the receiver is
    /// open, by rising number, they hold the sum over dealers i of i^r times the correction of i for it
    /// there, for each output r whose value lies below the count.
    pub fn sums<F: Scalar>(&self, party: u8, told_all: &[F]) -> Vec<F> {
        let (d, r, j) = (self.dealers.len(), self.parties.len(), place(&self.parties, party));
        let mut out = Vec::new();
        if j == r {
            return out;
        }
        let (open, weights) = (self.open_dealings(party), self.output_weights::<F>());
        let mut next = Vec::with_capacity(d);
        for i in 0..d {
            next.push(self.starts[(r + 1) * i + j]);
        }
        let mut column = vec![F::ZERO; d];
        for k in 0..open.len() {
            let g = open[k];
            for i in 0..d {
                column[i] = F::ZERO;
                if self.telling[(d * (g % r) + i) * r + j] {
                    column[i] = told_all[next[i]];
                    next[i] += 1;
                }
            }
            for out_r in 0..self.served(g) {
                out.push(F::dot(&weights[out_r], &column));
            }
        }
        out
    }

    /// Step 4 of Deal by corrections in one field. A receiver's shares of the values of the deal, from its
    /// own values, the stream values of the other dealers (all dealings of the first other dealer by rising
    /// number, then all of the next) and the coordinator's sums for it. A party that is no receiver holds
    /// shares of 0.
    pub fn points<F: Scalar>(&self, party: u8, own: &[F], streams: &[F], sums: &[F]) -> Secret<Vec<F>> {
        let mut out = Secret::new(vec![F::ZERO; self.count]);
        if !has(&self.parties, party) {
            return out;
        }
        let dealings = self.dealings();
        let mut held = Secret::new(vec![F::ZERO; dealings * self.dealers.len()]);
        let mut other = 0;
        for i in 0..self.dealers.len() {
            if self.dealers[i] == party {
                held[dealings * i..dealings * (i + 1)].copy_from_slice(&own[..dealings]);
            } else {
                held[dealings * i..dealings * (i + 1)]
                    .copy_from_slice(&streams[dealings * other..dealings * (other + 1)]);
                other += 1;
            }
        }
        mix(&held, dealings, &self.output_weights::<F>(), &mut out, [self.width, 1]);
        let open = self.open_dealings(party);
        let mut next = 0;
        for k in 0..open.len() {
            let g = open[k];
            for r in 0..self.served(g) {
                out[self.width * g + r] = out[self.width * g + r] + sums[next];
                next += 1;
            }
        }
        out
    }
}

/// The coordinator's sums of the corrections of full-degree masks, over the dealers at places i with i %
/// parts == part alone. For each value n and slot s from 1 on, the sum over these dealers i of i^r times
/// their corrections lands at place slots * n + s, and slot 0 stays 0. Adding the results of all parts, value
/// by value, gives the sums over all dealers.
pub fn cover_sums_part<F: Scalar>(
    dealers: &[u8],
    width: usize,
    count: usize,
    slots: usize,
    told_all: &[F],
    part: usize,
    parts: usize,
) -> Vec<F> {
    let mut mine = Vec::with_capacity(dealers.len());
    for i in 0..dealers.len() {
        if i % parts == part {
            mine.push(i);
        }
    }
    let layout = Layout::new(dealers, dealers, dealers.len() - 1, width, count);
    let dealings = layout.dealings();
    let per_dealer = (slots - 1) * dealings;
    let all = layout.output_weights::<F>();
    let mut weights = Vec::with_capacity(width);
    for r in 0..width {
        let mut row = Vec::with_capacity(mine.len());
        for a in 0..mine.len() {
            row.push(all[r][mine[a]]);
        }
        weights.push(row);
    }
    let mut out = vec![F::ZERO; slots * count];
    let mut rows = vec![F::ZERO; dealings * mine.len()];
    let mut summed = vec![F::ZERO; count];
    for s in 1..slots {
        for a in 0..mine.len() {
            for g in 0..dealings {
                rows[dealings * a + g] = told_all[per_dealer * mine[a] + (slots - 1) * g + s - 1];
            }
        }
        mix(&rows, dealings, &weights, &mut summed, [width, 1]);
        for n in 0..count {
            out[slots * n + s] = summed[n];
        }
    }
    out
}
