//! Returned shares of the packed form (the Return step of section 3 of the packed form). The coordinator
//! returns values as polynomials that hold them at fixed points and vanish at the f zero parties of
//! polynomial number g, and sends each other party its share. To S the values lie in the k slots, so the
//! degree is d; to W one value lies at 0, so the degree is f. The zero parties turn with g, so one table for
//! each g modulo the count of parties holds all weights.
use super::reveal::{Kind, Reveal};
use super::roots::roots;
use super::shape::{Shape, given_count, is_zero_party, zero_parties};
use super::slots::SlotReader;
use super::units::mix_units;
use crate::field::{Fp, Scalar};
use crate::shamir::numbers;
use crate::wire::{read_values, write_values};
use crate::{End, Test, check};

/// The weights that give each party of the receiving set its share of a returned polynomial.
pub struct GivenTable<F> {
    /// The count of parties in the receiving set.
    count: usize,
    /// The count of values of one polynomial: k to S, 1 to W.
    width: usize,
    f: usize,
    /// The weight of value s at the party at place j, for polynomials of number g modulo count, lies at width
    /// (count g + j) + s. It is 0 where j is a zero party of g.
    weights: Vec<F>,
}

impl<F: Scalar> GivenTable<F> {
    /// The table for polynomials of degree d over S with their values in the slots.
    pub fn to_parties(shape: &Shape) -> Self {
        Self::new(shape.parties(), &shape.slot_points(), shape.f())
    }

    /// The table for polynomials of degree f over the signers W with their value at 0.
    pub fn to_signers(shape: &Shape) -> Self {
        let mut at = Vec::with_capacity(1);
        at.push(F::ZERO);
        Self::new(shape.signers(), &at, shape.f())
    }

    /// The table for polynomials with their values at the points `at` and 0 at f zero parties among
    /// `parties`.
    fn new(parties: &[u8], at: &[F], f: usize) -> Self {
        let (count, width) = (parties.len(), at.len());
        let party_points: Vec<F> = numbers(parties);
        let mut weights = vec![F::ZERO; count * count * width];
        for g in 0..count {
            // The polynomial is fixed by its values at the points of `at` and by 0 at the zero parties.
            let mut points = at.to_vec();
            let zeros: Vec<F> = numbers(&zero_parties(parties, f, g));
            points.extend_from_slice(&zeros);
            let below = denominators(&points);
            for j in 0..count {
                if !is_zero_party(count, f, j, g) {
                    for s in 0..width {
                        weights[width * (count * g + j) + s] = weight(&points, &below, s, party_points[j]);
                    }
                }
            }
        }
        Self { count, width, f, weights }
    }

    /// The shares of the party at this place of the returned polynomials numbered `first`, `first + 1` and
    /// on. `values` holds each polynomial's values in turn, `width` to a polynomial. `out` takes the party's
    /// share of each polynomial at which it is not a zero party, in the order of their numbers.
    pub fn points(&self, place: usize, first: usize, values: &[F], out: &mut Vec<F>) {
        let width = self.width;
        assert_eq!(values.len() % width, 0, "each polynomial has all its values");
        for i in 0..values.len() / width {
            let g = first + i;
            if !is_zero_party(self.count, self.f, place, g) {
                let at = width * (self.count * (g % self.count) + place);
                out.push(F::dot(&values[width * i..width * i + width], &self.weights[at..at + width]));
            }
        }
    }
}

/// For each point, the inverse of the product of its differences from all other points.
fn denominators<F: Scalar>(points: &[F]) -> Vec<F> {
    let mut out = Vec::with_capacity(points.len());
    for a in 0..points.len() {
        let mut below = F::ONE;
        for b in 0..points.len() {
            if b != a {
                below = below * (points[a] - points[b]);
            }
        }
        out.push(below.inv());
    }
    out
}

/// The Lagrange weight at x of the point at place a, given the inverses of the denominators.
fn weight<F: Scalar>(points: &[F], below: &[F], a: usize, x: F) -> F {
    let mut above = below[a];
    for b in 0..points.len() {
        if b != a {
            above = above * (x - points[b]);
        }
    }
    above
}

/// The numbers below `count` of the returned polynomials among these parties at which this party gets a
/// share. A party that is not among them gets none.
pub fn given_at(parties: &[u8], f: usize, party: u8, count: usize) -> Vec<usize> {
    let mut out = Vec::new();
    let mut place = parties.len();
    for j in 0..parties.len() {
        if parties[j] == party {
            place = j;
        }
    }
    if place < parties.len() {
        for g in 0..count {
            if !is_zero_party(parties.len(), f, place, g) {
                out.push(g);
            }
        }
    }
    out
}

/// How many shares this party of S gets of `counts[0]` polynomials returned to S and of `counts[1]` returned
/// to W.
pub fn given_form(shape: &Shape, party: u8, counts: [usize; 2]) -> [usize; 2] {
    let (parties, signers, f) = (shape.parties(), shape.signers(), shape.f());
    let mut out = [0; 2];
    for j in 0..parties.len() {
        if parties[j] == party {
            out[0] = given_count(parties.len(), f, j, counts[0]);
            if shape.keeps(j) {
                out[1] = given_count(signers.len(), f, j, counts[1]);
            }
        }
    }
    out
}

/// What the coordinator forms once a batch to return shares: the weights that read the slots and both tables
/// of returned shares.
pub struct Gives {
    shape: Shape,
    reader: SlotReader<Fp>,
    to_parties: GivenTable<Fp>,
    to_signers: GivenTable<Fp>,
}

impl Gives {
    pub fn new(shape: &Shape) -> Self {
        let reader = SlotReader::new(shape);
        Self {
            shape: shape.clone(),
            reader,
            to_parties: GivenTable::to_parties(shape),
            to_signers: GivenTable::to_signers(shape),
        }
    }

    pub fn shape(&self) -> &Shape {
        &self.shape
    }
}

/// The coordinator's reply to a round that returns shares: the values returned in the common part, each
/// party's returned shares by place in S (private parts), and each reveal's read values (held).
pub type Gave = (Vec<u8>, Vec<Vec<u8>>, Vec<Vec<u8>>);

/// The slot values of all reveals of a round, before any party's values are folded in: slot s of value v lies
/// at k v + s.
pub fn unread(gives: &Gives, reveals: &[Reveal]) -> Vec<Fp> {
    let mut count = 0;
    for i in 0..reveals.len() {
        count += reveals[i].len();
    }
    vec![Fp::ZERO; gives.shape.k() * count]
}

/// Folds the values of all reveals that the party at place j sent into the slot values as its message is
/// received, so that the coordinator keeps no message of the round. `entry` holds at least `count` values, as
/// the round's form requires.
pub fn fold_entry(gives: &Gives, count: usize, j: usize, entry: &[u8], read: &mut [Fp]) {
    let values: Vec<Fp> = read_values(entry);
    gives.reader.fold(j, &values[..count], read);
}

/// The coordinator's reply to a round that returns shares, from the slot values of all its reveals once every
/// party's values are folded in.
pub fn gave(gives: &Gives, reveals: &[Reveal], told: &[Fp], read: Vec<Fp>) -> Result<Gave, End> {
    let (k, m) = (gives.shape.k(), gives.shape.m());
    let (mut held, mut at, mut squared) = (Vec::with_capacity(reveals.len()), 0, false);
    for i in 0..reveals.len() {
        let n = reveals[i].len();
        let mut x = Vec::with_capacity(k * n);
        for v in 0..n {
            let cover = reveals[i].covers[v] as usize;
            for s in 0..k {
                x.push(read[k * (at + v) + s] + told[k * cover + s]);
            }
        }
        held.push(write_values(&x));
        squared = squared || reveals[i].kind == Kind::Square;
        at += n;
    }
    // The held values carry all that the reply needs of the slot values, so these are dropped before the
    // reply forms its parts.
    drop(read);
    // Test::SquareOrBit is checked once over all square reveals after every root is formed, so that no loop
    // ends early.
    let (sides, rooted) = given_sides(gives, reveals, &held);
    if squared {
        check(Test::SquareOrBit, rooted)?;
    }
    let mut private = Vec::with_capacity(m);
    for j in 0..m {
        private.push(given_part(gives, &sides, j));
    }
    Ok((write_values(&sides[2]), private, held))
}

/// Applies the Hadamard transform to the values of a reveal under mixing masks.
fn mix_if_mixed(kind: Kind, k: usize, x: &mut [Fp]) {
    if kind == Kind::Mixed {
        mix_units(k, x, Fp::ONE);
    }
}

/// The values that the coordinator returns in a round, to S, to W and in the common part, from the held
/// values of its reveals, and whether each value of a square reveal is a nonzero square. A square reveal
/// returns its low roots and their inverses, and a mixed reveal is mixed on its units. A replay forms them
/// again from the held values in the log.
pub fn given_sides(gives: &Gives, reveals: &[Reveal], held: &[Vec<u8>]) -> ([Vec<Fp>; 3], bool) {
    let k = gives.shape.k();
    let (mut sides, mut rooted) = ([Vec::new(), Vec::new(), Vec::new()], true);
    for i in 0..reveals.len() {
        let mut x: Vec<Fp> = read_values(&held[i]);
        x.truncate(k * reveals[i].len());
        if reveals[i].kind == Kind::Square {
            // The low roots and then their inverses, formed in place among the values returned to S.
            let at = sides[0].len();
            sides[0].resize(at + 2 * x.len(), Fp::ZERO);
            let (low, over) = sides[0][at..].split_at_mut(x.len());
            let holds = roots(&x, low, over).is_ok();
            rooted = rooted && holds;
        } else {
            mix_if_mixed(reveals[i].kind, k, &mut x);
            sides[reveals[i].kind.side()].extend_from_slice(&x);
        }
    }
    (sides, rooted)
}

/// The private part that the party at place j of S gets in a round that returns shares: its shares returned
/// to S, and then those returned to W if it is a signer.
pub fn given_part(gives: &Gives, sides: &[Vec<Fp>; 3], j: usize) -> Vec<u8> {
    let (mut wide, mut kept) = (Vec::new(), Vec::new());
    gives.to_parties.points(j, 0, &sides[0], &mut wide);
    if gives.shape.keeps(j) {
        gives.to_signers.points(j, 0, &sides[1], &mut kept);
    }
    let mut bytes = write_values(&wide);
    bytes.extend_from_slice(&write_values(&kept));
    bytes
}
