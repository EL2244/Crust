//! The shape of a packed batch: its parties S, the signers W, the slots, and the zero parties of each
//! returned polynomial, as in section 1 and the Return step of section 3 of the packed form. It reads only
//! the task's parties, the packing factor and signer count (k, w), and the committee's t and f.
use crate::field::Scalar;
use crate::quorum::Quorum;

/// Slot s, for s from 1, lies at this number plus s. Party indices run from 1 to 128, so no slot is a party's
/// index.
const SLOTS_PAST: i64 = 128;

/// The parties and counts of one packed batch. All parties of S deal and send. The w least parties, the
/// signers, keep the output values at degree f. The others, the helpers, end at the commit point.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shape {
    /// S, in rising order of index.
    parties: Vec<u8>,
    /// The most corrupt parties that the committee tolerates.
    f: usize,
    /// The count of slots, the packing factor.
    k: usize,
    /// The count of signers.
    w: usize,
}

impl Shape {
    /// The shape of a run's parties. The caller must pass a packed task that has passed Test::TaskForm, so
    /// that `packs` holds for its (k, w).
    pub fn of(quorum: &Quorum) -> Self {
        Self { parties: quorum.old.clone(), f: quorum.f, k: quorum.k, w: quorum.w }
    }

    /// m, the count of S.
    pub fn m(&self) -> usize {
        self.parties.len()
    }

    pub fn f(&self) -> usize {
        self.f
    }

    pub fn k(&self) -> usize {
        self.k
    }

    /// The parties of S, in rising order.
    pub fn parties(&self) -> &[u8] {
        &self.parties
    }

    /// The signers W, the w least parties of S.
    pub fn signers(&self) -> &[u8] {
        &self.parties[..self.w]
    }

    /// Whether the party at this position of S is a signer.
    pub fn keeps(&self, place: usize) -> bool {
        place < self.w
    }

    /// The points of the k slots.
    pub fn slot_points<F: Scalar>(&self) -> Vec<F> {
        slot_points(self.k)
    }
}

/// The points of k slots: 0, and then 129, 130 and on.
pub fn slot_points<F: Scalar>(k: usize) -> Vec<F> {
    let mut out = Vec::with_capacity(k);
    out.push(F::ZERO);
    for s in 1..k {
        out.push(F::small(SLOTS_PAST + s as i64));
    }
    out
}

/// Whether (k, w) fits m parties of S under a committee's t and f, the test of section 1 of the packed form:
/// k is 2 or more, 2d + 1 is at most m, and w lies from t to m, where d = f + k - 1.
// The bound keeps the form 2d + 1 <= m in which the specification states it.
#[allow(clippy::int_plus_one)]
pub fn packs(m: usize, f: usize, t: usize, k: usize, w: usize) -> bool {
    k >= 2 && 2 * (f + k - 1) + 1 <= m && t <= w && w <= m
}

/// The f zero parties of returned polynomial g among these parties: the f parties from position g on,
/// cyclically. They take the share 0 with no message.
pub fn zero_parties(parties: &[u8], f: usize, g: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(f);
    for j in 0..f {
        out.push(parties[(g + j) % parties.len()]);
    }
    out
}

/// Whether the party at this position among count parties is a zero party of returned polynomial g, as
/// `zero_parties` lists them.
pub fn is_zero_party(count: usize, f: usize, place: usize, g: usize) -> bool {
    (place + count - g % count) % count < f
}

/// How many of the returned polynomials 0 to total - 1 among count parties give the party at this position a
/// share, that is, do not have it as a zero party.
pub fn given_count(count: usize, f: usize, place: usize, total: usize) -> usize {
    let mut out = total / count * (count - f);
    for g in 0..total % count {
        if !is_zero_party(count, f, place, g) {
            out += 1;
        }
    }
    out
}
