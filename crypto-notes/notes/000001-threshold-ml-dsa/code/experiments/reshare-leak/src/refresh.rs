//! A refresh of one coefficient at 2 of 3. Parties 1 and 2 deal, and all three receive.
//!
//! The check that all points lie on one line is ideal here: it compares a point with the dealers' lines in clear
//! and shows its verdict alone. The full protocol gets this verdict from a random linear check under proofs.
use crate::receive::{Form, receive};
use crate::{P, add, mul, sub};

/// The number of dealers.
pub const DEALERS: u16 = 2;

/// A line modulo q.
#[derive(Clone, Copy)]
pub struct Line {
    /// The value at 0.
    pub constant: u64,
    /// The slope.
    pub slope: u64,
}

impl Line {
    /// The value at the index of a party.
    pub fn at(&self, index: u64) -> u64 {
        add(self.constant, mul(self.slope, index))
    }
}

/// What a dealer holds in one run.
#[derive(Clone, Copy)]
pub struct Dealer {
    /// The dealer's index, 1 or 2.
    pub index: u64,
    /// Its share of the old sharing.
    pub share: u64,
    /// The fresh line that it deals.
    pub line: Line,
    /// The pad toward the other dealer.
    pub pad_to_dealer: u64,
    /// The pad toward party 3.
    pub pad_to_third: u64,
}

impl Dealer {
    /// The word for the other dealer, which the coordinator sees.
    pub fn word_to_dealer(&self) -> u64 {
        add(self.line.at(3 - self.index), self.pad_to_dealer)
    }

    /// The word for party 3, which the coordinator sees.
    pub fn word_to_third(&self) -> u64 {
        add(self.line.at(3), self.pad_to_third)
    }

    /// The offset that the dealer publishes after a pass: its weighted share less the line's value at 0.
    pub fn offset(&self) -> u64 {
        // The Lagrange weights of parties 1 and 2 at 0 are 2 and -1.
        let weighted = if self.index == 1 { add(self.share, self.share) } else { sub(0, self.share) };
        sub(weighted, self.line.constant)
    }
}

/// What all parties see when the check has run.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The receiver refused the delivered word.
    Refused,
    /// The receiver's point is off the line, so the run ends with no offset shown.
    Failed,
    /// The point is on the line, so the dealers publish their offsets.
    Passed,
}

/// The sum that an honest coordinator delivers to party 3.
pub fn honest_sum(first: &Dealer, second: &Dealer) -> u64 {
    (first.word_to_third() + second.word_to_third()) % P
}

/// The verdict on party 3's point when the coordinator delivers `x`.
pub fn verdict(form: Form, first: &Dealer, second: &Dealer, x: u64) -> Verdict {
    match receive(form, x, first.pad_to_third + second.pad_to_third, DEALERS) {
        None => Verdict::Refused,
        Some(point) => {
            if point == add(first.line.at(3), second.line.at(3)) {
                Verdict::Passed
            } else {
                Verdict::Failed
            }
        }
    }
}

/// The verdict of the repaired step, computed from the honest sum and the delivered word with no secret.
pub fn simulated_verdict(honest: u64, x: u64) -> Verdict {
    if x >= DEALERS as u64 * crate::Q {
        Verdict::Refused
    } else if sub(x, honest) == 0 {
        Verdict::Passed
    } else {
        Verdict::Failed
    }
}

/// A whole honest run. It gives the three new shares.
pub fn honest_run(form: Form, first: &Dealer, second: &Dealer) -> Option<[u64; 3]> {
    let shift = add(first.offset(), second.offset());
    let one = receive(form, second.word_to_dealer(), second.pad_to_dealer, DEALERS)?;
    let two = receive(form, first.word_to_dealer(), first.pad_to_dealer, DEALERS)?;
    let three = receive(form, honest_sum(first, second), first.pad_to_third + second.pad_to_third, DEALERS)?;
    Some([add(add(one, first.line.at(1)), shift), add(add(two, second.line.at(2)), shift), add(three, shift)])
}
