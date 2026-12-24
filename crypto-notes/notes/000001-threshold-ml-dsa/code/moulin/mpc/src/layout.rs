//! The ciphertexts of a session, the pairs that multiply them slot by slot, and the slots of pairs that are
//! opened.
use core::ops::Range;

/// The slots of a ciphertext or a pair.
pub const SLOTS: usize = crate::ring::N;

const NO_PAIR: usize = usize::MAX;

/// A place counts slots through all ciphertexts and then through all pairs.
#[derive(Clone, Debug)]
pub struct Layout {
    ciphertexts: usize,
    /// The two ciphertexts of each pair, the lower first, and the pair of each two ciphertexts.
    pairs: Vec<[usize; 2]>,
    index: Vec<usize>,
    /// The opened places as rising ranges, the count of opened places before each range and after the last,
    /// and the first range of each pair, with one more entry at the end.
    shown: Vec<Range<usize>>,
    before: Vec<usize>,
    first: Vec<usize>,
    /// The tosses to which the signers commit.
    pub tosses: usize,
    /// The attempts of a batch, which size the room for the program's values.
    pub attempts: usize,
}

/// Each pair with the lower ciphertext first, and the pair of each two ciphertexts.
fn order_pairs(ciphertexts: usize, pairs: &[[usize; 2]]) -> (Vec<[usize; 2]>, Vec<usize>) {
    let (mut ordered, mut index) = (Vec::new(), vec![NO_PAIR; ciphertexts * ciphertexts]);
    for p in 0..pairs.len() {
        let (a, b) = (pairs[p][0], pairs[p][1]);
        assert!(a < ciphertexts && b < ciphertexts, "a pair joins two ciphertexts");
        assert!(index[ciphertexts * a + b] == NO_PAIR, "no pair comes twice");
        index[ciphertexts * a + b] = p;
        index[ciphertexts * b + a] = p;
        ordered.push(if a <= b { [a, b] } else { [b, a] });
    }
    (ordered, index)
}

/// Appends the value until the list has this length.
fn fill_to(list: &mut Vec<usize>, len: usize, value: usize) {
    while list.len() < len {
        list.push(value);
    }
}

impl Layout {
    /// The opened slots come as a pair and a range of its slots, rising. Only a square opens slots.
    pub fn new(
        ciphertexts: usize,
        pairs: &[[usize; 2]],
        opened: &[(usize, Range<usize>)],
        tosses: usize,
        attempts: usize,
    ) -> Self {
        let (ordered, index) = order_pairs(ciphertexts, pairs);
        let (mut shown, mut before, mut first, mut last) = (Vec::new(), vec![0], Vec::new(), 0);
        for r in 0..opened.len() {
            let (p, start, end) = (opened[r].0, opened[r].1.start, opened[r].1.end);
            let base = SLOTS * (ciphertexts + p);
            assert!(pairs[p][0] == pairs[p][1] && start < end && end <= SLOTS, "a range lies in a square");
            assert!(last <= base + start, "the ranges rise");
            fill_to(&mut first, p + 1, r);
            shown.push(base + start..base + end);
            before.push(before[r] + end - start);
            last = base + end;
        }
        fill_to(&mut first, pairs.len() + 1, opened.len());
        Self { ciphertexts, pairs: ordered, index, shown, before, first, tosses, attempts }
    }

    /// The number of ciphertexts.
    pub fn ciphertexts(&self) -> usize {
        self.ciphertexts
    }

    /// The number of pairs.
    pub fn pairs(&self) -> usize {
        self.pairs.len()
    }

    /// The two ciphertexts of pair p.
    pub fn pair(&self, p: usize) -> [usize; 2] {
        self.pairs[p]
    }

    /// The places of all slots of ciphertexts.
    pub fn fresh(&self) -> Range<usize> {
        0..SLOTS * self.ciphertexts
    }

    /// The places of all slots of pairs.
    pub fn products(&self) -> Range<usize> {
        SLOTS * self.ciphertexts..SLOTS * (self.ciphertexts + self.pairs.len())
    }

    /// The place of the product of the values at two places, which share a slot of two paired ciphertexts.
    pub fn product(&self, a: usize, b: usize) -> usize {
        assert!(a < self.fresh().end && b < self.fresh().end, "a product takes two slots of ciphertexts");
        let p = self.index[self.ciphertexts * (a / SLOTS) + b / SLOTS];
        assert!(a % SLOTS == b % SLOTS && p != NO_PAIR, "a pair holds the product");
        SLOTS * (self.ciphertexts + p) + a % SLOTS
    }

    /// The place of the square of a slot.
    pub fn square(&self, place: usize) -> usize {
        self.product(place, place)
    }

    /// The opened places, as rising ranges.
    pub fn shown_ranges(&self) -> &[Range<usize>] {
        &self.shown
    }

    /// The same for pair p alone.
    pub fn opened_in(&self, p: usize) -> &[Range<usize>] {
        &self.shown[self.first[p]..self.first[p + 1]]
    }

    /// The number of opened places.
    pub fn shown_count(&self) -> usize {
        self.before[self.shown.len()]
    }

    /// The number of a place of a pair among the opened places, if it is opened.
    pub fn shown_index(&self, place: usize) -> Option<usize> {
        let p = place / SLOTS - self.ciphertexts;
        // The ranges before low start at or before the place, and those from high on start after it.
        let (mut low, mut high) = (self.first[p], self.first[p + 1]);
        while low < high {
            let middle = (low + high) / 2;
            if self.shown[middle].start <= place { low = middle + 1 } else { high = middle }
        }
        if low > self.first[p] && place < self.shown[low - 1].end {
            Some(self.before[low - 1] + place - self.shown[low - 1].start)
        } else {
            None
        }
    }

    /// The hidden places that go to the party at this place of the signers, as rising ranges.
    pub fn held(&self, place: usize, parties: usize) -> Vec<Range<usize>> {
        let mut held = Vec::new();
        for p in 0..self.pairs.len() {
            if p % parties == place {
                let (opened, mut at) = (self.opened_in(p), SLOTS * (self.ciphertexts + p));
                for r in 0..opened.len() {
                    held.push(at..opened[r].start);
                    at = opened[r].end;
                }
                held.push(at..SLOTS * (self.ciphertexts + p + 1));
            }
        }
        held
    }

    /// The number of these places.
    pub fn held_count(&self, place: usize, parties: usize) -> usize {
        let (held, mut count) = (self.held(place, parties), 0);
        for r in 0..held.len() {
            count += held[r].end - held[r].start;
        }
        count
    }

    /// Whether a place of a pair is opened.
    pub fn shown(&self, place: usize) -> bool {
        self.shown_index(place).is_some()
    }
}
