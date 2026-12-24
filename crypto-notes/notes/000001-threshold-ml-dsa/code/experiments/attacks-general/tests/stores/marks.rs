//! A model of a host that stops at a refused load, with the rules on its mark, and a writer's moves against them.
use std::ops::Range;

/// One rule on the mark, and the move that it bars.
#[derive(Clone, Copy, PartialEq)]
pub enum Rule {
    /// The mark is written before each test and cleared after a pass. The writer cuts the power once a refusal shows.
    WrittenBefore,
    /// The mark lies where no restore sets it back. The writer restores the machine after each refusal.
    NeverRestored,
    /// Tests run one at a time. The writer starts one test for each value of a byte, on copies of the store, and lets
    /// the test that passes end last.
    OneAtATime,
}

/// The host, with at most one rule dropped.
pub struct Host<L> {
    load: L,
    dropped: Option<Rule>,
    mark: bool,
    /// The tests that have begun and not ended.
    open: usize,
}

impl<L: Fn(&[u8]) -> bool> Host<L> {
    pub fn new(load: L, dropped: Option<Rule>) -> Self {
        Host { load, dropped, mark: false, open: 0 }
    }

    fn keeps(&self, rule: Rule) -> bool {
        self.dropped != Some(rule)
    }

    /// The first step of a test reads the mark.
    fn begin(&mut self) -> bool {
        let free = !self.mark && (self.open == 0 || !self.keeps(Rule::OneAtATime));
        self.open += free as usize;
        free
    }

    /// The second step ends with the verdict, which the writer sees.
    fn test(&mut self, bytes: &[u8]) -> bool {
        self.mark |= self.keeps(Rule::WrittenBefore);
        (self.load)(bytes)
    }

    /// The last step sets the mark after a refusal and clears it after a pass.
    fn end(&mut self, passed: bool) {
        (self.mark, self.open) = (!passed, self.open - 1);
    }

    /// A loss of power ends all open tests.
    fn reset(&mut self) {
        self.open = 0;
    }

    /// A snapshot from before the first test comes back.
    fn restore(&mut self) {
        self.mark &= self.keeps(Rule::NeverRestored);
    }

    /// The byte at this place under one of the writer's moves, and the tests that ran.
    fn byte(&mut self, bytes: &mut [u8], at: usize, against: Rule, tests: &mut u64) -> Option<u8> {
        let (mut guess, mut found) = (0, None);
        while found.is_none() && guess < 256 {
            let width = if against == Rule::OneAtATime { 256 } else { 1 };
            let begun = (0..width).take_while(|_| self.begin()).count();
            if begun == 0 {
                return None;
            }
            for value in guess..guess + begun {
                bytes[at] = value as u8;
                *tests += 1;
                match (self.test(bytes), against) {
                    (true, _) => found = Some(value as u8),
                    (false, Rule::WrittenBefore) => self.reset(),
                    (false, Rule::NeverRestored) => {
                        self.end(false);
                        self.restore();
                    }
                    (false, Rule::OneAtATime) => self.end(false),
                }
            }
            guess += begun;
        }
        bytes[at] = found?;
        self.end(true);
        found
    }

    /// The bytes that the move finds, as far as it comes, and the number of tests.
    pub fn read_blind(&mut self, stored: &[u8], places: Range<usize>, against: Rule) -> (Vec<u8>, u64) {
        let (mut bytes, mut tests) = (stored.to_vec(), 0);
        let found = places.map_while(|at| self.byte(&mut bytes, at, against, &mut tests)).collect();
        (found, tests)
    }
}
