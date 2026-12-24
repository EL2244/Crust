//! The fuzzer's bytes, read as choices and as edits of valid messages.

/// Beyond its end an input reads as zeros; zero always picks the honest course. Hence the empty
/// input runs a target on valid messages, and no corpus depends on a key.
pub struct Input<'a>(pub &'a [u8]);

impl Input<'_> {
    pub fn byte(&mut self) -> u8 {
        self.0.split_off_first().copied().unwrap_or(0)
    }

    pub fn flag(&mut self) -> bool {
        self.byte() & 1 == 1
    }

    pub fn array<const N: usize>(&mut self) -> [u8; N] {
        std::array::from_fn(|_| self.byte())
    }

    pub fn bytes(&mut self, length: usize) -> Vec<u8> {
        (0..length).map(|_| self.byte()).collect()
    }

    /// A number below `bound`, which is at most 2^24.
    pub fn below(&mut self, bound: usize) -> usize {
        let width = bound.next_power_of_two().ilog2().div_ceil(8);
        (0..width).fold(0, |number, _| number << 8 | usize::from(self.byte())) % bound
    }

    /// A length below `bound`, more often short than long.
    pub fn length(&mut self, bound: usize) -> usize {
        let shift = self.below(1 + bound.ilog2() as usize);
        self.below(bound) >> shift
    }

    /// A copy of `valid` with edits anywhere or in one of its fields, which have these lengths and are followed by a last one.
    pub fn edit_field(&mut self, valid: &[u8], lengths: &[usize]) -> Vec<u8> {
        let field = self.below(lengths.len() + 2);
        let start = lengths.iter().take(field).sum();
        let (start, end) = match lengths.get(field) {
            Some(length) => (start, start + length),
            None => (if field == lengths.len() { start } else { 0 }, valid.len()),
        };
        let edited = match self.byte() {
            0..240 => self.edit(&valid[start..end]),
            240..248 => vec![0; end - start],
            _ => vec![0xff; end - start],
        };
        [&valid[..start], &edited, &valid[end..]].concat()
    }

    /// A copy of `valid` with up to three edits.
    pub fn edit(&mut self, valid: &[u8]) -> Vec<u8> {
        let mut bytes = valid.to_vec();
        for _ in 0..self.byte() % 4 {
            let (kind, length) = (self.byte(), bytes.len());
            let at = self.length(length + 1);
            let at = if kind < 128 { at } else { length - at };
            let span = at..at + self.length(length - at + 1);
            let other = self.below(length - span.len() + 1);
            match kind % 8 {
                0 => bytes[at..].iter_mut().take(1).for_each(|byte| *byte ^= 1 << (other % 8)),
                1 => bytes[span].iter_mut().take(64).for_each(|byte| *byte = self.byte()),
                2 => bytes[span].fill(0),
                3 => bytes[span].fill(0xff),
                4 => bytes.copy_within(span, other),
                5 => drop(bytes.drain(span)),
                6 => drop(bytes.splice(other..other, bytes[span].to_vec())),
                _ => drop(bytes.splice(at..at, self.bytes(1 + other % 64))),
            }
        }
        bytes
    }
}
