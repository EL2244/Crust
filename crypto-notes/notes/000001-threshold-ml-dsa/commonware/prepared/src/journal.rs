//! What a node keeps of the board on disk.
//!
//! A block may come again after a crash, so the store keeps the board before it too, and a process joins
//! only a session that no earlier process has seen. The first start leaves a record, so a loss shows.

pub(crate) struct Journal {
    /// The height of the newest board on disk.
    at: u64,
    /// The encoding of the newest final board.
    board: Vec<u8>,
    /// No session that opened at or below this height is joined.
    seen: u64,
}

impl Journal {
    pub fn new(at: u64, board: Vec<u8>, seen: u64) -> Journal {
        Journal { at, board, seen }
    }

    /// Takes the board after the final block of this height. It gives the boards before and after the block
    /// if they must go to disk.
    pub fn finalized(&mut self, height: u64, board: Vec<u8>) -> Option<(Vec<u8>, Vec<u8>)> {
        if height <= self.at {
            self.board = board;
            return None;
        }
        if board == self.board {
            return None;
        }
        self.at = height;
        let before = std::mem::replace(&mut self.board, board.clone());
        Some((before, board))
    }

    /// Whether the process may join a session that opens at this height.
    pub fn joins(&self, height: u64) -> bool {
        height > self.seen
    }

    /// The height that goes to disk with the boards, as `seen` of the next process.
    pub fn mark(&self) -> u64 {
        if self.at > self.seen { self.at } else { self.seen }
    }
}

/// Which board a process takes at its start.
pub(crate) enum Pick {
    /// The stored board before the block.
    Before,
    /// The stored board after the block.
    After,
    /// The board of the height at which the chain's stores begin.
    First,
    /// None, since the record is lost or does not fit.
    Lost,
}

/// The boards were stored at height `at`, if any, and the chain's stores end at `tip` and begin at `start`.
pub(crate) fn pick(at: Option<u64>, tip: u64, start: u64) -> Pick {
    if tip <= start {
        return Pick::First;
    }
    match at {
        Some(at) if at > tip + 1 || at < start => Pick::Lost,
        Some(at) if at > tip => Pick::Before,
        Some(_) => Pick::After,
        None => Pick::Lost,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The rule in a second form, not an independent one.
    fn twin(stored: &mut (u64, Vec<u8>), height: u64, encoded: Vec<u8>) -> Option<(Vec<u8>, Vec<u8>)> {
        let new = height > stored.0;
        let mut store = None;
        if new && encoded != stored.1 {
            store = Some((stored.1.clone(), encoded.clone()));
        }
        if store.is_some() || !new {
            *stored = (height.max(stored.0), encoded);
        }
        store
    }

    #[test]
    fn the_journal_agrees_with_its_earlier_form() {
        let (mut journal, mut stored, mut writes) = (Journal::new(3, vec![0], 3), (3, vec![0]), 0);
        for k in 0u64..4000 {
            let word = k.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 40;
            let (height, board) = (k / 4 + word % 5, vec![(word >> 8) as u8 % 3]);
            let write = journal.finalized(height, board.clone());
            assert_eq!(write, twin(&mut stored, height, board));
            assert_eq!((journal.at, &journal.board), (stored.0, &stored.1));
            writes += u64::from(write.is_some());
        }
        assert!(writes > 100 && writes < 3900);
        assert_eq!([3, 4].map(|height| journal.joins(height)), [false, true]);
        assert_eq!([1, 7].map(|seen| Journal::new(4, Vec::new(), seen).mark()), [4, 7]);
        for (at, tip, start) in (0..252).map(|k: u64| ((k % 7).checked_sub(1), k / 7 % 6, k / 42)) {
            let twin = at.filter(|at| *at <= tip + 1 && *at >= start).map(|at| at > tip);
            let picked = match pick(at, tip, start) {
                Pick::Before => (false, Some(true)),
                Pick::After => (false, Some(false)),
                Pick::First => (true, twin),
                Pick::Lost => (false, None),
            };
            assert_eq!(picked, (tip <= start, twin));
        }
    }
}
