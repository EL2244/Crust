//! Premises of the Lean ties, played against this crate (lean/LAWS.md). They reach private items, so they run as a
//! part of the module coding.
use super::{Shards, fragment};

/// Refine.ChainDesk.Lines: Shards::default returns the empty map at each call. A new value gives the piece just at
/// the shard f + 1, whatever other values have taken before.
#[test]
fn law_lines_default() {
    for n in [4, 5, 7, 10, 64, 128] {
        let (f, piece) = ((n - 1) / 3, vec![n as u8; 1_000]);
        for first in [1, 2, n - f] {
            let mut shards = Shards::default();
            assert!(shards.0.is_empty());
            for k in first..first + f + 1 {
                let due = (k == first + f).then_some(piece.clone());
                assert_eq!(shards.take(n, k as u16, fragment(n, k as u16, &piece)), Some(due), "{n} {k}");
            }
        }
    }
}
