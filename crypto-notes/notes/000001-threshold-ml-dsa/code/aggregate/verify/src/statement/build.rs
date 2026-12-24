//! Builds a statement.

use alloc::vec::Vec;

/// The words 1, the level, the system's key, the top, the salt, zeros to a multiple of 16, the accumulator
/// and the payload.
pub fn statement<const D: usize>(
    level: u64,
    key: &[u64],
    root: &[u64],
    salt: &[u64],
    acc: &[u64],
    payload: &[u64],
) -> Vec<u64> {
    let mut s = alloc::vec![1, level];
    for part in [key, root, salt] {
        s.extend_from_slice(part)
    }
    while s.len() % 16 != 0 {
        s.push(0)
    }
    let per = 16 / D;
    for (i, e) in acc.chunks(D).enumerate() {
        if i > 0 && i % per == 0 {
            while s.len() % 16 != 0 {
                s.push(0)
            }
        }
        s.extend_from_slice(e);
    }
    s.extend_from_slice(payload);
    s
}
