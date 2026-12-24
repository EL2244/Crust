//! The constants of long sessions as the text states them, for tests.

/// The chains of ym_1, pm and lg: the count of draws, and the extra weight in fifths of the last one.
pub const YM_1: (usize, u64) = (22, 3);
pub const PM: (usize, u64) = (45, 10);
pub const LG: (usize, u64) = (51, 15);
/// 4 pb_1 = 2^135 as a sum of squares.
pub const EDGE: [i128; 2] = [1 << 67, 1 << 67];
/// The margin m_L over 2^134, the bits of pr_1, the caps, and the file of a run.
pub const MARGIN: u64 = 36;
pub const BITS: u32 = 68;
pub const CAPS: [usize; 2] = [656, 728];
pub const RUN: &str = "engine-run-long.txt";
