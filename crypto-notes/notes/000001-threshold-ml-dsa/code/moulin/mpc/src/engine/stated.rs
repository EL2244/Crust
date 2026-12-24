//! The constants that the two builds of the engine do not share, as the text states them, for tests.

/// The chains of ym_1, pm and lg: the count of draws, and the extra weight in fifths of the last one.
pub const YM_1: (usize, u64) = (21, 20);
pub const PM: (usize, u64) = (45, 0);
pub const LG: (usize, u64) = (51, 0);
/// 4 pb_1 = 17 2^129 as a sum of squares.
pub const EDGE: [i128; 2] = [5 << 64, 3 << 64];
/// The margin m_L over 2^134, the bits of pr_1, the caps, and the file of a run.
pub const MARGIN: u64 = 15;
pub const BITS: u32 = 67;
pub const CAPS: [usize; 2] = [176, 192];
pub const RUN: &str = "engine-run.txt";
