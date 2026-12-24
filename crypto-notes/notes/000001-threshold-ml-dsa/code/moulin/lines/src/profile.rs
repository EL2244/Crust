//! The two profiles. A profile fixes the space of points, the lines, their weights and the size of a block.

/// The levels whose points feed the short sum of a line. The other levels feed the long sum.
pub const SHORT: usize = 4;
/// The short factor is divided by this number.
pub const DIVISOR: u64 = 4;
/// The kinds of lines, which differ in their weights. A dropped line has this number as its kind.
pub const KINDS: usize = 3;
/// The most runs of equal weights in a long sum.
pub const RUNS: usize = 6;

/// The constants of one distribution of nonces.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Profile {
    /// The prime of the grid. A point is a level and two numbers mod this prime.
    pub prime: usize,
    /// The levels. A line has one point on each.
    pub levels: usize,
    /// The directions of lines. A point lies on one line of each direction.
    pub directions: usize,
    /// The direction whose lines have several kinds. Earlier directions have kind 0, and later ones kind 2.
    pub mixed: usize,
    /// The lines of kinds 0, 1 and 2 in the mixed direction, in this order. The lines after them are dropped.
    pub counts: [usize; KINDS],
    /// The weights of the long sum by kind, one for each run of levels.
    pub weights: [[u64; RUNS]; KINDS],
    /// The lengths of these runs.
    pub lengths: [[usize; RUNS]; KINDS],
    /// The weight of a line's own sign in its short factor.
    pub own_short: u64,
    /// The weight of a line's second own sign in its long factor.
    pub own_long: u64,
    /// The attempts that a block serves.
    pub attempts: usize,
    /// The variance of a coordinate of the nonce.
    pub variance: u64,
    /// The honest parties' dithers must hold normal noise of the variance over this number.
    pub noise: u64,
}

/// 18 directions over F_193. The whole dither of majority Moulin, which any f + 1 honest parties add up to, gives it enough noise.
pub const D18: Profile = Profile {
    prime: 193,
    levels: 97,
    directions: 18,
    mixed: 11,
    counts: [12_773, 23_385, 1_009],
    weights: [[8, 12, 11, 12, 7, 0], [8, 6, 4, 0, 9, 0], [8, 7, 4, 10, 4, 0]],
    lengths: [[80, 2, 8, 1, 2, 0], [11, 5, 4, 1, 70, 2], [60, 2, 3, 26, 2, 0]],
    own_short: 40,
    own_long: 22,
    attempts: 238,
    variance: 477_308_375_200,
    noise: 165,
};

/// 35 directions over F_139. It takes half as many points, and needs wider dithers. No line has kind 1.
pub const D35: Profile = Profile {
    prime: 139,
    levels: 93,
    directions: 35,
    mixed: 21,
    counts: [1_604, 0, 17_322],
    weights: [[7, 8, 9, 11, 0, 0], [11, 10, 8, 7, 0, 0], [11, 10, 8, 7, 0, 0]],
    lengths: [[6, 68, 12, 3, 0, 0], [1, 8, 76, 4, 0, 0], [1, 8, 76, 4, 0, 0]],
    own_short: 40,
    own_long: 21,
    attempts: 240,
    variance: 435_109_509_120,
    noise: 24,
};

#[cfg(test)]
mod tests;
