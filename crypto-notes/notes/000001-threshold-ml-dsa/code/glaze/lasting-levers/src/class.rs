//! The classes of constants (specification, section 2).
use crate::params::Chain;
use moulin_mpc::ring::I192;

/// A class. The task names it, and so does the label of the vectors a_j.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    /// Up to 4,096 slots.
    A,
    /// Up to 16,384 slots.
    B,
    /// Up to 65,536 slots.
    C,
    /// A with hashed projections.
    HashedA,
    /// B with hashed projections.
    HashedB,
    /// C with hashed projections.
    HashedC,
}

/// The constants of a class.
#[derive(Clone, Copy)]
pub struct Constants {
    /// The cap on slots.
    pub slots: usize,
    /// Rows of G.
    pub rows: usize,
    /// Bits that a sample of the engine drops.
    pub cut: u32,
    /// Bits of an entry of z, with its sign.
    pub z_bits: u32,
    /// 20 times the factor of K2.
    pub gram: i128,
    /// nz.
    pub noise: Chain,
    /// y.
    pub projection: Chain,
    /// pm.
    pub product: Chain,
    /// g.
    pub lane: Chain,
    /// beta_z of K3.
    pub beta_z: I192,
    /// b_W of K9.
    pub lane_bound: I192,
}

const fn times(x: u64, k: u32) -> I192 {
    I192::pow2(k).mul_u64(x)
}

const fn chain(draws: usize, x: u64, k: u32) -> Chain {
    Chain { draws, extra: times(x, k) }
}

impl Class {
    /// The number in tasks and labels.
    pub const fn number(self) -> u8 {
        self as u8 + 1
    }

    /// Whether G comes from a hash.
    pub const fn hashed(self) -> bool {
        self as u8 >= 3
    }

    /// The constants.
    pub const fn constants(self) -> Constants {
        let size = self as usize % 3;
        let (rows, gram, projection, product, beta_z) = match self {
            Class::A => (47, 27, chain(24, 5, 60), chain(45, 197, 114), times(65, 141)),
            Class::B => (57, 24, chain(23, 39, 57), chain(44, 43, 116), times(143, 144)),
            Class::C => (67, 22, chain(23, 37, 57), chain(44, 33, 116), times(161, 146)),
            Class::HashedA => (70, 28, chain(24, 181, 55), chain(45, 181, 114), times(173, 140)),
            Class::HashedB => (85, 25, chain(23, 5, 60), chain(44, 165, 114), times(3, 150)),
            Class::HashedC => (99, 23, chain(23, 19, 58), chain(44, 1, 121), times(27, 149)),
        };
        Constants {
            slots: [4_096, 16_384, 65_536][size],
            rows,
            cut: [59, 60, 60][size],
            z_bits: [74, 76, 77][size],
            gram,
            noise: [chain(19, 43, 45), chain(18, 75, 42), chain(18, 99, 40)][size],
            projection,
            product,
            lane: [chain(38, 253, 97), chain(38, 183, 96), chain(38, 183, 96)][size],
            beta_z,
            lane_bound: times(1, 111),
        }
    }
}
