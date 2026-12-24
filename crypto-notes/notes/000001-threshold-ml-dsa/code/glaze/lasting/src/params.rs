//! The form of a store and the constants of its sessions (specification, section 2).
use moulin_mpc::ring::I192;

/// The degree n' of the ring.
pub const DEGREE: usize = 256;
/// Values of a row, at the points 1 to 12.
pub const WIDTH: usize = 12;
/// Columns, at the points 13 to 43.
pub const COLUMNS: usize = 31;
/// Values that fix a polynomial of degree 2k - 2.
pub const OPENED: usize = 2 * WIDTH - 1;
/// Columns at which a cover takes the values of the leaves.
pub const FREE: usize = OPENED - 1;
/// Differences that a cover sends.
pub const GAPS: usize = COLUMNS - FREE;
/// The most slots of a session.
pub const MOST_SLOTS: usize = 16_384;
/// The most groups.
pub const MOST_GROUPS: usize = 64;
/// The most parties.
pub const MOST_PARTIES: usize = 32;
/// The most set-ups.
pub const MOST_SETUPS: u64 = 1 << 10;
/// Rows of the matrix G.
pub const MASKS: usize = 48;
/// Bits that a sample drops.
pub const CUT: u32 = 57;
/// Bits of a sent sample.
pub const SAMPLE_BITS: u32 = 132 - CUT;
/// Bits of an entry of z, with its sign.
pub const Z_BITS: u32 = 73;
/// Lanes of the tie in a set-up.
pub const TIE_LANES: usize = 12;
/// The size e: their weights lie within 2^(e - 1).
pub const TIE_BITS: u32 = 24;
/// Base transfers of a pair.
pub const BASE: usize = 216;

/// Chain(draws; extra) of the signing layer of Moulin. An extra weight of zero adds no draw.
#[derive(Clone, Copy)]
pub struct Chain {
    /// The count of weighted draws.
    pub draws: usize,
    /// The extra weight.
    pub extra: I192,
}

const fn times(x: u64, k: u32) -> I192 {
    I192::pow2(k).mul_u64(x)
}

/// The noise nz of a sample.
pub const NOISE: Chain = Chain { draws: 18, extra: times(185, 42) };
/// The masks y of the early test.
pub const PROJECTION: Chain = Chain { draws: 23, extra: times(185, 56) };
/// The masks pm of the products.
pub const PRODUCT: Chain = Chain { draws: 44, extra: times(190, 114) };
/// The values g behind the masks Y of Check.
pub const LANE: Chain = Chain { draws: 39, extra: times(208, 99) };
/// The masks w of the lift.
pub const LIFT: Chain = Chain { draws: 13, extra: I192::ZERO };
/// The values g behind the masks Y of the tie.
pub const TIE: Chain = Chain { draws: 18, extra: I192::ZERO };
/// beta_z of K3.
pub const BETA_Z: I192 = times(36, 140);
/// b_W of K9.
pub const LANE_BOUND: I192 = times(1, 114);

/// The bits bt of a share of a product.
pub const fn product_bits(signers: usize) -> u32 {
    40 + (15 * signers).ilog2() + 1 + (signers == 2) as u32 + (signers == 4) as u32
}

/// The form of a store. Only LATE is secure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Form {
    number: u8,
    rank: usize,
    digit: usize,
}

impl Form {
    /// The late form at degree 256, rank 32 and digits of 11 bits.
    pub const LATE: Form = Form { number: 1, rank: 32, digit: 11 };

    /// For tests alone: a smaller rank and shorter digits.
    #[cfg(feature = "lab")]
    pub const fn small(rank: usize, digit: usize) -> Form {
        assert!(1 <= rank && rank <= 32 && 1 <= digit && digit <= 11);
        Form { number: 255, rank, digit }
    }

    /// The rank of the key.
    pub const fn rank(&self) -> usize {
        self.rank
    }

    /// Bits of a digit, which is the depth of a tree.
    pub const fn digit(&self) -> usize {
        self.digit
    }

    /// Coefficients of sk.
    pub const fn keyed(&self) -> usize {
        DEGREE * self.rank
    }

    /// Coefficients of sk and tr together.
    pub const fn dealt(&self) -> usize {
        DEGREE * (self.rank + self.rank * (self.rank + 1) / 2)
    }

    /// Lasting rows, which hold the share of sk.
    pub const fn rows(&self) -> usize {
        self.keyed().div_ceil(WIDTH)
    }

    /// The three bytes that tasks and stores hold.
    pub const fn bytes(&self) -> [u8; 3] {
        [self.number, self.rank as u8, self.digit as u8]
    }

    /// The form of these bytes, if this build has it.
    pub fn read(bytes: &[u8]) -> Option<Form> {
        if *bytes == Form::LATE.bytes() {
            return Some(Form::LATE);
        }
        #[cfg(feature = "lab")]
        if let [255, rank @ 1..=32, digit @ 1..=11] = *bytes {
            return Some(Form::small(rank as usize, digit as usize));
        }
        None
    }
}
