//! The form of a store and the constants of samples, set-up and proofs (specification, section 2).
use moulin_mpc::ring::I192;

/// The degree n' of the ring.
pub const DEGREE: usize = 256;
/// Columns of an ordered pair.
pub const COLUMNS: usize = 20;
/// The bits between the factors that join digits, tags and keys.
pub const STEP: u32 = 11;
/// No digit is larger in size.
pub const LARGEST: i64 = 1024;
/// Places of a chunk, which share one counter.
pub const CHUNK: usize = 28;
/// The count of shifts that a counter may name.
pub const SHIFTS: usize = 256;
/// The stride of their order.
pub const STRIDE: usize = 97;
/// The fixed part wd of the margin mg = wd + 1024 |rs| that a rounded tag keeps.
pub const MARGIN: i64 = 47_000_000_000;
/// Bits of a difference on the own secret, with its sign.
pub const DIFFERENCE_BITS: u32 = 14;
/// Bits of a long key or tag, with its sign.
pub const LONG_BITS: u32 = 24;
/// Lanes of a column test modulo P, whose weights are hashed.
pub const HASHED: usize = 5;
/// Lanes of a column test modulo Q, whose weights are tossed.
pub const TOSSED: usize = 2;
/// Lanes of the test on the own secret.
pub const OWN_LANES: usize = 4;
/// The most groups of a session.
pub const MOST_GROUPS: usize = 64;
/// The most parties of a key.
pub const MOST_PARTIES: usize = 32;
/// The most starts of a set-up under one key.
pub const MOST_SETUPS: u64 = 1 << 10;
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

/// The masks w of the lift.
pub const LIFT: Chain = Chain { draws: 13, extra: I192::ZERO };
/// The values g behind the masks Y of the tie.
pub const TIE: Chain = Chain { draws: 18, extra: I192::ZERO };
/// The own secret os.
pub const OWN: Chain = Chain { draws: 1, extra: I192::ZERO };
/// An entry of the vector of a leaf.
pub const LEAF: Chain = Chain { draws: 1, extra: times(10, 0) };
/// The noise er of a commitment.
pub const ERROR: Chain = Chain { draws: 6, extra: times(70_400, 0) };
/// A dither dt.
pub const DITHER: Chain = Chain { draws: 11, extra: times(305_000_000, 0) };

/// The bits bt of a share of a product.
pub const fn product_bits(signers: usize) -> u32 {
    40 + (15 * signers).ilog2() + 1 + (signers == 2) as u32 + (signers == 4) as u32
}

/// The form of a store. Only SAMPLES is secure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Form {
    number: u8,
    rank: usize,
    own: usize,
    depths: [usize; 2],
}

impl Form {
    /// The late form at degree 256 and rank 32, with an own secret of rank 39 and trees of depth 6 and 5.
    pub const SAMPLES: Form = Form { number: 2, rank: 32, own: 39, depths: [6, 5] };

    /// For tests alone: smaller ranks and lower trees.
    #[cfg(feature = "lab")]
    pub const fn small(rank: usize, own: usize, depths: [usize; 2]) -> Form {
        assert!(1 <= rank && rank <= 32 && 1 <= own && own <= 39);
        assert!(1 <= depths[0] && depths[0] <= 6 && 1 <= depths[1] && depths[1] <= 5);
        Form { number: 254, rank, own, depths }
    }

    /// The rank of the key.
    pub const fn rank(&self) -> usize {
        self.rank
    }

    /// The rank of the own secret.
    pub const fn own(&self) -> usize {
        self.own
    }

    /// Coefficients of the own secret, and of each long key or tag.
    pub const fn long(&self) -> usize {
        DEGREE * self.own
    }

    /// The depths of the deep tree and of the other one. A digit is 2^d1 (delta - 2^(d0 - 1)) + delta'.
    pub const fn depths(&self) -> [usize; 2] {
        self.depths
    }

    /// Bits of a digit.
    pub const fn digit(&self) -> usize {
        self.depths[0] + self.depths[1]
    }

    /// Coefficients of sk.
    pub const fn keyed(&self) -> usize {
        DEGREE * self.rank
    }

    /// Coefficients of sk and tr together.
    pub const fn dealt(&self) -> usize {
        DEGREE * (self.rank + self.rank * (self.rank + 1) / 2)
    }

    /// The five bytes that tasks and stores hold.
    pub const fn bytes(&self) -> [u8; 5] {
        [self.number, self.rank as u8, self.own as u8, self.depths[0] as u8, self.depths[1] as u8]
    }

    /// The form of these bytes, if this build has it.
    pub fn read(bytes: &[u8]) -> Option<Form> {
        if *bytes == Form::SAMPLES.bytes() {
            return Some(Form::SAMPLES);
        }
        #[cfg(feature = "lab")]
        if let [254, rank @ 1..=32, own @ 1..=39, a @ 1..=6, b @ 1..=5] = *bytes {
            return Some(Form::small(rank as usize, own as usize, [a as usize, b as usize]));
        }
        None
    }
}
