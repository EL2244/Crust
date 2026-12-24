//! The trade between rounds and traffic. See `docs/protocols/fewer-rounds.md`.

/// Roughly the most extra bytes that a party will send to save one round, counted as for three parties.
///
/// It changes how a circuit is evaluated, never its result.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RoundPrice(pub u32);

impl RoundPrice {
    /// The least traffic: four rounds for each round of AES.
    pub const ZERO: Self = Self(0);
    /// For one EM-128f presignature, speeds up the seed tree but not its leaves.
    pub const LOW: Self = Self(32 << 10);
    /// For one EM-128f presignature, speeds up everything. Suits a wide-area network.
    pub const HIGH: Self = Self(256 << 10);
    /// Higher prices count as this one, since all masked layers are in memory at once.
    pub const MAX: Self = Self(1 << 20);

    fn bytes(self) -> usize {
        self.0.min(Self::MAX.0) as usize
    }

    /// The widest layer of S-boxes to evaluate in one round instead of four, for 20 more bits each.
    pub(crate) fn sboxes(self) -> usize {
        self.bytes() * 8 * 3 / 20
    }

    /// The widest layer to evaluate in one round with the next, for 1442 more bits per lane.
    pub(crate) fn sbox_pairs(self) -> usize {
        self.bytes() * 8 / 1442
    }

    /// The most Keccak states to advance by two Keccak rounds per message, for 1600 more bits each.
    pub(crate) fn keccak_states(self) -> usize {
        self.bytes() / 200
    }
}

impl std::str::FromStr for RoundPrice {
    type Err = &'static str;

    fn from_str(text: &str) -> Result<Self, Self::Err> {
        match text {
            "low" => Ok(Self::LOW),
            "high" => Ok(Self::HIGH),
            _ => text.parse().map(Self).map_err(|_| "expected low, high or a number of bytes"),
        }
    }
}
