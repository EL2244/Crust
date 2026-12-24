//! The names of the checks of a proof.

/// A check of a proof.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Check {
    /// A claim does not fit the class.
    ClaimShape,
    /// A claim on words.
    ClaimOnWords,
    /// A layer of the product tree.
    Layer,
    /// Alignment.
    Alignment,
    /// A pole of the merged point.
    Pole,
    /// A segment has no weight.
    Unweighed,
    /// Carried claims.
    Carried,
    /// Closing rounds.
    Closing,
    /// Grinding.
    Grinding,
    /// Last evaluation.
    LastEvaluation,
    /// Ring switch.
    RingSwitch,
    /// Root.
    Root,
    /// SampleInBall passes its bound.
    Ball,
    /// Slot table.
    SlotTable,
    /// The bits of the exponents.
    ExponentBits,
    /// The block of nonces.
    NonceBlock,
    /// The block's challenge.
    BlockChallenge,
    /// The claims or the slots do not fit the class.
    ClassShape,
    /// The folds' sum over F.
    FoldsOverF,
    /// The folds' sum over F'.
    FoldsOverFp,
    /// The four leaves of a nibble.
    FourLeaves,
    /// The key table's root.
    KeyRoot,
    /// The leaves.
    Leaves,
    /// The leaves of the exponents.
    ExponentLeaves,
    /// The length of a point.
    PointLength,
    /// The lower layer on the bits.
    LowerLayer,
    /// A part of the object has another length than the class asks.
    ObjectShort,
    /// Another test of the outer opening: equal points, a fold at 1, a shape out of range or a failed self-test of its kernels.
    Opening,
    /// The proof is too long.
    ProofLong,
    /// The proof is too short.
    ProofShort,
    /// The rows' sum over F.
    RowsOverF,
    /// The rows' sum over F'.
    RowsOverFp,
    /// The split into table and data.
    Split,
    /// The split into three sides.
    ThreeSides,
    /// The twist's end.
    TwistEnd,
    /// The upper layer on the bits.
    UpperLayer,
    /// Zerocheck final.
    Zerocheck,
    /// The slices against the claim on bits.
    Slices,
    /// A nonce of the outer opening.
    OpeningNonce,
    /// The paths of a level of the outer opening.
    OpeningPaths,
    /// The last test of the outer opening.
    OpeningEnd,
    /// The first nonce before the ring check's points.
    FirstNonce,
    /// The second nonce before the ring check's points.
    PointNonce,
    /// The nonce of a ring round.
    RingNonce,
    /// The nonce before the points of a link.
    LinkNonce,
    /// The nonce before the zerocheck's point.
    ZerocheckNonce,
    /// The nonce before the point of the skip.
    SkipNonce,
    /// Nonces are left, or one is missing.
    NoncesLeft,
}
impl Check {
    /// The name under which tests and vector files list the check.
    pub const fn name(self) -> &'static str {
        match self {
            Self::ClaimShape => "a claim does not fit the class",
            Self::ClaimOnWords => "a claim on words",
            Self::Layer => "a layer of the product tree",
            Self::Alignment => "alignment",
            Self::Pole => "a pole of the merged point",
            Self::Unweighed => "a segment has no weight",
            Self::Carried => "carried claims",
            Self::Closing => "closing rounds",
            Self::Grinding => "grinding",
            Self::LastEvaluation => "last evaluation",
            Self::RingSwitch => "ring switch",
            Self::Root => "root",
            Self::Ball => "SampleInBall passes its bound",
            Self::SlotTable => "slot table",
            Self::ExponentBits => "the bits of the exponents",
            Self::NonceBlock => "the block of nonces",
            Self::BlockChallenge => "the block's challenge",
            Self::ClassShape => "the claims or the slots do not fit the class",
            Self::FoldsOverF => "the folds' sum over F",
            Self::FoldsOverFp => "the folds' sum over F'",
            Self::FourLeaves => "the four leaves of a nibble",
            Self::KeyRoot => "the key table's root",
            Self::Leaves => "the leaves",
            Self::ExponentLeaves => "the leaves of the exponents",
            Self::PointLength => "the length of a point",
            Self::LowerLayer => "the lower layer on the bits",
            Self::ObjectShort => "the object is too short",
            Self::Opening => "the opening",
            Self::ProofLong => "the proof is too long",
            Self::ProofShort => "the proof is too short",
            Self::RowsOverF => "the rows' sum over F",
            Self::RowsOverFp => "the rows' sum over F'",
            Self::Split => "the split into table and data",
            Self::ThreeSides => "the split into three sides",
            Self::TwistEnd => "the twist's end",
            Self::UpperLayer => "the upper layer on the bits",
            Self::Zerocheck => "zerocheck final",
            Self::Slices => "the slices",
            Self::OpeningNonce => "a nonce of the opening",
            Self::OpeningPaths => "the paths of the opening",
            Self::OpeningEnd => "the end of the opening",
            Self::FirstNonce => "the first nonce",
            Self::PointNonce => "the second nonce",
            Self::RingNonce => "a nonce of the ring rounds",
            Self::LinkNonce => "a nonce of the links",
            Self::ZerocheckNonce => "the nonce of the zerocheck",
            Self::SkipNonce => "the nonce of the skip",
            Self::NoncesLeft => "the count of nonces",
        }
    }
}
impl core::fmt::Debug for Check {
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        self.name().fmt(f)
    }
}
