//! Rules of the engine, one bit for each. All hold, unless a test under the feature lab leaves some out.

/// The sum of MACs of Join.
pub const JOIN: u32 = 1;
/// The first echo.
pub const FIRST_ECHO: u32 = 2;
/// The first echo covers the slices of the sender's bits.
pub const WORDS: u32 = 4;
/// The MACs on the points of the test of form.
pub const FORM_MACS: u32 = 8;
/// The degree of these points.
pub const FORM_DEGREE: u32 = 16;
/// The rows of the domain for owned bits.
pub const OWNED: u32 = 32;
/// The rows of the domain for drawn bits.
pub const DRAWN: u32 = 64;
/// The rows of kept places.
pub const KEPT: u32 = 128;
/// The rows of open places.
pub const OPEN: u32 = 256;
/// The weights of the rows read all replies of the circuit.
pub const WEIGHTS: u32 = 512;
/// A coin reads the reply of its level.
pub const COINS: u32 = 1 << 10;
/// The coin of a level is read from the hash. A test leaves this out to meet a coin that is a node.
pub const HASHED_COIN: u32 = 1 << 11;
/// The second echo.
pub const SECOND_ECHO: u32 = 1 << 12;
/// The MACs on the last lists.
pub const LAST_MACS: u32 = 1 << 13;
/// The degree of the last lists.
pub const LAST_DEGREE: u32 = 1 << 14;
/// The trace of the product.
pub const TRACE: u32 = 1 << 15;
/// The last mask of X.
pub const MASK_X: u32 = 1 << 16;
/// The last mask of Y.
pub const MASK_Y: u32 = 1 << 17;
