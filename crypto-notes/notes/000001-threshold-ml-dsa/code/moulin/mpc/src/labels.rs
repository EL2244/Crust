//! The labels of Hash, G and PRF in this crate, each after moulin-core's prefix, and the names of the echoes. They are
//! those of unaided Moulin's specification. Designs stay apart by their names, with which their tasks begin.

/// Hash: the session identifier.
pub const SID: &str = "u/sid";
/// Hash: a task.
pub const TASK: &str = "u/task";
/// Hash: the digest after a round.
pub const VIEW: &str = "u/view";
/// Hash: the fields that new parties do not read.
pub const REST: &str = "u/rest";
/// Hash: the first digest of a request on a finished session.
pub const SIGN: &str = "u/sign";

/// G: a commitment.
pub const COMMIT: &str = "u/commit";
/// G: the streams of a toss.
pub const TOSS: &str = "u/toss";
/// G: the reference string.
pub const CRS: &str = "u/crs";

/// PRF: the keys of a session's coins.
pub const COINS: &str = "u/coins";
/// PRF: a tag of an echo.
pub const ECHO: &str = "u/echo";
/// PRF: a one-time encryption.
pub const ENCRYPT: &str = "u/encrypt";
/// PRF: the pads on the key step and on the program's openings.
pub const PREP: &str = "u/prep";
/// PRF: the pad on revealed values.
pub const REVEAL: &str = "u/reveal";
/// PRF: the pad on a check share.
pub const CHECK: &str = "u/check";
/// PRF and G: secret draws.
pub const DRAW: &str = "u/draw";
/// PRF: the nonce of round 0, under the coin secret.
pub const NONCE: &str = "u/nonce";

/// The echoes. A name serves once in a session.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Echo {
    /// The opening of toss 1 to 6, where 5 and 6 serve the set-ups of lasting keys.
    Toss(u8),
    /// The last step of the final check, or the echo after G4 in a set-up of a lasting key.
    FinalCheck,
    /// The check on the seed sd, and in a resharing on the key rows too.
    SeedCommit,
    /// Its opening.
    SeedOpen,
    /// The check on the test bits, the conversion's sums and t.
    KeyCommit,
    /// Its opening.
    KeyOpen,
    /// The check on the conversion's sums in a resharing.
    ConvertCommit,
    /// Its opening.
    ConvertOpen,
    /// The check on the key rows of a batch.
    LoadCommit,
    /// Its opening.
    LoadOpen,
    /// The signers vouch for the checked seed to the new parties.
    Weights,
    /// The signers pass the next CRS seed on.
    Handed,
    /// The last echo. In a key session its senders have stored their shares. A set-up writes only after it.
    Stored,
}

impl Echo {
    /// The name, as tags and commitments hash it.
    pub fn name(self) -> Vec<u8> {
        match self {
            Echo::Toss(number) => vec![b't', b'o', b's', b's', b'-', b'0' + number],
            Echo::FinalCheck => b"final".to_vec(),
            Echo::SeedCommit => b"seed-commit".to_vec(),
            Echo::SeedOpen => b"seed-open".to_vec(),
            Echo::KeyCommit => b"key-commit".to_vec(),
            Echo::KeyOpen => b"key-open".to_vec(),
            Echo::ConvertCommit => b"convert-commit".to_vec(),
            Echo::ConvertOpen => b"convert-open".to_vec(),
            Echo::LoadCommit => b"load-commit".to_vec(),
            Echo::LoadOpen => b"load-open".to_vec(),
            Echo::Weights => b"weights".to_vec(),
            Echo::Handed => b"crs-seed".to_vec(),
            Echo::Stored => b"stored".to_vec(),
        }
    }
}
