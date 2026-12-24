//! The names that enter hashes, and the parameter set.
use moulin_core::params::{FIPS_SMALL, Params};

/// The parameters of the signing step.
pub const PARAMS: Params = FIPS_SMALL;
/// The degrees over F_P and over F_q of the fields in which the check's coins lie.
pub const D: usize = 8;
/// See D.
pub const DQ: usize = 16;
/// The same for the coins of resharing.
pub const RESHARE_D: usize = 16;
/// See RESHARE_D.
pub const RESHARE_DQ: usize = 32;
/// The protocol's name, which each task holds.
pub const VERSION: &[u8] = b"moulin-m-1";
/// The name of the echo that opens an online phase.
pub const SIGN_ECHO: &[u8] = b"sign";

/// Expands a party's seed.
pub const SOURCE: &str = "m/1/source";
/// Expands the key of the wide masks in key generation.
pub const DRAW: &str = "m/1/draw";
/// Hashes a committee.
pub const COMMITTEE: &str = "m/1/cohort";
/// Hashes a stored share.
pub const RECORD: &str = "m/1/record";
/// Hashes the task of a resharing.
pub const TASK: &str = "m/1/task";
/// Hashes the task and the nonces into the session identifier.
pub const SESSION: &str = "m/1/rid";
/// Chains the common parts of replies.
pub const VIEW: &str = "m/1/view";
/// Starts the chain of an online phase.
pub const SIGN: &str = "m/1/sign";
/// Hashes a public key, and commits to a session key.
pub const KEY_HASH: &str = "m/1/key";
/// Hashes a product with A.
pub const IMAGE: &str = "m/1/image";
/// Derives a pair key from an encapsulated secret.
pub const PAIR: &str = "m/1/pair";
/// Derives a session key.
pub const SESSION_KEY: &str = "m/1/run";
/// Hashes a message, with which the coordinator compares its replay.
pub const MESSAGE: &str = "m/1/message";
/// Tags an entry.
pub const ECHO: &str = "m/1/echo";
/// Pads a sum after the commit point.
pub const PAD: &str = "m/1/pad";
/// Commits to a dither seed.
pub const SEED: &str = "m/1/seed";
/// Gives points of dealt polynomials.
pub const POINT: &str = "m/1/point";
/// Pads dealt points, and gives points of covers.
pub const DEAL: &str = "m/1/deal";
/// Pads opened relations.
pub const OPEN_PAD: &str = "m/1/show pad";
/// Pads the shares that are rounded.
pub const ROUND_PAD: &str = "m/1/round pad";
/// Pads the rounded shares.
pub const FIELD_PAD: &str = "m/1/field pad";
/// Expands a dither seed.
pub const DITHER: &str = "m/1/dither";
/// Draws the audit.
pub const AUDIT: &str = "m/1/audit";
/// Draws the weights that tie the key's shares mod P and mod q.
pub const TIE: &str = "m/1/tie";
/// Hedges the one draw of a sealed session.
pub const SEALED_DRAW: &str = "m/1/sealed draw";
/// Gives its nonce.
pub const SEALED_NONCE: &str = "m/1/sealed nonce";
/// Gives its secret.
pub const SEALED_SECRET: &str = "m/1/sealed secret";
/// Gives encapsulation coins from that secret.
pub const SEALED_COINS: &str = "m/1/sealed coins";
/// Gives dither seeds and the seed of wide masks from it.
pub const SEALED_SEED: &str = "m/1/sealed seed";
/// Hashes the private part of a reply.
pub const PRIVATE: &str = "m/1/private";
/// Tags a transcript hash.
pub const VIEW_TAG: &str = "m/1/view tag";
/// Encrypts a message under view tags.
pub const VIEW_STREAM: &str = "m/1/view stream";
/// Tags the failure of a batch.
pub const FAILED_TAG: &str = "m/1/failed tag";
/// Hashes an expected tag.
pub const TAG_HASH: &str = "m/1/sealed tag hash";
/// Encrypts a disclosure under such tags.
pub const FAILED_STREAM: &str = "m/1/failed stream";

/// The purposes of a seed, which enter its stream: coins of ML-KEM, the nonce of key generation and resharing, the nonce
/// and seeds of a batch, and the key of the wide masks.
pub const FOR_KEM: u64 = 0;
/// See FOR_KEM.
pub const FOR_NONCE: u64 = 1;
/// See FOR_KEM.
pub const FOR_BATCH: u64 = 2;
/// See FOR_KEM.
pub const FOR_WIDE: u64 = 3;
