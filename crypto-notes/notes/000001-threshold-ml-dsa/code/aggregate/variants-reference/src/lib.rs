//! A reference verifier of four variants of two-layer Moraine: the ring digest and the form near category 3
//! (specs/two-layer-variants.md, "variants"), the tree form of aggregate-verify and unregistered keys
//! (unregistered-keys.md, "any"). They change moraine-two-layer.md ("scheme"), aggregate-proof-system.md ("tools") and
//! aggregate-inner-proof.md ("inner"). Each call that verifies takes [Checks], and its verdict counts under
//! the default value alone. [failed_checks] passes another one.
#![forbid(unsafe_code)]

pub mod any;
pub mod header;
pub mod inner_hash;
pub mod keccak;
pub mod level3;
pub mod message;
pub mod outer;
pub mod register;
pub mod ring;
pub mod system;
pub mod tables;
pub mod tree;

use shared::binary::{E, E4};
pub use shared::{Check, Checks};

/// Why a call refused. The names are those of the specifications.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(missing_docs, reason = "the specifications define the names")]
pub enum Refusal {
    Empty,
    SaltKind,
    TooMany,
    Duplicate(usize, usize),
    Weights,
    SameAddress(usize, usize),
    Short(usize),
    Malformed,
    UnknownVersion,
    WrongId,
    KeyLength,
    TooLong,
    Unsupported,
    Length,
    Bitmap,
    Cover,
    TooDeep,
    BelowNeed,
    Proof(Check),
}

impl From<shared::Refusal> for Refusal {
    /// The shared steps refuse with Proof alone.
    fn from(refusal: shared::Refusal) -> Refusal {
        match refusal {
            shared::Refusal::Proof(check) => Refusal::Proof(check),
            _ => Refusal::Unsupported,
        }
    }
}

/// A value, or a refusal.
pub type Checked<T> = Result<T, Refusal>;

/// The first byte is no system byte of the form and class.
pub const SYSTEM_BYTE: Check = Check::Named("system byte");
/// Fewer words follow than the accumulator and the words before it take.
pub const ACCUMULATOR_WORDS: Check = Check::Named("accumulator words");
/// The shape of the statement (tools 7, step 1).
pub const STATEMENT: Check = Check::Named("statement");
/// The linear check of Keccak by layers (tools 7.1).
pub const LINEAR: Check = Check::Named("linear check");
/// The test on va, vb and vc (tools 7, step 5).
pub const ROWS: Check = Check::Named("rows");
/// Tab at the fresh point (variants 2, step 8).
pub const MATRIX_CLAIM: Check = Check::Named("matrix claim");
/// The value of the accumulator.
pub const ACCUMULATOR: Check = Check::Named("accumulator");

/// The tests of the proof that fail, in the order of the text, when a call goes on past them.
pub fn failed_checks<T>(call: impl FnOnce(&mut Checks) -> Checked<T>) -> Checked<Vec<Check>> {
    let mut checks = Checks::going_on();
    match call(&mut checks) {
        Ok(_) => Ok(checks.noted(None)),
        Err(Refusal::Proof(last)) => Ok(checks.noted(Some(last))),
        Err(other) => Err(other),
    }
}

/// Refuses unless the test holds.
fn ensure(holds: bool, refusal: Refusal) -> Checked<()> {
    if holds { Ok(()) } else { Err(refusal) }
}

/// The set bits of a bitmap, unless none is set or one from n on.
fn set_bits(bitmap: &[u8], n: usize) -> Checked<Vec<usize>> {
    let set: Vec<usize> = (0..8 * bitmap.len()).filter(|i| (bitmap[i / 8] >> (i % 8)) & 1 == 1).collect();
    ensure(set.last().is_some_and(|&last| last < n), Refusal::Bitmap)?;
    Ok(set)
}

/// A bitmap filled with zeros to 2^bits bits, as words.
fn filled(bitmap: &[u8], bits: usize) -> Vec<u64> {
    shared::words_of(&[bitmap, &vec![0; (1 << (bits - 3)) - bitmap.len()]].concat())
}

/// The accumulator: a point on the stack and a value.
pub struct Accumulator {
    /// A.
    pub point: Vec<E4>,
    /// v.
    pub value: E4,
}

impl Accumulator {
    /// Reads the coordinates from the highest down, and then the value. Those of fixed are not sent (tools 8).
    fn read(words: &[u64], nv: usize, fixed: impl Fn(usize) -> Option<E4>) -> Accumulator {
        let mut sent = words.chunks(4).map(E::from_words);
        let mut point: Vec<E4> = (0..nv).rev().filter_map(|i| fixed(i).or_else(|| sent.next())).collect();
        point.reverse();
        Accumulator { point, value: sent.next().unwrap_or(E::ZERO) }
    }
    /// The accumulator with free coordinates below cz, on a stack with four table bits.
    fn with_fixed(words: &[u64], [mu, mr]: [usize; 2], cz: usize) -> Accumulator {
        let nv = mu + mr + 6;
        let zero = |i| (cz..mu).contains(&i) || (mu + 18..mu + mr).contains(&i);
        Self::read(words, nv, |i| if i == nv - 1 { Some(E::ONE) } else { zero(i).then_some(E::ZERO) })
    }
}

/// Words 0 to 31 of a statement and the accumulator (scheme 8).
fn statement(key: &[u64; 7], top: &[u64; 7], salt: &[u64; 7], accumulator: &Accumulator) -> Vec<u64> {
    let mut words = [&[1, 65535], &key[..], top, salt, &[0; 9]].concat();
    words.extend(accumulator.point.iter().rev().chain([&accumulator.value]).flat_map(|e| e.words()));
    words
}
