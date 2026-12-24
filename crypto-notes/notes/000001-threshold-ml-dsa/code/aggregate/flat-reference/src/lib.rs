//! A reference verifier of flat Moraine, an aggregate of ML-DSA-65 signatures. It follows specs/moraine-flat.md ("flat")
//! and moraine-flat-registered.md ("appendix"), with the parts of aggregate-proof-system.md ("tools"),
//! aggregate-inner-proof.md ("inner") and moraine-two-layer.md ("scheme") that they name.
#![forbid(unsafe_code)]

pub mod binary;
pub mod boolean;
pub mod class;
pub mod derive;
pub mod flat;
pub mod hash;
pub mod keys;
pub mod leaves;
pub mod mldsa;
pub mod opening;
pub mod outer_opening;
pub mod powers;
pub mod prime;
pub mod registered;
pub mod ring;
pub mod rounds;
pub mod tables;
pub mod transcript;

/// Why a call refused. The names are those of flat, sections 3 and 8.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The key at this index is not 1,952 bytes long.
    KeyLength(usize),
    /// A count of keys, signers or messages, a message, a key or a table that the form does not take.
    Unsupported,
    /// The object is not whole words, is shorter than its bitmap, or names an index past the list.
    Length,
    /// Two signers have one address or, on registered keys, one label, or a signer's matrix is short.
    Address,
    /// The header has another shape or identifier.
    Header,
    /// A test of the proof failed.
    Proof(Check),
}

/// The tests of a proof, each with the step that makes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Check {
    /// A read past the end of the object.
    End,
    /// A word is left after the last step.
    WordLeft,
    /// Half form: SampleInBall reads more than 1,032 bytes (flat 5, message 0).
    Challenge,
    /// Bits of the nonce block from NB on are set (flat 7, step 1).
    NonceBlock,
    /// The steps took another count of nonce bits than NB (flat 7, step 12).
    NonceCount,
    /// The nonce before tf (flat 5, step 2; flat 7, step 3).
    FirstNonce,
    /// The nonce before rho (flat 7, step 3).
    SecondNonce,
    /// A nonce of the ring rounds (flat 7, step 4).
    RingNonce,
    /// The nonce before the queries to tree 0 (appendix, step 7).
    KeyNonce,
    /// The nonce before eta (flat 5 and 7, step 6; appendix, step 9).
    EtaNonce,
    /// A nonce of 16 bits before a draw (flat 7, steps 7 to 10).
    RoundNonce,
    /// The nonce before the point of link 1 (flat 7, step 10).
    LinkNonce,
    /// The nonce before ro (flat 7, step 10).
    ZerocheckNonce,
    /// The nonce before z (flat 7, step 10).
    SkipNonce,
    /// A nonce of the ring switch or of an opening (flat 6; flat 7, step 11; tools 7.3).
    OpeningNonce,
    /// The rows V_y give the claim over F (flat 5, step 6; appendix, step 9).
    RowsF,
    /// The rows V_y give the claim over F'.
    RowsFPrime,
    /// The factors of a layer of Dense multiply to the claim (inner 1).
    Layer,
    /// Bottom, step 2.
    BottomSplit,
    /// Bottom, step 4.
    BottomUpper,
    /// Bottom, step 5.
    BottomLower,
    /// A dn_k is zero (flat 5, step 9).
    Denominator,
    /// The four leaves of a nibble give the claim (flat 5, step 9).
    Nibble,
    /// The claim is the extension of the leaves (flat 5, step 9; appendix, step 12).
    Leaves,
    /// The opened rows of tree 0 climb to rg (appendix, step 7).
    KeyRoot,
    /// V_L, V_K and V_P give the bit claim (appendix, step 11).
    Sides,
    /// The twist ends in Mw (appendix, step 12).
    Twist,
    /// The bit claim on dataP (appendix, step 12).
    PowerBits,
    /// The claim on the leaves Hp (appendix, step 12).
    PowerLeaves,
    /// The carried claims meet at zo (inner 8).
    Carried,
    /// The end of the zerocheck (inner 8).
    Zerocheck,
    /// The end of the closing rounds (inner 8).
    Closing,
    /// The test on T and Kc (flat 5).
    Tables,
    /// The 64 slices give the one claim on a table (flat 6, Group, step 2; flat 7, step 11).
    Slices,
    /// The 64 slices give the merged claims on a table (flat 6, Group, step 2).
    MergedSlices,
    /// Two of the five points z are equal (tools 7.3).
    EqualPoints,
    /// A fold's challenge is 1 (tools 7.3).
    FoldAtOne,
    /// The opened rows climb to their root (flat 6; tools 7.3).
    Root,
    /// A factor of the last test is zero (flat 6, Open, step 4).
    ZeroFactor,
    /// The last test of an opening.
    Last,
    /// A test of a crate that runs steps of its own on this crate's transcript.
    Named(&'static str),
}

/// A value, or a refusal.
pub type Checked<T> = Result<T, Refusal>;

/// What a run does at a failed test: by default it stops, or else it notes the test and goes on.
#[derive(Default)]
pub struct Checks {
    /// The failed tests so far, in a run that goes on.
    noted: Option<Vec<Check>>,
}

impl Checks {
    /// For a run that goes on. Such a run ends well on a false proof too, and [Checks::noted] alone tells.
    pub fn going_on() -> Checks {
        Checks { noted: Some(Vec::new()) }
    }
    /// "Require" of the specifications.
    pub fn require(&mut self, holds: bool, check: Check) -> Checked<()> {
        match &mut self.noted {
            _ if holds => Ok(()),
            None => Err(Refusal::Proof(check)),
            Some(noted) => {
                noted.push(check);
                Ok(())
            }
        }
    }
    /// The tests that failed, in the order of the text, and then the one that stopped the run, if any did.
    pub fn noted(self, last: Option<Check>) -> Vec<Check> {
        self.noted.into_iter().flatten().chain(last).collect()
    }
}

/// The tests that fail when a run goes on past them.
fn failed<T>(run: impl FnOnce(&mut Checks) -> Checked<T>) -> Checked<Vec<Check>> {
    let mut checks = Checks::going_on();
    match run(&mut checks) {
        Ok(_) => Ok(checks.noted(None)),
        Err(Refusal::Proof(last)) => Ok(checks.noted(Some(last))),
        Err(other) => Err(other),
    }
}

/// Bytes as little-endian words. Bytes after the last whole word are dropped.
pub fn words_of(bytes: &[u8]) -> Vec<u64> {
    bytes.as_chunks::<8>().0.iter().map(|c| u64::from_le_bytes(*c)).collect()
}

/// Words as little-endian bytes.
pub fn bytes_of(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|w| w.to_le_bytes()).collect()
}

/// Bits at..at + width of words that are read as one integer, for a width of at most 128.
pub fn field(words: &[u64], at: usize, width: usize) -> u128 {
    let (mut value, mut done) = (0u128, 0);
    while done < width {
        let bit = at + done;
        let take = (64 - bit % 64).min(width - done);
        let part = (words[bit / 64] >> (bit % 64)) & (u64::MAX >> (64 - take));
        value |= u128::from(part) << done;
        done += take;
    }
    value
}

/// The words of an object and its set indices, after the tests that refuse with Length (flat 3).
pub fn set_indices(object: &[u8], nk: usize) -> Checked<(Vec<u64>, Vec<usize>)> {
    let bitmap = nk.div_ceil(64);
    if !object.len().is_multiple_of(8) || object.len() < 8 * bitmap {
        return Err(Refusal::Length);
    }
    let words = words_of(object);
    let set: Vec<usize> = (0..64 * bitmap).filter(|i| (words[i / 64] >> (i % 64)) & 1 == 1).collect();
    if set.iter().any(|&i| i >= nk) {
        return Err(Refusal::Length);
    }
    Ok((words, set))
}

/// Whether a list holds a value twice.
fn repeats<T: Ord>(mut list: Vec<T>) -> bool {
    let count = list.len();
    list.sort();
    list.dedup();
    list.len() < count
}
