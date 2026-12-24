//! Splits the bytes of an object into its parts, as moraine-flat.md, section 4, lays them out.
//! An object is words: the bitmap, then in the half form each w1, then ct, then the proof.
//! It makes the Length and Unsupported refusals of moraine-flat.md, section 3, and of section 8.
use crate::Refused;
use crate::mldsa::W1_BYTES;
use crate::pins;
use crate::pins::Form;
#[cfg(not(feature = "gf192"))]
use crate::pins::Kind;
use crate::pins::Pin;
#[cfg(not(feature = "gf128"))]
use crate::pins::RegisteredPin;
use crate::primes;
use crate::statement::put_words;
use alloc::vec::Vec;

/// An object split into its parts, with the class that its form and its counts of keys and set indices fix.
pub struct Object<'a> {
    /// The parameters of the class.
    pub pin: Pin,
    /// The set indices, in rising order.
    pub indices: Vec<usize>,
    /// The bitmap's bytes, whole words, with index `i` at bit `i mod 8` of byte `i / 8`.
    pub bitmap: &'a [u8],
    /// The w1 encodings of the signers in slot order, in the half form alone; empty in the other forms.
    pub w1: &'a [[u8; W1_BYTES]],
    /// The bytes of the digest ct; empty in the form with no digest, or where the object ends early.
    pub ct: &'a [u8],
    /// Whether the proof has more words than a check in the class can read. A check refuses such a proof.
    pub long: bool,
    /// The proof's words, read little-endian; empty if the proof is long.
    pub proof: Vec<u64>,
}
/// Returns the bytes of the bitmap over `keys` keys: `ceil(keys / 64)` whole words.
pub const fn bitmap_bytes(keys: usize) -> usize {
    8 * keys.div_ceil(64)
}
/// Bounds the words of a proof before its opening.
///
/// The link's rows take at most 14 words each, and `2^13` words bound all the rest.
const fn most_front_words(pin: &Pin) -> usize {
    (14 << pin.row_bits) + (1 << 13)
}
const _: () = assert!(crate::link::ROW_WORDS <= 14);
/// Tells whether the bitmap sets the index.
fn set(bitmap: &[u8], index: usize) -> bool {
    (bitmap[index / 8] >> (index % 8)) % 2 == 1
}
/// The set indices from `first` up to `end`, rising.
fn set_between(bitmap: &[u8], first: usize, end: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for i in first..end {
        if set(bitmap, i) {
            out.push(i)
        }
    }
    out
}
/// Returns the bitmap over `keys` keys, or refuses Length.
///
/// Length covers bytes that are not whole words, that are shorter than the bitmap, or that set an index from `keys` on.
fn bitmap(bytes: &[u8], keys: usize) -> Result<&[u8], Refused> {
    let n = bitmap_bytes(keys);
    if bytes.len() < n || !bytes.len().is_multiple_of(8) || !set_between(bytes, keys, 8 * n).is_empty() {
        return Err(Refused::Length);
    }
    Ok(&bytes[..n])
}
/// The first n bytes and the rest, or two empty parts if there are fewer.
fn cut(bytes: &[u8], n: usize) -> (&[u8], &[u8]) {
    if n <= bytes.len() { (&bytes[..n], &bytes[n..]) } else { (&bytes[..0], &bytes[..0]) }
}
impl<'a> Object<'a> {
    /// Splits the bytes of an object of a whole or half form over `keys` keys.
    ///
    /// It refuses Length for a malformed bitmap and Unsupported when no class serves the count of set indices.
    #[cfg(not(feature = "gf192"))]
    pub fn parse(form: Kind, bytes: &'a [u8], keys: usize) -> Result<Self, Refused> {
        let bitmap = bitmap(bytes, keys)?;
        let indices = set_between(bitmap, 0, keys);
        let Some(pin) = pins::pin(form, indices.len()) else {
            return Err(Refused::Unsupported);
        };
        let most = most_front_words(&pin) + pin.most_opening_words();
        Ok(Self::split(pin, bytes, bitmap, indices, most))
    }
    /// Splits the bytes of an object of the registered form over `keys` keys, and returns its class too.
    ///
    /// It refuses Length for a malformed bitmap and Unsupported when no class serves the counts.
    #[cfg(not(feature = "gf128"))]
    pub fn parse_registered(bytes: &'a [u8], keys: usize) -> Result<(RegisteredPin, Self), Refused> {
        let bitmap = bitmap(bytes, keys)?;
        let indices = set_between(bitmap, 0, keys);
        let Some(pin) = pins::registered(keys, indices.len()) else {
            return Err(Refused::Unsupported);
        };
        // Before its opening, this form's proof holds step 9's rows with their high bits, steps 4 to 8 and the rounds
        // of the tree of powers. The bound doubles the flat forms' allowance to hold them.
        let most = 2 * most_front_words(&pin.base) + pin.most_opening_words();
        Ok((pin, Self::split(pin.base, bytes, bitmap, indices, most)))
    }
    /// Cuts the bytes after the bitmap into w1, ct and the proof; `most` bounds the words of a proof in the class.
    fn split(pin: Pin, bytes: &'a [u8], bitmap: &'a [u8], indices: Vec<usize>, most: usize) -> Self {
        let clear = if pin.form == Form::Half { indices.len() * W1_BYTES } else { 0 };
        // Address comes before Proof among the refusals, so a missing part reads as empty here and fails later.
        let (w1, rest) = cut(&bytes[bitmap.len()..], clear);
        let (ct, rest) = cut(rest, primes::ct_bytes(&pin));
        let (long, mut proof) = (rest.len() / 8 > most, Vec::new());
        if !long {
            put_words(&mut proof, rest)
        }
        Self { pin, indices, bitmap, w1: w1.as_chunks().0, ct, long, proof }
    }
}
/// Joins the bitmap, the w1 encodings, ct and the proof's words into the bytes of an object.
pub fn join(bitmap: &[u8], w1: &[[u8; W1_BYTES]], ct: &[u8], proof: &[u64]) -> Vec<u8> {
    let mut o = [bitmap, w1.as_flattened(), ct].concat();
    o.extend(proof.iter().flat_map(|w| w.to_le_bytes()));
    o
}
