//! Parsing of bytes that come from a peer or a disk.

use tf_core::{BitMatrix, Gf128, ct};
use tf_net::{Error, Result};

/// The error for any encoding that does not parse.
pub(crate) const MALFORMED: Error = Error::Abort("malformed encoding");

/// A cursor that fails, instead of panicking, when the input runs out.
pub(crate) struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self(bytes)
    }

    pub fn bytes(&mut self, length: usize) -> Result<&'a [u8]> {
        self.0.split_off(..length).ok_or(MALFORMED)
    }

    pub fn array<const N: usize>(&mut self) -> Result<[u8; N]> {
        self.bytes(N)?.try_into().map_err(|_| MALFORMED)
    }

    pub fn byte(&mut self) -> Result<u8> {
        self.array().map(|[byte]| byte)
    }

    pub fn element(&mut self) -> Result<Gf128> {
        self.array().map(Gf128::from_bytes)
    }

    pub fn elements(&mut self, count: usize) -> Result<Vec<Gf128>> {
        (0..count).map(|_| self.element()).collect()
    }

    pub fn element_array<const N: usize>(&mut self) -> Result<[Gf128; N]> {
        let (blocks, _) = self.bytes(16 * N)?.as_chunks();
        Ok(std::array::from_fn(|i| Gf128::from_bytes(blocks[i])))
    }

    pub fn matrix(&mut self, rows: usize, lanes: usize) -> Result<BitMatrix> {
        self.bytes(rows * lanes.div_ceil(8)).map(|bytes| BitMatrix::from_bytes(rows, lanes, bytes))
    }

    /// The rest of the input, which must be a whole number of elements.
    pub fn remaining_elements(mut self) -> Result<Vec<Gf128>> {
        self.elements(self.0.len().div_ceil(16))
    }

    /// Fails unless the whole input has been read.
    pub fn finish(self) -> Result<()> {
        if self.0.is_empty() { Ok(()) } else { Err(MALFORMED) }
    }
}

/// The concatenated encodings of `elements`.
pub(crate) fn encode(elements: &[Gf128]) -> Vec<u8> {
    elements.iter().flat_map(|element| element.to_bytes()).collect()
}

/// The rows of an `N` by 128 matrix, which is wiped.
pub(crate) fn take_rows<const N: usize>(mut matrix: BitMatrix) -> [Gf128; N] {
    assert_eq!((matrix.rows(), matrix.lanes()), (N, 128));
    let rows =
        Reader::new(tf_core::bits::bytes(matrix.words())).element_array().expect("shape checked above");
    ct::wipe(matrix.words_mut());
    rows
}

/// Bytes that are wiped when dropped.
#[derive(Clone)]
pub struct SecretBytes(pub(crate) Vec<u8>);

tf_core::spare!(SecretBytes { 0 });

impl From<Vec<u8>> for SecretBytes {
    fn from(bytes: Vec<u8>) -> Self {
        Self(bytes)
    }
}

impl std::ops::Deref for SecretBytes {
    type Target = [u8];
    fn deref(&self) -> &[u8] {
        &self.0
    }
}

impl std::ops::DerefMut for SecretBytes {
    fn deref_mut(&mut self) -> &mut [u8] {
        &mut self.0
    }
}

impl Drop for SecretBytes {
    fn drop(&mut self) {
        ct::wipe(&mut self.0);
    }
}
