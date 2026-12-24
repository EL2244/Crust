//! Two helpers on bytes for key generation and its engine: a builder of the injective codes that oracle calls read
//! (the forms of [crate::code]), and a reader that refuses to read past the end.
use crate::Abort;
use crate::code;
use crate::link;
use crate::oracle::{Key, View};

/// Room that a code has from the start, more than any code with a secret key, part or contribution takes, so that no
/// block with such a value is freed as the code grows.
const ROOM: usize = 256;

/// An injective code of the inputs of one call: fields of fixed size, and strings with their lengths.
pub struct Code {
    /// The bytes so far.
    pub bytes: Vec<u8>,
}

impl Code {
    /// An empty code.
    pub fn new() -> Code {
        Code { bytes: Vec::with_capacity(ROOM) }
    }

    /// An empty code with room for n bytes, for a long code that holds secrets.
    pub fn with_room(n: usize) -> Code {
        Code { bytes: Vec::with_capacity(n) }
    }

    /// Appends a number of four bytes, little endian.
    pub fn number(mut self, x: u32) -> Code {
        code::number(&mut self.bytes, x);
        self
    }

    /// Appends a field of fixed size.
    pub fn fixed(mut self, data: &[u8]) -> Code {
        code::fixed(&mut self.bytes, data);
        self
    }

    /// Appends a string with its length of eight bytes.
    pub fn string(mut self, data: &[u8]) -> Code {
        code::string(&mut self.bytes, data);
        self
    }
}

impl Default for Code {
    fn default() -> Code {
        Code::new()
    }
}

/// A reader of bytes that refuses to read past the end.
pub struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Reader<'a> {
    /// A reader from the start.
    pub fn new(bytes: &'a [u8]) -> Reader<'a> {
        Reader { bytes, at: 0 }
    }

    /// The next n bytes.
    pub fn take(&mut self, n: usize) -> Result<&'a [u8], Abort> {
        link::read(self.bytes, &mut self.at, n)
    }

    /// One byte.
    pub fn byte(&mut self) -> Result<u8, Abort> {
        link::read_byte(self.bytes, &mut self.at)
    }

    /// A number of four bytes, little endian.
    pub fn number(&mut self) -> Result<u32, Abort> {
        link::read_u32(self.bytes, &mut self.at)
    }

    /// A string with its length of four bytes, at most cap bytes long.
    pub fn string(&mut self, cap: usize) -> Result<&'a [u8], Abort> {
        link::read_string(self.bytes, &mut self.at, cap)
    }

    /// A field of 32 bytes.
    pub fn key(&mut self) -> Result<Key, Abort> {
        link::read_key(self.bytes, &mut self.at)
    }

    /// A field of 64 bytes.
    pub fn view(&mut self) -> Result<View, Abort> {
        link::read_view(self.bytes, &mut self.at)
    }

    /// Whether all bytes were read.
    pub fn done(&self) -> bool {
        self.at == self.bytes.len()
    }
}
