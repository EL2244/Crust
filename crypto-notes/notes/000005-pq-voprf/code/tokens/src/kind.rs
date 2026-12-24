//! The token types.

use sylvanite_core::params::{HW, REF_LEN};
use alloc::vec::Vec;
use sylvanite_core::suites;

/// A token type; lengths in bytes.
#[derive(Clone, Copy, Debug)]
pub struct Kind {
    pub value: u16,
    /// Tokens per request.
    pub outputs: usize,
    /// Whether tokens carry extensions.
    pub tagged: bool,
    pub key_len: usize,
    pub max_public_key: usize,
    pub min_request: usize,
    pub max_request: usize,
    pub response: usize,
}

const fn k(value: u16, key_len: usize, max_public_key: usize, min_request: usize, max_request: usize, response: usize) -> Kind {
    let outputs = if value & 15 == 5 { 31 } else { 1 };
    Kind { value, outputs, tagged: value & 15 == 4, key_len, max_public_key, min_request, max_request, response }
}

/// 0x5300 plus the suite's id. Unregistered values.
pub fn kind(value: u16) -> Option<Kind> {
    match value {
        0x5303 => Some(k(value, REF_LEN, 423178, 50816, 69632, 139)),
        0x5304 => Some(k(value, REF_LEN, 665402, 57344, 76944, 139)),
        0x5305 => Some(k(value, REF_LEN, 720914, 170224, 191392, 2629)),
        _ => None,
    }
}

/// The digest of the constants of the type's suite.
pub fn parameters(value: u16) -> [u64; HW] {
    match value & 15 {
        3 => suites::V192.pd,
        4 => suites::V192T.pd,
        _ => suites::B192.pd,
    }
}

/// The longest request of any type, extensions included.
pub const LONGEST_REQUEST: usize = 7 + 191392;
/// The most requests in one generic batch.
pub const MAX_BATCH: usize = 16;

pub const SINGLE: u8 = 0;
pub const AMORTIZED: u8 = 1;
pub const GENERIC: u8 = 2;

/// The form of a request that is not in a generic batch.
pub fn form(k: &Kind) -> u8 {
    if k.outputs > 1 { AMORTIZED } else { SINGLE }
}

pub fn request_media(form: u8) -> Vec<u8> {
    match form {
        0 => b"application/private-token-request".to_vec(),
        1 => b"application/private-token-amortized-batch-request".to_vec(),
        _ => b"application/private-token-generic-batch-request".to_vec(),
    }
}

pub fn response_media(form: u8) -> Vec<u8> {
    match form {
        0 => b"application/private-token-response".to_vec(),
        1 => b"application/private-token-amortized-batch-response".to_vec(),
        _ => b"application/private-token-generic-batch-response".to_vec(),
    }
}
