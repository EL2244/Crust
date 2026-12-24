//! The library's codec of side certificates, as the plain rules call it.

use crate::fields::Certificate;
use commonware_codec::{Copying, Encode, EncodeSize, Read};

/// The certificate among n members with which the bytes begin, and its length.
pub(crate) fn first(n: usize, bytes: &[u8]) -> Option<(Certificate, usize)> {
    let side = Certificate::read_cfg(&mut Copying(bytes), &n).ok()?;
    let size = side.encode_size();
    Some((side, size))
}

pub(crate) fn encoded(side: &Certificate) -> Vec<u8> {
    side.encode().to_vec()
}
