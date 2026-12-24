//! The bytes that the linker placed for an assembly routine, against their record.

#![allow(unsafe_code, reason = "the bytes of a routine in the text section")]

use crate::testkit::oracle::{Digest, Sha256};
use std::string::String;
use std::vec::Vec;

/// More than the length of each routine, and less than the text section of a test binary.
const LONGEST: usize = 16384;

/// The architecture's name in the records.
const ARCH: &str = if cfg!(target_arch = "aarch64") { "aarch64" } else { "x86_64" };

/// The landing pad that precedes the recorded bytes. On x86-64 it is among them.
const PAD: &[u8] = if cfg!(target_arch = "aarch64") { &[0x5f, 0x24, 0x03, 0xd5] } else { &[] };

/// Asserts that the bytes that the linker placed for `routines` are those of their records in
/// `kernels.toml`, and that they are the routines of this architecture whose symbols `ours`
/// picks.
///
/// # Safety
///
/// Each address is the start of a routine in the text section of this binary.
pub(crate) unsafe fn assert_linked_bytes(routines: &[(&str, *const ())], ours: fn(&str) -> bool) {
    const RECORDS: &str = include_str!("../../../lean/kernels.toml");
    fn field<'a>(entry: &'a str, name: &str) -> &'a str {
        entry
            .lines()
            .find_map(|l| l.strip_prefix(name)?.strip_prefix(" = "))
            .expect("a field of the record")
            .trim_matches('"')
    }
    let recorded: Vec<_> = RECORDS
        .split("[[kernel]]")
        .skip(1)
        .filter(|e| field(e, "arch") == ARCH && ours(field(e, "symbol")))
        .collect();
    assert_eq!(recorded.len(), routines.len(), "a routine without its record, or the reverse");
    for &(symbol, address) in routines {
        let entry = recorded.iter().find(|e| field(e, "symbol") == symbol).expect("a record");
        let len: usize = field(entry, "len").parse().expect("a length");
        assert!(len < LONGEST, "{symbol}");
        // SAFETY: `address` is the start of a routine in the text section (the caller's contract),
        // whose bytes are initialized and never written. `len` is the recorded length, checked above
        // to be below `LONGEST`, which is less than the text section of a test binary, so the slice
        // stays inside that section.
        let code = unsafe { core::slice::from_raw_parts(address.cast::<u8>(), PAD.len() + len) };
        let code = code.strip_prefix(PAD).expect("a landing pad");
        assert!(PAD.is_empty() || code.as_ptr().addr() % 64 == 0, "{symbol}");
        let digest: String =
            Sha256::digest(code).iter().map(|b| std::format!("{b:02x}")).collect();
        assert_eq!(digest, field(entry, "sha256"), "{symbol}");
    }
}
