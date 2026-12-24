//! The pinned classes (aggregate-inner-proof.md, section 1; unregistered-keys.md, section 1): par and the
//! opening's rates and schedule of each class. The builders and the round errors read this table, and nothing
//! is searched.

use super::key_table::KeyTableParams;
use crate::boolean::opening::Schedule;

/// One class of 2^n keys or slots.
pub struct InnerPin {
    /// log2 of the keys or slots.
    pub n: usize,
    /// t, gk, cap and arity_log of par.
    pub key_table: [usize; 4],
    /// The low bits of a slot's word index that are row variables of group 0.
    pub log_row: usize,
    /// log2 of the inverse rates of groups 0 and 1.
    pub(crate) rates: [usize; 2],
    /// The opening's queries, levels and grinding bits.
    pub schedule: Schedule,
}
/// The classes of registered keys, 2^8, 2^10 and 2^12.
pub const REGISTERED: [InnerPin; 3] = [
    InnerPin {
        n: 8,
        key_table: [25, 19, 4, 2],
        log_row: 7,
        rates: [4, 6],
        schedule: Schedule { queries: &[104, 72], levels: &[(3, 6, 72), (4, 8, 52)], pows: &[16, 12, 13] },
    },
    InnerPin {
        n: 10,
        key_table: [34, 17, 5, 2],
        log_row: 7,
        rates: [4, 6],
        schedule: Schedule { queries: &[104, 72], levels: &[(4, 6, 72), (4, 8, 52)], pows: &[16, 12, 14] },
    },
    InnerPin {
        n: 12,
        key_table: [50, 19, 5, 2],
        log_row: 7,
        rates: [4, 6],
        schedule: Schedule { queries: &[104, 72], levels: &[(4, 7, 64), (5, 9, 48)], pows: &[20, 16, 16] },
    },
];
/// The classes of unregistered slots, 2^6, 2^8 and 2^10. A slot has 2^17 words, and par is that of the class
/// of registered keys with the same n where there is one.
#[cfg(not(feature = "module"))]
pub(crate) const ANY: [InnerPin; 3] = [
    InnerPin {
        n: 6,
        key_table: [20, 19, 4, 2],
        log_row: 10,
        rates: [4, 6],
        schedule: Schedule { queries: &[104, 72], levels: &[(4, 6, 72), (4, 8, 52)], pows: &[16, 12, 13] },
    },
    InnerPin {
        log_row: 10,
        rates: [4, 6],
        schedule: Schedule { queries: &[104, 72], levels: &[(5, 6, 72), (4, 8, 52)], pows: &[18, 14, 14] },
        ..REGISTERED[0]
    },
    InnerPin {
        log_row: 10,
        rates: [4, 6],
        schedule: Schedule { queries: &[104, 72], levels: &[(5, 7, 64), (5, 10, 44)], pows: &[23, 17, 17] },
        ..REGISTERED[1]
    },
];
/// The class of 2^n unregistered slots.
#[cfg(not(feature = "module"))]
pub fn any(n: usize) -> &'static InnerPin {
    ANY.iter().find(|p| p.n == n).expect("a class of 2^6, 2^8 or 2^10 slots")
}
/// The class of 2^n registered keys.
pub fn registered(n: usize) -> &'static InnerPin {
    REGISTERED.iter().find(|p| p.n == n).expect("a class of 2^8, 2^10 or 2^12 keys")
}
impl InnerPin {
    /// par of the class, at 512 cosets, arity 4 and level 1.
    pub fn par(&self) -> KeyTableParams {
        let [queries, grind, cap_log, arity_log] = self.key_table;
        KeyTableParams {
            log_keys: self.n,
            cosets: 512,
            queries,
            grind: grind as u32,
            cap_log,
            arity_log,
            level: 1,
            keyless: false,
        }
    }
}
