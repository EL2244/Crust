//! The 37 rows of each slot of a shard (aggregate-inner-proof.md, section 3).
use crate::register::NP;
use crate::register::mldsa::K;
use crate::register::mldsa::L;
use crate::register::mldsa::N;
use crate::register::mldsa::PK_BYTES;
use crate::register::mldsa::Poly;
use crate::register::mldsa::Q;
use crate::register::mldsa::expand_a_many;
use crate::register::mldsa::intt;
use crate::register::mldsa::pk_decode;
use crate::register::mldsa::shake256;
use alloc::vec::Vec;

/// A slot with no key holds the first 1,952 bytes of SHAKE256 of this label.
const ABSENT_LABEL: &[u8] = b"aggregate/absent-key";
/// Keys expanded at once.
const GROUP: usize = 8;

/// The rows of each key: the entries of A as polynomials, -2^13 t1, and the nibbles of tr.
fn key_rows(keys: &[&[u8; PK_BYTES]], nibble: impl Fn(usize, usize) -> u32) -> Vec<Poly> {
    let (rhos, t1s): (Vec<_>, Vec<_>) = keys.iter().map(|pk| pk_decode(pk)).unzip();
    let mut a = expand_a_many(&rhos);
    a.iter_mut().for_each(intt);
    let mut out = Vec::with_capacity(keys.len() * NP);
    for (i, (a, t1)) in a.as_chunks::<{ K * L }>().0.iter().zip(&t1s).enumerate() {
        out.extend_from_slice(a);
        out.extend(t1.iter().map(|p| p.map(|t| (Q - (t << 13)) % Q)));
        out.push(core::array::from_fn(|u| if u < 128 { nibble(i, u) } else { 0 }));
    }
    out
}

/// Calls put with the rows of each slot. Slots past the keys hold the absent key, with 16 for each nibble.
pub(crate) fn each_index(
    n: usize,
    keys: &[&[u8; PK_BYTES]],
    trs: &[[u8; 64]],
    mut put: impl FnMut(usize, &[u32]),
) {
    for (g, (keys, trs)) in keys.chunks(GROUP).zip(trs.chunks(GROUP)).enumerate() {
        let rows = key_rows(keys, |i, u| (trs[i][u / 2] >> (4 * (u % 2)) & 15) as u32);
        for (i, row) in rows.as_flattened().as_chunks::<{ NP * N }>().0.iter().enumerate() {
            put(g * GROUP + i, row);
        }
    }
    let mut pk = [0; PK_BYTES];
    shake256(&[ABSENT_LABEL], &mut pk);
    let absent = key_rows(&[&pk], |_, _| 16);
    for i in keys.len()..1 << n {
        put(i, absent.as_flattened());
    }
}
