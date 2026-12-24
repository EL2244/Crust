//! The calls into common/mldsa that assemble and check a signature (this workspace's own ML-DSA-65), and the check of
//! a key file. Tests add outside verifiers: three under the empty context, else two, and one for a key file.
use crate::fips::{PK_BYTES, SET, SIGNATURE_BYTES};
use crate::hash::Digest;
use crate::key::REPORT_BYTES;
use crate::session::key_file_form;
use mldsa::ring::from_signed;
use mldsa::{MAX_K, MAX_L, Poly, PublicKey};

/// Polynomials from signed values.
fn signed_polys<const M: usize>(x: &[i64], count: usize) -> [Poly; M] {
    let mut out = [[0; 256]; M];
    for r in 0..count {
        for j in 0..256 {
            out[r][j] = from_signed(x[256 * r + j] as i32);
        }
    }
    out
}

/// The signature from the commitment hash, z and w1, if a hint of at most 55 ones reaches w1, z is short, and the
/// stock verifier accepts the result.
pub fn signature(
    key: &[u8; PK_BYTES],
    mu: &[u8; 64],
    c_tilde: &[u8; 48],
    z: &[i64],
    w1: &[i64],
) -> Option<Vec<u8>> {
    let key = PublicKey::expand(SET, key)?;
    let (z, w1) = (signed_polys::<MAX_L>(z, 5), signed_polys::<MAX_K>(w1, 6));
    let mut signature = vec![0; SIGNATURE_BYTES];
    let assembled = key.assemble(c_tilde, &z, &w1, &mut signature);
    if assembled && key.verify_mu(mu, &signature) { Some(signature) } else { None }
}

/// Whether bytes are a key file under this public key and table: a report that names both, and then a signature on
/// the report's form that Verify_internal of FIPS 204 accepts.
pub fn key_file_holds(key: &[u8; PK_BYTES], table: &Digest, file: &[u8]) -> bool {
    if file.len() != REPORT_BYTES + SIGNATURE_BYTES {
        return false;
    }
    let (report, signature) = (&file[..REPORT_BYTES], &file[REPORT_BYTES..]);
    // The public key follows the order, the committee's hash, the handle and the two sizes, and the table's hash
    // follows the key.
    let at = 8 + 64 + 66;
    let (named_key, named_table) = (&report[at..at + PK_BYTES], &report[at + PK_BYTES..at + PK_BYTES + 64]);
    *named_key == key[..]
        && *named_table == table[..]
        && mldsa::verify_internal(SET, key, &key_file_form(report), signature)
}
