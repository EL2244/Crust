//! The keys of a list, eight at a time, so that they share their calls of the hash.
use super::Key;
use super::address;
use crate::Refused;
use crate::matrix::Matrix;
use crate::mldsa;
use crate::mldsa::KEY_BYTES;
use crate::run::Checked;
use crate::run::Runner;
use alloc::boxed::Box;
use alloc::vec::Vec;

/// The keys of a list in index order. It refuses Unsupported only if ExpandA passes its bound on draws for a key.
#[expect(clippy::vec_box, reason = "Held keeps these boxes")]
pub(crate) fn expand(list: &[[u8; KEY_BYTES]], run: &impl Runner) -> Result<Vec<Box<Key>>, Refused> {
    let eight = |i: usize| -> Option<Vec<_>> {
        let some = &list[8 * i..list.len().min(8 * i + 8)];
        let hashes = mldsa::key_hashes(some);
        let matrices = Matrix::of_slots(&hashes.iter().map(address).collect::<Vec<_>>());
        let key = |((pk, tr), matrix): ((_, _), Option<Matrix>)| {
            let (a, t) = mldsa::expand_key(pk)?;
            Some(Box::new(Key::pack(&a, &t, tr, &matrix)))
        };
        some.iter().zip(hashes).zip(matrices).map(key).collect()
    };
    let groups = Checked(run).map(list.len().div_ceil(8), eight);
    let groups: Option<Vec<_>> = groups.into_iter().collect();
    let keys = groups.map(|g| g.into_iter().flatten().collect());
    keys.ok_or(Refused::Unsupported)
}
