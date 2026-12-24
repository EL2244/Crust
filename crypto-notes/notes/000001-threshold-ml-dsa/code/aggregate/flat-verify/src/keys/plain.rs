//! The keys of a list, one after another.
use super::Key;
use super::address;
use crate::Refused;
use crate::matrix::Matrix;
use crate::mldsa::KEY_BYTES;
use crate::mldsa::expand_key;
#[cfg(feature = "threads")]
use crate::run::Checked;
use crate::run::Runner;
use alloc::boxed::Box;
use alloc::vec::Vec;
use standard::hash::tr;

/// One key. It has no rows if ExpandA passes its bound on draws.
fn key(pk: &[u8; KEY_BYTES]) -> Box<Key> {
    let tr = tr(pk);
    Box::new(match expand_key(pk) {
        Some((a, t)) => Key::pack(&a, &t, tr, &Matrix::of(address(&tr))),
        None => Key { rows: Vec::new(), matrix: Vec::new(), tr },
    })
}
fn expanded(keys: &[Box<Key>]) -> bool {
    for i in 0..keys.len() {
        if keys[i].rows.is_empty() {
            return false;
        }
    }
    true
}
/// The keys of a list in index order. It refuses Unsupported only if ExpandA passes its bound on draws for a key.
#[expect(clippy::vec_box, reason = "Held keeps these boxes")]
pub(crate) fn expand(list: &[[u8; KEY_BYTES]], run: &impl Runner) -> Result<Vec<Box<Key>>, Refused> {
    let keys = spread!(&Checked(run), list.len(), |i| key(&list[i]));
    if expanded(&keys) { Ok(keys) } else { Err(Refused::Unsupported) }
}
