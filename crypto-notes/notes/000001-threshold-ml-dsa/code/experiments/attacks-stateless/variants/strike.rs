//! One armed fault. The low byte holds its kind, the next byte the strikes that are left, and the rest a place.
use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// The armed fault.
pub static FAULT: AtomicU64 = AtomicU64::new(0);

/// The place of the armed fault, if it has this kind and a strike left, which this call uses up.
pub fn strikes(kind: u64) -> Option<usize> {
    let f = FAULT.load(Relaxed);
    let hits = f & 255 == kind && f >> 8 & 255 > 0;
    if hits {
        FAULT.store(f - 256, Relaxed);
    }
    hits.then_some((f >> 16) as usize)
}

/// Whether a fault of this kind is armed, whatever strikes are left.
pub fn armed(kind: u64) -> bool {
    FAULT.load(Relaxed) & 255 == kind
}
