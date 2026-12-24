//! The host's default policy (Section 14). It needs no memory: the last try and the locks are caches.
use crate::net::Net;

#[derive(PartialEq, Eq, Debug)]
pub enum Next {
    Resend,
    ProveAt(u64),
}

/// The anchor at a fixed depth below the tip of a chain of n blocks.
pub fn anchor_at(n: u64, depth: u64) -> u64 {
    n.saturating_sub(depth)
}

/// `last`: the anchor of the last version, and whether it is still on the chain. A lost anchor does not change the epoch early.
pub fn next(net: &Net, n: u64, depth: u64, last: Option<(u64, bool)>, raise: bool) -> Next {
    let Some((a, on_chain)) = last else { return Next::ProveAt(anchor_at(n, depth)) };
    let (e, live) = (net.ep(a), n <= net.exp(net.ep(a)));
    match (live, on_chain, raise) {
        (true, true, false) => Next::Resend,
        (true, true, true) => Next::ProveAt(a),
        (true, false, _) => Next::ProveAt(anchor_at(n, depth).min((e + 1) * net.epoch_len() + net.p.lag)),
        _ => Next::ProveAt(anchor_at(n, depth)),
    }
}

/// A first version has an epoch below e_max, and later ones at most that of the first plus 1.
pub fn may_prove(e_max: u64, e: u64, first: Option<u64>) -> bool {
    first.map_or(e < e_max, |e0| e <= e0 + 1)
}

/// A new plan repeats no nullifier of a version of epoch e.
pub fn unlinked(net: &Net, n: u64, depth: u64, e: u64) -> bool {
    e + 2 <= net.ep(anchor_at(n, depth))
}

/// A new plan for the same payment is safe once the old approval has lapsed, or if it spends one of the same inputs.
pub fn may_replan<T: PartialEq>(net: &Net, n: u64, e_max: u64, old: &[T], new: &[T]) -> bool {
    net.exp(e_max) < n || old.iter().any(|x| new.contains(x))
}

/// Without the user: the tip is at most 30 minutes old, and the last try at most 40 blocks.
pub fn unattended(now: u64, tip_time: u64, n: u64, tried: Option<u64>) -> bool {
    now <= tip_time + 1800 && tried.is_some_and(|t| n <= t + 40)
}
