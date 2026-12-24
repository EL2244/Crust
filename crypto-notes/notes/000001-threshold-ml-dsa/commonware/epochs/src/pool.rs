//! Items that wait for a block: which are taken from peers, kept, and put into a proposal.

use crate::rules::{Id, Item, Params, State, names};
use chain_core::{Digest, bytes::same};

/// Whether the place that `item` would fill is free. No signature is read.
pub(crate) fn open<P: Id>(params: &Params, state: &State<P>, item: &Item<P>) -> bool {
    if state.clashes(params, item) || state.repeats(params, item) {
        return false;
    }
    match item {
        Item::Post { index, .. } => {
            let i = *index as usize;
            i < state.posts.len() && state.posts[i].is_none()
        }
        Item::Ready { position, .. } => match &state.change {
            Some(recorded) => {
                (*position as usize) < recorded.ready.len() && !recorded.ready[*position as usize]
            }
            None => false,
        },
        Item::Change { change, .. } => state.admits(params, change),
    }
}

/// Whether these bytes are the scope of a ready mark on the recorded change.
fn of_change<P: Id>(state: &State<P>, scope: &[u8]) -> bool {
    match &state.change {
        Some(recorded) => same(scope, &recorded.scope(&state.term.domain)),
        None => false,
    }
}

/// Whether these bytes are the domain of the term, or the scope of a ready mark in it.
pub(crate) fn in_scope<P: Id>(state: &State<P>, scope: &[u8]) -> bool {
    same(scope, &state.term.domain) || of_change(state, scope)
}

/// Whether the name at this place is `from`.
fn sits<P: Id>(ids: &[P], at: u32, from: &P) -> bool {
    (at as usize) < ids.len() && ids[at as usize] == *from
}

/// Whether an item from a peer bears its scope. Posts and marks count only from their signer.
pub(crate) fn fits<P: Id>(state: &State<P>, from: &P, scope: &Digest, item: &Item<P>) -> bool {
    match item {
        Item::Post { index, .. } => {
            *scope == state.term.domain && sits(names(&state.term.members), *index, from)
        }
        Item::Ready { position, .. } => match &state.change {
            Some(recorded) => of_change(state, scope) && sits(names(&recorded.change.names), *position, from),
            None => false,
        },
        Item::Change { .. } => *scope == state.term.domain,
    }
}

/// Whether `held` is an item for the same place, or a change with at least that number.
fn covers<P>(held: &Item<P>, item: &Item<P>) -> bool {
    match (held, item) {
        (Item::Post { index: a, .. }, Item::Post { index: b, .. }) => *a == *b,
        (Item::Ready { position: a, .. }, Item::Ready { position: b, .. }) => *a == *b,
        (Item::Change { change: a, .. }, Item::Change { change: b, .. }) => a.sequence >= b.sequence,
        _ => false,
    }
}

/// Whether the pool holds an item for the same place, or a change with at least that number.
pub(crate) fn holds<P>(pool: &[Item<P>], item: &Item<P>) -> bool {
    let mut found = false;
    for at in 0..pool.len() {
        found = found || covers(&pool[at], item);
    }
    found
}

/// The kinds of item.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Post,
    Ready,
    Change,
}

fn kind<P>(item: &Item<P>) -> Kind {
    match item {
        Item::Post { .. } => Kind::Post,
        Item::Ready { .. } => Kind::Ready,
        Item::Change { .. } => Kind::Change,
    }
}

/// The items of other kinds.
fn without<P: Id>(pool: &[Item<P>], dropped: Kind) -> Vec<Item<P>> {
    let mut kept = Vec::new();
    for at in 0..pool.len() {
        if kind(&pool[at]) != dropped {
            kept.push(pool[at].clone());
        }
    }
    kept
}

/// Adds a valid item. A change replaces a waiting one.
pub(crate) fn offer<P: Id>(pool: &mut Vec<Item<P>>, item: Item<P>) {
    if kind(&item) == Kind::Change {
        *pool = without(pool, Kind::Change);
    }
    pool.push(item);
}

/// Drops the ready marks, which belong to one change.
pub(crate) fn drop_marks<P: Id>(pool: &mut Vec<Item<P>>) {
    *pool = without(pool, Kind::Ready);
}

/// Drops the items that can no longer count after a final block, which are all at a turn.
pub(crate) fn prune<P: Id>(pool: &mut Vec<Item<P>>, params: &Params, state: &State<P>, turn: bool) {
    let mut kept = Vec::new();
    for at in 0..pool.len() {
        if !turn && open(params, state, &pool[at]) {
            kept.push(pool[at].clone());
        }
    }
    *pool = kept;
}

/// The items that a leader puts into the block at this height, in order. The state takes them in.
pub(crate) fn fill<P: Id>(
    params: &Params,
    state: &mut State<P>,
    height: u64,
    pool: &[Item<P>],
) -> Vec<Item<P>> {
    let (room, mut items) = (params.room(height), Vec::new());
    for at in 0..pool.len() {
        if items.len() < room && state.apply(params, &pool[at]) {
            items.push(pool[at].clone());
        }
    }
    items
}

/// Whether a node keeps an item of its own: while its scope lasts, and a change while it may still count.
pub(crate) fn stays<P: Id>(params: &Params, state: &State<P>, scope: &Digest, item: &Item<P>) -> bool {
    (kind(item) != Kind::Change || open(params, state, item)) && in_scope(state, scope)
}

/// Whether a turn is near, so that members draw and post their next keys.
pub(crate) fn near<P: Id>(params: &Params, state: &State<P>, epoch: u64) -> bool {
    state.change.is_some() || state.due(params, epoch)
}

/// The place at which the recorded change lists a key for this name that is not yet marked ready.
pub(crate) fn unmarked<P: Id>(state: &State<P>, me: &P) -> Option<usize> {
    let recorded = state.change.as_ref()?;
    let at = recorded.change.names.position(me)?;
    if !recorded.ready[at] && recorded.change.names.values()[at].is_some() { Some(at) } else { None }
}
