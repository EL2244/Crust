//! The rules in a second form, which is not translated. `slack` spoils the cap on carried keys for a control.

use crate::rules::{Change, Id, Item, MIN_MEMBERS, Members, Params, Recorded, State, Term};
use bytes::Bytes;
use chain_core::committee::{Committee, MAX_MEMBERS, Member, faults, quorum};
use chain_core::ext::verify;
use chain_core::header::{Header, epoch, follows, is_last};
use chain_core::vote::{self, message};
use chain_core::{Digest, hash, list};
use chain_scheme::VoteKey;
use commonware_utils::ordered::Map;
use std::sync::Arc;

const CHANGE_TAG: u8 = 1;
const SCOPE_TAG: u8 = 3;

pub fn valid(this: &Params) -> bool {
    (1..this.length).contains(&this.quiet)
        && (this.extra > 0 || !this.distinct)
        && this.max_items > 0
        && (MIN_MEMBERS..=MAX_MEMBERS).contains(&this.max_members)
}

pub fn digest<P: Id>(this: &Change<P>) -> Digest {
    let mut data = vec![CHANGE_TAG];
    data.extend_from_slice(&this.sequence.to_be_bytes());
    for (id, key) in this.names.iter_pairs() {
        data.extend_from_slice(&hash::identity(id.as_ref()));
        match key {
            Some(key) => {
                data.push(1);
                data.extend_from_slice(key.bytes());
            }
            None => data.push(0),
        }
    }
    hash::data(&data)
}

pub fn committee<P: Id>(params: &Params, members: &Members<P>) -> Option<Committee> {
    if members.len() < MIN_MEMBERS || members.len() > params.max_members {
        return None;
    }
    let entry = |(id, key): (&P, &VoteKey)| Member { id: hash::identity(id.as_ref()), key: *key.bytes() };
    Committee::new(members.iter_pairs().map(entry).collect())
}

/// The address of a key: the first 8 bytes of its hash in FIPS 204.
fn address(key: &VoteKey) -> [u8; 8] {
    let tr = mldsa::hash::tr(key.bytes());
    core::array::from_fn(|i| tr[i])
}

pub fn scope<P: Id>(this: &Recorded<P>, domain: &Digest) -> Digest {
    hash::data(&[&[SCOPE_TAG][..], domain, &this.digest].concat())
}

pub fn ripe<P: Id>(this: &Recorded<P>) -> bool {
    this.change.names.values().iter().zip(&this.ready).all(|(key, ready)| key.is_none() || *ready)
}

pub fn admits<P: Id>(this: &State<P>, params: &Params, change: &Change<P>) -> bool {
    let names = &change.names;
    names.len() >= MIN_MEMBERS
        && names.len() <= params.max_members
        && this.change.as_ref().is_none_or(|recorded| change.sequence > recorded.change.sequence)
        && names.iter_pairs().all(|(id, key)| key.is_some() || this.term.members.position(id).is_some())
}

pub fn clashes<P: Id>(this: &State<P>, params: &Params, item: &Item<P>) -> bool {
    let counts = params.labelled || params.addressed;
    let (sitting, change) = (&this.term.members, this.change.as_ref().filter(|_| counts));
    let named = match item {
        Item::Post { index, key, .. } if counts => sitting.get(*index as usize).zip(Some(key)),
        Item::Ready { position, .. } => change.and_then(|recorded| {
            let (names, i) = (&recorded.change.names, *position as usize);
            names.get(i).zip(names.value(i)?.as_ref())
        }),
        _ => None,
    };
    let Some((name, key)) = named else { return false };
    let posts = if matches!(item, Item::Post { .. }) { &this.posts[..] } else { &[] };
    let posted = sitting.iter().zip(posts).filter_map(|(id, post)| Some((id, post.as_ref()?)));
    let marked = change.into_iter().flat_map(|recorded| {
        let listed = recorded.change.names.iter_pairs().zip(&recorded.ready);
        listed.filter_map(|((id, key), ready)| Some((id, key.as_ref().filter(|_| *ready)?)))
    });
    let wanted = address(key);
    sitting.iter_pairs().chain(posted).chain(marked).any(|(id, other)| id != name && address(other) == wanted)
}

pub fn repeats<P: Id>(this: &State<P>, params: &Params, item: &Item<P>) -> bool {
    let (sitting, change) = (&this.term.members, this.change.as_ref());
    let (name, extra, posts) = match item {
        Item::Post { index, extra, .. } => (sitting.get(*index as usize), extra, &this.extras[..]),
        Item::Ready { position, extra, .. } => {
            (change.and_then(|recorded| recorded.change.names.get(*position as usize)), extra, &[][..])
        }
        Item::Change { .. } => return false,
    };
    let marked = change.into_iter().flat_map(|recorded| recorded.change.names.iter().zip(&recorded.extras));
    let mut others = sitting.iter().zip(&this.term.extras).chain(sitting.iter().zip(posts)).chain(marked);
    params.distinct && others.any(|(id, other)| Some(id) != name && other == extra)
}

pub fn apply<P: Id>(this: &mut State<P>, params: &Params, item: &Item<P>) -> bool {
    if clashes(this, params, item) || repeats(this, params, item) {
        return false;
    }
    let term = &this.term;
    match item {
        Item::Post { index, key, extra, signature, own } => {
            let i = *index as usize;
            let Some(running) = term.members.value(i) else { return false };
            let signed = message(&term.domain, i, &[&vote::post(key.bytes()), &extra[..]].concat());
            let owned = match own {
                Some(own) => params.owned() && verify(key.bytes(), &signed, own.as_ref()),
                None => !params.owned(),
            };
            if this.posts[i].is_some() || !owned || !verify(running.bytes(), &signed, signature.as_ref()) {
                return false;
            }
            (this.posts[i], this.extras[i]) = (Some(key.clone()), extra.clone());
        }
        Item::Ready { position, extra, signature } => {
            let i = *position as usize;
            let Some(recorded) = &mut this.change else { return false };
            let Some(Some(key)) = recorded.change.names.value(i) else { return false };
            let signed = message(&term.domain, i, &[&vote::ready(&recorded.digest), &extra[..]].concat());
            if recorded.ready[i] || !verify(key.bytes(), &signed, signature.as_ref()) {
                return false;
            }
            (recorded.ready[i], recorded.extras[i]) = (true, extra.clone());
            let marked = (params.labelled || params.addressed).then(|| address(key));
            for (post, bytes) in this.posts.iter_mut().zip(&mut this.extras) {
                if post
                    .take_if(|posted| Some(address(posted)) == marked || (params.distinct && bytes == extra))
                    .is_some()
                {
                    *bytes = Bytes::new();
                }
            }
        }
        Item::Change { change, approvals } => {
            if !admits(this, params, change) {
                return false;
            }
            let digest = digest(change);
            let (body, q) = (vote::change(&digest), quorum(term.members.len()));
            if !list::check(&term.committee, &term.domain, &body, q, approvals) {
                return false;
            }
            let ready = vec![false; change.names.len()];
            let extras = vec![Bytes::new(); ready.len()];
            this.change = Some(Recorded { change: Arc::new(change.clone()), digest, ready, extras });
        }
    }
    true
}

pub fn turn<P: Id>(this: &State<P>, params: &Params, ending: u64, slack: usize) -> Option<Members<P>> {
    let sitting = &this.term.members;
    let names = match this.change.as_ref().filter(|recorded| ripe(recorded)) {
        Some(recorded) => recorded.change.names.clone(),
        None if this.due(params, ending) => sitting.map_values(|_, _| None),
        None => return None,
    };
    let mut carried = 0;
    let mut keys = Vec::with_capacity(names.len());
    for (id, listed) in names.iter_pairs() {
        let key = match listed {
            Some(key) => key,
            None => {
                let i = sitting.position(id)?;
                this.posts[i].as_ref().or(sitting.value(i))?
            }
        };
        carried += usize::from(sitting.get_value(id) == Some(key));
        keys.push(key.clone());
    }
    if carried > faults(sitting.len()) + slack {
        return None;
    }
    Map::from_parts(names.into_keys(), keys)
}

pub fn extras_of<P: Id>(this: &State<P>, params: &Params, next: &Members<P>) -> Vec<Bytes> {
    let extra = |(at, id): (usize, &P)| {
        let ripe = this.change.as_ref().filter(|recorded| ripe(recorded));
        if let Some(recorded) = ripe.filter(|r| r.change.names.values()[at].is_some()) {
            return recorded.extras[at].clone();
        }
        let i = this.term.members.position(id).expect("a name with no listed key sits");
        if this.posts[i].is_some() { this.extras[i].clone() } else { this.term.extras[i].clone() }
    };
    if params.extra == 0 { Vec::new() } else { next.iter().enumerate().map(extra).collect() }
}

pub fn step<P: Id>(
    this: &State<P>,
    params: &Params,
    parent: &Header,
    header: &Header,
    items: &[Item<P>],
    named: Option<&Members<P>>,
    extras: &[Bytes],
    slack: usize,
) -> Option<State<P>> {
    if !follows(params.length, parent, header)
        || header.domain != this.term.domain
        || items.len() > params.room(header.height)
        || items.iter().filter(|item| matches!(item, Item::Change { .. })).count() > 1
    {
        return None;
    }
    if is_last(params.length, header.height) {
        return match (turn(this, params, epoch(params.length, header.height), slack), named) {
            (Some(due), Some(named)) if due == *named && extras_of(this, params, &due) == extras => {
                Some(State::fresh(Term::opened(params, header, due)?.with(extras)))
            }
            (None, None) if !header.is_turn() => Some(this.clone()),
            _ => None,
        };
    }
    if named.is_some() {
        return None;
    }
    let mut next = this.clone();
    items.iter().all(|item| apply(&mut next, params, item)).then_some(next)
}
