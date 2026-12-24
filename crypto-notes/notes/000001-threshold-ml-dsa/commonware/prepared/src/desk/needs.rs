//! The streams that a node needs.

use super::{
    Chain,
    heard::{Heard, Seen},
    shelf::{Shelf, stand},
};
use crate::board::{Counted, Entry, Parties, Place, Post, Session, max_part, max_stored, only};
use crate::posts;
use crate::service::Coming;
use crate::streams::{BLOCK, BUNDLE, HEAD, KEYS, Name, SHARD, TABLE, Wanted, get_or};
use std::collections::{BTreeMap, VecDeque};
use varve::{Setup, setup::MAX_PARTIES, wire::Digest};

/// The wanted streams as they are gathered. `fragment` bounds a fragment among n parties of a piece with a bound.
pub(crate) struct Needs<P, F> {
    me: P,
    fragment: F,
    pub wanted: Wanted<P>,
}

impl<P: Clone + Ord, F: Fn(usize, usize) -> usize> Needs<P, F> {
    pub fn new(me: P, fragment: F) -> Self {
        Needs { me, fragment, wanted: BTreeMap::new() }
    }

    /// A stream that is opened for several places takes the lowest order and the largest bound.
    fn one(&mut self, peer: &P, name: Name, order: u64, most: usize) {
        let key = (peer.clone(), name);
        let old = get_or(&self.wanted, &key, (order, most));
        self.wanted.insert(key, (old.0.min(order), old.1.max(most)));
    }

    fn want(&mut self, names: &[P], from: Parties, name: Name, order: u64, most: usize) {
        for i in 0..names.len().min(MAX_PARTIES) {
            if from & only(i as u16 + 1) != 0 && names[i] != self.me {
                self.one(&names[i], name, order, most);
            }
        }
    }

    fn shards(&mut self, names: &[P], from: Parties, piece: Name, order: u64, (n, most): (usize, usize)) {
        let most = (self.fragment)(n, most);
        self.want(names, from, (piece.0 | SHARD, piece.1), order, most);
    }

    /// The table of an epoch, and then its keys, which can be tested only with the table.
    fn root<U>(
        &mut self,
        shelf: &Shelf<P>,
        (epoch, coming): (u64, &Coming<P>),
        ready: bool,
        read: &BTreeMap<Digest, U>,
    ) {
        let setup: &Setup = &coming.setup;
        let Some(root) = (if ready { coming.roots.keys } else { coming.roots.table }) else { return };
        let (kind, most) = if ready {
            (KEYS, posts::max_keys(setup))
        } else {
            (TABLE, max_stored(setup, coming.roots.size))
        };
        if !shelf.holds(&(kind, root)) && !read.contains_key(&root) {
            self.shards(&coming.names, Parties::MAX, (kind, root), epoch, (setup.n, most));
        }
    }

    /// Named tables and keys come from all members that they serve. `ready` holds the epochs whose tables are in
    /// use, and `read` the roots of tables that are read.
    pub fn roots<T, U>(
        &mut self,
        shelf: &Shelf<P>,
        chain: &Chain<P>,
        ready: &BTreeMap<u64, T>,
        read: &BTreeMap<Digest, U>,
    ) {
        for (epoch, coming) in chain.named.iter() {
            self.root(shelf, (*epoch, coming), ready.contains_key(epoch), read);
        }
    }

    fn block(&mut self, voters: &[P], view: u64, digest: Digest, seen: &Seen) {
        for (k, size) in seen.voters.iter() {
            self.shards(voters, only(*k), (BLOCK, digest), !view, (voters.len(), *size as usize));
        }
    }

    /// A lacked block comes from those who announced it, the newest view first.
    pub fn blocks(&mut self, chain: &Chain<P>, heard: &Heard<P>) {
        let voters: &[P] = &chain.voters;
        for (key, seen) in heard.seen.iter() {
            if seen.lacked() {
                self.block(voters, key.0, key.1.1, seen);
            }
        }
    }

    /// What is missing of a post comes whole from its maker, and in fragments from these.
    fn post(
        &mut self,
        (shelf, names, setup): (&Shelf<P>, &[P], &Setup),
        (me, round, j): (u16, u16, u16),
        post: &Post,
        (heads, parts): (Parties, Parties),
    ) {
        let Err(Some(name)) = shelf.part(setup, post, me) else { return };
        let (most, holders) =
            if name.0 == HEAD { (post.size as usize, heads) } else { (max_part(setup, post.step), parts) };
        self.want(names, only(j), name, u64::from(round), most);
        if holders != 0 {
            self.shards(names, holders, name, u64::from(round), (setup.n, most));
        }
    }

    fn counted(
        &mut self,
        (shelf, names, setup): (&Shelf<P>, &[P], &Setup),
        (me, round): (u16, u16),
        counted: &[Option<Place>],
    ) {
        for i in 0..counted.len() {
            if let Some(at) = &counted[i] {
                let parts = if at.owed & only(me) != 0 { at.bundles } else { 0 };
                self.post((shelf, names, setup), (me, round, i as u16 + 1), &at.post, (at.heads, parts));
            }
        }
    }

    fn closed(
        &mut self,
        (shelf, names, setup): (&Shelf<P>, &[P], &Setup),
        (me, working): (u16, u16),
        closed: &VecDeque<(u16, Counted)>,
    ) {
        for i in 0..closed.len() {
            if closed[i].0 >= working {
                self.counted((shelf, names, setup), (me, closed[i].0), &closed[i].1);
            }
        }
    }

    fn running(
        &mut self,
        (shelf, names, setup): (&Shelf<P>, &[P], &Setup),
        (me, round, stand): (u16, u16, bool),
        posts: &[Option<Place>],
    ) {
        for i in 0..posts.len() {
            if let Some(at) = &posts[i] {
                let heads = if stand { at.heads } else { 0 };
                self.post((shelf, names, setup), (me, round, i as u16 + 1), &at.post, (heads, 0));
            }
        }
    }

    fn pooled(&mut self, (shelf, names, setup): (&Shelf<P>, &[P], &Setup), me: u16, pool: &[Entry]) {
        for i in 0..pool.len() {
            if let Entry::Post { round, sender, post, .. } = &pool[i] {
                self.post((shelf, names, setup), (me, *round, *sender), post, (0, 0));
            }
        }
    }

    fn bundle(&mut self, (shelf, names): (&Shelf<P>, &[P]), round: u16, j: u16, size: u32, digest: Digest) {
        if !shelf.holds(&(BUNDLE, digest)) {
            self.want(names, only(j), (BUNDLE, digest), u64::from(round), size as usize);
        }
    }

    fn shown(&mut self, (shelf, names): (&Shelf<P>, &[P]), round: u16, posts: &[Option<Place>]) {
        for i in 0..posts.len() {
            if let Some(at) = &posts[i]
                && let Some((size, digest)) = at.show
            {
                self.bundle((shelf, names), round, i as u16 + 1, size, digest);
            }
        }
    }

    fn offered(&mut self, (shelf, names): (&Shelf<P>, &[P]), session: &Session, pool: &[Entry]) {
        for i in 0..pool.len() {
            if let Entry::Show { sender, size, digest, .. } = &pool[i]
                && session.admits(&pool[i])
            {
                self.bundle((shelf, names), session.round, *sender, *size, *digest);
            }
        }
    }

    /// The data of the session, for a participant that is at work in the round `working`, if any.
    pub fn session(
        &mut self,
        (shelf, names, session): (&Shelf<P>, &[P], &Session),
        (me, working): (u16, Option<u16>),
        closed: &VecDeque<(u16, Counted)>,
        pool: &[Entry],
    ) {
        if !session.listed(me) {
            return;
        }
        let setup: &Setup = &session.setup;
        if let Some(working) = working {
            self.closed((shelf, names, setup), (me, working), closed);
        }
        self.running((shelf, names, setup), (me, session.round, stand(session.stage)), &session.posts);
        self.pooled((shelf, names, setup), me, pool);
        self.shown((shelf, names), session.round, &session.posts);
        self.offered((shelf, names), session, pool);
    }
}
