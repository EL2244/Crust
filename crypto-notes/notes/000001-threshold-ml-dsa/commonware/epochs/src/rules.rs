//! The rules of membership: posts, changes, ready marks and turns.
//!
//! The state after a block is a function of the chain. After genesis and after a turn it is given
//! by that block alone. Validators test these rules before they notarize a block.

use crate::ext::{address, identity};
use bytes::Bytes;
use chain_core::bytes::put_u64;
use chain_core::committee::{Committee, MAX_MEMBERS, Member, faults, quorum};
use chain_core::header::{Header, epoch, follows, is_last};
use chain_core::vote::{self, message};
use chain_core::{Digest, ext::verify, hash, list};
use chain_scheme::{Signature, VoteKey};
use commonware_utils::ordered::{Map, Set};
use std::sync::Arc;

/// The fewest members of a committee, so that one may be corrupt.
pub const MIN_MEMBERS: usize = 4;

/// The first byte of the data that a change's digest covers.
const CHANGE_TAG: u8 = 1;
/// The first byte of the data that the inner digest of a body covers.
pub(crate) const REST_TAG: u8 = 2;
/// The first byte of the data that the scope of a ready mark covers.
const SCOPE_TAG: u8 = 3;

/// What names a validator on the network.
pub trait Id: Clone + Ord + AsRef<[u8]> {}
impl<P: Clone + Ord + AsRef<[u8]>> Id for P {}

/// A committee with its identities in full, in ascending order.
pub type Members<P> = Map<P, VoteKey>;

/// The names of a map, in ascending order.
pub(crate) fn names<P, V>(map: &Map<P, V>) -> &[P] {
    map.as_ref()
}

/// The bytes of `head`, then those of `tail`.
fn joined(head: &[u8], tail: &[u8]) -> Vec<u8> {
    let mut out = head.to_vec();
    out.extend_from_slice(tail);
    out
}

/// The constants of a chain. Genesis commits to them.
#[derive(Clone, Copy, Debug)]
pub struct Params {
    /// Heights in an epoch, at least 2.
    pub length: u64,
    /// A term of this many epochs ends in a turn once enough keys are posted. 0 turns this off.
    pub refresh: u64,
    /// The last heights of an epoch that carry no item, from 1 to `length` - 1. The next committee is
    /// known that many blocks ahead.
    pub quiet: u64,
    /// Bytes that go with each vote key for services beside consensus, under the same signature.
    pub extra: usize,
    /// Extra bytes may not repeat under another name. Only a service that cannot bear copies asks for
    /// this, since a copy can then keep an honest post out.
    pub distinct: bool,
    /// Turns carry a label of the next committee's keys, and keys have distinct addresses.
    pub labelled: bool,
    /// Keys have distinct addresses, also with no labels. A service that cannot bear equal keys asks for this.
    pub addressed: bool,
    /// The name of the form of certificates and services, [`crate::Form::NAME`].
    pub form: u32,
    /// The most members of a committee.
    pub max_members: usize,
    /// The most items in a block.
    pub max_items: usize,
    /// The most bytes of the application's payload in a block.
    pub max_payload: usize,
}

impl Params {
    /// Whether keys have distinct addresses.
    pub fn addresses(&self) -> bool {
        self.labelled || self.addressed
    }

    /// Whether a posted key signs its own post: where addresses count, and where bytes go with keys.
    pub fn owned(&self) -> bool {
        self.addresses() || self.extra > 0
    }

    /// Whether the constants are in range.
    pub fn valid(&self) -> bool {
        1 <= self.quiet
            && self.quiet < self.length
            && (self.extra > 0 || !self.distinct)
            && self.max_items > 0
            && MIN_MEMBERS <= self.max_members
            && self.max_members <= MAX_MEMBERS
    }

    /// The most items that the block at `height` may carry.
    pub fn room(&self, height: u64) -> usize {
        if height % self.length + self.quiet >= self.length { 0 } else { self.max_items }
    }
}

/// A change of members: the next committee's identities, each with a key or none. A newcomer must
/// come with a key. A sitting member may, which replaces a key that was lost or stolen.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Change<P> {
    /// A later change of the same term has a higher number.
    pub sequence: u64,
    /// The next members.
    pub names: Map<P, Option<VoteKey>>,
}

impl<P: Id> Change<P> {
    /// The digest that members approve.
    pub fn digest(&self) -> Digest {
        let (ids, keys) = (names(&self.names), self.names.values());
        let mut data = vec![CHANGE_TAG];
        put_u64(&mut data, self.sequence);
        for at in 0..ids.len() {
            put_entry(&mut data, &identity(ids[at].as_ref()), &keys[at]);
        }
        hash::data(&data)
    }
}

/// One entry of a change: the digest of the identity, then the key or the mark of none.
fn put_entry(data: &mut Vec<u8>, id: &Digest, key: &Option<VoteKey>) {
    data.extend_from_slice(id);
    match key {
        Some(key) => {
            data.push(1);
            data.extend_from_slice(key.bytes());
        }
        None => data.push(0),
    }
}

/// What a block may carry about membership.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Item<P> {
    /// A member's key for the next term, signed by its running key.
    Post {
        /// The member's index.
        index: u32,
        /// The next key.
        key: VoteKey,
        /// The bytes that go with it.
        extra: Bytes,
        /// The signature.
        signature: Signature,
        /// The signature of the next key on the same message, where [`Params::owned`] asks for it.
        own: Option<Signature>,
    },
    /// The holder of a key that the recorded change lists shows that it follows the chain.
    Ready {
        /// The place of the key in the change.
        position: u32,
        /// The bytes that go with the key.
        extra: Bytes,
        /// The signature under that key.
        signature: Signature,
    },
    /// A change, with the approvals of a quorum.
    Change {
        /// The change.
        change: Change<P>,
        /// A list of T signatures.
        approvals: Bytes,
    },
}

/// The committee of `members` as a header names it, if its size is allowed.
pub fn committee<P: Id>(params: &Params, members: &Members<P>) -> Option<Committee> {
    let (ids, keys) = (names(members), members.values());
    if ids.len() < MIN_MEMBERS || ids.len() > params.max_members {
        return None;
    }
    let mut seats = Vec::with_capacity(ids.len());
    for at in 0..ids.len() {
        seats.push(Member { id: identity(ids[at].as_ref()), key: *keys[at].bytes() });
    }
    Committee::new(seats)
}

/// A committee in office.
pub struct Term<P> {
    /// The header that named the committee: genesis or a turn.
    pub origin: Header,
    /// The digest of that header.
    pub domain: Digest,
    /// The members.
    pub members: Members<P>,
    /// The members as a client holds them.
    pub committee: Committee,
    /// The first epoch in which the committee votes.
    pub first_epoch: u64,
    /// The bytes that go with each member's key, or nothing if the chain has none.
    pub extras: Vec<Bytes>,
}

impl<P: Id> Term<P> {
    /// The term that `origin` opens, if it names `members`.
    pub fn opened(params: &Params, origin: &Header, members: Members<P>) -> Option<Self> {
        let committee = committee(params, &members)?;
        if committee.digest() != origin.next {
            return None;
        }
        let first_epoch = epoch(params.length, origin.height.checked_add(1)?);
        let (domain, extras) = (origin.digest(), Vec::new());
        Some(Term { origin: origin.clone(), domain, members, committee, first_epoch, extras })
    }

    /// The same term with the bytes that the block of its origin holds.
    pub fn with(self, extras: &[Bytes]) -> Self {
        Term { extras: extras.to_vec(), ..self }
    }
}

/// The change on record.
#[derive(Clone)]
pub struct Recorded<P> {
    /// The change.
    pub change: Arc<Change<P>>,
    /// Its digest.
    pub digest: Digest,
    /// For each place, whether its key is marked ready.
    pub ready: Vec<bool>,
    /// The bytes that came with each mark.
    pub extras: Vec<Bytes>,
}

impl<P: Id> Recorded<P> {
    /// What a ready mark names when it travels: the term and the change. One change can stand in two
    /// terms.
    pub fn scope(&self, domain: &Digest) -> Digest {
        let mut data = vec![SCOPE_TAG];
        data.extend_from_slice(domain);
        data.extend_from_slice(&self.digest);
        hash::data(&data)
    }

    /// Whether each key that the change lists is marked ready.
    pub fn ripe(&self) -> bool {
        all_ready(self.change.names.values(), &self.ready)
    }

    /// Marks the key at place `at` ready, if the change lists one, it is not marked and the signature passes.
    fn mark(&mut self, domain: &Digest, at: usize, extra: &Bytes, signature: &Signature) -> Option<VoteKey> {
        let key = self.change.names.values().get(at)?.clone()?;
        let signed = message(domain, at, &joined(&vote::ready(&self.digest), extra));
        if self.ready[at] || !verify(key.bytes(), &signed, signature.as_ref()) {
            return None;
        }
        self.ready[at] = true;
        self.extras[at] = extra.clone();
        Some(key)
    }
}

/// The address of a key.
pub(crate) type Address = [u8; 8];

/// Whether there is a key, and it has this address.
fn lies_at(key: &Option<VoteKey>, wanted: &Address) -> bool {
    match key {
        Some(key) => address(key.bytes()) == *wanted,
        None => false,
    }
}

/// Whether each place with a key is marked.
fn all_ready(keys: &[Option<VoteKey>], ready: &[bool]) -> bool {
    let mut ripe = true;
    for at in 0..keys.len().min(ready.len()) {
        ripe = ripe && (keys[at].is_none() || ready[at]);
    }
    ripe
}

/// Whether a name other than `name` holds a key with this address.
fn seated<P: Id>(ids: &[P], keys: &[VoteKey], name: &P, wanted: &Address) -> bool {
    let mut found = false;
    for at in 0..ids.len() {
        found = found || (ids[at] != *name && address(keys[at].bytes()) == *wanted);
    }
    found
}

/// Whether a name other than `name` holds this key.
fn runs<P: Id>(ids: &[P], keys: &[VoteKey], name: &P, key: &VoteKey) -> bool {
    let mut found = false;
    for at in 0..ids.len() {
        found = found || (ids[at] != *name && keys[at] == *key);
    }
    found
}

/// Whether a name other than `name` has posted a key with this address.
fn posted<P: Id>(ids: &[P], posts: &[Option<VoteKey>], name: &P, wanted: &Address) -> bool {
    let mut found = false;
    for at in 0..ids.len().min(posts.len()) {
        found = found || (ids[at] != *name && lies_at(&posts[at], wanted));
    }
    found
}

/// Whether a name other than `name` has marked a key with this address ready.
fn marked<P: Id>(ids: &[P], keys: &[Option<VoteKey>], ready: &[bool], name: &P, wanted: &Address) -> bool {
    let mut found = false;
    for at in 0..ids.len().min(ready.len()) {
        found = found || (ready[at] && ids[at] != *name && lies_at(&keys[at], wanted));
    }
    found
}

/// Whether `extra` goes with a name other than `name`.
fn given<P: Id>(ids: &[P], extras: &[Bytes], name: Option<&P>, extra: &Bytes) -> bool {
    let mut found = false;
    for at in 0..ids.len().min(extras.len()) {
        found = found || (Some(&ids[at]) != name && extras[at] == *extra);
    }
    found
}

/// The changes among the items.
pub(crate) fn changes<P>(items: &[Item<P>]) -> usize {
    let mut count = 0;
    for at in 0..items.len() {
        if let Item::Change { .. } = &items[at] {
            count += 1;
        }
    }
    count
}

/// The state after a block.
#[derive(Clone)]
pub struct State<P> {
    /// The term in which the next height is voted.
    pub term: Arc<Term<P>>,
    /// The posted key of each member.
    pub posts: Vec<Option<VoteKey>>,
    /// The bytes that came with each post.
    pub extras: Vec<Bytes>,
    /// The change on record.
    pub change: Option<Recorded<P>>,
}

impl<P: Id> State<P> {
    /// The state at the start of a term.
    pub fn fresh(term: Term<P>) -> Self {
        let n = names(&term.members).len();
        State { term: Arc::new(term), posts: vec![None; n], extras: vec![Bytes::new(); n], change: None }
    }

    /// Whether `change` has an allowed size, a key for each newcomer, and a number above the
    /// recorded one.
    pub fn admits(&self, params: &Params, change: &Change<P>) -> bool {
        let (ids, keys) = (names(&change.names), change.names.values());
        if ids.len() < MIN_MEMBERS || ids.len() > params.max_members || !self.above(change.sequence) {
            return false;
        }
        let mut keyed = true;
        for at in 0..ids.len() {
            keyed = keyed && (keys[at].is_some() || self.term.members.position(&ids[at]).is_some());
        }
        keyed
    }

    /// Whether this number lies above that of the recorded change.
    fn above(&self, sequence: u64) -> bool {
        match &self.change {
            Some(recorded) => sequence > recorded.change.sequence,
            None => true,
        }
    }

    /// Whether a member may approve `change` on this state, with its newest final block at `height`: the state
    /// admits it, its number leaves room for a later change, and no running key moves to another name.
    pub fn approves(&self, params: &Params, height: u64, change: &Change<P>) -> bool {
        if !self.admits(params, change) || change.sequence > height.saturating_add(1) {
            return false;
        }
        let (ids, keys) = (names(&change.names), change.names.values());
        let mut moves = false;
        for at in 0..ids.len() {
            moves = moves || self.moved(&ids[at], &keys[at]);
        }
        !moves
    }

    /// Whether a key is listed for `name` that the committee in office lists under another name.
    fn moved(&self, name: &P, listed: &Option<VoteKey>) -> bool {
        match listed {
            Some(key) => runs(names(&self.term.members), self.term.members.values(), name, key),
            None => false,
        }
    }

    /// Whether, where addresses count, the key of a post or mark has the address of a key that another
    /// name holds or has marked ready, or for a post, has posted. A mark displaces such a post.
    pub fn clashes(&self, params: &Params, item: &Item<P>) -> bool {
        if !params.addresses() {
            return false;
        }
        match item {
            Item::Post { index, key, .. } => match names(&self.term.members).get(*index as usize) {
                Some(name) => {
                    let wanted = address(key.bytes());
                    self.held(name, &wanted) || posted(names(&self.term.members), &self.posts, name, &wanted)
                }
                None => false,
            },
            Item::Ready { position, .. } => match &self.change {
                Some(recorded) => self.listed_clashes(&recorded.change, *position as usize),
                None => false,
            },
            Item::Change { .. } => false,
        }
    }

    /// Whether `change` lists a key at this place whose address another name holds or has marked.
    fn listed_clashes(&self, change: &Change<P>, at: usize) -> bool {
        let (ids, keys) = (names(&change.names), change.names.values());
        if at >= ids.len() {
            return false;
        }
        match &keys[at] {
            Some(key) => self.held(&ids[at], &address(key.bytes())),
            None => false,
        }
    }

    /// Whether another name holds a key with this address in the term, or has marked one ready.
    fn held(&self, name: &P, wanted: &Address) -> bool {
        if seated(names(&self.term.members), self.term.members.values(), name, wanted) {
            return true;
        }
        match &self.change {
            Some(recorded) => {
                let listed = &recorded.change.names;
                marked(names(listed), listed.values(), &recorded.ready, name, wanted)
            }
            None => false,
        }
    }

    /// Whether, where extra bytes are distinct, those of a post or mark repeat those that another name
    /// holds or has marked, or for a post, has posted. A mark displaces such a post.
    pub fn repeats(&self, params: &Params, item: &Item<P>) -> bool {
        if !params.distinct {
            return false;
        }
        let sitting = names(&self.term.members);
        match item {
            Item::Post { index, extra, .. } => {
                let name = sitting.get(*index as usize);
                self.taken(name, extra) || given(sitting, &self.extras, name, extra)
            }
            Item::Ready { position, extra, .. } => self.taken(self.named(*position as usize), extra),
            Item::Change { .. } => false,
        }
    }

    /// The name at this place of the recorded change.
    fn named(&self, at: usize) -> Option<&P> {
        match &self.change {
            Some(recorded) => names(&recorded.change.names).get(at),
            None => None,
        }
    }

    /// Whether another name holds these bytes in the term, or has marked them.
    fn taken(&self, name: Option<&P>, extra: &Bytes) -> bool {
        let held = given(names(&self.term.members), &self.term.extras, name, extra);
        match &self.change {
            Some(recorded) => held || given(names(&recorded.change.names), &recorded.extras, name, extra),
            None => held,
        }
    }

    /// Takes `item` into the state if it counts. The state is unchanged if it does not.
    pub fn apply(&mut self, params: &Params, item: &Item<P>) -> bool {
        if self.clashes(params, item) || self.repeats(params, item) {
            return false;
        }
        match item {
            Item::Post { index, key, extra, signature, own } => {
                self.post(params, *index as usize, key, extra, signature, own)
            }
            Item::Ready { position, extra, signature } => {
                self.ready(params, *position as usize, extra, signature)
            }
            Item::Change { change, approvals } => self.record(params, change, approvals),
        }
    }

    fn post(
        &mut self,
        params: &Params,
        i: usize,
        key: &VoteKey,
        extra: &Bytes,
        signature: &Signature,
        own: &Option<Signature>,
    ) -> bool {
        let Some(running) = self.term.members.values().get(i) else { return false };
        let signed = message(&self.term.domain, i, &joined(&vote::post(key.bytes()), extra));
        if self.posts[i].is_some()
            || !owns(params, key, &signed, own)
            || !verify(running.bytes(), &signed, signature.as_ref())
        {
            return false;
        }
        self.posts[i] = Some(key.clone());
        self.extras[i] = extra.clone();
        true
    }

    fn ready(&mut self, params: &Params, at: usize, extra: &Bytes, signature: &Signature) -> bool {
        let domain = self.term.domain;
        let marked = match &mut self.change {
            Some(recorded) => recorded.mark(&domain, at, extra, signature),
            None => None,
        };
        let Some(key) = marked else { return false };
        displace(params, &mut self.posts, &mut self.extras, &key, extra);
        true
    }

    fn record(&mut self, params: &Params, change: &Change<P>, approvals: &Bytes) -> bool {
        if !self.admits(params, change) {
            return false;
        }
        let digest = change.digest();
        let (body, q) = (vote::change(&digest), quorum(names(&self.term.members).len()));
        if !list::check(&self.term.committee, &self.term.domain, &body, q, approvals) {
            return false;
        }
        let n = names(&change.names).len();
        let (ready, extras) = (vec![false; n], vec![Bytes::new(); n]);
        self.change = Some(Recorded { change: Arc::new(change.clone()), digest, ready, extras });
        true
    }

    /// Whether the term will have lasted long enough for a forced turn at the end of `ending`.
    pub fn due(&self, params: &Params, ending: u64) -> bool {
        params.refresh > 0 && ending + 1 >= self.term.first_epoch.saturating_add(params.refresh)
    }

    /// The committee that the last block of epoch `ending` names on this state, if it is a turn.
    pub fn turn(&self, params: &Params, ending: u64) -> Option<Members<P>> {
        match self.ripe() {
            Some(recorded) => self.seat(recorded.change.names.keys(), recorded.change.names.values()),
            None if self.due(params, ending) => {
                self.seat(self.term.members.keys(), &vec![None; names(&self.term.members).len()])
            }
            None => None,
        }
    }

    /// The recorded change, if it is ripe.
    fn ripe(&self) -> Option<&Recorded<P>> {
        match &self.change {
            Some(recorded) if recorded.ripe() => Some(recorded),
            _ => None,
        }
    }

    /// These names with their keys, unless more keys are carried than the f of the committee in office.
    fn seat(&self, next: &Set<P>, listed: &[Option<VoteKey>]) -> Option<Members<P>> {
        let ids: &[P] = next.as_ref();
        let (mut known, mut carried) = (true, 0);
        let mut keys = Vec::with_capacity(ids.len());
        for at in 0..ids.len() {
            match self.key_of(&ids[at], &listed[at]) {
                Some(key) => {
                    carried += usize::from(self.carries(&ids[at], &key));
                    keys.push(key);
                }
                None => known = false,
            }
        }
        if !known || carried > faults(names(&self.term.members).len()) {
            return None;
        }
        Map::from_parts(next.clone(), keys)
    }

    /// The key that the change lists for a name, else its post, else its running key.
    fn key_of(&self, id: &P, listed: &Option<VoteKey>) -> Option<VoteKey> {
        if listed.is_some() {
            return listed.clone();
        }
        let i = self.term.members.position(id)?;
        match &self.posts[i] {
            Some(posted) => Some(posted.clone()),
            None => Some(self.term.members.values()[i].clone()),
        }
    }

    /// Whether the committee in office lists this key for this name.
    fn carries(&self, id: &P, key: &VoteKey) -> bool {
        match self.term.members.position(id) {
            Some(i) => self.term.members.values()[i] == *key,
            None => false,
        }
    }

    /// The bytes that go with the keys of `next`, which [`Self::turn`] gave.
    pub fn extras_of(&self, params: &Params, next: &Members<P>) -> Vec<Bytes> {
        let mut extras = Vec::new();
        if params.extra > 0 {
            let (ids, ripe) = (names(next), self.ripe());
            for at in 0..ids.len() {
                extras.push(self.extra_of(ripe, at, &ids[at]));
            }
        }
        extras
    }

    fn extra_of(&self, ripe: Option<&Recorded<P>>, at: usize, id: &P) -> Bytes {
        if let Some(recorded) = ripe
            && recorded.change.names.values()[at].is_some()
        {
            return recorded.extras[at].clone();
        }
        let i = self.term.members.position(id).expect("a name with no listed key sits");
        if self.posts[i].is_some() { self.extras[i].clone() } else { self.term.extras[i].clone() }
    }

    /// The state after a block with this header, items and named committee, if the block may
    /// stand on `parent`, whose state this is.
    pub fn step(
        &self,
        params: &Params,
        parent: &Header,
        header: &Header,
        items: &[Item<P>],
        named: Option<&Members<P>>,
        extras: &[Bytes],
    ) -> Option<State<P>> {
        if !follows(params.length, parent, header)
            || header.domain != self.term.domain
            || items.len() > params.room(header.height)
            || changes(items) > 1
        {
            return None;
        }
        if is_last(params.length, header.height) {
            return self.close(params, header, named, extras);
        }
        if named.is_some() {
            return None;
        }
        let mut next = self.clone();
        let mut counts = true;
        for at in 0..items.len() {
            counts = counts && next.apply(params, &items[at]);
        }
        if counts { Some(next) } else { None }
    }

    /// The state after the last block of an epoch, if it names the committee that is due.
    fn close(
        &self,
        params: &Params,
        header: &Header,
        named: Option<&Members<P>>,
        extras: &[Bytes],
    ) -> Option<State<P>> {
        match (self.turn(params, epoch(params.length, header.height)), named) {
            (Some(due), Some(named)) if due == *named && self.extras_of(params, &due) == extras => {
                Some(State::fresh(Term::opened(params, header, due)?.with(extras)))
            }
            (None, None) if !header.is_turn() => Some(self.clone()),
            _ => None,
        }
    }
}

/// Whether a post bears the signature of its own key exactly where the chain asks for it.
fn owns(params: &Params, key: &VoteKey, signed: &[u8], own: &Option<Signature>) -> bool {
    match own {
        Some(own) => params.owned() && verify(key.bytes(), signed, own.as_ref()),
        None => !params.owned(),
    }
}

/// The address of a key, on a chain where addresses count.
fn counted_address(params: &Params, key: &VoteKey) -> Option<Address> {
    if params.addresses() { Some(address(key.bytes())) } else { None }
}

/// Drops the posts that clash with a marked key or repeat its bytes.
fn displace(
    params: &Params,
    posts: &mut [Option<VoteKey>],
    extras: &mut [Bytes],
    key: &VoteKey,
    extra: &Bytes,
) {
    let wanted = counted_address(params, key);
    for at in 0..posts.len().min(extras.len()) {
        if displaced(params, &posts[at], &extras[at], &wanted, extra) {
            withdraw(&mut posts[at], &mut extras[at]);
        }
    }
}

fn withdraw(post: &mut Option<VoteKey>, bytes: &mut Bytes) {
    *post = None;
    *bytes = Bytes::new();
}

/// Whether a mark with this address and these bytes displaces a post.
fn displaced(
    params: &Params,
    post: &Option<VoteKey>,
    bytes: &Bytes,
    marked: &Option<Address>,
    extra: &Bytes,
) -> bool {
    let clashes = match marked {
        Some(wanted) => lies_at(post, wanted),
        None => false,
    };
    clashes || (post.is_some() && params.distinct && *bytes == *extra)
}
