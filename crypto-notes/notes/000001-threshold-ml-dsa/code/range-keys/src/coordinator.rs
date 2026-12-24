//! The coordinator. It is trusted for progress alone. All it handles but its seeds is public or encrypted.
//!
//! Replies come as one string for each of the N parties, which is empty for a party that sent nothing. A missing string
//! reads as empty, and strings past the N-th are not read.
use crate::deal::{self, same_values};
use crate::decode::{at_zero, exact, robust};
use crate::keygen::{COMPLAINT, JOIN, Plan, public_key, spot_values};
use crate::lot::{self, Layout};
use crate::shape::{EK_LEN, Group, LOT, SEAL_LEN, SEED, SEED_LEN, SPOT_TESTS, Shape, TAG_LEN};
use crate::wire::{equal, get_values, seed_at, seed_bytes};
use crate::{Digest, SIG_LEN, Salt, Seed, Terms, card, ext, label};
use mldsa::ring::{add, reduce_once};
use mldsa::{PublicKey, Set};
use nilas::challenge::{Challenge, key_hash, message_hash};
use nilas::commit::{digest_at, digest_from};
use nilas::list::place_of;
use nilas::vector::{K, L, Q_BITS, VecK, add_rotated, add_rotated_bits, dec_vector, get_vector, put_polys};

/// Why the coordinator cannot go on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fault {
    /// Too few parties gave a usable reply, or a false vector passed both sums of decoding. Ask more parties, and call
    /// again on a fresh seed.
    TooFew,
    /// The opening of a kept lot does not give its digest. The dealer cheated.
    BadLot(u8),
    /// The group is not the session's, the shape does not fit, the context is too long, the index is out of range, or the attempt has no challenge.
    Request,
    /// Under f + 1 dealers are left, or the key does not expand. More replies cannot help.
    Spoiled,
}

/// A call of key generation that cannot go on. It gives its state back, on which the call can run again.
pub struct Stopped<S> {
    /// Why the call stopped.
    pub fault: Fault,
    /// Parties found false, each once. The dealer of [Fault::BadLot] is here only for false shares.
    pub named: Vec<u8>,
    /// The state as it was before the call.
    pub state: Box<S>,
}

impl<S> core::fmt::Debug for Stopped<S> {
    fn fmt(&self, f: &mut core::fmt::Formatter) -> core::fmt::Result {
        self.fault.fmt(f)
    }
}

impl<S> From<Stopped<S>> for Fault {
    /// Drops the state and the named parties.
    fn from(stopped: Stopped<S>) -> Fault {
        stopped.fault
    }
}

fn stop<S>(fault: Fault, named: Vec<u8>, state: S) -> Stopped<S> {
    Stopped { fault, named, state: Box::new(state) }
}

/// The well-formed vectors of count values among the replies, with their senders.
fn vectors(group: &Group, replies: &[Vec<u8>], count: usize) -> (Vec<u32>, Vec<Vec<u32>>) {
    let mut points = Vec::new();
    let mut rows = Vec::new();
    for j in 0..group.n {
        if j < replies.len()
            && let Ok(row) = get_values(&replies[j], count)
        {
            points.push(j as u32 + 1);
            rows.push(row);
        }
    }
    (points, rows)
}

/// The numbers of the marked parties, in rising order.
fn marked(marks: &[bool]) -> Vec<u8> {
    let mut out = Vec::new();
    for j in 0..marks.len() {
        if marks[j] {
            out.push(j as u8 + 1);
        }
    }
    out
}

/// The tags that all senders made for the party at place l, with zeros for a sender whose echo is malformed.
fn tags_for(group: &Group, echoes: &[Vec<u8>], l: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..group.n {
        if i < echoes.len() && echoes[i].len() == TAG_LEN * group.n {
            out.extend_from_slice(&echoes[i][TAG_LEN * l..TAG_LEN * (l + 1)]);
        } else {
            out.extend_from_slice(&[0; TAG_LEN]);
        }
    }
    out
}

/// For each party, the tags that all senders made for it.
pub fn relay(group: &Group, echoes: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for l in 0..group.n {
        out.push(tags_for(group, echoes, l));
    }
    out
}

/// A session whose parties have joined.
pub struct Opened {
    group: [u8; 96],
    shape: Shape,
    terms: Terms,
    sid: Digest,
    lives: Vec<u8>,
    /// The digests of each party's keys, or nothing for an absent party.
    keys: Vec<Vec<u8>>,
}

/// The place of the key for dealer i in the join of l.
fn key_at(i: usize, l: usize) -> usize {
    if i < l { EK_LEN * (i - 1) } else { EK_LEN * (i - 2) }
}

/// The digests of the keys in a join if its keys and its signature pass, and else nothing.
fn admit(group: &Group, sid: &Digest, l: usize, join: &[u8]) -> Vec<u8> {
    let end = EK_LEN * (group.n - 1);
    if join.len() != end + group.list.set.sig_len() {
        return Vec::new();
    }
    let mut digests = Vec::new();
    let mut valid = true;
    for i in 1..group.n + 1 {
        if i == l {
            digests.extend_from_slice(&[0; 64]);
        } else {
            let at = key_at(i, l);
            if !ext::valid_key(&join[at..at + EK_LEN]) {
                valid = false;
            }
            digests.extend_from_slice(&label::key(&join[at..at + EK_LEN]));
        }
    }
    let signed = label::join(sid, l as u8, &digests);
    if valid && nilas::ext::verify(group.list.set, group.list.key(l as u8), &JOIN, &signed, &join[end..]) {
        digests
    } else {
        Vec::new()
    }
}

/// The request of round 2: the lives, with zeros for a party that sent none.
pub fn lives(group: &Group, hellos: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for l in 0..group.n {
        if l < hellos.len() && hellos[l].len() == 64 {
            out.extend_from_slice(&hellos[l]);
        } else {
            out.extend_from_slice(&[0; 64]);
        }
    }
    out
}

/// One flag for each party that joined, and their number.
fn flags_of(group: &Group, keys: &[Vec<u8>]) -> (Vec<u8>, usize) {
    let mut flags = Vec::new();
    let mut present = 0;
    for l in 0..group.n {
        if keys[l].is_empty() {
            flags.push(0);
        } else {
            flags.push(1);
            present += 1;
        }
    }
    (flags, present)
}

/// The request of round 3 for dealer i.
fn invite(group: &Group, keys: &[Vec<u8>], joins: &[Vec<u8>], flags: &[u8], i: usize) -> Vec<u8> {
    let mut request = flags.to_vec();
    for l in 1..group.n + 1 {
        if l != i && !keys[l - 1].is_empty() {
            let at = key_at(i, l);
            request.extend_from_slice(&keys[l - 1]);
            request.extend_from_slice(&joins[l - 1][at..at + EK_LEN]);
            request.extend_from_slice(&joins[l - 1][EK_LEN * (group.n - 1)..]);
        }
    }
    request
}

/// The place of the digests in a dealing, after the header and the seal.
fn digests_at(group: &Group) -> usize {
    group.header_len() + SEAL_LEN
}

/// The place of the body of lot a in a dealing. At the number of lots it is the place of the parcels.
fn body_at(group: &Group, shape: &Shape, a: usize) -> usize {
    digests_at(group) + 64 * shape.lots(group) + shape.body_at(group, a)
}

/// Whether each parcel of dealer i, with the key of its receiver, gives its leaf in the header.
fn leaves_match(group: &Group, keys: &[Vec<u8>], i: usize, reply: &[u8], places: &[usize]) -> bool {
    let mut good = true;
    for l in 1..group.n + 1 {
        if places[l] > places[l - 1] {
            let leaf = label::leaf(&keys[l - 1][64 * (i - 1)..64 * i], &reply[places[l - 1]..places[l]]);
            if !digest_at(reply, 128 + 64 * (l - 1), &leaf) {
                good = false;
            }
        }
    }
    good
}

impl Opened {
    /// From the joins to the requests of round 3. A party that did not join gets an empty request.
    pub fn new(
        group: &Group,
        shape: Shape,
        terms: &Terms,
        lives: &[u8],
        joins: &[Vec<u8>],
    ) -> Result<(Self, Vec<Vec<u8>>), Fault> {
        if !shape.fits(group) || lives.len() != 64 * group.n {
            return Err(Fault::Request);
        }
        let sid = label::session(&group.name(), &group.rule(), &shape.encode(), lives, &terms.encode());
        let mut keys = Vec::new();
        for l in 1..group.n + 1 {
            if l <= joins.len() {
                keys.push(admit(group, &sid, l, &joins[l - 1]));
            } else {
                keys.push(Vec::new());
            }
        }
        let (flags, present) = flags_of(group, &keys);
        if present < group.quorum() {
            return Err(Fault::TooFew);
        }
        let mut requests = Vec::new();
        for i in 1..group.n + 1 {
            if keys[i - 1].is_empty() {
                requests.push(Vec::new());
            } else {
                requests.push(invite(group, &keys, joins, &flags, i));
            }
        }
        Ok((
            Opened { group: group.name(), shape, terms: terms.clone(), sid, lives: lives.to_vec(), keys },
            requests,
        ))
    }

    /// Passes if the group is the one on which the session began.
    fn on(&self, group: &Group) -> Result<(), Fault> {
        if self.group == group.name() { Ok(()) } else { Err(Fault::Request) }
    }

    /// Where the parcels of dealer i begin, and where each of them ends.
    fn parcel_places(&self, group: &Group, i: usize) -> Vec<usize> {
        let mut at = body_at(group, &self.shape, self.shape.lots(group));
        let mut places = Vec::new();
        places.push(at);
        for l in 1..group.n + 1 {
            if l != i && !self.keys[l - 1].is_empty() {
                at += deal::parcel_len(group, &self.shape, i, l);
            }
            places.push(at);
        }
        places
    }

    /// The places of the parcels in a dealing if all of its parts match the sealed header, and else nothing.
    fn cut(&self, group: &Group, i: usize, reply: &[u8]) -> Vec<usize> {
        let places = self.parcel_places(group, i);
        if self.keys[i - 1].is_empty() || reply.len() != places[group.n] {
            return Vec::new();
        }
        let a = group.header_len();
        let b = digests_at(group);
        let c = body_at(group, &self.shape, 0);
        let once = &self.lives[64 * (i - 1)..64 * i];
        if leaves_match(group, &self.keys, i, reply, &places)
            && digest_at(reply, 0, &label::digests(&reply[b..c]))
            && digest_at(reply, 64, &label::bodies(&reply[c..places[0]]))
            && deal::sealed(&self.sid, i, once, &reply[..a], &reply[a..b])
        {
            places
        } else {
            Vec::new()
        }
    }

    /// The same for a dealing whose parcels went to their receivers directly. All places lie at its end.
    fn cut_front(&self, group: &Group, i: usize, reply: &[u8]) -> Vec<usize> {
        let end = body_at(group, &self.shape, self.shape.lots(group));
        if self.keys[i - 1].is_empty() || reply.len() != end {
            return Vec::new();
        }
        let a = group.header_len();
        let b = digests_at(group);
        let c = body_at(group, &self.shape, 0);
        let once = &self.lives[64 * (i - 1)..64 * i];
        if digest_at(reply, 0, &label::digests(&reply[b..c]))
            && digest_at(reply, 64, &label::bodies(&reply[c..end]))
            && deal::sealed(&self.sid, i, once, &reply[..a], &reply[a..b])
        {
            vec![end; group.n + 1]
        } else {
            Vec::new()
        }
    }

    /// From dealings without their parcels to one flag for each dealer and the fronts of the flagged dealings. A
    /// front is header, seal and digests. Each party joins fronts and parcels to its request of round 4.
    pub fn check_fronts(
        self,
        group: &Group,
        replies: Strings,
    ) -> Result<(Checking, Vec<u8>), Stopped<Dealings>> {
        if let Err(fault) = self.on(group) {
            return Err(stop(fault, Vec::new(), (self, replies)));
        }
        let mut places = Vec::new();
        let mut fronts = Vec::new();
        for i in 1..group.n + 1 {
            if i <= replies.len() {
                places.push(self.cut_front(group, i, &replies[i - 1]));
            } else {
                places.push(Vec::new());
            }
            fronts.push(if places[i - 1].is_empty() { 0 } else { 1 });
        }
        if passed(&places) < group.quorum() {
            return Err(stop(Fault::TooFew, Vec::new(), (self, replies)));
        }
        let front = body_at(group, &self.shape, 0);
        for i in 1..group.n + 1 {
            if !places[i - 1].is_empty() {
                fronts.extend_from_slice(&replies[i - 1][..front]);
            }
        }
        Ok((Checking::new(group, self, replies, places), fronts))
    }

    /// From the dealings to the requests of round 4. It needs a quorum of dealings that pass.
    pub fn check(self, group: &Group, replies: Strings) -> Result<(Checking, Strings), Stopped<Dealings>> {
        if let Err(fault) = self.on(group) {
            return Err(stop(fault, Vec::new(), (self, replies)));
        }
        let mut places = Vec::new();
        for i in 1..group.n + 1 {
            if i <= replies.len() {
                places.push(self.cut(group, i, &replies[i - 1]));
            } else {
                places.push(Vec::new());
            }
        }
        if passed(&places) < group.quorum() {
            return Err(stop(Fault::TooFew, Vec::new(), (self, replies)));
        }
        let checking = Checking::new(group, self, replies, places);
        let mut requests = Vec::new();
        for l in 1..group.n + 1 {
            requests.push(checking.shown(group, l));
        }
        Ok((checking, requests))
    }
}

/// One string for each party.
type Strings = Vec<Vec<u8>>;
/// The state before round 4, with the dealings that have come.
pub type Dealings = (Opened, Vec<Vec<u8>>);

/// The number of dealings that passed.
fn passed(places: &[Vec<usize>]) -> usize {
    let mut count = 0;
    for i in 0..places.len() {
        if !places[i].is_empty() {
            count += 1;
        }
    }
    count
}

/// A session that waits for the verdicts.
pub struct Checking {
    opened: Opened,
    replies: Vec<Vec<u8>>,
    /// The places of the parcels in each dealing, or nothing for one that failed.
    places: Vec<Vec<usize>>,
    /// Parcels that came apart from their dealings. That of dealer i for party l lies at place N (i - 1) + l - 1.
    apart: Vec<Vec<u8>>,
    /// Dealers that the host leaves out. Complaints on them are still judged.
    out: Vec<bool>,
}

/// A session after the first decision.
pub struct Counted {
    opened: Opened,
    /// Header, seal, digests and bodies of each counted dealer, or nothing.
    dealings: Vec<Vec<u8>>,
    dealers: Vec<u8>,
    deal: Digest,
    /// Dealers that a complaint convicts, and parties whose complaint was false.
    pub named: Vec<u8>,
}

/// The number of complaints among the N verdicts.
fn complaints(group: &Group, verdict: &[u8]) -> usize {
    let mut count = 0;
    for i in 0..group.n {
        if verdict[i] == COMPLAINT {
            count += 1;
        }
    }
    count
}

/// Whether a verdict has a byte for each dealer and a seed for each complaint.
fn whole(group: &Group, verdict: &[u8]) -> bool {
    verdict.len() >= group.n && verdict.len() == group.n + 64 * complaints(group, verdict)
}

/// The number of such verdicts.
fn heard(group: &Group, verdicts: &[Vec<u8>]) -> usize {
    let mut count = 0;
    for l in 0..group.n {
        if l < verdicts.len() && whole(group, &verdicts[l]) {
            count += 1;
        }
    }
    count
}

impl Checking {
    fn new(group: &Group, opened: Opened, replies: Strings, places: Vec<Vec<usize>>) -> Checking {
        let apart = vec![Vec::new(); group.n * group.n];
        Checking { opened, replies, places, apart, out: vec![false; group.n] }
    }

    /// Takes the parcel of dealer i for party l, if the group is the session's and the parcel gives the leaf in the header.
    pub fn supply(&mut self, group: &Group, i: usize, l: usize, parcel: &[u8]) -> bool {
        if self.opened.on(group).is_err() {
            return false;
        }
        if i < 1 || i > group.n || l < 1 || l > group.n || i == l || self.places[i - 1].is_empty() {
            return false;
        }
        if self.opened.keys[l - 1].is_empty()
            || parcel.len() != deal::parcel_len(group, &self.opened.shape, i, l)
        {
            return false;
        }
        let leaf = label::leaf(&self.opened.keys[l - 1][64 * (i - 1)..64 * i], parcel);
        if !digest_at(&self.replies[i - 1], 128 + 64 * (l - 1), &leaf) {
            return false;
        }
        if !self.shows(i, l) {
            self.apart[group.n * (i - 1) + l - 1] = parcel.to_vec();
        }
        true
    }

    /// Leaves out dealer i.
    pub fn leave_out(&mut self, i: usize) {
        if i >= 1 && i <= self.out.len() {
            self.out[i - 1] = true;
        }
    }

    /// Whether the dealing of i passed and its parcel for l is at hand. It is false for numbers outside 1 to N.
    pub fn shows(&self, i: usize, l: usize) -> bool {
        if i < 1 || i > self.places.len() || l < 1 || l >= self.places[i - 1].len() {
            return false;
        }
        self.places[i - 1][l] > self.places[i - 1][l - 1]
            || !self.apart[self.places.len() * (i - 1) + l - 1].is_empty()
    }

    /// The parcel of dealer i for party l, which is at hand.
    fn parcel(&self, i: usize, l: usize) -> &[u8] {
        let from = self.places[i - 1][l - 1];
        let to = self.places[i - 1][l];
        if to > from {
            &self.replies[i - 1][from..to]
        } else {
            &self.apart[self.places.len() * (i - 1) + l - 1]
        }
    }

    /// The request of round 4 for party l.
    fn shown(&self, group: &Group, l: usize) -> Vec<u8> {
        let mut request = Vec::new();
        for i in 1..group.n + 1 {
            request.push(if self.shows(i, l) { 1 } else { 0 });
        }
        let front = body_at(group, &self.opened.shape, 0);
        for i in 1..group.n + 1 {
            if self.shows(i, l) {
                request.extend_from_slice(&self.replies[i - 1][..front]);
                request.extend_from_slice(self.parcel(i, l));
            }
        }
        request
    }

    /// Whether the complaint of l with this seed convicts dealer i.
    fn convicts(&self, group: &Group, i: usize, l: usize, seed: &[u8; 64]) -> bool {
        if !self.shows(i, l)
            || !digest_at(&self.opened.keys[l - 1], 64 * (i - 1), &label::key(&ext::kem_key(seed)))
        {
            return false;
        }
        let header = &self.replies[i - 1][..group.header_len()];
        let parcel = self.parcel(i, l);
        let secret = deal::secret_of(seed, parcel);
        deal::receive(group, &self.opened.shape, &self.opened.sid, i, l, header, parcel, &secret).is_err()
    }

    /// Marks the dealers that the verdicts of l convict, and l itself if it complained falsely on a parcel at hand.
    fn judge(&self, group: &Group, l: usize, verdict: &[u8], convicted: &mut [bool], named: &mut [bool]) {
        if !whole(group, verdict) {
            return;
        }
        let mut at = group.n;
        for i in 1..group.n + 1 {
            if verdict[i - 1] == COMPLAINT {
                if self.convicts(group, i, l, &digest_from(verdict, at)) {
                    convicted[i - 1] = true;
                    named[i - 1] = true;
                } else if self.shows(i, l) {
                    named[l - 1] = true;
                }
                at += 64;
            }
        }
    }

    /// From the verdicts to the request of round 5. The salt is fresh. Barred dealers, which were caught in earlier
    /// sessions, are not counted. It needs a quorum of verdicts, and the caller waits for all honest ones.
    pub fn count(
        self,
        group: &Group,
        verdicts: &[Vec<u8>],
        barred: &[u8],
        salt: &Salt,
    ) -> Result<(Counted, Vec<u8>), Stopped<Checking>> {
        if let Err(fault) = self.opened.on(group) {
            return Err(stop(fault, Vec::new(), self));
        }
        if heard(group, verdicts) < group.quorum() {
            return Err(stop(Fault::TooFew, Vec::new(), self));
        }
        let mut convicted = vec![false; group.n];
        let mut named = vec![false; group.n];
        for l in 1..group.n + 1 {
            if l <= verdicts.len() {
                self.judge(group, l, &verdicts[l - 1], &mut convicted, &mut named);
            }
        }
        let mut dealers = Vec::new();
        let mut dealings = Vec::new();
        let mut headers = Vec::new();
        for i in 1..group.n + 1 {
            let dropped = self.places[i - 1].is_empty() || self.out[i - 1] || convicted[i - 1];
            if dropped || place_of(barred, i as u8).is_some() {
                dealings.push(Vec::new());
            } else {
                let header = &self.replies[i - 1][..group.header_len()];
                headers.extend_from_slice(&label::header(&self.opened.sid, i as u8, header));
                dealings.push(self.replies[i - 1][..self.places[i - 1][0]].to_vec());
                dealers.push(i as u8);
            }
        }
        let named = marked(&named);
        if dealers.len() < group.f + 1 {
            return Err(stop(Fault::Spoiled, named, self));
        }
        let deal = label::deal(&self.opened.sid, salt, &dealers, &headers);
        let mut request = salt.to_vec();
        request.extend_from_slice(&dealers);
        Ok((Counted { opened: self.opened, dealings, dealers, deal, named }, request))
    }
}

/// A session after the second decision.
pub struct Planned {
    counted: Counted,
    plan: Plan,
    digest: Digest,
    /// Parties that sent false shares, then the other dealers that failed the test on spares.
    pub named: Vec<u8>,
}

/// The passing dealers in a random order, which keeps cheaters from filling a nonce together.
fn shuffled(passing: &[u8], draws: &[u32]) -> Vec<u8> {
    let mut order = passing.to_vec();
    for j in 0..passing.len() {
        let r = j + draws[j] as usize % (passing.len() - j);
        order.swap(j, r);
    }
    order
}

/// The first f + 1 dealers of an order, in rising order.
fn first_of(group: &Group, order: &[u8]) -> Vec<u8> {
    let mut marks = vec![false; group.n];
    for j in 0..group.f + 1 {
        marks[order[j] as usize - 1] = true;
    }
    marked(&marks)
}

/// The listed parties that are not yet named.
fn besides(named: &[u8], listed: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    for j in 0..listed.len() {
        if place_of(named, listed[j]).is_none() {
            out.push(listed[j]);
        }
    }
    out
}

/// The lots whose openings are sought, with their dealers and digests.
struct Sought {
    dealers: Vec<u8>,
    lots: Vec<usize>,
    digests: Vec<u8>,
}

impl Counted {
    fn digest(&self, group: &Group, i: u8, a: usize) -> &[u8] {
        let at = digests_at(group) + 64 * a;
        &self.dealings[i as usize - 1][at..at + 64]
    }

    fn body(&self, group: &Group, i: u8, a: usize) -> &[u8] {
        let from = body_at(group, &self.opened.shape, a);
        let to = body_at(group, &self.opened.shape, a + 1);
        &self.dealings[i as usize - 1][from..to]
    }

    /// Whether the spares of dealer i, formed again from their opened seeds, agree with all that it sent.
    fn passes(&self, group: &Group, i: u8, opened: &[u32]) -> bool {
        let shape = self.opened.shape;
        let spare = lot::sort(group, &shape, &self.deal, i).spare;
        let mut values = vec![0; LOT * shape.lots(group)];
        let mut good = true;
        for j in 0..spare.len() {
            let a = spare[j];
            let mut body = Vec::new();
            values[LOT * a..LOT * a + SEED].copy_from_slice(&opened[SEED * j..SEED * (j + 1)]);
            let digest = lot::form(group, &shape, &self.opened.sid, i, a, &mut values, a, &mut body);
            if !equal(&digest, self.digest(group, i, a)) || !equal(&body, self.body(group, i, a)) {
                good = false;
            }
        }
        let mut again = Vec::new();
        spot_values(group, &shape, &self.deal, i, &values, &mut again);
        good && same_values(&again, opened)
    }

    /// The sum of the bodies of the key lots that these dealers keep.
    fn key_sum(&self, group: &Group, makers: &[u8]) -> VecK {
        let mut sum = [[0; 256]; K];
        for j in 0..makers.len() {
            let a = lot::sort(group, &self.opened.shape, &self.deal, makers[j]).key;
            add_rotated(&mut sum, &reduced(&get_vector(self.body(group, makers[j], a), 0, Q_BITS)), 0);
        }
        sum
    }

    /// The sum of the bodies of nonce v.
    fn nonce_sum(&self, group: &Group, layout: &Layout, v: usize) -> VecK {
        let bits = group.row.w_bits;
        let mut sum = [[0; 256]; K];
        for j in 0..group.f + 1 {
            let (i, a) = layout.place(v, j);
            add_rotated_bits(&mut sum, &get_vector(self.body(group, i, a), 0, bits), 0, bits);
        }
        sum
    }

    /// The marks of all nonces.
    fn marks(&self, group: &Group, passing: &[u8]) -> Vec<u8> {
        let layout = Layout::new(group, &self.opened.shape, &self.deal, passing);
        let mut out = Vec::new();
        for v in 0..layout.nonces {
            let mut bytes = Vec::new();
            put_polys(&mut bytes, &self.nonce_sum(group, &layout, v), K, group.row.w_bits);
            out.extend_from_slice(&label::mark(&bytes));
        }
        out
    }

    /// From the shares of the spares to the request of round 7. The seed is fresh and secret. It fails a dealer only
    /// on values that pass the test place by place.
    pub fn plan(
        self,
        group: &Group,
        replies: &[Vec<u8>],
        seed: &Seed,
    ) -> Result<(Planned, Vec<u8>), Stopped<Counted>> {
        if let Err(fault) = self.opened.on(group) {
            return Err(stop(fault, Vec::new(), self));
        }
        let each = SEED * self.opened.shape.spares() + SPOT_TESTS;
        let len = each * self.dealers.len();
        let (points, rows) = vectors(group, replies, len);
        let draws = label::coordinator(seed, 2 * len + group.n);
        let (opened, mut named) = match robust(&points, &rows, group.f, &draws[..2 * len]) {
            Some(found) => found,
            None => return Err(stop(Fault::TooFew, Vec::new(), self)),
        };
        let mut passing = Vec::new();
        let mut failing = Vec::new();
        for j in 0..self.dealers.len() {
            if self.passes(group, self.dealers[j], &opened[each * j..each * (j + 1)]) {
                passing.push(self.dealers[j]);
            } else {
                failing.push(self.dealers[j]);
            }
        }
        let sure = failing.is_empty() || exact(&points, &rows, group.f, &named, &opened);
        if !sure {
            return Err(stop(Fault::TooFew, named, self));
        }
        let more = besides(&named, &failing);
        named.extend_from_slice(&more);
        if passing.len() < group.f + 1 {
            return Err(stop(Fault::Spoiled, named, self));
        }
        let passing = shuffled(&passing, &draws[2 * len..]);
        let makers = first_of(group, &passing);
        let sum = self.key_sum(group, &makers);
        let mut request = Vec::new();
        put_polys(&mut request, &sum, K, Q_BITS);
        request.extend_from_slice(&makers);
        request.push(passing.len() as u8);
        request.extend_from_slice(&passing);
        let marks = self.marks(group, &passing);
        request.extend_from_slice(&marks);
        let digest = label::plan(&self.deal, &request);
        Ok((Planned { counted: self, plan: Plan { passing, makers, sum, marks }, digest, named }, request))
    }

    /// The first dealer whose opening does not give its digest, or zero.
    fn false_opening(&self, group: &Group, sought: &Sought, found: &[u8]) -> u8 {
        let mut bad = 0;
        for j in 0..sought.dealers.len() {
            let (i, a) = (sought.dealers[j], sought.lots[j]);
            let opening = seed_at(found, SEED_LEN * j);
            let (digest, _) = if a < self.opened.shape.key_lots() {
                label::commit_key(&self.opened.sid, i, a as u16, &opening)
            } else {
                label::commit_nonce(&self.opened.sid, i, a as u16, &opening, group.row.w_bits)
            };
            if bad == 0 && !digest_at(&sought.digests, 64 * j, &digest) {
                bad = i;
            }
        }
        bad
    }

    /// The openings by the first f + 1 senders, if they give their digests.
    fn quick(
        &self,
        group: &Group,
        sought: &Sought,
        points: &[u32],
        rows: &[Vec<u32>],
    ) -> Result<Vec<u8>, Fault> {
        let d = group.f + 1;
        if points.len() < d {
            return Err(Fault::TooFew);
        }
        let found = seeds_as_bytes(&at_zero(points, rows, d), d);
        if self.false_opening(group, sought, &found) == 0 { Ok(found) } else { Err(Fault::TooFew) }
    }

    /// Finds f + 1 openings from shares, and the senders of false shares. It decodes if 2f + 1 shares agree, and else
    /// tries the first f + 1 senders. It names a dealer only on values that pass the test place by place.
    fn openings(
        &self,
        group: &Group,
        sought: &Sought,
        replies: &[Vec<u8>],
        seed: &Seed,
    ) -> (Result<Vec<u8>, Fault>, Vec<u8>) {
        let d = group.f + 1;
        let (points, rows) = vectors(group, replies, SEED * d);
        let weights = label::coordinator(seed, 2 * SEED * d);
        let (values, liars) = match robust(&points, &rows, group.f, &weights) {
            Some(found) => found,
            None => return (self.quick(group, sought, &points, &rows), Vec::new()),
        };
        let found = seeds_as_bytes(&values, d);
        let bad = self.false_opening(group, sought, &found);
        if bad == 0 {
            (Ok(found), liars)
        } else if exact(&points, &rows, group.f, &liars, &values) {
            (Err(Fault::BadLot(bad)), liars)
        } else {
            (Err(Fault::TooFew), liars)
        }
    }
}

/// Values of 23 bits, mod q. A body that a dealer keeps is tested by nobody, so it may hold values of q or more.
fn reduced(v: &VecK) -> VecK {
    let mut out = *v;
    for i in 0..K {
        for j in 0..256 {
            out[i][j] = reduce_once(v[i][j]);
        }
    }
    out
}

fn seeds_as_bytes(values: &[u32], count: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for j in 0..count {
        out.extend_from_slice(&seed_bytes(values, SEED * j));
    }
    out
}

/// A finished key, with what signing needs.
pub struct Key {
    counted: Counted,
    plan: Digest,
    layout: Layout,
    pk: Vec<u8>,
    key: PublicKey,
    /// Parties that sent false shares of the key lots' openings, if 2f + 1 shares agreed.
    pub named: Vec<u8>,
}

impl Planned {
    /// From the shares of the openings to the key and the request of round 9. The seed is fresh and secret.
    pub fn open(
        self,
        group: &Group,
        replies: &[Vec<u8>],
        seed: &Seed,
    ) -> Result<(Key, Vec<u8>), Stopped<Planned>> {
        if let Err(fault) = self.counted.opened.on(group) {
            return Err(stop(fault, Vec::new(), self));
        }
        let shape = self.counted.opened.shape;
        let mut sought = Sought { dealers: self.plan.makers.clone(), lots: Vec::new(), digests: Vec::new() };
        for j in 0..self.plan.makers.len() {
            let a = lot::sort(group, &shape, &self.counted.deal, self.plan.makers[j]).key;
            sought.lots.push(a);
            sought.digests.extend_from_slice(self.counted.digest(group, self.plan.makers[j], a));
        }
        let (found, named) = self.counted.openings(group, &sought, replies, seed);
        let found = match found {
            Ok(found) => found,
            Err(fault) => return Err(stop(fault, named, self)),
        };
        let sid = self.counted.opened.sid;
        let t =
            match lot::open_key(&sid, &sought.dealers, &sought.lots, &sought.digests, &found, &self.plan.sum)
            {
                Ok(t) => t,
                Err(_) => return Err(stop(Fault::Spoiled, named, self)),
            };
        let pk = public_key(group, &t);
        let key = match PublicKey::expand(Set::MlDsa65, &pk) {
            Some(key) => key,
            None => return Err(stop(Fault::Spoiled, named, self)),
        };
        let layout = Layout::new(group, &shape, &self.counted.deal, &self.plan.passing);
        Ok((Key { counted: self.counted, plan: self.digest, layout, pk, key, named }, found))
    }
}

/// One attempt at one index.
pub struct Attempt {
    plan: Digest,
    index: usize,
    mu: [u8; 64],
    sum: VecK,
    challenge: Option<Challenge>,
    /// Senders of false shares in the last call of [Key::open] that read replies, if 2f + 1 shares agreed.
    pub named: Vec<u8>,
}

/// The end of an attempt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// A signature that verifies, and the parties whose shares of the response were false, as far as decoding ran.
    Signed(Vec<u8>, Vec<u8>),
    /// The true response does not give a signature. Start again at a new index.
    Missed,
}

impl Key {
    /// The encoded public key.
    pub fn public_key(&self) -> &[u8] {
        &self.pk
    }

    /// The number of nonces.
    pub fn nonces(&self) -> usize {
        self.layout.nonces
    }

    /// The digest of the plan, which names the key's session.
    pub fn plan(&self) -> &Digest {
        &self.plan
    }

    /// The card, from the first f + 1 vouches that verify.
    pub fn card(&self, group: &Group, vouches: &[Vec<u8>]) -> Result<Vec<u8>, Fault> {
        self.counted.opened.on(group)?;
        let v = card::statement(group, &self.pk, &self.counted.opened.terms);
        let mut parties = Vec::new();
        let mut signatures = Vec::new();
        for l in 1..group.n + 1 {
            if parties.len() < group.f + 1
                && l <= vouches.len()
                && card::vouched(group, l as u8, &v, &vouches[l - 1])
            {
                parties.push(l as u8);
                signatures.extend_from_slice(&vouches[l - 1]);
            }
        }
        if parties.len() < group.f + 1 {
            return Err(Fault::TooFew);
        }
        let mut out = v[64..].to_vec();
        out.extend_from_slice(&parties);
        out.extend_from_slice(&signatures);
        Ok(out)
    }

    /// The request of round 1 for index v.
    pub fn request(
        &self,
        group: &Group,
        v: usize,
        ctx: &[u8],
        message: &[u8],
    ) -> Result<(Attempt, Vec<u8>), Fault> {
        self.counted.opened.on(group)?;
        let mu = message_hash(&key_hash(&self.pk), ctx, message).ok_or(Fault::Request)?;
        if v >= self.layout.nonces {
            return Err(Fault::Request);
        }
        let sum = self.counted.nonce_sum(group, &self.layout, v);
        let mut request = (v as u32).to_le_bytes().to_vec();
        put_polys(&mut request, &sum, K, group.row.w_bits);
        Ok((Attempt { plan: self.plan, index: v, mu, sum, challenge: None, named: Vec::new() }, request))
    }

    /// The lots of nonce v.
    fn sought(&self, group: &Group, v: usize) -> Sought {
        let mut sought = Sought { dealers: Vec::new(), lots: Vec::new(), digests: Vec::new() };
        for j in 0..group.f + 1 {
            let (i, a) = self.layout.place(v, j);
            sought.dealers.push(i);
            sought.lots.push(a);
            sought.digests.extend_from_slice(self.counted.digest(group, i, a));
        }
        sought
    }

    /// From the shares of round 2 to the openings, which round 3 delivers. The seed is fresh and secret. The attempt
    /// takes the senders of false shares on each result but [Fault::Request], which leaves it as it was.
    pub fn open(
        &self,
        group: &Group,
        at: &mut Attempt,
        replies: &[Vec<u8>],
        seed: &Seed,
    ) -> Result<Vec<u8>, Fault> {
        self.counted.opened.on(group)?;
        if at.plan != self.plan || at.index >= self.layout.nonces {
            return Err(Fault::Request);
        }
        let (found, named) = self.counted.openings(group, &self.sought(group, at.index), replies, seed);
        at.named = named;
        let found = found?;
        let bits = group.row.w_bits;
        let (_, rounded) = self.layout.open(&self.counted.opened.sid, at.index, &found, &at.sum, bits);
        let w = dec_vector(&rounded, bits);
        at.challenge = Some(Challenge::new(&w, &group.basis.column, group.row.radius, &at.mu));
        Ok(found)
    }

    fn assemble(&self, found: &Challenge, values: &[u32]) -> Option<Vec<u8>> {
        let mut z = [[0; 256]; L];
        for i in 0..L {
            z[i].copy_from_slice(&values[256 * i..256 * (i + 1)]);
        }
        z[0][found.kappa as usize] = add(z[0][found.kappa as usize], 1);
        let mut signature = vec![0; SIG_LEN];
        if self.key.assemble(&found.c_tilde, &z, &found.w1, &mut signature) { Some(signature) } else { None }
    }

    /// From round 3 to a signature. It tries the first f + 1 senders, then decodes on the fresh, secret seed.
    pub fn combine(
        &self,
        group: &Group,
        at: &Attempt,
        replies: &[Vec<u8>],
        seed: &Seed,
    ) -> Result<Outcome, Fault> {
        self.counted.opened.on(group)?;
        if at.plan != self.plan {
            return Err(Fault::Request);
        }
        let found = match &at.challenge {
            Some(found) => found,
            None => return Err(Fault::Request),
        };
        let (points, rows) = vectors(group, replies, 256 * L);
        if points.len() < group.f + 1 {
            return Err(Fault::TooFew);
        }
        if let Some(signature) = self.assemble(found, &at_zero(&points, &rows, group.f + 1)) {
            return Ok(Outcome::Signed(signature, Vec::new()));
        }
        let weights = label::coordinator(seed, 2 * 256 * L);
        let (values, liars) = robust(&points, &rows, group.f, &weights).ok_or(Fault::TooFew)?;
        match self.assemble(found, &values) {
            Some(signature) => Ok(Outcome::Signed(signature, liars)),
            None => Ok(Outcome::Missed),
        }
    }
}
