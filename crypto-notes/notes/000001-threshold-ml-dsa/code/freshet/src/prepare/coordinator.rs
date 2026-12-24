//! The coordinator, trusted for progress alone. All that it handles but its own seeds is public or encrypted.
//!
//! Replies come as one string for each party, which is empty for a party that sent nothing. The calls fits,
//! examine and entry take a shared borrow, so that a host can run them side by side.
use crate::members::head;
use crate::prepare::lot::{self, MINUS, Sorted};
use crate::prepare::party::{COMPLAINT, Plan, join_body, table};
use crate::prepare::shape::{
    ECHO_LEN, Group, KEM_LEN, KEY_BODY_LEN, LEAF_LEN, OPENING_LEN, SEED, SEED_LEN, SPOT_TESTS, Shape,
};
use crate::prepare::spares::{self, Slots};
use crate::prepare::values::same;
use crate::prepare::{Seed, deal, label};
use crate::steer::Steer;
use crate::table::{Entry, Table};
use crate::{Digest, SIG_LEN, card, ext};
use mldsa::ring::reduce_once;
use nilas::commit::{digest_at, digest_from};
use nilas::list::place_of;
use nilas::vector::{K, Q_BITS, VecK, add_rotated, add_rotated_bits, dec_vector, get_vector, put_polys};
use range_keys::decode::robust;
use range_keys::wire::{equal, get_values, seed_bytes};

/// Why the coordinator cannot go on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fault {
    /// Too few parties gave a usable reply.
    TooFew,
    /// The opening of a kept key lot does not give its digest. The dealer cheated.
    BadLot(u8),
    /// The group, the shape, the results or the entries do not fit.
    Request,
}

/// Fails the dealer if the showing of l stands, and gives the dealer then, or else l.
fn convict(examined: &mut Examined, stands: bool, l: u8) -> u8 {
    if stands {
        examined.passes = false;
        examined.dealer
    } else {
        l
    }
}

/// The length of the reply of party l, which is zero if the list is too short.
fn length(replies: &[Vec<u8>], l: usize) -> usize {
    if l <= replies.len() { replies[l - 1].len() } else { 0 }
}

/// The well-formed vectors of count values among the replies, cut to the first keep values, with their senders and
/// the rest.
fn vectors(
    group: &Group,
    replies: &[Vec<u8>],
    count: usize,
    keep: usize,
) -> (Vec<u32>, Vec<Vec<u32>>, Vec<Vec<u32>>) {
    let mut points = Vec::new();
    let mut rows = Vec::new();
    let mut rest = Vec::new();
    for l in 1..group.setting.n + 1 {
        if l <= replies.len()
            && let Ok(row) = get_values(&replies[l - 1], count)
        {
            points.push(l as u32);
            rows.push(row[..keep].to_vec());
            rest.push(row[keep..].to_vec());
        }
    }
    (points, rows, rest)
}

/// Adds a party to a list that does not hold it.
fn name(list: &mut Vec<u8>, party: u8) {
    if place_of(list, party).is_none() {
        list.push(party);
    }
}

fn name_all(list: &mut Vec<u8>, parties: &[u8]) {
    for k in 0..parties.len() {
        name(list, parties[k]);
    }
}

fn tags_for(group: &Group, echoes: &[Vec<u8>], l: usize) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 1..group.setting.n + 1 {
        if length(echoes, i) == ECHO_LEN * group.setting.n {
            out.extend_from_slice(&echoes[i - 1][ECHO_LEN * l..ECHO_LEN * (l + 1)]);
        } else {
            out.extend_from_slice(&[0; ECHO_LEN]);
        }
    }
    out
}

/// For each party, the tags that all senders made for it.
pub fn relay(group: &Group, echoes: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    for l in 0..group.setting.n {
        out.push(tags_for(group, echoes, l));
    }
    out
}

/// The request of round 2: the lives, with zeros for a party that sent none.
pub fn lives(group: &Group, hellos: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for l in 1..group.setting.n + 1 {
        if length(hellos, l) == 64 {
            out.extend_from_slice(&hellos[l - 1]);
        } else {
            out.extend_from_slice(&[0; 64]);
        }
    }
    out
}

/// The place of the key for dealer i in the join of l.
fn key_at(i: usize, l: usize) -> usize {
    if i < l { KEM_LEN * (i - 1) } else { KEM_LEN * (i - 2) }
}

/// The digests of the keys in a join if its keys and its signature pass, and else nothing.
fn admit(group: &Group, sid: &Digest, l: usize, join: &[u8]) -> Vec<u8> {
    let end = KEM_LEN * (group.setting.n - 1);
    if join.len() != end + SIG_LEN {
        return Vec::new();
    }
    let mut digests = Vec::new();
    let mut valid = true;
    for i in 1..group.setting.n + 1 {
        if i == l {
            digests.extend_from_slice(&[0; 64]);
        } else {
            let key = &join[key_at(i, l)..key_at(i, l) + KEM_LEN];
            valid = valid && ext::key_fits(key);
            digests.extend_from_slice(&label::key(key));
        }
    }
    if valid && group.members.verify(l, &join_body(sid, l, &digests), &join[end..]) {
        digests
    } else {
        Vec::new()
    }
}

/// The request of round 3 for dealer i.
fn invite(group: &Group, keys: &[Vec<u8>], joins: &[Vec<u8>], flags: &[u8], i: usize) -> Vec<u8> {
    let mut request = flags.to_vec();
    for l in 1..group.setting.n + 1 {
        if l != i && flags[l - 1] == 1 {
            request.extend_from_slice(&keys[l - 1]);
            request.extend_from_slice(&joins[l - 1][key_at(i, l)..key_at(i, l) + KEM_LEN]);
            request.extend_from_slice(&joins[l - 1][KEM_LEN * (group.setting.n - 1)..]);
        }
    }
    request
}

/// A session whose parties have joined. It takes dealings and verdicts.
pub struct Checking {
    shape: Shape,
    sid: Digest,
    lives: Vec<u8>,
    /// The digests of each party's keys, or nothing for an absent party.
    keys: Vec<Vec<u8>>,
    fronts: Vec<Vec<u8>>,
    backs: Vec<Vec<u8>>,
    /// The dealers that were left out, of which no dealing is taken again.
    out: Vec<bool>,
    /// Dealers that a complaint convicts, and parties whose complaint was false.
    pub named: Vec<u8>,
}

impl Checking {
    /// From the joins, each with its signature, to the requests of round 3. A party that did not join gets none.
    pub fn new(
        group: &Group,
        shape: &Shape,
        lives: &[u8],
        joins: &[Vec<u8>],
    ) -> Result<(Checking, Vec<Vec<u8>>), Fault> {
        let n = group.setting.n;
        if shape.fits(group).is_err() || lives.len() != 64 * n {
            return Err(Fault::Request);
        }
        let sid = label::session(&group.name(), lives, &shape.encode());
        let mut keys = Vec::new();
        let mut flags = Vec::new();
        let mut present = 0;
        for l in 1..n + 1 {
            if l <= joins.len() {
                keys.push(admit(group, &sid, l, &joins[l - 1]));
            } else {
                keys.push(Vec::new());
            }
            flags.push(if keys[l - 1].is_empty() { 0 } else { 1 });
            present += flags[l - 1] as usize;
        }
        if present < group.setting.t {
            return Err(Fault::TooFew);
        }
        let mut requests = Vec::new();
        for i in 1..n + 1 {
            requests.push(if flags[i - 1] == 1 {
                invite(group, &keys, joins, &flags, i)
            } else {
                Vec::new()
            });
        }
        let (fronts, backs, out) = (vec![Vec::new(); n], vec![Vec::new(); n], vec![false; n]);
        let (shape, lives) = (shape.clone(), lives.to_vec());
        Ok((Checking { shape, sid, lives, keys, fronts, backs, out, named: Vec::new() }, requests))
    }

    /// Whether this is the group of the session.
    fn on(&self, group: &Group) -> bool {
        group.setting.n == self.keys.len()
            && equal(&self.sid, &label::session(&group.name(), &self.lives, &self.shape.encode()))
    }

    /// Whether l is a number from 1 to N, and this party joined.
    pub fn joined(&self, l: usize) -> bool {
        l >= 1 && l <= self.keys.len() && !self.keys[l - 1].is_empty()
    }

    /// Keeps the first dealing of i whose parts match its sealed header, unless i was left out.
    pub fn take(&mut self, group: &Group, i: usize, front: &[u8], back: &[u8]) -> bool {
        let good = self.on(group)
            && i >= 1
            && i <= group.setting.n
            && self.joined(i)
            && self.fronts[i - 1].is_empty()
            && !self.out[i - 1]
            && front.len() == self.shape.front_len(group)
            && back.len() == self.shape.listed_at(group, self.shape.lots(group))
            && digest_at(front, 64, &label::back(back))
            && deal::sealed(group, &self.sid, i, &self.lives[64 * (i - 1)..64 * i], front);
        if good {
            self.fronts[i - 1] = front.to_vec();
            self.backs[i - 1] = back.to_vec();
        }
        good
    }

    /// The front of dealer i, or nothing if none is kept or i is no number from 1 to N.
    pub fn front(&self, i: usize) -> &[u8] {
        if i >= 1 && i <= self.fronts.len() { &self.fronts[i - 1] } else { &self.lives[..0] }
    }

    /// Whether this is the parcel that the header of dealer i names for l.
    pub fn fits(&self, group: &Group, i: usize, l: usize, parcel: &[u8]) -> bool {
        let n = group.setting.n;
        if !self.on(group) {
            return false;
        }
        if i < 1 || i > n || l < 1 || l > n || i == l || self.fronts[i - 1].is_empty() || !self.joined(l) {
            return false;
        }
        parcel.len() == self.shape.parcel_len(group, i, l)
            && deal::named(&self.fronts[i - 1], l, &self.keys[l - 1][64 * (i - 1)..64 * i], parcel)
    }

    /// Leaves out dealer i for good, as one that did not supply a parcel or was caught before. A number outside 1 to N
    /// changes nothing.
    pub fn leave_out(&mut self, i: usize) {
        if i >= 1 && i <= self.fronts.len() {
            self.fronts[i - 1] = Vec::new();
            self.backs[i - 1] = Vec::new();
            self.out[i - 1] = true;
        }
    }

    fn convicts(&self, group: &Group, i: usize, l: usize, seed: &[u8; 64], parcel: &[u8]) -> bool {
        let header = &self.fronts[i - 1][..group.header_len()];
        digest_at(&self.keys[l - 1], 64 * (i - 1), &label::key(&ext::public_key(seed)))
            && self.fits(group, i, l, parcel)
            && deal::receive(group, &self.shape, &self.sid, i, l, header, parcel, seed).is_err()
    }

    /// The length that the verdicts at the head of a reply ask for.
    fn verdicts_len(&self, group: &Group, l: usize, verdicts: &[u8]) -> usize {
        let mut len = group.setting.n;
        for i in 1..group.setting.n + 1 {
            if verdicts[i - 1] == COMPLAINT {
                len += 64 + self.shape.parcel_len(group, i, l);
            }
        }
        len
    }

    /// Takes the reply of l in round 4. It leaves out each convicted dealer, and stops at a false complaint. A
    /// complaint about a dealer whose dealing is not kept changes nothing.
    pub fn judge(&mut self, group: &Group, l: usize, verdicts: &[u8]) {
        let n = group.setting.n;
        if !self.on(group) || l < 1 || l > n || !self.joined(l) || verdicts.len() < n {
            return;
        }
        let mut honest = verdicts.len() == self.verdicts_len(group, l, verdicts);
        let mut at = n;
        for i in 1..n + 1 {
            if honest && verdicts[i - 1] == COMPLAINT {
                let end = at + 64 + self.shape.parcel_len(group, i, l);
                if !self.fronts[i - 1].is_empty() {
                    honest = self.convicts(group, i, l, &digest_from(verdicts, at), &verdicts[at + 64..end]);
                    let cheater = if honest { i } else { l };
                    name(&mut self.named, cheater as u8);
                    if honest {
                        self.leave_out(i);
                    }
                }
                at = end;
            }
        }
    }

    /// The request of round 5. The salt is fresh.
    pub fn count(self, group: &Group, salt: &[u8; 32]) -> Result<(Counted, Vec<u8>), Fault> {
        if !self.on(group) {
            return Err(Fault::Request);
        }
        let mut request = salt.to_vec();
        let mut headers = Vec::new();
        for i in 1..group.setting.n + 1 {
            if !self.fronts[i - 1].is_empty() {
                let header = &self.fronts[i - 1][..group.header_len()];
                headers.extend_from_slice(&label::header(&self.sid, i as u8, header));
                request.push(i as u8);
            }
        }
        let dealers = request[32..].to_vec();
        if dealers.len() < group.setting.t {
            return Err(Fault::TooFew);
        }
        let deal = label::deal(&self.sid, &request, &headers);
        let sorted = lot::sort_all(group, &self.shape, &deal, &dealers);
        Ok((Counted { dealt: self, dealers, deal, sorted }, request))
    }
}

/// A session after the first decision.
pub struct Counted {
    dealt: Checking,
    dealers: Vec<u8>,
    deal: Digest,
    sorted: Vec<Sorted>,
}

/// A session with the seeds of all spares.
pub struct Judging {
    counted: Counted,
    seeds: Vec<u32>,
    senders: Vec<u32>,
    sums: Vec<Vec<u32>>,
    slots: Slots,
}

/// What the seeds and sums show of one dealer.
pub struct Examined {
    deal: Digest,
    dealer: u8,
    passes: bool,
    /// Whether a body, digest or dealt opening differs from what its seed gives.
    caught: bool,
    /// The openings of its spare nonce lots.
    openings: Vec<u8>,
    /// The senders whose sums do not fit.
    misfits: Vec<u8>,
}

impl Counted {
    /// The counted dealers.
    pub fn dealers(&self) -> &[u8] {
        &self.dealers
    }

    /// From the replies of round 6 to the seeds of the spares. The seed is fresh and secret.
    pub fn spares(mut self, group: &Group, replies: &[Vec<u8>], seed: &Seed) -> Result<Judging, Fault> {
        if !self.dealt.on(group) {
            return Err(Fault::Request);
        }
        let len = self.dealt.shape.opened() * self.dealers.len();
        let (senders, rows, sums) = vectors(group, replies, len + SPOT_TESTS * self.dealers.len(), len);
        let found = robust(&senders, &rows, group.setting.f, &label::coins(seed, 2 * len));
        let (seeds, liars) = found.ok_or(Fault::TooFew)?;
        for j in 0..liars.len() {
            name(&mut self.dealt.named, liars[j]);
        }
        Ok(Judging { counted: self, seeds, senders, sums, slots: Slots::new(group) })
    }

    fn body(&self, group: &Group, i: u8, a: usize) -> &[u8] {
        let shape = &self.dealt.shape;
        &self.dealt.backs[i as usize - 1][shape.body_at(group, a)..shape.body_at(group, a + 1)]
    }

    fn digests(&self, i: u8) -> &[u8] {
        let front = &self.dealt.fronts[i as usize - 1];
        &front[front.len() - 64 * self.dealt.shape.key_lots()..]
    }

    /// The opening that the list and the master give for nonce lot a.
    fn opening(&self, group: &Group, i: u8, a: usize, master: &[u8]) -> [u8; OPENING_LEN] {
        let at = self.dealt.shape.listed_at(group, a);
        label::listed(&self.dealt.sid, i, a, master, &self.dealt.backs[i as usize - 1][at..at + OPENING_LEN])
    }
}

impl Judging {
    /// The number of counted dealers.
    pub fn dealers(&self) -> usize {
        self.counted.dealers.len()
    }

    /// The values that the senders gave for repeat r of the dealer at place j.
    fn given(&self, j: usize, r: usize) -> Vec<u32> {
        let mut out = Vec::new();
        for k in 0..self.senders.len() {
            out.push(self.sums[k][SPOT_TESTS * j + r]);
        }
        out
    }

    /// Whether the results are those of this deal, one for each counted dealer, in order.
    fn ordered(&self, examined: &[Examined]) -> bool {
        let mut good = examined.len() == self.counted.dealers.len();
        for j in 0..examined.len() {
            good = good
                && examined[j].dealer == self.counted.dealers[j]
                && equal(&examined[j].deal, &self.counted.deal);
        }
        good
    }

    /// Forms the spares of the counted dealer at place j again, and finds the senders whose sums do not fit. Under
    /// another group, or at a place with no dealer, the result names no dealer, and later calls refuse it.
    pub fn examine(&self, group: &Group, j: usize) -> Examined {
        if !self.counted.dealt.on(group) || j >= self.counted.dealers.len() {
            return Examined {
                deal: [0; 64],
                dealer: 0,
                passes: false,
                caught: false,
                openings: Vec::new(),
                misfits: Vec::new(),
            };
        }
        let c = &self.counted;
        let (i, shape) = (c.dealers[j], &c.dealt.shape);
        let spare = &c.sorted[i as usize - 1].spare;
        let mut rows = vec![vec![0; group.width() * spare.len()]; group.setting.slots];
        let mut out = Examined {
            deal: c.deal,
            dealer: i,
            passes: true,
            caught: false,
            openings: Vec::new(),
            misfits: Vec::new(),
        };
        for x in 0..spare.len() {
            let seed = seed_bytes(&self.seeds, shape.opened() * j + SEED * x);
            let a = spare[x];
            let formed = lot::form(group, shape, &c.dealt.sid, i, a, &seed, &mut rows, group.width() * x);
            out.passes = out.passes && equal(&formed.body, c.body(group, i, a));
            if a < shape.key_lots() {
                let dealt = &self.seeds[shape.opened() * j + SEED * (spare.len() + x)..];
                out.passes = out.passes
                    && digest_at(c.digests(i), 64 * a, &formed.digest)
                    && same(&formed.drawn.values, dealt);
            } else {
                out.openings.extend_from_slice(&formed.drawn.bytes);
            }
        }
        out.caught = !out.passes;
        let weights = spares::weights(group, shape, &c.deal, i);
        let mut at_slots = Vec::new();
        for s in 0..rows.len() {
            spares::sums(group, &rows[s], &weights, &mut at_slots);
        }
        let mut fits = vec![true; self.senders.len()];
        for r in 0..SPOT_TESTS {
            let mut slots = Vec::new();
            for s in 0..rows.len() {
                slots.push(at_slots[SPOT_TESTS * s + r]);
            }
            self.slots.sift(group, &self.senders, &self.given(j, r), &slots, &mut fits);
        }
        for k in 0..fits.len() {
            if !fits[k] {
                out.misfits.push(self.senders[k] as u8);
            }
        }
        // With 2f fitting senders, f honest ones fix the polynomial of an honest dealer.
        out.passes = out.passes && self.senders.len() - out.misfits.len() >= 2 * group.setting.f;
        out
    }

    /// The passing dealers, rising, for which the sums of party l do not fit, so that it must show. A number outside
    /// 1 to N has none.
    pub fn disputes(&self, examined: &[Examined], l: usize) -> Vec<u8> {
        let mut out = Vec::new();
        if l < 1 || l > self.counted.dealt.keys.len() {
            return out;
        }
        for j in 0..examined.len() {
            if examined[j].passes && place_of(&examined[j].misfits, l as u8).is_some() {
                out.push(examined[j].dealer);
            }
        }
        out
    }

    /// Whether 2f senders fit the sums of this result.
    fn fixed(&self, group: &Group, result: &Examined) -> bool {
        self.senders.len().saturating_sub(result.misfits.len()) >= 2 * group.setting.f
    }

    /// The dealers, rising, that are not caught and that fewer than 2f senders fit. Each sender shows for them. If they
    /// are more than f, an honest one is among them and replies are missing, so the list is empty. It is empty too
    /// under another group, and on results that are not one for each counted dealer, in order.
    pub fn short(&self, group: &Group, examined: &[Examined]) -> Vec<u8> {
        let mut out = Vec::new();
        if !self.counted.dealt.on(group) || !self.ordered(examined) {
            return out;
        }
        for j in 0..examined.len() {
            if !examined[j].caught && !self.fixed(group, &examined[j]) {
                out.push(examined[j].dealer);
            }
        }
        if out.len() > group.setting.f { Vec::new() } else { out }
    }

    /// Whether the showing of l holds the committed points of the dealer at place j, and these give the sums of l.
    fn stands(&self, group: &Group, j: usize, l: usize, showing: &[u8]) -> bool {
        let c = &self.counted;
        let (i, at) = (c.dealers[j], group.roots_at() + LEAF_LEN * (l - 1));
        let root = &c.dealt.fronts[i as usize - 1][at..at + LEAF_LEN];
        let pair = label::pair(&c.dealt.sid, i, l as u8);
        let points =
            spares::shown(group, &c.dealt.shape, &pair, root, &c.sorted[i as usize - 1].spare, showing);
        let mut k = 0;
        while k < self.senders.len() && self.senders[k] != l as u32 {
            k += 1;
        }
        match points {
            Some(points) if k < self.senders.len() => {
                let mut sums = Vec::new();
                spares::sums(group, &points, &spares::weights(group, &c.dealt.shape, &c.deal, i), &mut sums);
                same(&sums, &self.sums[k][SPOT_TESTS * j..SPOT_TESTS * (j + 1)])
            }
            _ => false,
        }
    }

    /// Takes the showing of l for the dealers that it was asked for. A showing that stands fails the dealer. It names
    /// the dealer if 2f senders fit, since the dealer's own points then miss the true slots. One that does not stand
    /// names l. Results that are not one for each counted dealer, in order, change nothing.
    pub fn settle(
        &mut self,
        group: &Group,
        examined: &mut [Examined],
        l: usize,
        asked: &[u8],
        showing: &[u8],
    ) {
        if !self.counted.dealt.on(group) || !self.ordered(examined) {
            return;
        }
        let each = self.counted.dealt.shape.showing_len(group);
        if l < 1 || l > group.setting.n || showing.len() != each * asked.len() {
            return;
        }
        let mut honest = true;
        for j in 0..examined.len() {
            if let Some(x) = place_of(asked, examined[j].dealer)
                && honest
                && place_of(&examined[j].misfits, l as u8).is_some()
            {
                honest = self.stands(group, j, l, &showing[each * x..each * (x + 1)]);
                let fixed = self.fixed(group, &examined[j]);
                let cheater = convict(&mut examined[j], honest, l as u8);
                if fixed || !honest {
                    name(&mut self.counted.dealt.named, cheater);
                }
            }
        }
    }

    /// The senders whose showing for the dealer at place j stands, with their sums, and those whose showing has its
    /// length and does not stand.
    fn standing(&self, group: &Group, j: usize, showings: &[Vec<u8>]) -> (Vec<u32>, Vec<Vec<u32>>, Vec<u8>) {
        let each = self.counted.dealt.shape.showing_len(group);
        let (mut senders, mut sums, mut fallen) = (Vec::new(), Vec::new(), Vec::new());
        for k in 0..self.senders.len() {
            let l = self.senders[k] as usize;
            if length(showings, l) == each {
                if self.stands(group, j, l, &showings[l - 1]) {
                    senders.push(self.senders[k]);
                    sums.push(self.sums[k].clone());
                } else {
                    fallen.push(l as u8);
                }
            }
        }
        (senders, sums, fallen)
    }

    /// Takes one string of each party, its part for the counted dealer at place j, which [Judging::short] lists. It
    /// names each sender whose string has the length of a showing and does not stand. It names the dealer if more
    /// than f showings stand and the sums of their senders lie on no polynomial of degree e with the true slots, since
    /// these sums are those of the dealer's own points.
    pub fn expose(&mut self, group: &Group, j: usize, showings: &[Vec<u8>]) {
        if !self.counted.dealt.on(group) || j >= self.counted.dealers.len() {
            return;
        }
        let (senders, sums, fallen) = self.standing(group, j, showings);
        name_all(&mut self.counted.dealt.named, &fallen);
        if senders.len() > group.setting.f {
            let senders = core::mem::replace(&mut self.senders, senders);
            let sums = core::mem::replace(&mut self.sums, sums);
            let again = self.examine(group, j);
            self.senders = senders;
            self.sums = sums;
            if !again.misfits.is_empty() {
                name(&mut self.counted.dealt.named, again.dealer);
            }
        }
    }

    /// The parties found to have cheated so far, with the dealers whose spares differ from their seeds.
    pub fn named(&self, examined: &[Examined]) -> Vec<u8> {
        let mut out = self.counted.dealt.named.clone();
        if !self.ordered(examined) {
            return out;
        }
        for j in 0..examined.len() {
            if examined[j].caught {
                name(&mut out, examined[j].dealer);
            }
        }
        out
    }

    /// The request of round 7, from the results in the order of the dealers. The seed is fresh and secret.
    pub fn plan(
        mut self,
        group: &Group,
        examined: Vec<Examined>,
        seed: &Seed,
    ) -> Result<(Planned, Vec<u8>), Fault> {
        if !self.counted.dealt.on(group) || !self.ordered(&examined) {
            return Err(Fault::Request);
        }
        self.counted.dealt.named = self.named(&examined);
        let mut passing = Vec::new();
        let mut openings = vec![Vec::new(); group.setting.n];
        for j in 0..examined.len() {
            if examined[j].passes {
                passing.push(examined[j].dealer);
                openings[examined[j].dealer as usize - 1] = examined[j].openings.clone();
            }
        }
        if passing.len() <= group.setting.f {
            return Err(Fault::TooFew);
        }
        let draws = label::coins(seed, passing.len());
        for j in 0..passing.len() {
            let r = j + draws[j] as usize % (passing.len() - j);
            passing.swap(j, r);
        }
        let mut makers = Vec::new();
        for i in 1..group.setting.n as u8 + 1 {
            if place_of(&passing[..group.setting.f + 1], i).is_some() {
                makers.push(i);
            }
        }
        let counted = self.counted;
        let mut sums = vec![[[0; 256]; K]; counted.dealt.shape.keys()];
        for x in 0..sums.len() * makers.len() {
            let (k, i) = (x / makers.len(), makers[x % makers.len()]);
            let body = counted.body(group, i, counted.sorted[i as usize - 1].keys[k]);
            add_rotated(&mut sums[k], &reduced(&get_vector(body, 0, Q_BITS)), 0);
        }
        let mut request = Vec::with_capacity(KEY_BODY_LEN * sums.len());
        for k in 0..sums.len() {
            put_polys(&mut request, &sums[k], K, Q_BITS);
        }
        request.extend_from_slice(&makers);
        request.extend_from_slice(&passing);
        let digest = label::plan(&counted.deal, &request);
        Ok((Planned { counted, plan: Plan { passing, makers, sums }, digest, openings }, request))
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

/// A session after the second decision.
pub struct Planned {
    counted: Counted,
    plan: Plan,
    digest: Digest,
    openings: Vec<Vec<u8>>,
}

/// A session with its keys and masters.
pub struct Tabling {
    planned: Planned,
    keys: Vec<u8>,
    opened: Vec<u8>,
    /// The master of each passing dealer whose list fits its spares, or nothing.
    masters: Vec<Vec<u8>>,
    steer: Steer,
}

impl Planned {
    /// Whether the list of dealer i, under this master, gives the openings of its spare nonce lots.
    fn lists(&self, group: &Group, i: u8, master: &[u8]) -> bool {
        let spare = &self.counted.sorted[i as usize - 1].spare;
        let from = spare.len() - self.counted.dealt.shape.spare_nonces;
        let mut found = Vec::new();
        for x in from..spare.len() {
            found.extend_from_slice(&self.counted.opening(group, i, spare[x], master));
        }
        found == self.openings[i as usize - 1]
    }

    /// From the replies of round 8 to keys and masters. The seed is fresh and secret. Beside [Fault::BadLot] stands the
    /// list that [Tabling::named] gives after a pass, and beside another fault an empty list.
    pub fn open(
        mut self,
        group: &Group,
        replies: &[Vec<u8>],
        seed: &Seed,
    ) -> Result<Tabling, (Fault, Vec<u8>)> {
        if !self.counted.dealt.on(group) {
            return Err((Fault::Request, Vec::new()));
        }
        let cut = self.plan.sums.len() * self.plan.makers.len();
        let len = SEED * (cut + self.plan.passing.len());
        let (senders, rows, _) = vectors(group, replies, len, len);
        let found = robust(&senders, &rows, group.setting.f, &label::coins(seed, 2 * len));
        let (values, liars) = found.ok_or((Fault::TooFew, Vec::new()))?;
        let mut opened = Vec::with_capacity(SEED_LEN * cut);
        for x in 0..cut {
            opened.extend_from_slice(&seed_bytes(&values, SEED * x));
        }
        let mut digests = vec![Vec::new(); group.setting.n];
        let mut masters = vec![Vec::new(); group.setting.n];
        for j in 0..self.plan.passing.len() {
            let i = self.plan.passing[j];
            let master = seed_bytes(&values, SEED * (cut + j));
            digests[i as usize - 1] = self.counted.digests(i).to_vec();
            if self.lists(group, i, &master) {
                masters[i as usize - 1] = master.to_vec();
            } else {
                name(&mut self.counted.dealt.named, i);
            }
        }
        for j in 0..liars.len() {
            name(&mut self.counted.dealt.named, liars[j]);
        }
        match self.plan.keys(group, &self.counted.dealt.sid, &self.counted.sorted, &digests, &opened) {
            Ok(keys) => {
                Ok(Tabling { planned: self, keys, opened, masters, steer: Steer::new(&group.basis.a) })
            }
            Err(dealer) => Err((Fault::BadLot(dealer), self.counted.dealt.named)),
        }
    }
}

impl Tabling {
    /// The number of nonces.
    pub fn nonces(&self, group: &Group) -> usize {
        self.planned.counted.dealt.shape.nonces(group, self.planned.plan.passing.len())
    }

    /// All parties found to have cheated in this session.
    pub fn named(&self) -> &[u8] {
        &self.planned.counted.dealt.named
    }

    /// The entry of nonce v under the best of 512 times shifts shifts, or nothing if one of its dealers listed falsely,
    /// if there is no such nonce or if shifts is above 16.
    pub fn entry(&self, group: &Group, v: usize, shifts: u16) -> Vec<u8> {
        if !self.planned.counted.dealt.on(group) || v >= self.nonces(group) || shifts > 16 {
            return Vec::new();
        }
        let (p, bits) = (&self.planned, group.setting.bits);
        let spins = label::spins(&p.digest, v, group.setting.f + 1);
        let mut sum = [[0; 256]; K];
        let mut good = true;
        for j in 0..spins.len() {
            let (i, a) = lot::place(group, &p.counted.sorted, &p.plan.passing, v, j);
            let master = &self.masters[i as usize - 1];
            let pad = label::cover(&p.counted.dealt.sid, i, a, &p.counted.opening(group, i, a, master), bits);
            let mut image = get_vector(p.counted.body(group, i, a), 0, bits);
            add_rotated_bits(&mut image, &pad, MINUS, bits);
            add_rotated_bits(&mut sum, &image, spins[j], bits);
            good = good && !master.is_empty();
        }
        let mut out = Vec::new();
        if good {
            self.steer.entry(v as u32, &dec_vector(&sum, bits), shifts).put(&mut out);
        }
        out
    }

    /// The table and the request of round 9. entries holds the result of [Tabling::entry] for each nonce. In the block
    /// of each key, the nonces that are left serve the first views.
    pub fn close(&self, group: &Group, entries: &[Vec<u8>]) -> Result<(Table, Vec<u8>), Fault> {
        if !self.planned.counted.dealt.on(group) {
            return Err(Fault::Request);
        }
        let shape = &self.planned.counted.dealt.shape;
        let mut all = Vec::new();
        let mut next = 0;
        for v in 0..shape.views {
            let end = (v / shape.span + 1) * shape.span;
            next = skip(entries, if v % shape.span == 0 { v } else { next }, end);
            if next < end && next < entries.len() {
                all.extend_from_slice(&entries[next]);
                next += 1;
            } else {
                Entry::put_none(&mut all);
            }
        }
        let mut base = Vec::new();
        for b in 0..group.setting.t {
            base.push(self.planned.counted.dealers[b] as u32);
        }
        let mut request = self.opened.clone();
        request.extend_from_slice(&all);
        match table(group, shape, &self.planned.digest, self.keys.clone(), &base, &all) {
            Ok(table) => Ok((table, request)),
            Err(_) => Err(Fault::Request),
        }
    }
}

/// The first place from at on, below end, that holds an entry.
fn skip(entries: &[Vec<u8>], at: usize, end: usize) -> usize {
    let mut at = at;
    while at < end && at < entries.len() && entries[at].is_empty() {
        at += 1;
    }
    at
}

/// The card, from the first count vouches that verify.
pub fn card(group: &Group, table: &Table, vouches: &[Vec<u8>], count: usize) -> Result<Vec<u8>, Fault> {
    let body = card::statement(&group.members, &table.tab, &table.terms);
    let mut who = Vec::new();
    let mut signatures = Vec::new();
    for l in 1..group.setting.n + 1 {
        if who.len() < count && l <= vouches.len() && group.members.verify(l, &body, &vouches[l - 1]) {
            who.push(l);
            signatures.extend_from_slice(&vouches[l - 1]);
        }
    }
    if who.len() < count {
        return Err(Fault::TooFew);
    }
    let mut out = card::front(&table.tab, &table.terms);
    out.extend_from_slice(&head(&group.setting, &who));
    out.extend_from_slice(&signatures);
    Ok(out)
}
