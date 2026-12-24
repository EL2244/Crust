//! A party's nine steps. Each consumes its state, so a refusal ends the party's part and a decision is echoed
//! once. The calls take and show keep the state. join and vouch give a body, which the caller signs.
use crate::decode::{evaluate, nearest};
use crate::holding::{Holding, put_elements, put_share};
use crate::members::JOIN;
use crate::prepare::deal::{self, DEAL, Dealing};
use crate::prepare::echo::Links;
use crate::prepare::lot::{self, Sorted};
use crate::prepare::shape::{
    Group, KEM_LEN, KEY_BODY_LEN, SEAL_LEN, SEED, SEED_LEN, SPOT_TESTS, Shape, VIEW,
};
use crate::prepare::values::{blend_of, to_coefficients};
use crate::prepare::{Lasting, Seed, label, spares};
use crate::setting::LOCKS;
use crate::table::{ENTRY_LEN, NONE, Table};
use crate::{Abort, Digest, PK_LEN, card, ext};
use mldsa::Set;
use mldsa::ring::sub;
use mldsa::sign::split_public;
use nilas::certificate::Identity;
use nilas::commit::{digest_from, salt_from};
use nilas::list::place_of;
use nilas::vector::{K, Q_BITS, VecK, below_q, get_vector, rotate};
use range_keys::share::{add_values, inner, sub_values};
use range_keys::wire::{equal, get_values, put_values};
use zeroize::{Zeroize, Zeroizing};

/// The verdicts of a receiver on a dealer.
pub const GOOD: u8 = 0;
/// See [GOOD]. Front or parcel did not arrive as the dealer signed them.
pub const MISSING: u8 = 1;
/// See [GOOD]. The points failed, and the seed of the key and the parcel follow.
pub const COMPLAINT: u8 = 2;

type Rows = Zeroizing<Vec<Vec<u32>>>;
/// One string for each party.
pub type Columns = Vec<Vec<u8>>;

fn one_time(seed: &[u8]) -> Result<Identity, Abort> {
    match Identity::from_seed(Set::MlDsa87, &Zeroizing::new(salt_from(seed, 0))) {
        Some(key) => Ok(key),
        None => Err(Abort::Signature),
    }
}

/// The body of a join.
pub fn join_body(sid: &Digest, party: usize, keys: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(JOIN);
    out.extend_from_slice(&label::join(sid, party as u8, keys));
    out
}

/// After round 1.
pub struct Greeted {
    group: [u8; 96],
    me: usize,
    life: Digest,
    once: Zeroizing<Vec<u8>>,
}

/// Round 1. The reply is the life of the process, the digest of its one-time key.
pub fn hello(group: &Group, me: usize, seed: &Seed, lasting: &Lasting) -> Result<(Greeted, Vec<u8>), Abort> {
    ct::wiped!(131072, {
        if me < 1 || me > group.setting.n {
            return Err(Abort::Members);
        }
        let drawn = Zeroizing::new(label::once_seed(seed, lasting, &group.members.hash, me as u8));
        let once = Zeroizing::new(drawn.to_vec());
        let life = ct::open(label::key(one_time(&once)?.public_key()));
        Ok((Greeted { group: group.name(), me, life, once }, life.to_vec()))
    })
}

/// What stays fixed in a session.
struct Session {
    group: [u8; 96],
    me: usize,
    shape: Shape,
    sid: Digest,
}

impl Session {
    fn on(&self, group: &Group) -> Result<(), Abort> {
        if self.group == group.name() && group.members.fit(&group.setting) {
            Ok(())
        } else {
            Err(Abort::Session)
        }
    }
}

/// After round 2.
pub struct Joined {
    session: Session,
    lives: Vec<u8>,
    once: Zeroizing<Vec<u8>>,
    seeds: Zeroizing<Vec<[u8; 64]>>,
    keys: Vec<u8>,
}

impl Greeted {
    /// Round 2. The request holds the lives. To give the shape is to approve it. The step gives one encapsulation key
    /// for each other party, and the body to sign.
    pub fn join(
        self,
        group: &Group,
        shape: &Shape,
        lives: &[u8],
        seed: &Seed,
        lasting: &Lasting,
    ) -> Result<(Joined, Vec<u8>, Vec<u8>), Abort> {
        ct::wiped!(32768, {
            let me = self.me;
            shape.fits(group)?;
            if lives.len() != 64 * group.setting.n {
                return Err(Abort::Malformed);
            }
            if self.group != group.name() || !equal(&lives[64 * (me - 1)..64 * me], &self.life) {
                return Err(Abort::Session);
            }
            let sid = label::session(&self.group, lives, &shape.encode());
            let mut seeds = Zeroizing::new(Vec::with_capacity(group.setting.n));
            let mut reply = Vec::new();
            let mut keys = Vec::new();
            for i in 1..group.setting.n + 1 {
                seeds.push(label::kem_seed(seed, lasting, &sid, me as u8, i as u8));
                if i == me {
                    keys.extend_from_slice(&[0; 64]);
                } else {
                    let key = ext::public_key(&seeds[i - 1]);
                    keys.extend_from_slice(&label::key(&key));
                    reply.extend_from_slice(&key);
                }
            }
            let body = join_body(&sid, me, &keys);
            let session = Session { group: self.group, me, shape: shape.clone(), sid };
            Ok((Joined { session, lives: lives.to_vec(), once: self.once, seeds, keys }, reply, body))
        })
    }
}

/// What a party holds of all dealings, by the number of the dealer less one. Points are empty unless they passed.
struct Held {
    low: Rows,
    high: Rows,
    digests: Vec<Vec<u8>>,
    headers: Vec<Digest>,
    links: Links,
    sieves: Zeroizing<Vec<label::Link>>,
    /// For each power of Y, the coefficients of the rows that the party dealt.
    rows: Rows,
}

/// What a dealer sends.
pub struct Deal {
    /// Header, seal and digests, for all.
    pub front: Vec<u8>,
    /// Bodies and listed openings, for the coordinator.
    pub back: Vec<u8>,
    /// One parcel for each party that joined, and nothing for the others.
    pub parcels: Vec<Vec<u8>>,
}

/// After round 3.
pub struct Dealt {
    session: Session,
    seeds: Zeroizing<Vec<[u8; 64]>>,
    keys: Vec<u8>,
    lives: Vec<Digest>,
    held: Held,
    verdicts: Vec<u8>,
    complaints: Vec<Vec<u8>>,
}

/// The other parties whose flag is set, if each flag is 0 or 1.
fn flagged(group: &Group, me: usize, request: &[u8]) -> Result<Vec<usize>, Abort> {
    if request.len() < group.setting.n {
        return Err(Abort::Malformed);
    }
    let mut present = Vec::new();
    let mut good = true;
    for l in 1..group.setting.n + 1 {
        if request[l - 1] > 1 {
            good = false;
        }
        if l != me && request[l - 1] == 1 {
            present.push(l);
        }
    }
    if good { Ok(present) } else { Err(Abort::Malformed) }
}

/// The ciphertexts and secrets for all parties. An absent party gets no ciphertext, and its secret is the coins.
struct Keys {
    digests: Vec<Digest>,
    ciphertexts: Vec<Vec<u8>>,
    secrets: Zeroizing<Vec<[u8; 32]>>,
}

fn encapsulate_all(group: &Group, present: &[usize], parts: &[u8], coins: &[u8]) -> Result<Keys, Abort> {
    let n = group.setting.n;
    let mut keys = Keys {
        digests: vec![[0; 64]; n],
        ciphertexts: vec![Vec::new(); n],
        secrets: Zeroizing::new(Vec::with_capacity(n)),
    };
    for l in 0..n {
        keys.secrets.push(salt_from(coins, 32 * l));
    }
    let mut good = true;
    for j in 0..present.len() {
        let at = group.shown_join_len() * j + 64 * n;
        match ext::seal(&parts[at..at + KEM_LEN], &keys.secrets[present[j] - 1]) {
            Some((ciphertext, secret)) => {
                keys.digests[present[j] - 1] = label::key(&parts[at..at + KEM_LEN]);
                keys.ciphertexts[present[j] - 1] = ciphertext;
                keys.secrets[present[j] - 1] = secret;
            }
            None => good = false,
        }
    }
    if good { Ok(keys) } else { Err(Abort::Malformed) }
}

/// For each power of Y, the coefficients of the polynomials through the rows at these points. places names the rows.
fn coefficients(rows: &[Vec<u32>], places: &[u32], points: &[u32], at: usize, n: usize) -> Rows {
    let weights = to_coefficients(points);
    let mut out = Zeroizing::new(Vec::with_capacity(points.len()));
    for e in 0..points.len() {
        out.push(blend_of(rows, places, &weights[e], at, n));
    }
    out
}

/// The numbers from 1 to n.
fn count_to(n: usize) -> Vec<u32> {
    let mut out = Vec::new();
    for j in 0..n {
        out.push(j as u32 + 1);
    }
    out
}

impl Joined {
    /// Whether l signed the part of its join that this dealer is shown.
    fn shows(&self, group: &Group, l: usize, part: &[u8]) -> bool {
        let (me, keys) = (self.session.me, 64 * group.setting.n);
        equal(&part[64 * (me - 1)..64 * me], &label::key(&part[keys..keys + KEM_LEN]))
            && group.members.verify(
                l,
                &join_body(&self.session.sid, l, &part[..keys]),
                &part[keys + KEM_LEN..],
            )
    }

    fn admit(&self, group: &Group, request: &[u8]) -> Result<Vec<usize>, Abort> {
        self.session.on(group)?;
        let present = flagged(group, self.session.me, request)?;
        let (head, len) = (group.setting.n, group.shown_join_len());
        if present.len() + 1 < group.setting.t {
            return Err(Abort::Session);
        }
        if request.len() != head + len * present.len() {
            return Err(Abort::Malformed);
        }
        let mut good = true;
        for j in 0..present.len() {
            good = good && self.shows(group, present[j], &request[head + len * j..head + len * (j + 1)]);
        }
        if good { Ok(present) } else { Err(Abort::Signature) }
    }

    /// Round 3. The request holds one flag for each party, then the joins of the flagged ones.
    pub fn deal(
        self,
        group: &Group,
        request: &[u8],
        seed: &Seed,
        lasting: &Lasting,
    ) -> Result<(Dealt, Deal), Abort> {
        let drawn = self.draw(group, request, seed, lasting)?;
        drawn.seal(group)
    }

    /// The first half of round 3, which tests the request and forms the polynomials.
    pub fn draw(self, group: &Group, request: &[u8], seed: &Seed, lasting: &Lasting) -> Result<Drawn, Abort> {
        ct::wiped!(131072, {
            let present = self.admit(group, request)?;
            let (n, me, sid) = (group.setting.n, self.session.me, self.session.sid);
            let shape = &self.session.shape;
            let (coins, fresh) =
                label::dealer(seed, lasting, &sid, request, 32 * (n + 1), deal::fresh_count(group, shape));
            let (coins, fresh) = (Zeroizing::new(coins), Zeroizing::new(fresh));
            let keys = encapsulate_all(group, &present, &request[n..], &coins)?;
            let mut dealing = Dealing::new(group, shape, &sid, me as u8, &fresh);
            let base = group.low_base(me);
            for j in 1..base.len() {
                let (l, count) = (base[j] as usize, shape.low(group) + shape.high(group));
                dealing.add_stream(label::stream(&sid, me as u8, l as u8, &keys.secrets[l - 1], count));
            }
            let rnd = Zeroizing::new(coins[32 * n..].to_vec());
            Ok(Drawn { joined: self, present, keys, rnd, dealing })
        })
    }
}

/// In round 3, before the parcels are formed.
pub struct Drawn {
    joined: Joined,
    present: Vec<usize>,
    keys: Keys,
    rnd: Zeroizing<Vec<u8>>,
    /// The polynomials, which tests of cheating change.
    #[cfg(feature = "lab")]
    pub dealing: Dealing,
    #[cfg(not(feature = "lab"))]
    dealing: Dealing,
}

impl Drawn {
    /// The parcel and the root for l, or nothing and zeros for an absent party.
    fn serve(&self, group: &Group, l: usize, roots: &mut Vec<u8>) -> Vec<u8> {
        let s = &self.joined.session;
        if self.keys.ciphertexts[l - 1].is_empty() && l != s.me {
            roots.extend_from_slice(&[0; crate::prepare::shape::LEAF_LEN]);
            return Vec::new();
        }
        let mut points = self.dealing.points(group, s.me, l);
        let sieve = Zeroizing::new(label::sieve(&s.sid, s.me as u8, l as u8, &self.keys.secrets[l - 1]));
        roots.extend_from_slice(&label::root(&deal::leaves(group, &s.shape, &sieve, &points.high)));
        let mut out = Vec::new();
        if l != s.me {
            let streams = group.streams(s.me, l);
            let count = if streams { 0 } else { points.low.len() + points.high.len() };
            let stream = label::stream(&s.sid, s.me as u8, l as u8, &self.keys.secrets[l - 1], count);
            out = deal::parcel(&self.keys.ciphertexts[l - 1], &points, stream, streams);
        }
        points.low.zeroize();
        points.high.zeroize();
        out
    }

    /// The second half of round 3.
    pub fn seal(self, group: &Group) -> Result<(Dealt, Deal), Abort> {
        ct::wiped!(262144, {
            let s = &self.joined.session;
            s.on(group)?;
            let (n, me) = (group.setting.n, s.me);
            let mut links =
                Links { me, out: Vec::with_capacity(n), back: vec![[0; 98]; n], heard: vec![false; n] };
            let mut front = label::digests(&self.dealing.digests).to_vec();
            front.extend_from_slice(&label::back(&self.dealing.back));
            let mut roots = Vec::new();
            let mut parcels = Vec::new();
            for l in 1..n + 1 {
                links.out.push(label::link(&s.sid, me as u8, l as u8, &self.keys.secrets[l - 1]));
                parcels.push(self.serve(group, l, &mut roots));
                if parcels[l - 1].is_empty() {
                    front.extend_from_slice(&[0; 64]);
                } else {
                    front.extend_from_slice(&label::parcel(&self.keys.digests[l - 1], &parcels[l - 1]));
                }
            }
            front.extend_from_slice(&roots);
            self.dealing.close(group, &s.shape, &s.sid, me as u8, &mut front);
            let digest = label::header(&s.sid, me as u8, &front);
            let once = one_time(&self.joined.once)?;
            front.reserve(SEAL_LEN + self.dealing.digests.len());
            front.extend_from_slice(once.public_key());
            match once.sign(&DEAL, &digest, &Zeroizing::new(salt_from(&self.rnd, 0))) {
                Ok(signature) => front.extend_from_slice(&Zeroizing::new(signature)),
                Err(_) => return Err(Abort::Signature),
            }
            front.extend_from_slice(&self.dealing.digests);
            ct::open_slice(&front);
            let base = group.low_base(me);
            let at = s.shape.locks_at(group);
            let mut held = Held {
                low: Zeroizing::new(vec![Vec::new(); n]),
                high: Zeroizing::new(vec![Vec::new(); n]),
                digests: vec![Vec::new(); n],
                headers: vec![[0; 64]; n],
                links,
                sieves: Zeroizing::new(vec![[0; 98]; n]),
                rows: coefficients(&self.dealing.low, &count_to(base.len()), &base, at, VIEW * s.shape.views),
            };
            let own = self.dealing.points(group, me, me);
            held.sieves[me - 1] = label::sieve(&s.sid, me as u8, me as u8, &self.keys.secrets[me - 1]);
            held.low[me - 1] = own.low;
            held.high[me - 1] = own.high;
            held.digests[me - 1] = self.dealing.digests;
            held.headers[me - 1] = digest;
            let mut lives = vec![[0; 64]; n];
            for j in 0..self.present.len() {
                lives[self.present[j] - 1] = digest_from(&self.joined.lives, 64 * (self.present[j] - 1));
            }
            let mut verdicts = vec![MISSING; n];
            verdicts[me - 1] = GOOD;
            let Joined { session, seeds, keys, .. } = self.joined;
            let dealt =
                Dealt { session, seeds, keys, lives, held, verdicts, complaints: vec![Vec::new(); n] };
            Ok((dealt, Deal { front, back: self.dealing.back, parcels }))
        })
    }
}

/// After round 4.
pub struct Checked {
    session: Session,
    held: Held,
}

impl Dealt {
    /// A part of round 4: takes the front of dealer i and the parcel for this party, and gives the verdict. Only a
    /// verdict of missing can change.
    pub fn take(&mut self, group: &Group, i: usize, front: &[u8], parcel: &[u8]) -> Result<u8, Abort> {
        ct::wiped!(32768, {
            let s = &self.session;
            s.on(group)?;
            if i == 0 || i > group.setting.n {
                return Err(Abort::Malformed);
            }
            if self.verdicts[i - 1] != MISSING
                || front.len() != s.shape.front_len(group)
                || parcel.len() != s.shape.parcel_len(group, i, s.me)
                || !deal::named(front, s.me, &self.keys[64 * (i - 1)..64 * i], parcel)
                || !deal::sealed(group, &s.sid, i, &self.lives[i - 1], front)
            {
                return Ok(self.verdicts[i - 1]);
            }
            let header = &front[..group.header_len()];
            match deal::receive(group, &s.shape, &s.sid, i, s.me, header, parcel, &self.seeds[i - 1]) {
                Ok((points, link, sieve)) => {
                    self.held.sieves[i - 1] = sieve;
                    self.held.links.back[i - 1] = link;
                    self.held.links.heard[i - 1] = true;
                    self.held.low[i - 1] = points.low;
                    self.held.high[i - 1] = points.high;
                    self.held.digests[i - 1] = front[front.len() - 64 * s.shape.key_lots()..].to_vec();
                    self.held.headers[i - 1] = label::header(&s.sid, i as u8, header);
                    self.verdicts[i - 1] = GOOD;
                }
                Err(_) => {
                    self.complaints[i - 1] = parcel.to_vec();
                    self.verdicts[i - 1] = COMPLAINT;
                }
            }
            Ok(self.verdicts[i - 1])
        })
    }

    /// The length of the reply in round 4.
    fn reply_len(&self) -> usize {
        let mut len = self.verdicts.len();
        for i in 0..self.verdicts.len() {
            if self.verdicts[i] == COMPLAINT {
                len += 64 + self.complaints[i].len();
            }
        }
        len
    }

    /// The end of round 4. The reply holds one verdict for each dealer, then seed and parcel of each complaint.
    pub fn check(self) -> (Checked, Vec<u8>) {
        let mut reply = Vec::with_capacity(self.reply_len());
        reply.extend_from_slice(&self.verdicts);
        for i in 0..self.verdicts.len() {
            if self.verdicts[i] == COMPLAINT {
                reply.extend_from_slice(&self.seeds[i]);
                reply.extend_from_slice(&self.complaints[i]);
            }
        }
        ct::open_slice(&reply);
        (Checked { session: self.session, held: self.held }, reply)
    }
}

/// After round 5.
pub struct DealEchoed {
    session: Session,
    held: Held,
    counted: Vec<u8>,
    deal: Digest,
}

impl Checked {
    /// Round 5. The request holds the salt, then T or more counted dealers.
    pub fn echo(self, group: &Group, request: &[u8]) -> Result<(DealEchoed, Vec<u8>), Abort> {
        ct::wiped!(16384, {
            self.session.on(group)?;
            if request.len() < 32 {
                return Err(Abort::Malformed);
            }
            let counted = request[32..].to_vec();
            if counted.len() < group.setting.t || !group.rising(&counted) {
                return Err(Abort::Dealers);
            }
            let mut headers = Vec::new();
            let mut good = true;
            for j in 0..counted.len() {
                good = good && !self.held.low[counted[j] as usize - 1].is_empty();
                headers.extend_from_slice(&self.held.headers[counted[j] as usize - 1]);
            }
            if !good {
                return Err(Abort::Dealers);
            }
            let deal = label::deal(&self.session.sid, request, &headers);
            let reply = self.held.links.echo(&deal);
            Ok((DealEchoed { session: self.session, held: self.held, counted, deal }, reply))
        })
    }
}

/// After round 6.
pub struct Spared {
    earlier: DealEchoed,
    sorted: Vec<Sorted>,
    base: Vec<u32>,
}

impl DealEchoed {
    /// The values at X = j of all columns of this party.
    fn column(&self, group: &Group, base: &[u32], j: usize) -> Vec<u32> {
        let shape = &self.session.shape;
        let weights = group.setting.weights(base, j as u32);
        blend_of(&self.held.low, base, &weights, shape.locks_at(group), VIEW * shape.views)
    }

    /// The same under the pad of the link to j, or nothing for this party and for the base.
    fn covered(&self, group: &Group, base: &[u32], j: usize) -> Vec<u8> {
        let mut out = Vec::new();
        if j != self.session.me && place_of(&self.counted[..base.len()], j as u8).is_none() {
            let mut values = self.column(group, base, j);
            let mut pad = label::column(&self.held.links.out[j - 1], values.len());
            add_values(&mut values, &pad);
            pad.zeroize();
            ct::open_slice(&values);
            put_values(&mut out, &values);
            let stamp = ct::open(label::stamp(&self.held.links.out[j - 1], &out));
            out.extend_from_slice(&stamp);
        }
        out
    }

    /// Round 6. The request holds the tags on the deal. The reply holds the shares that open the spares, then two
    /// sums for each dealer. The step also gives one string of columns for each party outside the base.
    pub fn spares(self, group: &Group, tags: &[u8]) -> Result<(Spared, Vec<u8>, Columns), Abort> {
        ct::wiped!(16384, {
            self.session.on(group)?;
            self.held.links.hold(group, &self.deal, tags)?;
            let shape = &self.session.shape;
            let sorted = lot::sort_all(group, shape, &self.deal, &self.counted);
            let mut values = Vec::with_capacity((shape.opened() + SPOT_TESTS) * self.counted.len());
            let mut sums = Vec::with_capacity(SPOT_TESTS * self.counted.len());
            let mut base = Vec::new();
            for j in 0..self.counted.len() {
                let i = self.counted[j] as usize - 1;
                put_seeds(&mut values, &self.held.low[i], &sorted[i].spare);
                let keys = &sorted[i].spare[..shape.keys() * shape.spare_keys];
                put_seeds(&mut values, &self.held.low[i][shape.openings_at(group)..], keys);
                let points = Zeroizing::new(spares::gather(group, &self.held.high[i], &sorted[i].spare));
                spares::sums(
                    group,
                    &points,
                    &spares::weights(group, shape, &self.deal, self.counted[j]),
                    &mut sums,
                );
                if j < group.setting.t {
                    base.push(i as u32 + 1);
                }
            }
            values.extend_from_slice(&sums);
            sums.zeroize();
            ct::open_slice(&values);
            let mut reply = Vec::new();
            put_values(&mut reply, &values);
            values.zeroize();
            let mut columns = Vec::new();
            for j in 1..group.setting.n + 1 {
                columns.push(self.covered(group, &base, j));
            }
            Ok((Spared { earlier: self, sorted, base }, reply, columns))
        })
    }
}

fn put_seeds(out: &mut Vec<u32>, low: &[u32], lots: &[usize]) {
    for j in 0..lots.len() {
        out.extend_from_slice(&low[SEED * lots[j]..SEED * (lots[j] + 1)]);
    }
}

/// The second decision.
pub struct Plan {
    /// The passing dealers, in the order in which they serve.
    pub passing: Vec<u8>,
    /// The dealers of the keys.
    pub makers: Vec<u8>,
    /// For each key, the sum of the bodies of their kept lots.
    pub sums: Vec<VecK>,
}

fn inside(part: &[u8], whole: &[u8]) -> bool {
    let mut good = true;
    for j in 0..part.len() {
        good = good && place_of(whole, part[j]).is_some();
    }
    good
}

fn distinct(parties: &[u8]) -> bool {
    let mut seen = [false; 256];
    let mut good = true;
    for j in 0..parties.len() {
        good = good && !seen[parties[j] as usize];
        seen[parties[j] as usize] = true;
    }
    good
}

impl Plan {
    /// Reads the sums, the f + 1 dealers of the keys and the passing dealers.
    pub fn decode(group: &Group, shape: &Shape, counted: &[u8], bytes: &[u8]) -> Result<Plan, Abort> {
        let at = KEY_BODY_LEN * shape.keys();
        let end = at + group.setting.f + 1;
        if bytes.len() < end {
            return Err(Abort::Malformed);
        }
        let mut sums = Vec::new();
        let mut good = true;
        for k in 0..shape.keys() {
            sums.push(get_vector(bytes, KEY_BODY_LEN * k, Q_BITS));
            good = good && below_q(&sums[k], K);
        }
        if !good {
            return Err(Abort::Malformed);
        }
        let (makers, passing) = (bytes[at..end].to_vec(), bytes[end..].to_vec());
        let apart = group.rising(&makers) && distinct(&passing);
        if !apart || !inside(&passing, counted) || !inside(&makers, &passing) {
            return Err(Abort::Dealers);
        }
        Ok(Plan { passing, makers, sums })
    }

    /// The keys, if each opening holds values below q and gives its digest. Openings go by key, then maker.
    pub fn keys(
        &self,
        group: &Group,
        sid: &Digest,
        sorted: &[Sorted],
        digests: &[Vec<u8>],
        openings: &[u8],
    ) -> Result<Vec<u8>, u8> {
        let mut out = vec![0; PK_LEN * self.sums.len()];
        let mut sums = self.sums.clone();
        let mut bad = 0;
        for x in 0..sums.len() * self.makers.len() {
            let (k, i) = (x / self.makers.len(), self.makers[x % self.makers.len()]);
            let (a, listed) = (sorted[i as usize - 1].keys[k], &digests[i as usize - 1]);
            if lot::open_key(sid, i, a, listed, &openings[SEED_LEN * x..], &mut sums[k]).is_err() {
                bad = i;
            }
        }
        for k in 0..sums.len() {
            split_public(
                Set::MlDsa65,
                &group.basis.rho,
                &mut sums[k],
                &mut out[PK_LEN * k..PK_LEN * (k + 1)],
            );
        }
        if bad == 0 { Ok(out) } else { Err(bad) }
    }
}

/// After round 7.
pub struct PlanEchoed {
    earlier: Spared,
    plan: Plan,
    digest: Digest,
}

impl Spared {
    /// The length of the showings for count dealers.
    fn shown_len(&self, group: &Group, count: usize) -> usize {
        self.earlier.session.shape.showing_len(group) * count
    }

    fn put_showing(&self, group: &Group, i: usize, out: &mut Vec<u8>) {
        let (held, spare) = (&self.earlier.held, &self.sorted[i].spare);
        out.extend_from_slice(&deal::leaves(
            group,
            &self.earlier.session.shape,
            &held.sieves[i],
            &held.high[i],
        ));
        for j in 0..spare.len() {
            out.extend_from_slice(&deal::salted(group, &held.sieves[i], &held.high[i], spare[j]));
        }
    }

    /// Between rounds 6 and 7, on request: for each listed dealer, all leaves, then salt and points of each spare.
    pub fn show(&self, group: &Group, dealers: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(16384, {
            self.earlier.session.on(group)?;
            if !group.rising(dealers) || !inside(dealers, &self.earlier.counted) {
                return Err(Abort::Dealers);
            }
            let mut out = Vec::with_capacity(self.shown_len(group, dealers.len()));
            for j in 0..dealers.len() {
                self.put_showing(group, dealers[j] as usize - 1, &mut out);
            }
            ct::open_slice(&out);
            Ok(out)
        })
    }

    /// Round 7. The request is the plan.
    pub fn echo(self, group: &Group, request: &[u8]) -> Result<(PlanEchoed, Vec<u8>), Abort> {
        ct::wiped!(16384, {
            self.earlier.session.on(group)?;
            let plan = Plan::decode(group, &self.earlier.session.shape, &self.earlier.counted, request)?;
            let digest = label::plan(&self.earlier.deal, request);
            let reply = self.earlier.held.links.echo(&digest);
            Ok((PlanEchoed { earlier: self, plan, digest }, reply))
        })
    }
}

/// After round 8.
pub struct Opened {
    session: Session,
    links: Links,
    digests: Vec<Vec<u8>>,
    sorted: Vec<Sorted>,
    base: Vec<u32>,
    plan: Plan,
    digest: Digest,
    keys: Zeroizing<Vec<u32>>,
    nonces: Rows,
    /// The values of the columns at the base, by the number of the party less one.
    columns: Rows,
    /// The rows of a party of the base, or its own column at its own point.
    rows: Rows,
}

/// Adds X^g times the polynomials of a share.
fn add_turned(sum: &mut [u32], share: &[u32], g: u16) {
    let mut p = [0; 256];
    for k in 0..sum.len() / 256 {
        p.copy_from_slice(&share[256 * k..256 * (k + 1)]);
        p = rotate(&p, g);
        add_values(&mut sum[256 * k..256 * (k + 1)], &p);
    }
    p.zeroize();
}

impl PlanEchoed {
    /// The share of nonce v.
    fn nonce(&self, group: &Group, v: usize) -> Vec<u32> {
        let (d, width) = (group.setting.f + 1, group.width());
        let spins = label::spins(&self.digest, v, d);
        let mut sum = vec![0; width];
        for j in 0..d {
            let (i, a) = lot::place(group, &self.earlier.sorted, &self.plan.passing, v, j);
            add_turned(&mut sum, &self.earlier.earlier.held.high[i as usize - 1][width * a..], spins[j]);
        }
        sum
    }

    /// Round 8. The request holds the tags on the plan. The reply holds the shares of the openings of the kept key
    /// lots, then those of the masters of all passing dealers.
    pub fn open(self, group: &Group, tags: &[u8]) -> Result<(Opened, Vec<u8>), Abort> {
        ct::wiped!(16384, {
            let dealt = &self.earlier.earlier;
            dealt.session.on(group)?;
            dealt.held.links.hold(group, &self.digest, tags)?;
            let (shape, width, d) = (&dealt.session.shape, group.width(), self.plan.makers.len());
            let mut keys = Zeroizing::new(vec![0; width * shape.keys()]);
            let mut values = Vec::with_capacity(SEED * (shape.keys() * d + self.plan.passing.len()));
            for x in 0..shape.keys() * d {
                let (k, i) = (x / d, self.plan.makers[x % d] as usize - 1);
                let a = self.earlier.sorted[i].keys[k];
                add_values(&mut keys[width * k..width * (k + 1)], &dealt.held.high[i][width * a..]);
                put_seeds(&mut values, &dealt.held.low[i][shape.openings_at(group)..], &[a]);
            }
            for j in 0..self.plan.passing.len() {
                put_seeds(
                    &mut values,
                    &dealt.held.low[self.plan.passing[j] as usize - 1][shape.master_at(group)..],
                    &[0],
                );
            }
            let mut nonces = Zeroizing::new(Vec::new());
            for v in 0..shape.nonces(group, self.plan.passing.len()) {
                nonces.push(self.nonce(group, v));
            }
            let (at, len) = (shape.locks_at(group), VIEW * shape.views);
            let mut columns = Zeroizing::new(vec![Vec::new(); group.setting.n]);
            for b in 0..self.earlier.base.len() {
                let i = self.earlier.base[b] as usize - 1;
                columns[i] = dealt.held.low[i][at..at + len].to_vec();
            }
            let me = dealt.session.me;
            let outside = columns[me - 1].is_empty();
            let own = if outside { dealt.column(group, &self.earlier.base, me) } else { Vec::new() };
            ct::open_slice(&values);
            let mut reply = Vec::new();
            put_values(&mut reply, &values);
            values.zeroize();
            let Spared { earlier: DealEchoed { session, held, .. }, sorted, base } = self.earlier;
            let Held { digests, links, mut rows, .. } = held;
            if outside {
                rows = Zeroizing::new(vec![own; 1]);
            }
            let (plan, digest) = (self.plan, self.digest);
            Ok((
                Opened { session, links, digests, sorted, base, plan, digest, keys, nonces, columns, rows },
                reply,
            ))
        })
    }
}

/// What a party has at the end.
pub struct Finished {
    /// The table.
    pub table: Table,
    /// The bytes of the holding, which leave by [crate::stored::seal] alone.
    pub(crate) holding: Zeroizing<Vec<u8>>,
    /// The body of the vouch, to sign.
    pub body: Vec<u8>,
}

/// The senders whose folded values lie on one polynomial of degree f. The values are first taken less the polynomial
/// through f + 1 of them, so that the decoder reads errors and no secret.
fn sift(group: &Group, sent: &[Vec<u32>], senders: &[u32], weights: &[u32]) -> Vec<u32> {
    let d = group.setting.f + 1;
    let mut folded = Zeroizing::new(Vec::with_capacity(senders.len()));
    for j in 0..senders.len() {
        folded.push(fold(&sent[senders[j] as usize - 1], weights));
    }
    let mut errors = Vec::new();
    for j in 0..senders.len() {
        errors.push(sub(folded[j], inner(&group.setting.weights(&senders[..d], senders[j]), &folded)));
    }
    ct::open_slice(&errors);
    let mut out = Vec::new();
    if let Some(p) = nearest(&group.setting, senders, &errors, d - 1) {
        for j in 0..senders.len() {
            if evaluate(&p, senders[j]) == errors[j] {
                out.push(senders[j]);
            }
        }
    }
    out
}

fn fold(row: &[u32], weights: &[u32]) -> u32 {
    let mut total = 0;
    for v in 0..row.len() / VIEW {
        total = mldsa::ring::add(total, inner(&row[VIEW * v..VIEW * (v + 1)], &weights[VIEW * v..]));
    }
    total
}

impl Opened {
    /// The values that l sent, without their pad, or nothing if the tag fails.
    fn uncover(&self, l: usize, column: &[u8]) -> Vec<u32> {
        let end = column.len().saturating_sub(32);
        if !equal(&column[end..], &label::stamp(&self.links.back[l - 1], &column[..end])) {
            return Vec::new();
        }
        match get_values(&column[..end], VIEW * self.session.shape.views) {
            Ok(mut values) => {
                let mut pad = label::column(&self.links.back[l - 1], values.len());
                sub_values(&mut values, &pad);
                pad.zeroize();
                values
            }
            Err(_) => Vec::new(),
        }
    }

    /// The rows of a party outside the base: the polynomials of degree f that fit 2f + 1 senders.
    fn decode_rows(&self, group: &Group, columns: &[Vec<u8>], seed: &[u8; 32]) -> Result<Rows, Abort> {
        let (f, me, len) = (group.setting.f, self.session.me, VIEW * self.session.shape.views);
        let mut sent = Zeroizing::new(vec![Vec::new(); group.setting.n]);
        let mut senders = Vec::new();
        for l in 1..group.setting.n + 1 {
            if l == me {
                sent[l - 1] = self.rows[0].clone();
            } else if l <= columns.len() && self.links.heard[l - 1] {
                sent[l - 1] = self.uncover(l, &columns[l - 1]);
            }
            if !sent[l - 1].is_empty() {
                senders.push(l as u32);
            }
        }
        let weights = Zeroizing::new(label::coins(seed, 2 * len));
        for r in 0..2 {
            if senders.len() > 2 * f {
                senders = sift(group, &sent, &senders, &weights[len * r..]);
            }
        }
        if senders.len() <= 2 * f {
            return Err(Abort::Columns);
        }
        Ok(coefficients(&sent, &senders[..f + 1], &senders[..f + 1], 0, len))
    }

    /// Appends the record of the view at this place.
    fn put_record(&self, group: &Group, rows: &[Vec<u32>], place: usize, nonce: u32, out: &mut Vec<u8>) {
        let mut element = [0; 9];
        for x in 0..LOCKS * rows.len() {
            let at = VIEW * place + 9 * (x / rows.len());
            element.copy_from_slice(&rows[x % rows.len()][at..at + 9]);
            put_elements(out, &[element]);
        }
        for x in 0..LOCKS * self.base.len() {
            let at = VIEW * place + 9 * (x / self.base.len());
            element.copy_from_slice(&self.columns[self.base[x % self.base.len()] as usize - 1][at..at + 9]);
            put_elements(out, &[element]);
        }
        element.zeroize();
        if nonce == NONE {
            put_share(out, &vec![0; group.width()]);
        } else {
            put_share(out, &self.nonces[nonce as usize]);
        }
    }

    /// Round 9. The request holds the openings of the kept key lots and the entries. columns holds what each party
    /// sent to this one in round 6.
    pub fn vouch(
        self,
        group: &Group,
        request: &[u8],
        columns: &[Vec<u8>],
        seed: &Seed,
        lasting: &Lasting,
    ) -> Result<Finished, Abort> {
        ct::wiped!(16384, {
            let s = &self.session;
            s.on(group)?;
            let at = SEED_LEN * s.shape.keys() * self.plan.makers.len();
            if request.len() != at + ENTRY_LEN * s.shape.views {
                return Err(Abort::Malformed);
            }
            let keys = match self.plan.keys(group, &s.sid, &self.sorted, &self.digests, request) {
                Ok(keys) => keys,
                Err(_) => return Err(Abort::Opening),
            };
            let table = table(group, &s.shape, &self.digest, keys, &self.base, &request[at..])?;
            let mut exist = true;
            for v in 0..s.shape.views {
                exist = exist && (table.nonce(v) == NONE || (table.nonce(v) as usize) < self.nonces.len());
            }
            if !exist {
                return Err(Abort::Nonces);
            }
            let own = Zeroizing::new(label::once_seed(seed, lasting, &table.tab, s.me as u8));
            let outside = self.columns[s.me - 1].is_empty();
            let decoded =
                if outside { self.decode_rows(group, columns, &own)? } else { Zeroizing::new(Vec::new()) };
            let rows = if outside { &decoded } else { &self.rows };
            let head = Holding::head(s.me, &table.tab, &own, &self.keys);
            let mut holding =
                Zeroizing::new(Vec::with_capacity(head.len() + group.setting.record_len() * s.shape.views));
            holding.extend_from_slice(&head);
            for v in 0..s.shape.views {
                self.put_record(group, rows, v, table.nonce(v), &mut holding);
            }
            let body = card::statement(&group.members, &table.tab, &table.terms);
            Ok(Finished { table, holding, body })
        })
    }
}

/// The table of a session, which the call tests.
pub fn table(
    group: &Group,
    shape: &Shape,
    plan: &Digest,
    keys: Vec<u8>,
    base: &[u32],
    entries: &[u8],
) -> Result<Table, Abort> {
    let mut parties = Vec::new();
    for b in 0..base.len() {
        parties.push(base[b] as u8);
    }
    Table::decode(&group.setting, &Table::encode(plan, &shape.terms(keys), &parties, entries))
}
