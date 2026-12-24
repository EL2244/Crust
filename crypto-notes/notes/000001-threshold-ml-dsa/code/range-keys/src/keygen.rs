//! A party's nine steps of key generation. Each state is consumed by its step, so a refusal ends the party's part
//! in the session, and each decision is echoed once.
use crate::deal::{self, DEAL};
use crate::echo::{Links, Session};
use crate::lot::{self, Layout};
use crate::shape::{EK_LEN, Group, KEY_BODY_LEN, LOT, SEAL_LEN, SEED, SPOT_TESTS, STACK, Shape};
use crate::share::{add_values, score, weight_count};
use crate::signer::{Nonce, Signer};
use crate::wire::{equal, put_values};
use crate::{Abort, Digest, Lasting, PK_LEN, Seed, Terms, card, ext, label};
use mldsa::Set;
use mldsa::sign::split_public;
use nilas::certificate;
use nilas::commit::{digest_from, salt_from};
use nilas::list::place_of;
use nilas::vector::{K, Q_BITS, VecK, below_q, get_vector};
use zeroize::{Zeroize, Zeroizing};

/// The context of the signature on a join.
pub const JOIN: [u8; 15] = *b"range-keys/join";
/// The verdicts of a receiver on a dealer.
pub const GOOD: u8 = 0;
/// See [GOOD]. The header, the digests or the parcel did not arrive as the dealer signed them.
pub const MISSING: u8 = 1;
/// See [GOOD]. The points failed, and the seed of the decapsulation key follows.
pub const COMPLAINT: u8 = 2;

fn sign(
    identity: &certificate::Identity,
    ctx: &[u8],
    message: &[u8],
    rnd: &[u8; 32],
) -> Result<Vec<u8>, Abort> {
    match identity.sign(ctx, message, rnd) {
        Ok(signature) => Ok(signature),
        Err(_) => Err(Abort::Identity),
    }
}

/// A party's lasting signing key. Its refusals do not bind another signer on the same seed, such as Nilas's.
pub struct Identity(certificate::Identity);

impl Identity {
    /// ML-DSA.KeyGen on a seed of 32 uniform bytes.
    pub fn from_seed(set: Set, seed: &[u8; 32]) -> Option<Identity> {
        match certificate::Identity::from_seed(set, seed) {
            Some(key) => Some(Identity(key)),
            None => None,
        }
    }

    /// The public key, which the list holds.
    pub fn public_key(&self) -> &[u8] {
        self.0.public_key()
    }

    /// A stock signature, where rnd is 32 fresh bytes. It refuses [JOIN] and [card::VOUCH], under which the key signs
    /// only in the party's own steps, and the contexts of Nilas's vouches.
    pub fn sign(&self, ctx: &[u8], message: &[u8], rnd: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        if *ctx == JOIN[..] || *ctx == card::VOUCH[..] {
            return Err(Abort::Identity);
        }
        sign(&self.0, ctx, message, rnd)
    }
}

/// After round 1.
pub struct Greeted {
    group: [u8; 96],
    me: usize,
    life: Digest,
    once: Zeroizing<Vec<u8>>,
}

/// The one-time key that seals the header.
fn one_time(seed: &[u8]) -> Result<certificate::Identity, Abort> {
    let mut copy = salt_from(seed, 0);
    let key = certificate::Identity::from_seed(Set::MlDsa87, &copy);
    copy.zeroize();
    match key {
        Some(key) => Ok(key),
        None => Err(Abort::Identity),
    }
}

/// Round 1. The reply is the life of the process, the digest of its one-time key.
pub fn hello(group: &Group, me: usize, seed: &Seed, lasting: &Lasting) -> Result<(Greeted, Vec<u8>), Abort> {
    ct::wiped!(STACK, {
        if me < 1 || me > group.n {
            return Err(Abort::Identity);
        }
        let once = Zeroizing::new(label::once_seed(seed, lasting, &group.list.hash, me as u8));
        let life = label::key(one_time(&once)?.public_key());
        Ok((Greeted { group: group.name(), me, life, once }, life.to_vec()))
    })
}

/// After round 2.
pub struct Joined {
    group: [u8; 96],
    me: usize,
    shape: Shape,
    terms: Terms,
    sid: Digest,
    lives: Vec<u8>,
    once: Zeroizing<Vec<u8>>,
    seeds: Zeroizing<Vec<[u8; 64]>>,
    keys: Vec<u8>,
}

impl Greeted {
    /// Round 2. The request holds the lives. To give shape and terms is to approve them. The reply holds one
    /// encapsulation key for each other party, and the signature that binds them to the session.
    pub fn join(
        self,
        group: &Group,
        identity: &Identity,
        shape: Shape,
        terms: &Terms,
        lives: &[u8],
        seed: &Seed,
        lasting: &Lasting,
        rnd: &[u8; 32],
    ) -> Result<(Joined, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let (joined, mut reply) =
                self.join_unsigned(group, identity.0.public_key(), shape, terms, lives, seed, lasting)?;
            reply.extend_from_slice(&sign(&identity.0, &JOIN, &joined.to_sign(), rnd)?);
            Ok((joined, reply))
        })
    }

    /// The same for a caller whose identity key signs outside the process. It names this key, has it sign
    /// [Joined::to_sign] under [JOIN], and appends the signature to the reply.
    pub fn join_unsigned(
        self,
        group: &Group,
        public: &[u8],
        shape: Shape,
        terms: &Terms,
        lives: &[u8],
        seed: &Seed,
        lasting: &Lasting,
    ) -> Result<(Joined, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let me = self.me;
            if self.group != group.name() {
                return Err(Abort::List);
            }
            if !equal(group.list.key(me as u8), public) {
                return Err(Abort::Identity);
            }
            if lives.len() != 64 * group.n || !shape.fits(group) {
                return Err(Abort::Malformed);
            }
            if !terms.fit(&group.list) {
                return Err(Abort::Terms);
            }
            if !equal(&lives[64 * (me - 1)..64 * me], &self.life) {
                return Err(Abort::Life);
            }
            let sid = label::session(&self.group, &group.rule(), &shape.encode(), lives, &terms.encode());
            let mut seeds = Zeroizing::new(Vec::with_capacity(group.n));
            let mut reply = Vec::new();
            let mut digests = Vec::new();
            for i in 1..group.n + 1 {
                seeds.push(label::kem_seed(seed, lasting, &sid, me as u8, i as u8));
                if i == me {
                    digests.extend_from_slice(&[0; 64]);
                } else {
                    let key = ext::kem_key(&seeds[i - 1]);
                    digests.extend_from_slice(&label::key(&key));
                    reply.extend_from_slice(&key);
                }
            }
            let terms = terms.clone();
            Ok((
                Joined {
                    group: self.group,
                    me,
                    shape,
                    terms,
                    sid,
                    lives: lives.to_vec(),
                    once: self.once,
                    seeds,
                    keys: digests,
                },
                reply,
            ))
        })
    }
}

impl Joined {
    /// The digest that the identity key signs in round 2.
    pub fn to_sign(&self) -> Digest {
        label::join(&self.sid, self.me as u8, &self.keys)
    }
}

/// What a party holds of all dealings, by the number of the dealer less one. Points are empty unless they passed.
struct Holdings {
    points: Zeroizing<Vec<Vec<u32>>>,
    digests: Vec<Vec<u8>>,
    headers: Vec<Digest>,
}

/// After round 3.
pub struct Dealt {
    session: Session,
    seeds: Zeroizing<Vec<[u8; 64]>>,
    keys: Vec<u8>,
    once: Vec<Digest>,
    held: Holdings,
}

/// Bytes by which the request of round 3 shows one other party: its digests, its key for the dealer, its signature.
pub fn card_of_join_len(group: &Group) -> usize {
    64 * group.n + EK_LEN + group.list.set.sig_len()
}

/// Whether l signed the part of its join that dealer i is shown, for this session.
fn joined(group: &Group, sid: &Digest, i: usize, l: usize, part: &[u8]) -> bool {
    let keys = 64 * group.n;
    let signed = label::join(sid, l as u8, &part[..keys]);
    equal(&part[64 * (i - 1)..64 * i], &label::key(&part[keys..keys + EK_LEN]))
        && nilas::ext::verify(group.list.set, group.list.key(l as u8), &JOIN, &signed, &part[keys + EK_LEN..])
}

/// Whether the request begins with one flag, 0 or 1, for each party.
fn flagged(group: &Group, request: &[u8]) -> bool {
    if request.len() < group.n {
        return false;
    }
    let mut good = true;
    for l in 0..group.n {
        if request[l] > 1 {
            good = false;
        }
    }
    good
}

/// The other parties whose flag is set.
fn others(group: &Group, me: usize, flags: &[u8]) -> Vec<usize> {
    let mut present = Vec::new();
    for l in 1..group.n + 1 {
        if l != me && flags[l - 1] == 1 {
            present.push(l);
        }
    }
    present
}

/// The ciphertexts and secrets for all parties. An absent party gets no ciphertext, and its secret is the coins.
struct Keys {
    digests: Vec<Digest>,
    ciphertexts: Vec<Vec<u8>>,
    secrets: Zeroizing<Vec<[u8; 32]>>,
}

#[inline(never)]
fn encapsulate_all(group: &Group, present: &[usize], parts: &[u8], coins: &[u8]) -> Result<Keys, Abort> {
    let mut keys = Keys {
        digests: vec![[0; 64]; group.n],
        ciphertexts: Vec::new(),
        secrets: Zeroizing::new(Vec::with_capacity(group.n)),
    };
    for l in 0..group.n {
        keys.ciphertexts.push(Vec::new());
        keys.secrets.push(salt_from(coins, 32 * l));
    }
    let mut good = true;
    for j in 0..present.len() {
        let at = card_of_join_len(group) * j + 64 * group.n;
        match ext::encapsulate(&parts[at..at + EK_LEN], &keys.secrets[present[j] - 1]) {
            Some((ciphertext, secret)) => {
                keys.digests[present[j] - 1] = label::key(&parts[at..at + EK_LEN]);
                keys.ciphertexts[present[j] - 1] = ciphertext;
                keys.secrets[present[j] - 1] = secret;
            }
            None => good = false,
        }
    }
    if good { Ok(keys) } else { Err(Abort::Join) }
}

/// The values at zero, then the streams of the f parties that follow the dealer.
#[inline(never)]
fn base_rows(
    group: &Group,
    sid: &Digest,
    me: usize,
    values: Vec<u32>,
    keys: &Keys,
) -> Zeroizing<Vec<Vec<u32>>> {
    let count = values.len();
    let points = group.base(me);
    let mut rows = Zeroizing::new(Vec::new());
    rows.push(values);
    for j in 1..points.len() {
        let l = points[j] as usize;
        rows.push(label::stream(sid, me as u8, l as u8, &keys.secrets[l - 1], count));
    }
    rows
}

/// All parcels in the order of the parties. It appends the leaves to the front of the header.
#[inline(never)]
fn parcels(
    group: &Group,
    sid: &Digest,
    me: usize,
    base: &[Vec<u32>],
    keys: &Keys,
    front: &mut Vec<u8>,
) -> Vec<u8> {
    let mut out = Vec::new();
    for l in 1..group.n + 1 {
        if keys.ciphertexts[l - 1].is_empty() {
            front.extend_from_slice(&[0; 64]);
        } else {
            let parcel =
                deal::parcel(group, sid, me, base, l, &keys.ciphertexts[l - 1], &keys.secrets[l - 1]);
            front.extend_from_slice(&label::leaf(&keys.digests[l - 1], &parcel));
            out.extend_from_slice(&parcel);
        }
    }
    out
}

/// The links after dealing. A secret value holds the place of each key that has not arrived.
#[inline(never)]
fn outgoing(group: &Group, sid: &Digest, me: usize, keys: &Keys) -> Links {
    let mut out = Vec::with_capacity(group.n);
    for l in 1..group.n + 1 {
        out.push(label::tag_key(sid, me as u8, l as u8, &keys.secrets[l - 1]));
    }
    let back = out.clone();
    Links { me, out, back, heard: vec![false; group.n] }
}

/// The lives of the parties whose join was shown, and zeros for the others, whose dealings then cannot pass.
fn backed_lives(group: &Group, present: &[usize], lives: &[u8]) -> Vec<Digest> {
    let mut out = vec![[0; 64]; group.n];
    for j in 0..present.len() {
        out[present[j] - 1] = digest_from(lives, 64 * (present[j] - 1));
    }
    out
}

impl Joined {
    /// Tests the request of round 3, and gives the other parties that joined.
    fn admit(&self, group: &Group, request: &[u8]) -> Result<Vec<usize>, Abort> {
        if self.group != group.name() {
            return Err(Abort::List);
        }
        if !flagged(group, request) {
            return Err(Abort::Malformed);
        }
        let present = others(group, self.me, request);
        if present.len() + 1 < group.quorum() {
            return Err(Abort::Life);
        }
        let len = card_of_join_len(group);
        if request.len() != group.n + len * present.len() {
            return Err(Abort::Malformed);
        }
        let mut good = true;
        for j in 0..present.len() {
            let part = &request[group.n + len * j..group.n + len * (j + 1)];
            if !joined(group, &self.sid, self.me, present[j], part) {
                good = false;
            }
        }
        if good { Ok(present) } else { Err(Abort::Join) }
    }

    /// Round 3. The request holds one flag for each party, then the joins of the flagged ones. The reply holds the
    /// header, its seal, the digests, the bodies and the parcels.
    pub fn deal(
        self,
        group: &Group,
        request: &[u8],
        seed: &Seed,
        lasting: &Lasting,
        rnd: &[u8; 32],
    ) -> Result<(Dealt, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let present = self.admit(group, request)?;
            let me = self.me;
            let head = group.n;
            let shape = self.shape;
            let sid = self.sid;
            let count = SEED * shape.lots(group) + crate::shape::DEGREE_TESTS;
            let (mut coins, mut fresh) =
                label::dealer(seed, lasting, &sid, me as u8, request, group.n, count);
            let keys = encapsulate_all(group, &present, &request[head..], &coins);
            coins.zeroize();
            if keys.is_err() {
                fresh.zeroize();
            }
            let keys = keys?;
            let lots = deal::form_lots(group, &shape, &sid, me as u8, &fresh);
            fresh.zeroize();
            ct::open_slice(&lots.digests);
            ct::open_slice(&lots.bodies);
            let base = base_rows(group, &sid, me, lots.values, &keys);
            let mut header = label::digests(&lots.digests).to_vec();
            header.extend_from_slice(&label::bodies(&lots.bodies));
            let parcels = parcels(group, &sid, me, &base, &keys, &mut header);
            deal::close_header(group, &shape, &sid, me as u8, &base, &mut header);
            let digest = label::header(&sid, me as u8, &header);
            let mut reply = header;
            let once = one_time(&self.once)?;
            reply.extend_from_slice(once.public_key());
            reply.extend_from_slice(&sign(&once, &DEAL, &digest, rnd)?);
            reply.extend_from_slice(&lots.digests);
            reply.extend_from_slice(&lots.bodies);
            reply.extend_from_slice(&parcels);
            let mut held = Holdings {
                points: Zeroizing::new(vec![Vec::new(); group.n]),
                digests: vec![Vec::new(); group.n],
                headers: vec![[0; 64]; group.n],
            };
            held.points[me - 1] = deal::points_at(group, me, &base, me);
            held.digests[me - 1] = lots.digests;
            held.headers[me - 1] = digest;
            let session = Session {
                group: self.group,
                shape,
                terms: self.terms,
                sid,
                links: outgoing(group, &sid, me, &keys),
            };
            let once = backed_lives(group, &present, &self.lives);
            Ok((Dealt { session, seeds: self.seeds, keys: self.keys, once, held }, reply))
        })
    }
}

/// After round 4.
pub struct Checked {
    session: Session,
    held: Holdings,
}

/// Bytes by which the request of round 4 shows the dealing of i to l. On a shape that fits, it returns for all numbers.
pub fn shown_len(group: &Group, shape: &Shape, i: usize, l: usize) -> usize {
    group.header_len() + SEAL_LEN + 64 * shape.lots(group) + deal::parcel_len(group, shape, i, l)
}

impl Dealt {
    /// Takes the dealing of i, and gives the verdict.
    #[inline(never)]
    fn take(&mut self, group: &Group, i: usize, shown: &[u8]) -> u8 {
        let me = self.session.links.me;
        let sid = self.session.sid;
        let a = group.header_len();
        let b = a + SEAL_LEN;
        let c = b + 64 * self.session.shape.lots(group);
        if !deal::authentic(
            &sid,
            i,
            me,
            &self.once[i - 1],
            &self.keys[64 * (i - 1)..64 * i],
            &shown[..a],
            &shown[a..b],
            &shown[b..c],
            &shown[c..],
        ) {
            return MISSING;
        }
        let mut secret = deal::secret_of(&self.seeds[i - 1], &shown[c..]);
        let points =
            deal::receive(group, &self.session.shape, &sid, i, me, &shown[..a], &shown[c..], &secret);
        let key = label::tag_key(&sid, i as u8, me as u8, &secret);
        secret.zeroize();
        match points {
            Ok(points) => {
                self.session.links.back[i - 1] = key;
                self.session.links.heard[i - 1] = true;
                self.held.points[i - 1] = points;
                self.held.digests[i - 1] = shown[b..c].to_vec();
                self.held.headers[i - 1] = label::header(&sid, i as u8, &shown[..a]);
                GOOD
            }
            Err(_) => COMPLAINT,
        }
    }

    /// The place of each dealing in the request, or zero for none.
    fn places(&self, group: &Group, request: &[u8]) -> Result<Vec<usize>, Abort> {
        let me = self.session.links.me;
        if !flagged(group, request) {
            return Err(Abort::Malformed);
        }
        let mut places = Vec::new();
        let mut at = group.n;
        for i in 1..group.n + 1 {
            if i != me && request[i - 1] == 1 {
                places.push(at);
                at += shown_len(group, &self.session.shape, i, me);
            } else {
                places.push(0);
            }
        }
        if at == request.len() { Ok(places) } else { Err(Abort::Malformed) }
    }

    /// Round 4. The request holds one flag for each dealer, then the flagged dealings. The reply holds one verdict
    /// for each dealer, then the seeds of the complaints.
    pub fn check(mut self, group: &Group, request: &[u8]) -> Result<(Checked, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            self.session.on(group)?;
            let places = self.places(group, request)?;
            let me = self.session.links.me;
            let mut reply = Vec::new();
            let mut shown_seeds = Vec::with_capacity(64 * group.n);
            for i in 1..group.n + 1 {
                let at = places[i - 1];
                let mut verdict = if i == me { GOOD } else { MISSING };
                if at > 0 {
                    let len = shown_len(group, &self.session.shape, i, me);
                    verdict = self.take(group, i, &request[at..at + len]);
                }
                if verdict == COMPLAINT {
                    shown_seeds.extend_from_slice(&self.seeds[i - 1]);
                }
                reply.push(verdict);
            }
            reply.extend_from_slice(&shown_seeds);
            shown_seeds.zeroize();
            Ok((Checked { session: self.session, held: self.held }, reply))
        })
    }
}

/// After round 5.
pub struct DealEchoed {
    session: Session,
    held: Holdings,
    counted: Vec<u8>,
    deal: Digest,
}

impl Checked {
    /// Round 5. The request holds the salt, then the counted dealers.
    pub fn echo(self, group: &Group, request: &[u8]) -> Result<(DealEchoed, Vec<u8>), Abort> {
        self.session.on(group)?;
        if request.len() < 32 {
            return Err(Abort::Malformed);
        }
        let counted = request[32..].to_vec();
        if counted.len() < group.f + 1 || !group.list.rising(&counted) {
            return Err(Abort::Dealers);
        }
        let mut headers = Vec::new();
        let mut good = true;
        for j in 0..counted.len() {
            let i = counted[j] as usize;
            if self.held.points[i - 1].is_empty() {
                good = false;
            }
            headers.extend_from_slice(&self.held.headers[i - 1]);
        }
        if !good {
            return Err(Abort::Dealers);
        }
        let deal = label::deal(&self.session.sid, &salt_from(request, 0), &counted, &headers);
        let reply = self.session.links.echo(&deal);
        Ok((DealEchoed { session: self.session, held: self.held, counted, deal }, reply))
    }
}

/// After round 6.
pub struct Spared(DealEchoed);

/// The values that round 6 opens for one dealer: the seeds of its spares, then the weighted sums of the rest.
pub fn spot_values(
    group: &Group,
    shape: &Shape,
    deal: &Digest,
    dealer: u8,
    points: &[u32],
    out: &mut Vec<u32>,
) {
    let spare = lot::sort(group, shape, deal, dealer).spare;
    for j in 0..spare.len() {
        out.extend_from_slice(&points[LOT * spare[j]..LOT * spare[j] + SEED]);
    }
    let weights = label::spot(deal, dealer, weight_count(SPOT_TESTS, spare.len()));
    for r in 0..SPOT_TESTS {
        out.push(score(points, &spare, SEED, &weights, r));
    }
}

impl DealEchoed {
    /// Round 6. The request holds the tags on the deal.
    pub fn spares(self, group: &Group, tags: &[u8]) -> Result<(Spared, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            self.session.on(group)?;
            self.session.links.hold(group, &self.deal, tags)?;
            let each = SEED * self.session.shape.spares() + SPOT_TESTS;
            let mut values = Vec::with_capacity(each * self.counted.len());
            for j in 0..self.counted.len() {
                let i = self.counted[j];
                spot_values(
                    group,
                    &self.session.shape,
                    &self.deal,
                    i,
                    &self.held.points[i as usize - 1],
                    &mut values,
                );
            }
            let mut reply = Vec::new();
            put_values(&mut reply, &values);
            values.zeroize();
            Ok((Spared(self), reply))
        })
    }
}

/// The second decision.
pub struct Plan {
    /// The passing dealers, in the order in which they serve.
    pub passing: Vec<u8>,
    /// The dealers of the key.
    pub makers: Vec<u8>,
    /// The sum of the bodies of their kept key lots.
    pub sum: VecK,
    /// For each nonce, 32 bytes that fix the sum of its bodies.
    pub marks: Vec<u8>,
}

fn inside(part: &[u8], whole: &[u8]) -> bool {
    let mut good = true;
    for j in 0..part.len() {
        if place_of(whole, part[j]).is_none() {
            good = false;
        }
    }
    good
}

fn distinct(parties: &[u8]) -> bool {
    let mut seen = [false; 256];
    let mut good = true;
    for j in 0..parties.len() {
        if seen[parties[j] as usize] {
            good = false;
        }
        seen[parties[j] as usize] = true;
    }
    good
}

impl Plan {
    /// Reads the sum, the f + 1 dealers of the key, the number of passing dealers, these dealers and the marks.
    pub fn decode(group: &Group, shape: &Shape, counted: &[u8], bytes: &[u8]) -> Result<Plan, Abort> {
        let at = KEY_BODY_LEN + group.f + 1;
        if bytes.len() < at + 1 {
            return Err(Abort::Malformed);
        }
        let end = at + 1 + bytes[at] as usize;
        if bytes.len() != end + 32 * shape.usable(group, bytes[at] as usize) {
            return Err(Abort::Malformed);
        }
        let sum = get_vector(bytes, 0, Q_BITS);
        if !below_q(&sum, K) {
            return Err(Abort::Malformed);
        }
        let makers = bytes[KEY_BODY_LEN..at].to_vec();
        let passing = bytes[at + 1..end].to_vec();
        let apart = group.list.rising(&makers) && distinct(&passing);
        if !apart || !inside(&makers, &passing) || !inside(&passing, counted) {
            return Err(Abort::Dealers);
        }
        Ok(Plan { passing, makers, sum, marks: bytes[end..].to_vec() })
    }
}

/// After round 7.
pub struct PlanEchoed {
    earlier: DealEchoed,
    plan: Plan,
    digest: Digest,
}

impl Spared {
    /// Round 7. The request is the plan.
    pub fn echo(self, group: &Group, request: &[u8]) -> Result<(PlanEchoed, Vec<u8>), Abort> {
        self.0.session.on(group)?;
        let plan = Plan::decode(group, &self.0.session.shape, &self.0.counted, request)?;
        let digest = label::plan(&self.0.deal, request);
        let reply = self.0.session.links.echo(&digest);
        Ok((PlanEchoed { earlier: self.0, plan, digest }, reply))
    }
}

/// After round 8.
pub struct KeyOpened {
    session: Session,
    plan: Plan,
    digest: Digest,
    lots: Vec<usize>,
    digests: Vec<u8>,
    share: Zeroizing<Vec<u32>>,
    layout: Layout,
    nonces: Vec<Nonce>,
}

/// The shares of nonce v.
fn gather(group: &Group, held: &Holdings, layout: &Layout, marks: &[u8], v: usize) -> Nonce {
    let mut share = vec![0; LOT - 2 * SEED];
    let mut openings = Vec::with_capacity(SEED * (group.f + 1));
    let mut digests = Vec::new();
    for j in 0..group.f + 1 {
        let (i, a) = layout.place(v, j);
        let at = LOT * a;
        add_values(&mut share, &held.points[i as usize - 1][at + 2 * SEED..at + LOT]);
        openings.extend_from_slice(&held.points[i as usize - 1][at + SEED..at + 2 * SEED]);
        digests.extend_from_slice(&held.digests[i as usize - 1][64 * a..64 * a + 64]);
    }
    Nonce::new(share, openings, label::group(&digests), salt_from(marks, 32 * v))
}

impl PlanEchoed {
    /// Round 8. The request holds the tags on the plan. The reply holds the shares of the key lots' openings.
    pub fn open(self, group: &Group, tags: &[u8]) -> Result<(KeyOpened, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let DealEchoed { session, held, counted: _, deal } = self.earlier;
            session.on(group)?;
            session.links.hold(group, &self.digest, tags)?;
            let mut share = Zeroizing::new(vec![0; LOT - 2 * SEED]);
            let mut openings = Vec::with_capacity(SEED * self.plan.makers.len());
            let mut lots = Vec::new();
            let mut digests = Vec::new();
            for j in 0..self.plan.makers.len() {
                let i = self.plan.makers[j] as usize;
                let a = lot::sort(group, &session.shape, &deal, i as u8).key;
                add_values(&mut share, &held.points[i - 1][LOT * a + 2 * SEED..LOT * a + LOT]);
                openings.extend_from_slice(&held.points[i - 1][LOT * a + SEED..LOT * a + 2 * SEED]);
                digests.extend_from_slice(&held.digests[i - 1][64 * a..64 * a + 64]);
                lots.push(a);
            }
            let layout = Layout::new(group, &session.shape, &deal, &self.plan.passing);
            let mut nonces = Vec::new();
            for v in 0..layout.nonces {
                nonces.push(gather(group, &held, &layout, &self.plan.marks, v));
            }
            let mut reply = Vec::new();
            put_values(&mut reply, &openings);
            openings.zeroize();
            let next = KeyOpened {
                session,
                plan: self.plan,
                digest: self.digest,
                lots,
                digests,
                share,
                layout,
                nonces,
            };
            Ok((next, reply))
        })
    }
}

/// The encoded public key of the vector t.
pub fn public_key(group: &Group, t: &VecK) -> Vec<u8> {
    let mut low = *t;
    let mut pk = vec![0; PK_LEN];
    split_public(Set::MlDsa65, &group.basis.rho, &mut low, &mut pk);
    pk
}

impl KeyOpened {
    /// Round 9. The request holds the openings of the key lots. The reply is the vouch.
    pub fn vouch(
        self,
        group: &Group,
        identity: &Identity,
        openings: &[u8],
        rnd: &[u8; 32],
    ) -> Result<(Signer, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            let (signer, statement) = self.vouch_unsigned(group, identity.0.public_key(), openings)?;
            Ok((signer, sign(&identity.0, &card::VOUCH, &statement, rnd)?))
        })
    }

    /// The same for a caller whose identity key signs outside the process. It names this key, and has it sign the
    /// string that the call gives under [card::VOUCH]. The signature is the reply.
    pub fn vouch_unsigned(
        self,
        group: &Group,
        public: &[u8],
        openings: &[u8],
    ) -> Result<(Signer, Vec<u8>), Abort> {
        ct::wiped!(STACK, {
            self.session.on(group)?;
            if !equal(group.list.key(self.session.links.me as u8), public) {
                return Err(Abort::Identity);
            }
            let sid = self.session.sid;
            let t =
                lot::open_key(&sid, &self.plan.makers, &self.lots, &self.digests, openings, &self.plan.sum)?;
            let pk = public_key(group, &t);
            let statement = card::statement(group, &pk, &self.session.terms);
            Ok((Signer::new(self.session, self.digest, pk, &self.share, self.layout, self.nonces), statement))
        })
    }
}
