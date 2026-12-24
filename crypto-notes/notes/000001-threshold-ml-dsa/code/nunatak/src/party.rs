//! A party: its key, the batches in which it signs, and the marks on their nonces and attempts.
//!
//! The marks on a party's nonces and attempts live in a Party alone: it has no Clone, and the caller never
//! stores, copies or restores it. A nonce belongs to the roles of the batch that made it, serves one attempt at a
//! time, and is spent once its response opens; an attempt takes one message, once. The marks that the rules of use
//! name are set here before any message that depends on them leaves. A nonce serves an attempt or a batch, never
//! both at once. The party forgets what no call can use again, at the calls named in the comment on forget.
//!
//! Signing runs in sets of parallel attempts: E1 starts up to w attempts on distinct idle nonces, E2 answers each,
//! E1 closes those whose early test can fail and opens the others, and E2 tests the opened ones in order and
//! releases the first that passes. With w = 1 this is one attempt at a time. E2 signs under an Approval of the
//! message, which gives at most one signature. The caller holds the Approval, which records its release.
use crate::engine::{self, Keys, OldNonce, Plan, Prepared, Signer};
use crate::hash::{self, Key, Sid};
use crate::keygen::SEAL;
use crate::online::{self, Answered, BatchHeld, Held, KeyHeld, Opened, Started, Step3};
use crate::params::{COMMIT_LEN, NONCE_LEN, PK_LEN, Q};
use crate::pieces::{self, AttemptPiece, NoncePiece};
use crate::tags::{self, Chi, TAG_BYTES, Tag};
use crate::{Abort, Roles};
use mldsa::{PublicKey, Set};
use zeroize::{Zeroize, Zeroizing};

/// A party's secrets: the pair keys, the pieces of s1 and s2 and the salts of their seals, entry i for each piece i
/// that it holds.
struct Secret {
    pair: [Key; 3],
    s1: [Vec<u32>; 3],
    s2: [Vec<u32>; 3],
    salts: [Key; 3],
}

impl Drop for Secret {
    fn drop(&mut self) {
        self.pair.zeroize();
        self.salts.zeroize();
        for i in 0..3 {
            self.s1[i].zeroize();
            self.s2[i].zeroize();
        }
    }
}

/// A finished batch in which this party signs.
struct Batch {
    sid: Sid,
    roles: Roles,
    key_tags: Vec<Tag>,
}

/// A nonce: the batch that made it and its number there, its roles, its rounding g, and its marks.
struct NonceMark {
    name: OldNonce,
    roles: Roles,
    rounding: Vec<u8>,
    spent: bool,
    busy: bool,
}

/// An attempt: its batch, number, nonce (a place in the list of nonces), w1-hat, the dealer's tags, and its mark.
/// Three zero bytes stand where padding would take bytes of the stack, such as bits of a tag, into the list.
struct AttemptMark {
    batch: usize,
    number: u32,
    nonce: usize,
    masked: Vec<u8>,
    tags: Box<AttemptTags>,
    used: bool,
    _fill: [u8; 3],
}

/// The dealer's tags on an attempt's eta, xi and xi'. A mark holds them in a box, so that a list of marks that grows
/// leaves no copy of them.
struct AttemptTags {
    eta: [u8; tags::FIELD_BYTES],
    nonce: Tag,
    commit: Tag,
}

/// A batch in work. All but the plan lies in boxes, so that each state fills the value and takes no bytes of the stack
/// along to the heap.
#[allow(clippy::box_collection)]
enum Preparing {
    /// E1 after round 0.
    Begun { plan: Plan, n1: Box<[u8; 32]> },
    /// E1 after it has asked the dealer.
    Asked { plan: Plan, rq: Box<Vec<u8>> },
    /// E2 after round 0.
    Joined { plan: Plan, n1: Box<[u8; 32]>, n2: Box<[u8; 32]> },
    /// Either signer after the dealer's part.
    Running { plan: Plan, signer: Box<Signer> },
}

/// One attempt of a session at E1 or E2. Its state lies in a box, so that a small state carries no bytes of the
/// stack into the list of steps.
enum Step {
    Started(usize, Box<Started>),
    Opened(usize, Box<Opened>),
    Answered(usize, Box<Answered>),
    Done,
}

/// A signing session: the formatted message M' of FIPS 204 (0, the context's length, the context, the message),
/// the number of attempts that E1 starts at once, the roles, the attempts by position, the key as this signer holds
/// it, and the batches in use.
struct Signing {
    formatted: Vec<u8>,
    width: usize,
    roles: Roles,
    steps: Vec<Step>,
    key: KeyHeld,
    batches: Vec<(usize, Box<BatchHeld>)>,
    /// E2: an attempt of the session was released. E2 starts no further attempt of the session and tests none.
    released: bool,
}

/// The pair keys of the party that made an approval. They lie in a box, which wipes them when dropped.
struct Maker {
    pair: [Key; 3],
}

impl Drop for Maker {
    fn drop(&mut self) {
        self.pair.zeroize();
    }
}

/// E2's approval of one message under one context, share and set of roles: the key's hash tr, the pair keys of its
/// maker, the roles, the formatted message M', and whether an attempt has been released under it. It gives at most one signature: once it has released, cosign
/// refuses every further start under it, in this session or a new one. The caller makes one for each signature that
/// it approves, and has no way to copy it.
pub struct Approval {
    tr: [u8; 64],
    roles: Roles,
    formatted: Vec<u8>,
    released: bool,
    maker: Box<Maker>,
}

impl Approval {
    /// Whether an attempt was released under this approval, so that it gives no further signature.
    pub fn released(&self) -> bool {
        self.released
    }
}

/// A party of Nunatak. Its secrets and its seal lie in boxes, so that a party that moves leaves no copy of them. Its
/// session and its batch in work lie in boxes too, so that absent ones carry no bytes of the stack along.
pub struct Party {
    number: usize,
    secret: Box<Secret>,
    pk: Vec<u8>,
    public: PublicKey,
    t0: Vec<u32>,
    /// The seal of the piece that the party lacks, from key generation, which a repair checks that piece against.
    seal: Box<[u8; SEAL]>,
    batches: Vec<Batch>,
    nonces: Vec<NonceMark>,
    attempts: Vec<AttemptMark>,
    preparing: Option<Box<Preparing>>,
    signing: Option<Box<Signing>>,
    made: u64,
    /// The names of the batches in which this party has sent a body as E1 or E2, failed ones included: a batch runs
    /// once.
    seen: Vec<Sid>,
}

/// What E1 gets from E2's reply in signing.
#[derive(Debug, PartialEq, Eq)]
pub enum Signed {
    /// The next message to E2.
    Send(Vec<u8>),
    /// A signature that every check of E1 accepted.
    Signature(Vec<u8>),
}

/// Reads a little-endian u32 at place at, and moves the place.
fn read_u32(bytes: &[u8], at: &mut usize) -> Result<u32, Abort> {
    let b = read(bytes, at, 4)?;
    Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
}

/// Reads n bytes at place at, and moves the place. It tests n against the bytes left before it adds, since n may
/// come from the network.
fn read<'b>(bytes: &'b [u8], at: &mut usize, n: usize) -> Result<&'b [u8], Abort> {
    if *at > bytes.len() || n > bytes.len() - *at {
        return Err(Abort::Malformed);
    }
    let b = &bytes[*at..*at + n];
    *at += n;
    Ok(b)
}

/// Appends a length and the bytes.
fn put(out: &mut Vec<u8>, bytes: &[u8]) {
    out.extend_from_slice(&(bytes.len() as u32).to_le_bytes());
    out.extend_from_slice(bytes);
}

/// 1 if a value is q or more, and else 0, with no branch on the values.
fn any_above(values: &[u32]) -> u64 {
    let mut high = 0;
    for i in 0..values.len() {
        high |= (Q as u64 - 1).wrapping_sub(values[i] as u64) >> 63;
    }
    high
}

impl Party {
    /// A party from loose parts, for from_share: nothing here ties a piece (entry i, for i other than the party) to
    /// its place. It has no salts or seal yet. None if a length is wrong or a value is q or more.
    fn new(
        number: usize,
        pair: [Key; 3],
        s1: [Vec<u32>; 3],
        s2: [Vec<u32>; 3],
        pk: Vec<u8>,
        t0: Vec<u32>,
    ) -> Option<Party> {
        ct::wiped!(128 << 10, {
            // The secrets go into their holder first, so that a refusal wipes them too.
            let secret = Secret { pair, s1, s2, salts: [[0; 32]; 3] };
            let mut sizes = number < 3 && pk.len() == PK_LEN && t0.len() == COMMIT_LEN;
            for i in 0..3 {
                sizes &= i == number || (secret.s1[i].len() == NONCE_LEN && secret.s2[i].len() == COMMIT_LEN);
            }
            let mut high = any_above(&t0);
            for i in 0..3 {
                high |= any_above(&secret.s1[i]) | any_above(&secret.s2[i]);
            }
            sizes &= ct::open(high == 0);
            // The public key and t0 are public.
            ct::open_slice(&pk);
            ct::open_slice(&t0);
            let public = PublicKey::expand(Set::MlDsa65, &pk)?;
            if !sizes {
                return None;
            }
            Some(Party {
                number,
                secret: Box::new(secret),
                pk,
                public,
                t0,
                seal: Box::new([0; SEAL]),
                batches: Vec::new(),
                nonces: Vec::new(),
                attempts: Vec::new(),
                preparing: None,
                signing: None,
                made: 0,
                seen: Vec::new(),
            })
        })
    }

    /// A party from what key generation or import left it, with the salts of its two pieces and the seal of the
    /// piece that it lacks, which a repair needs. It copies the share, which keeps its secrets until dropped.
    pub fn from_share(share: &crate::keygen::Share) -> Option<Party> {
        ct::wiped!(448 << 10, {
            let mut party = Party::new(
                share.party,
                *share.keys,
                share.s1.clone(),
                share.s2.clone(),
                share.pk.clone(),
                share.t0.clone(),
            )?;
            party.secret.salts = *share.salts;
            *party.seal = *share.seal;
            Some(party)
        })
    }

    /// The public key.
    pub fn public_key(&self) -> &[u8] {
        &self.pk
    }

    /// The seal of the piece that the party lacks, which a repair checks that piece and its salt against.
    pub fn seal(&self) -> &[u8; SEAL] {
        &self.seal
    }

    fn keys(&self) -> Keys<'_> {
        Keys {
            party: self.number,
            pair: &self.secret.pair,
            s1: &self.secret.s1,
            s2: &self.secret.s2,
            a: &self.public.a,
            tr: &self.public.tr,
        }
    }

    /// Gives up the signing session and the batch in work, as on a timeout: the nonces of the session's attempts in
    /// flight are dropped, and so are the old nonces that the batch's plan names, in the cases of end_batch.
    pub fn abandon(&mut self) {
        ct::wiped!(16 << 10, {
            self.end_session();
            self.end_batch();
            self.forget();
        })
    }

    /// Gives up the session and the batch in work under these roles, as abandon does, and forgets every batch, nonce
    /// and attempt under them. After lost messages one signer can hold attempts that the other has dropped or never
    /// kept; both callers then start anew. Work under other roles goes on, and what is dropped here can then
    /// wait for a later call that forgets with no work left, as abandon always does.
    pub fn discard(&mut self, roles: Roles) {
        ct::wiped!(16 << 10, {
            if self.session_under(roles) {
                self.end_session();
            }
            if self.batch_under(roles) {
                self.end_batch();
            }
            for n in 0..self.nonces.len() {
                let same = self.nonces[n].roles == roles;
                self.nonces[n].spent |= same;
            }
            self.forget();
        })
    }

    /// Whether the signing session in work is under these roles.
    fn session_under(&self, roles: Roles) -> bool {
        match &self.signing {
            Some(session) => session.roles == roles,
            None => false,
        }
    }

    /// Whether the batch in work is under these roles.
    fn batch_under(&self, roles: Roles) -> bool {
        match &self.preparing {
            Some(preparing) => plan_of(preparing).roles == roles,
            None => false,
        }
    }

    /// Whether the approval names this party's key and its two pair keys. Only the verdict opens.
    fn made(&self, approval: &Approval) -> bool {
        let mut same = engine::equal(&approval.tr, &self.public.tr);
        for i in 0..3 {
            if i != self.number {
                same &= engine::equal(&approval.maker.pair[i], &self.secret.pair[i]);
            }
        }
        ct::open(same)
    }

    /// A copy of the pair keys, written in its box.
    fn maker(&self) -> Box<Maker> {
        let mut maker = Box::new(Maker { pair: [[0; 32]; 3] });
        for i in 0..3 {
            for j in 0..32 {
                maker.pair[i][j] = self.secret.pair[i][j];
            }
        }
        maker
    }

    /// E2's approval of message under ctx, to be signed with this party's share under roles, for cosign; Malformed
    /// for roles that are not the three parties or whose E2 is another party, and for a context above 255 bytes.
    pub fn approve(&self, roles: Roles, ctx: &[u8], message: &[u8]) -> Result<Approval, Abort> {
        ct::wiped!(16 << 10, {
            if !roles.valid() || roles.second != self.number {
                return Err(Abort::Malformed);
            }
            let formatted = formatted(ctx, message)?;
            Ok(Approval { tr: self.public.tr, roles, formatted, released: false, maker: self.maker() })
        })
    }

    /// Attempts made in signing so far.
    pub fn attempts_made(&self) -> u64 {
        self.made
    }

    /// Unused attempts under these roles whose nonce is unspent, whichever signer this party is. Attempts that share
    /// a nonce each count, so a set of parallel attempts may find fewer.
    pub fn ready(&self, roles: Roles) -> usize {
        let mut count = 0;
        for t in 0..self.attempts.len() {
            let (used, n, b) = (self.attempts[t].used, self.attempts[t].nonce, self.attempts[t].batch);
            count += (!used & !self.nonces[n].spent & (self.batches[b].roles == roles)) as usize;
        }
        count
    }

    /// Bytes that the party keeps between signatures, as a serialized store would hold them: the name of each batch
    /// that it has run; for each batch with a usable attempt its name and key tags, for each unspent nonce its name
    /// and rounding (3 bits a value), for each usable attempt its w1-hat (4 bits a value), tags and names; and the
    /// key: two pair keys, two pieces with their salts, pk, t0, the seal of the missing piece, and the version, number
    /// and digest of the stored form.
    pub fn store(&self) -> usize {
        let mut bytes =
            2 * 32 + 2 * (NONCE_LEN + COMMIT_LEN) * 3 + 2 * 32 + PK_LEN + COMMIT_LEN * 3 + SEAL + 34;
        bytes += 64 * self.seen.len();
        let attempts = self.live_attempts();
        let batches = self.live_batches(&attempts);
        for b in 0..batches.len() {
            bytes += batches[b] as usize * (64 + 1 + tags::KEY_TAGS * TAG_BYTES);
        }
        for n in 0..self.nonces.len() {
            bytes += !self.nonces[n].spent as usize * (68 + 1 + NONCE_LEN * 3 / 8);
        }
        for t in 0..attempts.len() {
            bytes += attempts[t] as usize * (4 + 4 + COMMIT_LEN / 2 + tags::FIELD_BYTES + 2 * TAG_BYTES);
        }
        bytes
    }

    /// For each nonce, whether it is unspent.
    fn live_nonces(&self) -> Vec<bool> {
        let mut live = vec![false; self.nonces.len()];
        for n in 0..self.nonces.len() {
            live[n] = !self.nonces[n].spent;
        }
        live
    }

    /// For each attempt, whether a start can still use it: it is unused and its nonce is unspent.
    fn live_attempts(&self) -> Vec<bool> {
        let mut live = vec![false; self.attempts.len()];
        for t in 0..self.attempts.len() {
            live[t] = !self.attempts[t].used & !self.nonces[self.attempts[t].nonce].spent;
        }
        live
    }

    /// For each batch, whether one of its attempts is live.
    fn live_batches(&self, attempts: &[bool]) -> Vec<bool> {
        let mut live = vec![false; self.batches.len()];
        for t in 0..attempts.len() {
            let b = self.attempts[t].batch;
            live[b] |= attempts[t];
        }
        live
    }

    /// Forgets what no call can use again: used attempts, spent nonces with their attempts, and batches with no
    /// live attempt, whose names stay in seen. A name that it has forgotten is refused as one that it never kept
    /// (Order). It waits while a session holds places in the lists, and while batch_in_work is true. cosign,
    /// abandon and discard end with it, and so do exchange in turn and signing when the session ends. What
    /// ask, dealt, sign or an exchange out of turn drops waits for the next of those.
    fn forget(&mut self) {
        if self.signing.is_some() || self.batch_in_work() {
            return;
        }
        let nonces = self.live_nonces();
        let attempts = self.live_attempts();
        let batches = self.live_batches(&attempts);
        let (nonce_places, batch_places) = (places_of(&nonces), places_of(&batches));
        for t in 0..self.attempts.len() {
            let (n, b) = (self.attempts[t].nonce, self.attempts[t].batch);
            self.attempts[t].nonce = nonce_places[n];
            self.attempts[t].batch = batch_places[b];
        }
        compact(&mut self.nonces, &nonces);
        compact(&mut self.attempts, &attempts);
        compact(&mut self.batches, &batches);
    }
}

/// For each entry, the number of live entries before it: its place once the others are gone.
fn places_of(live: &[bool]) -> Vec<usize> {
    let mut places = vec![0; live.len()];
    let mut count = 0;
    for i in 0..live.len() {
        places[i] = count;
        count += live[i] as usize;
    }
    places
}

/// Keeps the live entries of a list, in order, and drops the others where they lie, with no copy.
fn compact<T>(list: &mut Vec<T>, live: &[bool]) {
    let mut count = 0;
    for i in 0..live.len() {
        if live[i] {
            list.swap(count, i);
            count += 1;
        }
    }
    list.truncate(count);
}

impl Party {
    /// Whether an unused attempt waits on nonce n.
    fn has_ready(&self, n: usize) -> bool {
        let mut found = false;
        for t in 0..self.attempts.len() {
            found |= self.attempts[t].nonce == n && !self.attempts[t].used;
        }
        found
    }

    /// E1: a plan of count attempts under roles, one attempt a nonce: each unspent, idle nonce of these roles that
    /// has no unused attempt, up to count, then fresh nonces. In steady state this prepares each nonce side once
    /// and spends every nonce. A count above MOST gives a plan with no attempt, which begin refuses.
    pub fn plan(&self, roles: Roles, count: usize) -> Plan {
        let count = if count > engine::MOST { 0 } else { count };
        let mut old = Vec::new();
        for n in 0..self.nonces.len() {
            let m = &self.nonces[n];
            if old.len() < count && m.roles == roles && !m.spent && !m.busy && !self.has_ready(n) {
                old.push(m.name);
            }
        }
        let fresh = count - old.len();
        let mut attempts = Vec::new();
        for i in 0..count {
            attempts.push(i);
        }
        Plan { roles, fresh, old, attempts }
    }

    /// The place of an old nonce of a plan in the list, if it is this party's, under these roles, unspent, and
    /// without an attempt in flight.
    fn find_nonce(&self, name: &OldNonce, roles: Roles) -> Result<usize, Abort> {
        let mut place = None;
        for n in 0..self.nonces.len() {
            if same_nonce(&self.nonces[n].name, name) {
                place = Some(n);
            }
        }
        let n = place.ok_or(Abort::Order)?;
        if self.nonces[n].roles != roles {
            return Err(Abort::Order);
        }
        if self.nonces[n].spent | self.nonces[n].busy {
            return Err(Abort::Used);
        }
        Ok(n)
    }

    /// Whether a batch is in work that a new begin or join must wait for. A join that has not yet led to a body does
    /// not count: anyone can send one, so a new begin or join takes its place.
    fn batch_in_work(&self) -> bool {
        match &self.preparing {
            Some(p) => match &**p {
                Preparing::Joined { .. } => false,
                Preparing::Begun { .. } | Preparing::Asked { .. } | Preparing::Running { .. } => true,
            },
            None => false,
        }
    }

    /// Whether the batch in work names nonce n, which then takes no start: at E1 from round 0 on, and at E2 from
    /// its first body on.
    fn named(&self, n: usize) -> bool {
        match &self.preparing {
            Some(p) => match &**p {
                Preparing::Begun { plan, .. } => names(plan, &self.nonces[n].name),
                Preparing::Asked { plan, .. } => names(plan, &self.nonces[n].name),
                Preparing::Running { plan, .. } => names(plan, &self.nonces[n].name),
                Preparing::Joined { .. } => false,
            },
            None => false,
        }
    }

    /// The roundings of a plan's old nonces, after the checks of find_nonce.
    fn old_roundings(&self, plan: &Plan) -> Result<Zeroizing<Vec<Vec<u8>>>, Abort> {
        let mut out = Vec::new();
        let (mut ok, mut why) = (true, Abort::Malformed);
        for i in 0..plan.old.len() {
            if ok {
                let step = self.old_rounding(&plan.old[i], plan.roles, &mut out);
                if let Err(e) = step {
                    ok = false;
                    why = e;
                }
            }
        }
        let out = Zeroizing::new(out);
        if !ok {
            return Err(why);
        }
        Ok(out)
    }

    /// Appends the rounding of an old nonce, after the checks of find_nonce.
    fn old_rounding(&self, old: &OldNonce, roles: Roles, out: &mut Vec<Vec<u8>>) -> Result<(), Abort> {
        let n = self.find_nonce(old, roles)?;
        out.push(self.nonces[n].rounding.clone());
        Ok(())
    }

    /// E1: round 0 of a batch, with a fresh seed and the caller's clock: the message to E2. The batch's nonce n1 is
    /// hash::hedge of the two and of the pair key of piece A. It refuses before it draws or sends anything while
    /// another batch is in work (Order; abandon ends that batch), and a plan that E2 would refuse (Malformed). A
    /// refusal drops nothing.
    pub fn begin(&mut self, plan: Plan, seed: &[u8; 32], clock: u64) -> Result<Vec<u8>, Abort> {
        ct::wiped!(16 << 10, {
            if self.batch_in_work() {
                return Err(Abort::Order);
            }
            if !plan.valid() {
                return Err(Abort::Malformed);
            }
            if plan.roles.first != self.number {
                return Err(Abort::Order);
            }
            self.old_roundings(&plan)?;
            let n1 = hash::hedge(seed, clock, &self.secret.pair[plan.roles.a()]);
            // n1 is public: it travels in the clear.
            ct::open_slice(&n1);
            let message = engine::begin(&plan, &n1);
            self.preparing = Some(Box::new(Preparing::Begun { plan, n1: Box::new(n1) }));
            Ok(message)
        })
    }

    /// E1: E2's answer (n2 and its tag) gives the message to the dealer: the request, E1's tag and E2's. Out of turn
    /// it ends the batch in work. An answer of another length counts as none, and drops the plan's old nonces.
    pub fn ask(&mut self, answer: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(16 << 10, {
            let (plan, n1) = match self.preparing.take() {
                Some(p) => match *p {
                    Preparing::Begun { plan, n1 } => (plan, n1),
                    other => return Err(self.out_of_turn(Some(Box::new(other)))),
                },
                None => return Err(self.out_of_turn(None)),
            };
            if answer.len() != 32 + engine::REQUEST_TAG {
                self.drop_plan(&plan);
                return Err(Abort::Malformed);
            }
            let mut n2 = [0u8; 32];
            n2.copy_from_slice(&answer[..32]);
            let rq = engine::request(&self.public.tr, &plan, &n1, &n2);
            let mut out = rq.clone();
            out.extend_from_slice(&engine::request_tag(
                &self.secret.pair[plan.roles.a()],
                &hash::sid(&rq),
                true,
            ));
            out.extend_from_slice(&answer[32..]);
            self.preparing = Some(Box::new(Preparing::Asked { plan, rq: Box::new(rq) }));
            Ok(out)
        })
    }

    /// The dealer: its one message for a request under roles and under both signers' tags, the part for E1 after its
    /// length and then the part for E2. It refuses (Order) a request under other roles.
    pub fn deal(&self, roles: Roles, rq: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(64 << 10, {
            if rq.len() < 2 * engine::REQUEST_TAG {
                return Err(Abort::Malformed);
            }
            let plain = &rq[..rq.len() - 2 * engine::REQUEST_TAG];
            let (plan, _, _) = engine::read_request(&self.public.tr, plain).ok_or(Abort::Malformed)?;
            if plan.roles != roles {
                return Err(Abort::Order);
            }
            let (one, two) = engine::dealer(&self.keys(), rq)?;
            let mut out = Vec::new();
            put(&mut out, &one);
            out.extend_from_slice(&two);
            Ok(out)
        })
    }

    /// E1: the dealer's message gives the first message to E2. Out of turn it ends the batch in work. A refusal ends
    /// the batch and drops nothing, since no body has left.
    pub fn dealt(&mut self, reply: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(320 << 10, {
            let (plan, rq) = match self.preparing.take() {
                Some(p) => match *p {
                    Preparing::Asked { plan, rq } => (plan, rq),
                    other => return Err(self.out_of_turn(Some(Box::new(other)))),
                },
                None => return Err(self.out_of_turn(None)),
            };
            let sid = hash::sid(&rq);
            if self.saw(&sid) {
                return Err(Abort::Used);
            }
            let (signer, message) = self.open_batch(&plan, &rq, reply)?;
            self.seen.push(sid);
            self.preparing = Some(Box::new(Preparing::Running { plan, signer }));
            Ok(message)
        })
    }

    /// E1: the state and first message of a batch from the dealer's message.
    fn open_batch(&self, plan: &Plan, rq: &[u8], reply: &[u8]) -> Result<(Box<Signer>, Vec<u8>), Abort> {
        let mut at = 0;
        let length = read_u32(reply, &mut at)? as usize;
        let one = read(reply, &mut at, length)?;
        let old = self.old_roundings(plan)?;
        engine::open_first(&self.keys(), rq, old.to_vec(), one, &reply[at..])
    }

    /// E2: round 0 of a batch under roles, with a fresh seed and the caller's clock, gives the answer to E1: the
    /// batch's nonce n2, hash::hedge of the two and of the pair key of piece B, and E2's tag on the request. It
    /// refuses (Order) a plan under other roles, and while another batch is in work; abandon ends that batch. Anyone
    /// can send a plan, so a refusal drops nothing.
    pub fn join(
        &mut self,
        roles: Roles,
        message: &[u8],
        seed: &[u8; 32],
        clock: u64,
    ) -> Result<Vec<u8>, Abort> {
        ct::wiped!(16 << 10, {
            if self.batch_in_work() {
                return Err(Abort::Order);
            }
            let (plan, n1) = engine::read_begin(message)?;
            if plan.roles != roles || plan.roles.second != self.number {
                return Err(Abort::Order);
            }
            self.old_roundings(&plan)?;
            let n2 = hash::hedge(seed, clock, &self.secret.pair[plan.roles.b()]);
            // n2 is public: it travels in the clear.
            ct::open_slice(&n2);
            let sid = hash::sid(&engine::request(&self.public.tr, &plan, &n1, &n2));
            let mut out = n2.to_vec();
            out.extend_from_slice(&engine::request_tag(&self.secret.pair[plan.roles.b()], &sid, false));
            self.preparing = Some(Box::new(Preparing::Joined { plan, n1: Box::new(n1), n2: Box::new(n2) }));
            Ok(out)
        })
    }

    /// E1 and E2: takes the other signer's message of a batch and gives the reply, or None when this signer has
    /// nothing left to send. A finished batch is kept; an error, or a call out of turn, ends the batch, and drops
    /// the old nonces that it names once this signer has sent a body, or at E1 with no answer to round 0.
    pub fn exchange(&mut self, message: &[u8]) -> Result<Option<Vec<u8>>, Abort> {
        ct::wiped!(320 << 10, {
            let preparing = match self.preparing.take() {
                Some(p) => match *p {
                    Preparing::Joined { plan, n1, n2 } => Preparing::Joined { plan, n1, n2 },
                    Preparing::Running { plan, signer } => Preparing::Running { plan, signer },
                    other => return Err(self.out_of_turn(Some(Box::new(other)))),
                },
                None => return Err(self.out_of_turn(None)),
            };
            let (plan, drops) = (plan_of(&preparing), drops_plan(&preparing));
            let result = self.exchange_batch(preparing, message);
            if result.is_err() && drops {
                self.drop_plan(&plan);
            }
            self.forget();
            result
        })
    }

    /// One message of a batch in work, for exchange.
    fn exchange_batch(&mut self, preparing: Preparing, message: &[u8]) -> Result<Option<Vec<u8>>, Abort> {
        let (plan, signer, reply) = match preparing {
            Preparing::Joined { plan, n1, n2 } => {
                let sid = hash::sid(&engine::request(&self.public.tr, &plan, &n1, &n2));
                if self.saw(&sid) {
                    return Err(Abort::Used);
                }
                let old = self.old_roundings(&plan)?;
                let (signer, reply) =
                    engine::open_second(&self.keys(), plan.clone(), &n1, &n2, old.to_vec(), message)?;
                self.seen.push(sid);
                (plan, signer, Some(reply))
            }
            Preparing::Running { plan, mut signer } => {
                let reply = signer.exchange(message)?;
                (plan, signer, reply)
            }
            _ => return Err(Abort::Order),
        };
        if signer.finished() {
            self.keep(signer.prepared()?)?;
        } else {
            self.preparing = Some(Box::new(Preparing::Running { plan, signer }));
        }
        Ok(reply)
    }

    /// Whether the batch in work waits for a message: the other signer's or, after ask, the dealer's (false
    /// once it is kept, or if E1's last message needs no answer).
    pub fn awaits_reply(&self) -> bool {
        match &self.preparing {
            Some(p) => match &**p {
                Preparing::Running { signer, .. } => signer.awaits_reply(),
                _ => true,
            },
            None => false,
        }
    }

    /// Keeps a finished batch: its key tags, its fresh nonces, and its attempts with their tags. Every part is
    /// checked first, and a batch that fails stores nothing.
    fn keep(&mut self, prepared: Prepared) -> Result<(), Abort> {
        let plan = &prepared.plan;
        let bytes = &prepared.tags;
        if bytes.len() < tags::KEY_TAGS * TAG_BYTES {
            return Err(Abort::Malformed);
        }
        let (mut ok, mut why) = (true, Abort::Malformed);
        let mut key_tags = Vec::with_capacity(tags::KEY_TAGS);
        for k in 0..tags::KEY_TAGS {
            if ok {
                let step = decode_into(bytes, k * TAG_BYTES, &mut key_tags);
                if let Err(e) = step {
                    ok = false;
                    why = e;
                }
            }
        }
        let key_tags = Zeroizing::new(key_tags);
        let mut places = Vec::new();
        for j in 0..plan.fresh {
            places.push(self.nonces.len() + j);
        }
        for i in 0..plan.old.len() {
            if ok {
                let step = self.place_of(&plan.old[i], plan.roles, &mut places);
                if let Err(e) = step {
                    ok = false;
                    why = e;
                }
            }
        }
        let mut at = tags::KEY_TAGS * TAG_BYTES;
        let mut marks = Vec::with_capacity(plan.attempts.len());
        for _ in 0..plan.attempts.len() {
            if ok {
                let step = attempt_tags(bytes, &mut at, &mut marks);
                if let Err(e) = step {
                    ok = false;
                    why = e;
                }
            }
        }
        if !ok {
            return Err(why);
        }
        if at != bytes.len() {
            return Err(Abort::Malformed);
        }
        for j in 0..plan.fresh {
            self.nonces.push(NonceMark {
                name: OldNonce { sid: prepared.sid, number: j as u32 },
                roles: plan.roles,
                rounding: prepared.rounding[j].clone(),
                spent: false,
                busy: false,
            });
        }
        let batch = self.batches.len();
        for t in 0..plan.attempts.len() {
            self.attempts.push(AttemptMark {
                batch,
                number: t as u32,
                nonce: places[plan.attempts[t]],
                masked: prepared.masked[t].clone(),
                tags: Box::new(AttemptTags {
                    eta: marks[t].eta,
                    nonce: marks[t].nonce,
                    commit: marks[t].commit,
                }),
                used: false,
                _fill: [0; 3],
            });
        }
        self.batches.push(Batch { sid: prepared.sid, roles: plan.roles, key_tags: key_tags.to_vec() });
        Ok(())
    }

    /// Appends the place of an old nonce of a batch, after the checks of find_nonce.
    fn place_of(&self, old: &OldNonce, roles: Roles, places: &mut Vec<usize>) -> Result<(), Abort> {
        places.push(self.find_nonce(old, roles)?);
        Ok(())
    }

    /// Whether this party has sent a body in the batch of this name.
    fn saw(&self, sid: &Sid) -> bool {
        let mut found = false;
        for i in 0..self.seen.len() {
            found |= engine::equal(&self.seen[i], sid);
        }
        found
    }

    /// Ends the batch in work, if any, and drops the nonces that its plan names in the cases of drops_plan.
    fn end_batch(&mut self) {
        if let Some(preparing) = self.preparing.take()
            && drops_plan(&preparing)
        {
            self.drop_plan(&plan_of(&preparing));
        }
    }

    /// A call out of turn for the batch in work, which was taken from it: the batch ends as in end_batch, and the
    /// abort is Order.
    fn out_of_turn(&mut self, preparing: Option<Box<Preparing>>) -> Abort {
        self.preparing = preparing;
        self.end_batch();
        Abort::Order
    }

    /// Drops the nonces that a failed batch's plan names again: each is marked spent.
    fn drop_plan(&mut self, plan: &Plan) {
        for i in 0..plan.old.len() {
            for n in 0..self.nonces.len() {
                if same_nonce(&self.nonces[n].name, &plan.old[i]) && self.nonces[n].roles == plan.roles {
                    self.nonces[n].spent = true;
                    self.nonces[n].busy = false;
                }
            }
        }
    }
}

/// Whether a batch that ends in this state drops the old nonces of its plan. It does once the signer has sent a
/// body, which may read them. It does too at E1 with no answer to round 0, since E2 may have refused a nonce that it
/// holds as spent, and the next plan must not name it again.
fn drops_plan(preparing: &Preparing) -> bool {
    match preparing {
        Preparing::Begun { .. } | Preparing::Running { .. } => true,
        Preparing::Asked { .. } | Preparing::Joined { .. } => false,
    }
}

/// Whether a plan names this nonce among its old ones.
fn names(plan: &Plan, name: &OldNonce) -> bool {
    let mut found = false;
    for i in 0..plan.old.len() {
        found |= same_nonce(&plan.old[i], name);
    }
    found
}

/// Whether two names of nonces are equal.
fn same_nonce(a: &OldNonce, b: &OldNonce) -> bool {
    a.number == b.number && engine::equal(&a.sid, &b.sid)
}

/// The plan of a batch in work.
fn plan_of(preparing: &Preparing) -> Plan {
    match preparing {
        Preparing::Begun { plan, .. } => plan.clone(),
        Preparing::Asked { plan, .. } => plan.clone(),
        Preparing::Joined { plan, .. } => plan.clone(),
        Preparing::Running { plan, .. } => plan.clone(),
    }
}

/// Reads an attempt's tags from the dealer at place at: the tag on eta, then the nonce tag and the commitment tag.
fn attempt_tags(bytes: &[u8], at: &mut usize, out: &mut Vec<AttemptTags>) -> Result<(), Abort> {
    let part = read(bytes, at, tags::FIELD_BYTES + 2 * TAG_BYTES)?;
    let mut eta_tag = [0u8; tags::FIELD_BYTES];
    eta_tag.copy_from_slice(&part[..tags::FIELD_BYTES]);
    let nonce_tag = tags::decode(part, tags::FIELD_BYTES).ok_or(Abort::Malformed)?;
    let commit_tag = tags::decode(part, tags::FIELD_BYTES + TAG_BYTES).ok_or(Abort::Malformed)?;
    out.push(AttemptTags { eta: eta_tag, nonce: nonce_tag, commit: commit_tag });
    Ok(())
}

/// Appends the tag at place at.
fn decode_into(bytes: &[u8], at: usize, out: &mut Vec<Tag>) -> Result<(), Abort> {
    out.push(tags::decode(bytes, at).ok_or(Abort::Malformed)?);
    Ok(())
}

/// One item of a signing message: its kind, its position in the session (none for a start, which takes the next),
/// the name of the attempt that a start names, and its body. The name lies in a box, so that an item without one
/// does not copy the 68 bytes of a name from the stack into the list of items.
struct Item {
    kind: u8,
    pos: usize,
    name: Option<Box<(Sid, u32)>>,
    body: Vec<u8>,
}

/// The most items of a signing message: E1 sends at most a close and a start for each attempt of a set, so a set has
/// at most half as many attempts.
const MOST_ITEMS: usize = 64;

/// The name of the attempt that an item starts, or the given abort for an item of another kind.
fn start_name(item: &Item, why: Abort) -> Result<(Sid, u32), Abort> {
    match &item.name {
        Some(name) => Ok(**name),
        None => Err(why),
    }
}

/// Kinds of the items of signing messages.
const START: u8 = 0;
const OPEN: u8 = 1;
const CLOSE: u8 = 2;
const ANSWER: u8 = 3;
const RELEASE: u8 = 4;
const REJECT: u8 = 5;
const SKIP: u8 = 6;

impl Party {
    /// The keys of an attempt's pieces for this signer: its own piece's (A for E1, B for E2) and piece C's.
    fn piece_keys(&self, roles: Roles) -> (&Key, &Key, usize) {
        let own = if roles.first == self.number { roles.a() } else { roles.b() };
        (&self.secret.pair[own], &self.secret.pair[roles.c()], own)
    }

    /// The key as a signer under these roles holds it.
    fn key_held(&self, roles: Roles) -> KeyHeld {
        let (_, _, own) = self.piece_keys(roles);
        let c = roles.c();
        KeyHeld {
            own1: self.secret.s1[own].clone(),
            own2: self.secret.s2[own].clone(),
            common1: self.secret.s1[c].clone(),
            common2: self.secret.s2[c].clone(),
            t0: self.t0.clone(),
            pk: self.public.clone(),
        }
    }

    /// What a signer holds for batch b: the dealer's key tags, and the keys, from its own seed, that check the
    /// other signer.
    fn batch_held(&self, b: usize) -> BatchHeld {
        let batch = &self.batches[b];
        let (own, common, _) = self.piece_keys(batch.roles);
        BatchHeld {
            sid: batch.sid,
            key_tags: batch.key_tags.clone(),
            chi: Chi::of(own, &batch.sid),
            key_masks: tags::key_masks(own, &batch.sid),
            mac_key: hash::online_mac_key(common, &batch.sid),
        }
    }

    /// The xi' of a piece of attempt t's commitment (piece C takes the nonce's rounding).
    fn commit_xi(&self, nonce: &NoncePiece, attempt: &AttemptPiece, rounding: Option<&[u8]>) -> Vec<u32> {
        let w = Zeroizing::new(pieces::commitment(&self.public.a, nonce, attempt, rounding));
        let x = Zeroizing::new(pieces::commit_x(&w, &attempt.dither2, rounding.is_some()));
        pieces::commit_xi(&x)
    }

    /// What a signer holds for attempt t: its pieces, expanded again from the pair keys, and the tags and keys.
    fn held(&self, t: usize) -> Box<Held> {
        let mark = &self.attempts[t];
        let (batch, nonce) = (&self.batches[mark.batch], &self.nonces[mark.nonce]);
        let (own, common, _) = self.piece_keys(batch.roles);
        let (n_own, n_common) = (
            NoncePiece::expand(own, &nonce.name.sid, nonce.name.number),
            NoncePiece::expand(common, &nonce.name.sid, nonce.name.number),
        );
        let (a_own, a_common) = (
            AttemptPiece::expand(own, &batch.sid, mark.number),
            AttemptPiece::expand(common, &batch.sid, mark.number),
        );
        let eta_key = engine::eta_key(own, &batch.sid, mark.number);
        let (nonce_mask, commit_mask) = tags::tag_masks(own, &batch.sid, mark.number);
        Box::new(Held {
            attempt: mark.number,
            xi: [n_own.xi(), n_common.xi()],
            dither: [n_own.dither.clone(), n_common.dither.clone()],
            mask: [a_own.mask.clone(), a_common.mask.clone()],
            rounding: nonce.rounding.clone(),
            xi2: [
                self.commit_xi(&n_own, &a_own, None),
                self.commit_xi(&n_common, &a_common, Some(&nonce.rounding)),
            ],
            eta: pieces::eta(own, &batch.sid, mark.number),
            masked: mark.masked.clone(),
            eta_tag: tags::field_from(&mark.tags.eta, 0),
            nonce_tag: mark.tags.nonce,
            commit_tag: mark.tags.commit,
            eta_key,
            nonce_mask,
            commit_mask,
        })
    }

    /// The batch held for a batch of the session, built once.
    fn session_batch(&self, session: &mut Signing, b: usize) -> usize {
        let mut place = session.batches.len();
        for i in 0..session.batches.len() {
            if session.batches[i].0 == b {
                place = i;
            }
        }
        if place == session.batches.len() {
            session.batches.push((b, Box::new(self.batch_held(b))));
        }
        place
    }

    /// E1: starts a set of parallel attempts, each on its own idle, unspent nonce of these roles that the batch in
    /// work does not name, and appends their first messages. It starts a whole set or none, and gives how many
    /// started.
    fn start_set(&mut self, session: &mut Signing, out: &mut Vec<Vec<u8>>) -> Result<usize, Abort> {
        let mut picked: Vec<usize> = Vec::new();
        for t in 0..self.attempts.len() {
            let a = &self.attempts[t];
            let n = &self.nonces[a.nonce];
            let mut free = picked.len() < session.width
                && !a.used
                && !n.spent
                && !n.busy
                && !self.named(a.nonce)
                && self.batches[a.batch].roles == session.roles;
            for p in 0..picked.len() {
                free &= self.attempts[picked[p]].nonce != a.nonce;
            }
            if free {
                picked.push(t);
            }
        }
        if picked.len() < session.width {
            return Ok(0);
        }
        let (mut ok, mut why) = (true, Abort::Malformed);
        for p in 0..picked.len() {
            if ok {
                let step = self.start_one(session, picked[p], out);
                if let Err(e) = step {
                    ok = false;
                    why = e;
                }
            }
        }
        if !ok {
            return Err(why);
        }
        Ok(picked.len())
    }

    /// E1: starts attempt t of a set, and appends its first message.
    fn start_one(&mut self, session: &mut Signing, t: usize, out: &mut Vec<Vec<u8>>) -> Result<(), Abort> {
        self.attempts[t].used = true;
        let n = self.attempts[t].nonce;
        self.nonces[n].busy = true;
        self.made = self.made.saturating_add(1);
        let b = self.session_batch(session, self.attempts[t].batch);
        let (state, message) =
            match online::start(&session.key, &session.batches[b].1, self.held(t), &session.formatted) {
                Ok(started) => started,
                Err(e) => return Err(self.drop_nonce(t, e)),
            };
        session.steps.push(Step::Started(t, Box::new(state)));
        let mut item = vec![START];
        item.extend_from_slice(&self.batches[self.attempts[t].batch].sid);
        item.extend_from_slice(&self.attempts[t].number.to_le_bytes());
        put(&mut item, &Zeroizing::new(message));
        out.push(item);
        Ok(())
    }

    /// E1: starts signing message under ctx with this party as E1 under roles, in sets of width parallel attempts,
    /// at most 32 (Malformed).
    /// Abort::Used means that fewer than width attempts are ready on distinct free nonces: a batch must come first.
    pub fn sign(&mut self, roles: Roles, ctx: &[u8], message: &[u8], width: usize) -> Result<Vec<u8>, Abort> {
        ct::wiped!(320 << 10, {
            if !roles.valid() || width > MOST_ITEMS / 2 {
                return Err(Abort::Malformed);
            }
            if roles.first != self.number || width == 0 {
                return Err(Abort::Order);
            }
            self.end_session();
            let formatted = formatted(ctx, message)?;
            let mut session = Box::new(Signing {
                formatted,
                width,
                roles,
                steps: Vec::new(),
                key: self.key_held(roles),
                batches: Vec::new(),
                released: false,
            });
            let mut items = Zeroizing::new(Vec::new());
            if self.start_set(&mut session, &mut items)? == 0 {
                return Err(Abort::Used);
            }
            self.signing = Some(session);
            Ok(items_message(true, &items))
        })
    }

    /// E1: E2's reply gives the next message, or a signature.
    pub fn signing(&mut self, reply: &[u8]) -> Result<Signed, Abort> {
        ct::wiped!(320 << 10, {
            let mut session = self.signing.take().ok_or(Abort::Order)?;
            let result = self.signing_step(&mut session, reply);
            match result {
                Ok(Signed::Send(m)) => {
                    self.signing = Some(session);
                    Ok(Signed::Send(m))
                }
                other => {
                    self.signing = Some(session);
                    self.end_session();
                    self.forget();
                    other
                }
            }
        })
    }

    /// E1: E2's reply, which takes one item for each attempt in flight: an answer for each started one, and a
    /// release, reject or skip for each opened one.
    fn signing_step(&mut self, session: &mut Signing, reply: &[u8]) -> Result<Signed, Abort> {
        let items = read_items(reply, false)?;
        // A reply that leaves out an attempt in flight is refused before any item is taken; the session then ends,
        // and drops the nonces of all its attempts in flight.
        if !answers_all(&session.steps, &items) {
            return Err(Abort::Order);
        }
        let (mut out, mut opened, mut signature) = (Vec::new(), false, None);
        let (mut ok, mut why) = (true, Abort::Malformed);
        for i in 0..items.len() {
            if ok {
                let step = self.signing_item(session, &items[i], &mut out, &mut opened, &mut signature);
                if let Err(e) = step {
                    ok = false;
                    why = e;
                }
            }
        }
        // Items that an abort keeps from being sent are wiped.
        let mut out = Zeroizing::new(out);
        if !ok {
            return Err(why);
        }
        if let Some(sig) = signature {
            return Ok(Signed::Signature(sig));
        }
        if !opened {
            self.start_set(session, &mut out)?;
        }
        if out.is_empty() {
            return Err(Abort::Used);
        }
        Ok(Signed::Send(items_message(false, &out)))
    }

    /// E1: one item of E2's reply. An answer opens or closes its attempt; a release, a reject or a skip finishes it.
    /// An item of the wrong kind drops the attempt's nonce.
    fn signing_item(
        &mut self,
        session: &mut Signing,
        item: &Item,
        out: &mut Vec<Vec<u8>>,
        opened: &mut bool,
        signature: &mut Option<Vec<u8>>,
    ) -> Result<(), Abort> {
        let (kind, pos, body) = (item.kind, item.pos, &item.body);
        let step = take_step(session, pos)?;
        match (kind, step) {
            (ANSWER, Step::Started(t, state)) => self.open_item(session, pos, t, *state, body, out, opened),
            (RELEASE, Step::Opened(t, state)) | (REJECT, Step::Opened(t, state)) => {
                let b = self.session_batch(session, self.attempts[t].batch);
                let got = match online::finish(&session.key, &session.batches[b].1, *state, body) {
                    Ok(g) => g,
                    Err(e) => return Err(self.drop_nonce(t, e)),
                };
                if kind == RELEASE && got.is_none() || kind == REJECT && got.is_some() {
                    return Err(Abort::Malformed);
                }
                if got.is_some() {
                    *signature = got;
                }
                Ok(())
            }
            (SKIP, Step::Opened(t, state)) => {
                let b = self.session_batch(session, self.attempts[t].batch);
                match online::skipped(&session.key, &session.batches[b].1, *state, body) {
                    Ok(()) => Ok(()),
                    Err(e) => Err(self.drop_nonce(t, e)),
                }
            }
            (_, other) => Err(self.drop_step(&other, Abort::Order)),
        }
    }

    /// E1: E2's answer to attempt t at position pos, which opens the attempt or closes it. An attempt whose nonce
    /// was dropped after its start goes no further (Used).
    fn open_item(
        &mut self,
        session: &mut Signing,
        pos: usize,
        t: usize,
        state: Started,
        body: &[u8],
        out: &mut Vec<Vec<u8>>,
        opened: &mut bool,
    ) -> Result<(), Abort> {
        let b = self.session_batch(session, self.attempts[t].batch);
        let n = self.attempts[t].nonce;
        if self.nonces[n].spent {
            return Err(self.drop_nonce(t, Abort::Used));
        }
        let step3 = match online::open(&session.key, &session.batches[b].1, state, body) {
            Ok(s) => s,
            Err(e) => return Err(self.drop_nonce(t, e)),
        };
        match step3 {
            Step3::Closed(close) => {
                self.nonces[n].busy = false;
                out.push(make_item(CLOSE, pos, &Zeroizing::new(close)));
            }
            Step3::Opened(next, message) => {
                // The nonce is spent before its response leaves.
                self.nonces[n].spent = true;
                self.nonces[n].busy = false;
                session.steps[pos] = Step::Opened(t, Box::new(next));
                out.push(make_item(OPEN, pos, &Zeroizing::new(message)));
                *opened = true;
            }
        }
        Ok(())
    }

    /// Drops the nonce of attempt t after a failed check of the other signer's message, and gives the abort back.
    fn drop_nonce(&mut self, t: usize, abort: Abort) -> Abort {
        let n = self.attempts[t].nonce;
        self.nonces[n].spent = true;
        self.nonces[n].busy = false;
        abort
    }

    /// Drops the nonce of a step's attempt, if it is in flight, and gives the abort back.
    fn drop_step(&mut self, step: &Step, abort: Abort) -> Abort {
        match step {
            Step::Started(t, _) | Step::Opened(t, _) | Step::Answered(t, _) => self.drop_nonce(*t, abort),
            Step::Done => abort,
        }
    }

    /// Ends a signing session. In normal flow no attempt is in flight then; one that is (after a failed MAC or
    /// tag, a timeout, or a session that the other signer left) has its nonce dropped, since its first messages may
    /// have gone out.
    fn end_session(&mut self) {
        if let Some(session) = self.signing.take() {
            for i in 0..session.steps.len() {
                self.drop_step(&session.steps[i], Abort::Order);
            }
        }
    }

    /// E2: one message of E1, in signing the message of the approval, gives the reply. A message whose first byte is
    /// 1 opens a new session, under the approval's roles, and ends the one in work; one whose first byte is 0 needs
    /// a session in work (Order). Any abort ends the session, and drops the nonces of its attempts in flight. Once
    /// the approval has released an attempt, every further start under it is refused, and the session ends as soon
    /// as none of its attempts is in flight.
    pub fn cosign(&mut self, approval: &mut Approval, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(320 << 10, {
            let result = self.cosign_frame(approval, incoming);
            self.forget();
            result
        })
    }

    /// E2: one message of E1, for cosign. An approval for another key or share is refused (Order).
    fn cosign_frame(&mut self, approval: &mut Approval, incoming: &[u8]) -> Result<Vec<u8>, Abort> {
        if !self.made(approval) {
            self.end_session();
            return Err(Abort::Order);
        }
        let items = match read_items(incoming, true) {
            Ok(items) => items,
            Err(e) => {
                self.end_session();
                return Err(e);
            }
        };
        // read_items has checked that the message has a first byte.
        if incoming[0] == 1 {
            self.end_session();
        }
        let mut session = match self.signing.take() {
            Some(s) if s.roles == approval.roles && engine::equal(&s.formatted, &approval.formatted) => s,
            Some(s) => {
                self.signing = Some(s);
                self.end_session();
                return Err(Abort::Order);
            }
            None => {
                let roles = self.roles_of(&items)?;
                if incoming[0] == 0 || roles != approval.roles {
                    return Err(Abort::Order);
                }
                self.check_first(&items[0], &approval.formatted)?;
                Box::new(Signing {
                    formatted: approval.formatted.clone(),
                    width: 0,
                    roles,
                    steps: Vec::new(),
                    key: self.key_held(roles),
                    batches: Vec::new(),
                    released: false,
                })
            }
        };
        let result = self.cosign_items(&mut session, approval, &items);
        let over = session.released && idle(&session.steps);
        self.signing = Some(session);
        if result.is_err() || over {
            self.end_session();
        }
        result
    }

    /// The roles of the first started attempt of a message, with this party as E2.
    fn roles_of(&self, items: &[Item]) -> Result<Roles, Abort> {
        let name = match items.first() {
            Some(item) => start_name(item, Abort::Order)?,
            None => return Err(Abort::Order),
        };
        let t = self.find_attempt(&name)?;
        Ok(self.batches[self.attempts[t].batch].roles)
    }

    /// E2: the length and MAC of the start that opens a session, before the session copies the key.
    fn check_first(&self, item: &Item, formatted: &[u8]) -> Result<(), Abort> {
        let t = self.find_attempt(&start_name(item, Abort::Order)?)?;
        self.check_start(t, formatted, &item.body)
    }

    /// The attempt of a name, where this party is E2.
    fn find_attempt(&self, name: &(Sid, u32)) -> Result<usize, Abort> {
        let mut place = None;
        for t in 0..self.attempts.len() {
            let b = &self.batches[self.attempts[t].batch];
            if engine::equal(&b.sid, &name.0)
                && self.attempts[t].number == name.1
                && b.roles.second == self.number
            {
                place = Some(t);
            }
        }
        place.ok_or(Abort::Order)
    }

    fn cosign_items(
        &mut self,
        session: &mut Signing,
        approval: &mut Approval,
        items: &[Item],
    ) -> Result<Vec<u8>, Abort> {
        let mut out = Vec::new();
        let (mut ok, mut why) = (true, Abort::Malformed);
        for i in 0..items.len() {
            if ok {
                let step = self.cosign_item(session, approval, &items[i], &mut out);
                if let Err(e) = step {
                    ok = false;
                    why = e;
                }
            }
        }
        // Items that an abort keeps from being sent are wiped.
        let out = Zeroizing::new(out);
        if !ok {
            return Err(why);
        }
        Ok(items_message(false, &out))
    }

    /// E2: one item of E1's message. A start answers a new attempt; a close ends its attempt under E1's MAC; an open
    /// tests its attempt, unless the session or the approval has released one, and then is skipped under E2's MAC.
    /// An open of an attempt whose nonce was dropped after its answer is refused (Used).
    fn cosign_item(
        &mut self,
        session: &mut Signing,
        approval: &mut Approval,
        item: &Item,
        out: &mut Vec<Vec<u8>>,
    ) -> Result<(), Abort> {
        let (kind, pos, body) = (item.kind, item.pos, &item.body);
        if kind == START {
            return self.answer_item(session, approval, item, out);
        }
        let (t, state) = match take_step(session, pos)? {
            Step::Answered(t, state) => (t, *state),
            other => return Err(self.drop_step(&other, Abort::Order)),
        };
        let n = self.attempts[t].nonce;
        let b = self.session_batch(session, self.attempts[t].batch);
        if kind == CLOSE {
            // A close frees the nonce for a later attempt, but never unspends it.
            return match online::close(&session.key, &session.batches[b].1, state, body) {
                Ok(()) => {
                    self.nonces[n].busy = false;
                    Ok(())
                }
                Err(e) => Err(self.drop_nonce(t, e)),
            };
        }
        if kind != OPEN {
            return Err(self.drop_nonce(t, Abort::Malformed));
        }
        if self.nonces[n].spent {
            return Err(self.drop_nonce(t, Abort::Used));
        }
        // The nonce is spent before the test reads the opened response.
        self.nonces[n].busy = false;
        self.nonces[n].spent = true;
        if session.released | approval.released {
            let skip = match online::skip(&session.key, &session.batches[b].1, state, body) {
                Ok(s) => s,
                Err(e) => return Err(self.drop_nonce(t, e)),
            };
            out.push(make_item(SKIP, pos, &Zeroizing::new(skip)));
            return Ok(());
        }
        let (pass, message) = match online::test(&session.key, &session.batches[b].1, state, body) {
            Ok(tested) => tested,
            Err(e) => return Err(self.drop_nonce(t, e)),
        };
        if pass {
            session.released = true;
            approval.released = true;
        }
        out.push(make_item(if pass { RELEASE } else { REJECT }, pos, &Zeroizing::new(message)));
        Ok(())
    }

    /// E2: a start, which takes the next position of the session and answers its attempt. The marks are set once
    /// message 1 has passed E1's MAC, and before the answer leaves. A busy nonce takes no start, so only E1's close
    /// frees it, and beside an honest E2 two processes of E1 do not open it under two challenges.
    fn answer_item(
        &mut self,
        session: &mut Signing,
        approval: &Approval,
        item: &Item,
        out: &mut Vec<Vec<u8>>,
    ) -> Result<(), Abort> {
        if session.released | approval.released {
            return Err(Abort::Order);
        }
        let pos = session.steps.len();
        let t = self.find_attempt(&start_name(item, Abort::Malformed)?)?;
        let n = self.attempts[t].nonce;
        if self.batches[self.attempts[t].batch].roles != session.roles {
            return Err(Abort::Order);
        }
        if self.attempts[t].used || self.nonces[n].spent || self.nonces[n].busy || self.named(n) {
            return Err(Abort::Used);
        }
        self.check_start(t, &session.formatted, &item.body)?;
        self.attempts[t].used = true;
        self.nonces[n].busy = true;
        let b = self.session_batch(session, self.attempts[t].batch);
        let held = self.held(t);
        let (state, message) =
            match online::answer(&session.key, &session.batches[b].1, held, &session.formatted, &item.body) {
                Ok(answered) => answered,
                Err(e) => return Err(self.drop_nonce(t, e)),
            };
        session.steps.push(Step::Answered(t, Box::new(state)));
        out.push(make_item(ANSWER, pos, &Zeroizing::new(message)));
        Ok(())
    }

    /// E2: the length and MAC of a start of attempt t. A start that fails them may come from anyone, so it marks
    /// nothing and builds nothing of the batch or the attempt.
    fn check_start(&self, t: usize, formatted: &[u8], body: &[u8]) -> Result<(), Abort> {
        let batch = &self.batches[self.attempts[t].batch];
        let (_, common, _) = self.piece_keys(batch.roles);
        let key = Zeroizing::new(hash::online_mac_key(common, &batch.sid));
        online::check_start(&key, &batch.sid, self.attempts[t].number, formatted, body)
    }
}

/// FIPS 204's formatted message M' = 0, the context's length, the context, the message; Malformed for a context
/// above 255 bytes.
fn formatted(ctx: &[u8], message: &[u8]) -> Result<Vec<u8>, Abort> {
    if ctx.len() > 255 {
        return Err(Abort::Malformed);
    }
    let mut out = vec![0, ctx.len() as u8];
    out.extend_from_slice(ctx);
    out.extend_from_slice(message);
    Ok(out)
}

/// For each position of a session, whether its attempt is in flight: started or opened at E1, answered at E2.
fn in_flight(steps: &[Step]) -> Vec<bool> {
    let mut out = Vec::new();
    for p in 0..steps.len() {
        out.push(!matches!(steps[p], Step::Done));
    }
    out
}

/// Whether no attempt of a session is in flight.
fn idle(steps: &[Step]) -> bool {
    let due = in_flight(steps);
    let mut none = true;
    for p in 0..due.len() {
        none &= !due[p];
    }
    none
}

/// E1: whether the items of a reply take each attempt of the session in flight once, and nothing else.
fn answers_all(steps: &[Step], items: &[Item]) -> bool {
    let due = in_flight(steps);
    let mut taken = vec![false; steps.len()];
    let mut all = true;
    for i in 0..items.len() {
        let pos = items[i].pos;
        let fresh = pos < due.len() && due[pos] && !taken[pos];
        all &= fresh;
        if fresh {
            taken[pos] = true;
        }
    }
    for p in 0..due.len() {
        all &= !due[p] | taken[p];
    }
    all
}

/// Takes the step at a position, leaving Done.
fn take_step(session: &mut Signing, pos: usize) -> Result<Step, Abort> {
    if pos >= session.steps.len() {
        return Err(Abort::Order);
    }
    Ok(core::mem::replace(&mut session.steps[pos], Step::Done))
}

/// An item of a signing message other than a start: its kind, its position (4 bytes, little endian), and its body
/// after its length.
fn make_item(kind: u8, pos: usize, body: &[u8]) -> Vec<u8> {
    let mut out = vec![kind];
    out.extend_from_slice(&(pos as u32).to_le_bytes());
    put(&mut out, body);
    out
}

/// A signing message: whether it begins a session (a byte), the count of items (4 bytes, little endian), and the
/// items.
fn items_message(new: bool, items: &[Vec<u8>]) -> Vec<u8> {
    let mut size = 5;
    for i in 0..items.len() {
        size += items[i].len();
    }
    let mut out = Vec::with_capacity(size);
    out.push(new as u8);
    out.extend_from_slice(&(items.len() as u32).to_le_bytes());
    for i in 0..items.len() {
        out.extend_from_slice(&items[i]);
    }
    out
}

/// The items of a signing message: kind, position (for a start, its place among the session's starts is implied
/// and the position is the count of earlier starts), the attempt's name for a start, and the body. Only E1 begins
/// a session, so the first byte of E2's message is 0.
fn read_items(bytes: &[u8], from_first: bool) -> Result<Vec<Item>, Abort> {
    if bytes.len() < 5 || bytes[0] > from_first as u8 {
        return Err(Abort::Malformed);
    }
    let mut at = 1;
    let count = read_u32(bytes, &mut at)? as usize;
    // An item takes at least 9 bytes: its kind, its position and the length of its body.
    if count > MOST_ITEMS || count > (bytes.len() - 5) / 9 {
        return Err(Abort::Malformed);
    }
    // E1 never goes on with no item, and such a message has no MAC, so it must not keep a session open.
    if from_first & (bytes[0] == 0) & (count == 0) {
        return Err(Abort::Malformed);
    }
    let mut items = Vec::new();
    let (mut ok, mut why) = (true, Abort::Malformed);
    for _ in 0..count {
        if ok {
            let step = read_item(bytes, &mut at, from_first, &mut items);
            if let Err(e) = step {
                ok = false;
                why = e;
            }
        }
    }
    if !ok {
        return Err(why);
    }
    if at != bytes.len() {
        return Err(Abort::Malformed);
    }
    Ok(items)
}

/// Reads one item of a signing message at place at, and moves the place.
fn read_item(bytes: &[u8], at: &mut usize, from_first: bool, items: &mut Vec<Item>) -> Result<(), Abort> {
    let kind = read(bytes, at, 1)?[0];
    let allowed = if from_first { kind <= CLOSE } else { kind >= ANSWER && kind <= SKIP };
    if !allowed {
        return Err(Abort::Malformed);
    }
    let (mut pos, mut name) = (0, None);
    if kind == START {
        let mut sid: Sid = [0u8; 64];
        sid.copy_from_slice(read(bytes, at, 64)?);
        name = Some(Box::new((sid, read_u32(bytes, at)?)));
    } else {
        pos = read_u32(bytes, at)? as usize;
    }
    let length = read_u32(bytes, at)? as usize;
    let body = read(bytes, at, length)?.to_vec();
    items.push(Item { kind, pos, name, body });
    Ok(())
}

impl Drop for Party {
    fn drop(&mut self) {
        self.seal.zeroize();
    }
}

// Wiping of the marks, as a best effort: the key tags of a batch give its checker linear equations on the piece that
// it lacks.

impl Drop for Batch {
    fn drop(&mut self) {
        self.key_tags.zeroize();
    }
}

impl Drop for NonceMark {
    fn drop(&mut self) {
        self.rounding.zeroize();
    }
}

impl Drop for AttemptMark {
    fn drop(&mut self) {
        self.masked.zeroize();
    }
}

impl Drop for AttemptTags {
    fn drop(&mut self) {
        self.eta.zeroize();
        self.nonce.zeroize();
        self.commit.zeroize();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::Plan;
    use mldsa::Xof;

    fn bytes<const N: usize>(label: &str, i: u64) -> [u8; N] {
        let mut out = [0u8; N];
        Xof::shake256().with(label.as_bytes()).with(&i.to_le_bytes()).finish().squeeze(&mut out);
        out
    }

    /// Three parties on a stock key, split into uniform pieces.
    fn parties() -> Vec<Party> {
        let (mut pk, mut sk) = (vec![0u8; PK_LEN], vec![0u8; 4032]);
        assert!(mldsa::sign::keygen(Set::MlDsa65, &bytes("key", 0), &mut pk, &mut sk));
        let parts = mldsa::encode::sk_decode(Set::MlDsa65, &sk);
        let (mut s1, mut s2, mut t0) = (Vec::new(), Vec::new(), Vec::new());
        for p in 0..5 {
            s1.extend_from_slice(&parts.s1[p]);
        }
        for p in 0..6 {
            s2.extend_from_slice(&parts.s2[p]);
            t0.extend_from_slice(&parts.t0[p]);
        }
        let split = |v: &[u32], label: &str| -> [Vec<u32>; 3] {
            let (mut a, mut b, mut c) = (Vec::new(), Vec::new(), Vec::new());
            for i in 0..v.len() {
                let x = (u64::from_le_bytes(bytes(label, 2 * i as u64)) % mldsa::Q as u64) as u32;
                let y = (u64::from_le_bytes(bytes(label, 2 * i as u64 + 1)) % mldsa::Q as u64) as u32;
                a.push(x);
                b.push(y);
                c.push(((v[i] as u64 + 2 * mldsa::Q as u64 - x as u64 - y as u64) % mldsa::Q as u64) as u32);
            }
            [a, b, c]
        };
        let (p1, p2) = (split(&s1, "s1"), split(&s2, "s2"));
        let keys: [Key; 3] = [bytes("pair", 0), bytes("pair", 1), bytes("pair", 2)];
        let mut out = Vec::new();
        for i in 0..3 {
            let (mut pair, mut a, mut b) = (keys, p1.clone(), p2.clone());
            pair[i] = [0; 32];
            a[i] = Vec::new();
            b[i] = Vec::new();
            out.push(Party::new(i, pair, a, b, pk.clone(), t0.clone()).unwrap());
        }
        out
    }

    /// One batch with this plan, by direct calls.
    fn batch(p: &mut [Party], plan: Plan, n: u64) {
        let r = plan.roles;
        let m0 = p[r.first].begin(plan, &bytes("n1", n), n).unwrap();
        let n2 = p[r.second].join(r, &m0, &bytes("n2", n), n).unwrap();
        let rq = p[r.first].ask(&n2).unwrap();
        let reply = p[r.dealer].deal(r, &rq).unwrap();
        let m = p[r.first].dealt(&reply).unwrap();
        exchange_all(p, r, m);
    }

    /// The exchange of a batch between the signers, from E1's first message to the end.
    fn exchange_all(p: &mut [Party], r: Roles, first: Vec<u8>) {
        let mut m = first;
        loop {
            if !p[r.first].awaits_reply() {
                p[r.second].exchange(&m).unwrap();
                break;
            }
            let back = p[r.second].exchange(&m).unwrap().unwrap();
            match p[r.first].exchange(&back).unwrap() {
                Some(next) => m = next,
                None => break,
            }
        }
    }

    /// E2's approval of message under the empty context, with party 2 as the dealer and party 0 as E1.
    fn approval(message: &[u8]) -> Approval {
        approval_as(Roles::new(2, 0, 1).unwrap(), message)
    }

    /// An approval for the key of parties() under roles. It holds all three pair keys, so it fits each party.
    fn approval_as(roles: Roles, message: &[u8]) -> Approval {
        static TR: std::sync::OnceLock<[u8; 64]> = std::sync::OnceLock::new();
        let tr = *TR.get_or_init(|| parties()[0].public.tr);
        let maker = Box::new(Maker { pair: [bytes("pair", 0), bytes("pair", 1), bytes("pair", 2)] });
        Approval { tr, roles, formatted: formatted(b"", message).unwrap(), released: false, maker }
    }

    #[test]
    fn an_approval_with_another_byte_in_a_held_pair_key_is_refused_beside_twins() {
        let p = parties();
        for key in 0..3 {
            for at in [0, 31] {
                let mut other = approval(b"x");
                other.maker.pair[key][at] ^= 1;
                assert_eq!(p[1].made(&other), key == 1, "key {key}, byte {at}");
            }
        }
        let mut other = approval(b"x");
        other.tr[63] ^= 1;
        assert!(!p[1].made(&other), "another key on the same pair keys");
    }

    /// Whether the party holds the nonce of this name unspent; a dropped nonce is spent or forgotten.
    fn holds(p: &Party, name: &OldNonce) -> bool {
        p.nonces.iter().any(|n| n.name == *name && !n.spent)
    }

    /// The place of the nonce of this name.
    fn place(p: &Party, name: &OldNonce) -> usize {
        p.nonces.iter().position(|n| n.name == *name).expect("a nonce that the party keeps")
    }

    /// The place of attempt number in the batch sid, if the party keeps it.
    fn attempt(p: &Party, sid: &Sid, number: u32) -> Option<usize> {
        p.attempts.iter().position(|a| p.batches[a.batch].sid == *sid && a.number == number)
    }

    /// E1's next message, where one is due.
    fn sent(got: Result<Signed, Abort>) -> Vec<u8> {
        match got {
            Ok(Signed::Send(m)) => m,
            other => panic!("no message to send: {other:?}"),
        }
    }

    /// Signs one attempt at a time, under one approval, until a signature comes.
    fn sign(p: &mut [Party], r: Roles, message: &[u8]) -> Result<Vec<u8>, Abort> {
        let mut approval = approval(message);
        let mut m = p[r.first].sign(r, b"", message, 1)?;
        loop {
            let back = p[r.second].cosign(&mut approval, &m)?;
            match p[r.first].signing(&back)? {
                Signed::Send(next) => m = next,
                Signed::Signature(sig) => return Ok(sig),
            }
        }
    }

    #[test]
    fn e2_refuses_a_second_attempt_on_a_spent_nonce_beside_a_twin_before_it_opens() {
        for twin in [false, true] {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            // One nonce with 32 attempts, so that the nonce is spent while attempts on it stay unused.
            batch(&mut p, Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0; 32] }, 0);
            let name = p[0].nonces[0].name;
            // A corrupt E1 keeps a start of the last attempt, on another message.
            let again = items_message(true, &[start_item(&p[0], r, 31, b"again")]);
            if twin {
                assert!(p[1].cosign(&mut approval(b"again"), &again).is_ok());
                continue;
            }
            let mut approved = approval(b"m");
            let mut m = p[0].sign(r, b"", b"m", 1).unwrap();
            while read_items(&m, true).unwrap()[0].kind != OPEN {
                let back = p[1].cosign(&mut approved, &m).unwrap();
                m = sent(p[0].signing(&back));
            }
            // E2 skips the opening, which spends the nonce and leaves the session open.
            approved.released = true;
            p[1].cosign(&mut approved, &m).unwrap();
            assert!(!holds(&p[0], &name) && !holds(&p[1], &name), "the nonce opened");
            let last = attempt(&p[1], &name.sid, 31).expect("kept while the session is open");
            assert!(!p[1].attempts[last].used);
            assert_eq!(p[1].cosign(&mut approval(b"again"), &again).err(), Some(Abort::Used));
            // With the session over, E2 has forgotten the nonce and its attempts.
            assert!(attempt(&p[1], &name.sid, 31).is_none());
            assert_eq!(p[1].cosign(&mut approval(b"again"), &again).err(), Some(Abort::Order));
        }
    }

    #[test]
    fn a_failed_mac_drops_the_nonce_beside_a_twin_that_keeps_it() {
        for tamper in [true, false] {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] }, 0);
            let name = p[0].nonces[0].name;
            let m1 = p[0].sign(r, b"", b"x", 1).unwrap();
            let mut m2 = p[1].cosign(&mut approval(b"x"), &m1).unwrap();
            if tamper {
                let at = m2.len() - 40;
                m2[at] ^= 1;
            }
            let got = p[0].signing(&m2);
            if tamper {
                assert_eq!(got.err(), Some(Abort::Mac));
                assert!(!holds(&p[0], &name), "a failed MAC drops the nonce");
            } else {
                assert!(got.is_ok());
                // The attempt either closed (the nonce idle and unspent) or opened (spent before its response left).
                let opened = matches!(got, Ok(Signed::Send(ref m)) if m.len() > 100);
                assert_eq!(holds(&p[0], &name), !opened);
            }
        }
    }

    #[test]
    fn a_start_marks_its_attempt_only_under_e1s_mac_beside_a_twin() {
        // 0: the start as sent; 1: a bit flipped; 2: a byte short; 3: a false eta under E1's MAC.
        for case in 0..4 {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] }, 0);
            let name = p[0].nonces[0].name;
            let lie = items_message(true, &[start_with(&p[0], r, 0, b"x", true)]);
            let m1 = p[0].sign(r, b"", b"x", 1).unwrap();
            let mut first = m1.clone();
            let end = first.len();
            match case {
                1 => first[end - 40] ^= 1,
                2 => {
                    first.pop();
                    first[74] -= 1;
                }
                3 => first = lie,
                _ => {}
            }
            let got = p[1].cosign(&mut approval(b"x"), &first).err();
            assert_eq!(got, [None, Some(Abort::Mac), Some(Abort::Malformed), Some(Abort::Tag)][case]);
            assert_eq!(holds(&p[1], &name), case != 3, "case {case}");
            // A start that anyone could send leaves the attempt for E1's own; one under the MAC does not.
            if case > 0 {
                let again = p[1].cosign(&mut approval(b"x"), &m1).err();
                assert_eq!(again, if case == 3 { Some(Abort::Order) } else { None }, "case {case}");
            }
        }
    }

    /// The message 3 of E1 for a new message, with E2's state after step 2, for the first attempt that E1 closes
    /// (close) or opens (open).
    fn until(p: &mut [Party], r: Roles, kind: u8, label: &str) -> (String, Vec<u8>) {
        let (m, [_, _, m3]) = frames_until(p, r, kind, label);
        (m, m3)
    }

    /// As until, with the three frames of that attempt.
    fn frames_until(p: &mut [Party], r: Roles, kind: u8, label: &str) -> (String, [Vec<u8>; 3]) {
        for i in 0..16 {
            let m = format!("{label}{i}");
            let m1 = p[0].sign(r, b"", m.as_bytes(), 1).unwrap();
            let m2 = p[1].cosign(&mut approval(m.as_bytes()), &m1).unwrap();
            if let Ok(Signed::Send(m3)) = p[0].signing(&m2)
                && read_items(&m3, true).unwrap()[0].kind == kind
            {
                return (m, [m1, m2, m3]);
            }
        }
        panic!("no attempt of that kind in 16");
    }

    /// The name of the nonce of E2's attempt at position pos of its session.
    fn nonce_at(e2: &Party, pos: usize) -> OldNonce {
        match &e2.signing.as_ref().unwrap().steps[pos] {
            Step::Answered(t, _) => e2.nonces[e2.attempts[*t].nonce].name,
            _ => panic!("no live attempt there"),
        }
    }

    /// A start item for attempt t on message, made outside E1's session, as a corrupt E1 would.
    fn start_item(e1: &Party, r: Roles, t: usize, message: &[u8]) -> Vec<u8> {
        start_with(e1, r, t, message, false)
    }

    /// As start_item, with a false eta under E1's MAC if lie.
    fn start_with(e1: &Party, r: Roles, t: usize, message: &[u8], lie: bool) -> Vec<u8> {
        let b = e1.attempts[t].batch;
        let held = (e1.key_held(r), e1.batch_held(b), formatted(b"", message).unwrap());
        let mut own = e1.held(t);
        own.eta[0] ^= lie as u8;
        let (_, first) = online::start(&held.0, &held.1, own, &held.2).unwrap();
        let mut item = vec![START];
        item.extend_from_slice(&e1.batches[b].sid);
        item.extend_from_slice(&e1.attempts[t].number.to_le_bytes());
        put(&mut item, &first);
        item
    }

    /// E1's close of the one attempt of frames m1 and m2, as a corrupt E1 can make it for an attempt that it opens.
    fn close_of(e1: &Party, message: &[u8], m1: &[u8], m2: &[u8]) -> Vec<u8> {
        let (start, answer) = (read_items(m1, true).unwrap(), read_items(m2, false).unwrap());
        let (sid, number) = start_name(&start[0], Abort::Order).unwrap();
        let t = attempt(e1, &sid, number).unwrap();
        let text = formatted(b"", message).unwrap();
        let length = (text.len() as u64).to_le_bytes();
        let log = [&sid[..], &number.to_le_bytes(), &length, &text, &start[0].body, &answer[0].body].concat();
        let close = hash::mac(&e1.batch_held(e1.attempts[t].batch).mac_key, b"nunatak/sign-close", &log);
        items_message(false, &[make_item(CLOSE, 0, &close)])
    }

    #[test]
    fn e2_refuses_step_4_for_a_closed_attempt_and_a_batch_that_names_a_spent_nonce_beside_twins() {
        for twin in [false, true] {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 16, old: Vec::new(), attempts: (0..16).collect() }, 1);
            // E2 takes a close under E1's MAC, and then refuses the opening of that attempt. In the twin E2 has not
            // taken the close, and tests the same opening.
            let (m, [m1, m2, m3]) = frames_until(&mut p, r, OPEN, "x");
            let mut approved = approval(m.as_bytes());
            if !twin {
                let close = close_of(&p[0], m.as_bytes(), &m1, &m2);
                assert!(p[1].cosign(&mut approved, &close).is_ok());
            }
            let got = p[1].cosign(&mut approved, &m3).err();
            assert_eq!(got, if twin { None } else { Some(Abort::Order) });
            // A nonce marked spent at E2 cannot be named again; in the twin it is unspent, and E2 joins.
            let name = p[0].nonces[15].name;
            let n = place(&p[1], &name);
            p[1].nonces[n].spent = !twin;
            let plan = Plan { roles: r, fresh: 1, old: vec![name], attempts: vec![0, 1] };
            let m0 = p[0].begin(plan, &bytes("n1", 9), 9).unwrap();
            let joined = p[1].join(r, &m0, &bytes("n2", 9), 9);
            assert_eq!(joined.err(), if twin { None } else { Some(Abort::Used) });
        }
    }

    #[test]
    fn a_start_on_a_busy_nonce_is_refused_and_drops_it_beside_a_twin() {
        for again in [true, false] {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            let pairs = (0..32).map(|t| t / 2).collect();
            batch(&mut p, Plan { roles: r, fresh: 16, old: Vec::new(), attempts: pairs }, 0);
            let (m, m3) = until(&mut p, r, OPEN, "x");
            let name = nonce_at(&p[1], 0);
            let (n1, n2) = (place(&p[0], &name), place(&p[1], &name));
            assert!(p[1].nonces[n2].busy);
            if again {
                // A corrupt E1 starts the other attempt on the same nonce in the same session.
                let other = p[0].attempts.iter().position(|a| a.nonce == n1 && !a.used).unwrap();
                let start = start_item(&p[0], r, other, m.as_bytes());
                let got = p[1].cosign(&mut approval(m.as_bytes()), &items_message(false, &[start]));
                assert!(got.err() == Some(Abort::Used) && !holds(&p[1], &name));
            }
            // The session has ended, so the opening is out of order; the twin's is tested.
            let got = p[1].cosign(&mut approval(m.as_bytes()), &m3).err();
            assert_eq!(got, if again { Some(Abort::Order) } else { None });
        }
    }

    #[test]
    fn after_a_release_the_approval_starts_nothing_more_in_any_session_beside_a_new_approval() {
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        batch(&mut p, Plan { roles: r, fresh: 32, old: Vec::new(), attempts: (0..32).collect() }, 0);
        let mut approved = approval(b"m");
        let mut m = p[0].sign(r, b"", b"m", 1).unwrap();
        loop {
            let back = p[1].cosign(&mut approved, &m).unwrap();
            match p[0].signing(&back).unwrap() {
                Signed::Send(next) => m = next,
                Signed::Signature(_) => break,
            }
        }
        assert!(approved.released() && p[1].signing.is_none(), "the release ends the session");
        let start = start_item(&p[0], r, 0, b"m");
        let (same, new) = (
            items_message(false, std::slice::from_ref(&start)),
            items_message(true, std::slice::from_ref(&start)),
        );
        // With no session, in a session that E1's first byte opens, and after that refusal.
        assert_eq!(p[1].cosign(&mut approved, &same).err(), Some(Abort::Order));
        assert_eq!(p[1].cosign(&mut approved, &new).err(), Some(Abort::Order));
        assert_eq!(p[1].cosign(&mut approved, &same).err(), Some(Abort::Order));
        assert_eq!(p[1].attempts.len(), p[0].attempts.len(), "a refused start marks nothing");
        // The twin: a second approval of the same message is answered.
        let mut again = approval(b"m");
        assert!(p[1].cosign(&mut again, &new).is_ok() && !again.released());
    }

    #[test]
    fn a_close_goes_under_the_mac_and_never_unspends_a_nonce() {
        // 0: the close as sent; 1: a bit of its MAC flipped; 2: the nonce spent at E2 before the close arrives.
        for case in 0..3 {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 16, old: Vec::new(), attempts: (0..16).collect() }, 0);
            let (m, mut m3) = until(&mut p, r, CLOSE, "c");
            let name = nonce_at(&p[1], 0);
            let n = place(&p[1], &name);
            if case == 1 {
                m3[14] ^= 1;
            }
            if case == 2 {
                p[1].nonces[n].spent = true;
            }
            let got = p[1].cosign(&mut approval(m.as_bytes()), &m3);
            match case {
                0 => assert!(got.is_ok() && !p[1].nonces[n].spent && !p[1].nonces[n].busy),
                1 => assert!(got.err() == Some(Abort::Mac) && !holds(&p[1], &name)),
                _ => assert!(got.is_ok() && p[1].nonces[n].spent),
            }
        }
    }

    #[test]
    fn a_skip_goes_under_e2s_mac() {
        for tamper in [false, true] {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 16, old: Vec::new(), attempts: (0..16).collect() }, 1);
            let (m, m3) = until(&mut p, r, OPEN, "s");
            // E2 has released an earlier attempt of the session, so it skips this one.
            p[1].signing.as_mut().unwrap().released = true;
            let mut m4 = p[1].cosign(&mut approval(m.as_bytes()), &m3).unwrap();
            assert_eq!(read_items(&m4, false).unwrap()[0].kind, SKIP);
            if tamper {
                m4[14] ^= 1;
            }
            let got = p[0].signing(&m4);
            if tamper {
                assert_eq!(got.err(), Some(Abort::Mac));
            } else {
                assert_eq!(
                    read_items(&sent(got), true).unwrap()[0].kind,
                    START,
                    "E1 starts the next attempt"
                );
            }
        }
    }

    #[test]
    fn a_failed_batch_stores_nothing_and_after_a_body_drops_the_nonces_that_it_names() {
        // Where it fails: 0, at E1 on the dealer's message; 1, at E2 on E1's first message; 2, at E1 on E2's first
        // reply; 3, at E2 on E1's second message; 4, nowhere. Only 2 and 3 come after the signer's own body.
        for fail in 0..5 {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 2, old: Vec::new(), attempts: vec![0, 1] }, 0);
            let name = p[0].nonces[0].name;
            let plan = Plan { roles: r, fresh: 1, old: vec![name], attempts: vec![0, 1] };
            let m0 = p[0].begin(plan, &bytes("n1", 5), 5).unwrap();
            let n2 = p[1].join(r, &m0, &bytes("n2", 5), 5).unwrap();
            let rq = p[0].ask(&n2).unwrap();
            let mut m = p[2].deal(r, &rq).unwrap();
            for step in 0..4 {
                m[20] ^= (step == fail) as u8;
                let who = step % 2;
                let got = if step == 0 { p[0].dealt(&m).map(Some) } else { p[who].exchange(&m) };
                if step == fail {
                    assert_eq!(got.err(), Some(Abort::Mac), "step {step}");
                    let after = fail >= 2;
                    assert_eq!(holds(&p[who], &name), !after, "step {step}");
                    let kept = (p[who].nonces.len(), p[who].attempts.len(), p[who].batches.len());
                    assert_eq!(kept, if after { (1, 1, 1) } else { (2, 2, 1) }, "step {step}");
                    assert_eq!(p[who].seen.len(), 1 + after as usize, "the name is kept after a body alone");
                    break;
                }
                m = got.unwrap().unwrap();
            }
            if fail == 4 {
                exchange_from(&mut p, r, m);
                for i in 0..2 {
                    assert!(holds(&p[i], &name));
                    assert_eq!((p[i].nonces.len(), p[i].attempts.len(), p[i].seen.len()), (3, 4, 2));
                }
            }
        }
    }

    #[test]
    fn positions_take_four_bytes_and_one_out_of_range_is_refused() {
        let it = make_item(OPEN, 300, b"abc");
        assert_eq!(&it[..5], &[OPEN, 44, 1, 0, 0]);
        let message = items_message(false, &[it]);
        assert_eq!(&message[..5], &[0, 1, 0, 0, 0]);
        let items = read_items(&message, true).unwrap();
        assert_eq!((items[0].kind, items[0].pos, items[0].body.clone()), (OPEN, 300, b"abc".to_vec()));
        // A count that the bytes cannot hold is malformed.
        let mut wide = message.clone();
        wide[1..5].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(read_items(&wide, true).err(), Some(Abort::Malformed));
        // A position past the session's steps is out of order.
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        batch(&mut p, Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] }, 0);
        let m1 = p[0].sign(r, b"", b"x", 1).unwrap();
        p[1].cosign(&mut approval(b"x"), &m1).unwrap();
        let open = make_item(OPEN, 300, &[0u8; 8155]);
        assert_eq!(
            p[1].cosign(&mut approval(b"x"), &items_message(false, &[open])).err(),
            Some(Abort::Order)
        );
    }

    #[test]
    fn a_batch_runs_once_for_each_name_beside_a_twin_with_a_fresh_n2() {
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        let plan = Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] };
        let m0 = p[0].begin(plan.clone(), &bytes("n1", 3), 3).unwrap();
        let n2 = p[1].join(r, &m0, &bytes("n2", 3), 3).unwrap();
        let rq = p[0].ask(&n2).unwrap();
        let reply = p[2].deal(r, &rq).unwrap();
        let m = p[0].dealt(&reply).unwrap();
        exchange_all(&mut p, r, m.clone());
        let kept = (p[0].nonces.len(), p[1].nonces.len());
        // E2 joins again with the same seed and clock, so the same n2 and sid, and refuses the first message.
        assert_eq!(p[1].join(r, &m0, &bytes("n2", 3), 3).unwrap(), n2);
        assert_eq!(p[1].exchange(&m).err(), Some(Abort::Used));
        // E1 refuses the same batch too, on the dealer's message, before it sends a body.
        p[0].begin(plan.clone(), &bytes("n1", 3), 3).unwrap();
        assert_eq!(p[0].ask(&n2).unwrap(), rq);
        assert_eq!(p[0].dealt(&reply).err(), Some(Abort::Used));
        assert_eq!((p[0].nonces.len(), p[1].nonces.len()), kept);
        // The twin: a fresh n2 names a new batch, which runs.
        let m0 = p[0].begin(plan, &bytes("n1", 3), 3).unwrap();
        let n2 = p[1].join(r, &m0, &bytes("n2", 4), 4).unwrap();
        let rq = p[0].ask(&n2).unwrap();
        let reply = p[2].deal(r, &rq).unwrap();
        let m = p[0].dealt(&reply).unwrap();
        exchange_all(&mut p, r, m);
        assert_eq!((p[0].nonces.len(), p[1].nonces.len()), (kept.0 + 1, kept.1 + 1));
    }

    /// E1's messages from a reply of E2 on, until the batch ends at both signers.
    fn exchange_from(p: &mut [Party], r: Roles, back: Vec<u8>) {
        let mut next = p[r.first].exchange(&back).unwrap();
        while let Some(m) = next {
            if !p[r.first].awaits_reply() {
                p[r.second].exchange(&m).unwrap();
                break;
            }
            let b = p[r.second].exchange(&m).unwrap().unwrap();
            next = p[r.first].exchange(&b).unwrap();
        }
    }

    #[test]
    fn a_batch_that_is_left_ends_for_good_and_drops_the_nonce_that_it_names_beside_twins() {
        // How the batch is left mid-exchange: 0, both signers abandon it; 1, ask out of turn at both; 2, dealt out
        // of turn at both. Twins: 3, a new begin and join are refused while it is in work, and it then finishes;
        // 4, it finishes.
        for how in 0..5 {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 2, old: Vec::new(), attempts: vec![0, 1] }, 0);
            let named = p[0].nonces[0].name;
            let plan = Plan { roles: r, fresh: 1, old: vec![named], attempts: vec![0, 1] };
            let m0 = p[0].begin(plan.clone(), &bytes("n1", 5), 5).unwrap();
            let n2 = p[1].join(r, &m0, &bytes("n2", 5), 5).unwrap();
            let rq = p[0].ask(&n2).unwrap();
            let reply = p[2].deal(r, &rq).unwrap();
            let m = p[0].dealt(&reply).unwrap();
            let back = p[1].exchange(&m).unwrap().unwrap();
            match how {
                0 => {
                    p[0].abandon();
                    p[1].abandon();
                }
                1 => {
                    assert_eq!(p[0].ask(&n2).err(), Some(Abort::Order));
                    assert_eq!(p[1].ask(&n2).err(), Some(Abort::Order));
                }
                2 => {
                    assert_eq!(p[0].dealt(&reply).err(), Some(Abort::Order));
                    assert_eq!(p[1].dealt(&reply).err(), Some(Abort::Order));
                }
                3 => {
                    assert_eq!(p[0].begin(plan.clone(), &bytes("n1", 6), 6).err(), Some(Abort::Order));
                    assert_eq!(p[1].join(r, &m0, &bytes("n2", 6), 6).err(), Some(Abort::Order));
                    exchange_from(&mut p, r, back);
                }
                _ => exchange_from(&mut p, r, back),
            }
            let left = how < 3;
            for i in 0..2 {
                assert_eq!(holds(&p[i], &named), !left, "how {how}, party {i}");
                assert!(p[i].preparing.is_none());
                let unspent = p[i].nonces.iter().filter(|n| !n.spent && !n.busy).count();
                assert_eq!(unspent, if left { 1 } else { 3 }, "how {how}, party {i}");
            }
            // A later batch that names the dropped nonce is refused before anything is sent: as unknown once abandon
            // has forgotten it, and as spent before.
            let again = p[0].begin(plan.clone(), &bytes("n1", 7), 7);
            let due = [Some(Abort::Order), Some(Abort::Used), Some(Abort::Used), None, None];
            assert_eq!(again.err(), due[how]);
        }
    }

    #[test]
    fn begin_and_sign_refuse_a_malformed_plan_or_roles_before_they_draw_beside_a_valid_twin() {
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        batch(&mut p, Plan { roles: r, fresh: 2, old: Vec::new(), attempts: vec![0, 1] }, 0);
        let named = p[0].nonces[1].name;
        let (bad, twice) =
            (Roles { dealer: 2, first: 0, second: 5 }, Roles { dealer: 2, first: 0, second: 0 });
        let plans = [
            Plan { roles: bad, fresh: 1, old: Vec::new(), attempts: vec![0] },
            Plan { roles: twice, fresh: 1, old: Vec::new(), attempts: vec![0] },
            Plan { roles: r, fresh: 1, old: Vec::new(), attempts: Vec::new() },
            Plan { roles: r, fresh: 65, old: Vec::new(), attempts: (0..65).collect() },
            Plan { roles: r, fresh: 257, old: Vec::new(), attempts: vec![0] },
            Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0, 256] },
            Plan { roles: r, fresh: 1, old: vec![named], attempts: vec![0] },
            Plan { roles: r, fresh: 0, old: vec![named], attempts: vec![1] },
        ];
        for (i, plan) in plans.into_iter().enumerate() {
            assert_eq!(p[0].begin(plan, &bytes("n1", 1), 1).err(), Some(Abort::Malformed), "plan {i}");
            assert!(p[0].preparing.is_none() && holds(&p[0], &named), "plan {i}");
        }
        assert_eq!(p[0].sign(bad, b"", b"m", 1).err(), Some(Abort::Malformed));
        assert!(p[0].signing.is_none() && !p[0].attempts[0].used);
        // The twins: a valid plan begins and E2 joins it, and signing under valid roles starts.
        let plan = Plan { roles: r, fresh: 1, old: vec![named], attempts: vec![0, 1] };
        let m0 = p[0].begin(plan, &bytes("n1", 1), 1).unwrap();
        assert!(p[1].join(r, &m0, &bytes("n2", 1), 1).is_ok());
        assert!(p[0].sign(r, b"", b"m", 1).is_ok());
    }

    #[test]
    fn an_item_of_the_wrong_kind_at_e1_drops_the_nonce_of_its_attempt_beside_a_twin() {
        for wrong in [true, false] {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] }, 0);
            let m1 = p[0].sign(r, b"", b"x", 1).unwrap();
            let mut m2 = p[1].cosign(&mut approval(b"x"), &m1).unwrap();
            if wrong {
                // A release in place of the answer to the started attempt.
                m2 = items_message(false, &[make_item(RELEASE, 0, &[0u8; 64])]);
            }
            let got = p[0].signing(&m2);
            if wrong {
                assert_eq!(got.err(), Some(Abort::Order));
                assert!(p[0].nonces.is_empty(), "the nonce is dropped and forgotten");
            } else {
                assert!(got.is_ok());
            }
        }
    }

    #[test]
    fn a_frame_that_e2_cannot_read_ends_the_session_and_drops_its_nonces_beside_a_twin() {
        for tamper in [true, false] {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] }, 0);
            let mut approved = approval(b"x");
            let m1 = p[0].sign(r, b"", b"x", 1).unwrap();
            let m2 = p[1].cosign(&mut approved, &m1).unwrap();
            assert!(p[1].nonces[0].busy);
            let mut m3 = sent(p[0].signing(&m2));
            if tamper {
                m3[0] = 7;
            }
            let got = p[1].cosign(&mut approved, &m3);
            if tamper {
                assert_eq!(got.err(), Some(Abort::Malformed));
                assert!(p[1].nonces.is_empty() && p[1].signing.is_none());
            } else {
                assert!(got.is_ok() && p[1].signing.is_some() | approved.released());
            }
        }
    }

    #[test]
    fn a_frame_with_no_item_ends_the_session_at_e2_beside_a_twin() {
        // A frame with no item under a first byte of 0 and of 1, or none, comes before the true frame.
        for (first, why) in [(Some(0), Some(Abort::Malformed)), (Some(1), Some(Abort::Order)), (None, None)] {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] }, 0);
            let mut approved = approval(b"x");
            let m1 = p[0].sign(r, b"", b"x", 1).unwrap();
            let m2 = p[1].cosign(&mut approved, &m1).unwrap();
            let m3 = sent(p[0].signing(&m2));
            if let Some(first) = first {
                assert_eq!(p[1].cosign(&mut approved, &[first, 0, 0, 0, 0]).err(), why);
                assert!(p[1].nonces.is_empty() && p[1].signing.is_none());
            }
            assert_eq!(p[1].cosign(&mut approved, &m3).err(), first.map(|_| Abort::Order));
        }
    }

    #[test]
    fn e1_refuses_a_reply_that_leaves_out_an_attempt_in_flight_beside_a_twin() {
        // 0: an empty reply to two starts; 1: one answer of two; 2: one answer twice; 3: the whole reply (twin).
        for case in 0..4 {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 4, old: Vec::new(), attempts: (0..4).collect() }, 0);
            let m1 = p[0].sign(r, b"", b"x", 2).unwrap();
            let m2 = p[1].cosign(&mut approval(b"x"), &m1).unwrap();
            let items = read_items(&m2, false).unwrap();
            assert_eq!(items.len(), 2);
            let item = |i: usize| make_item(items[i].kind, items[i].pos, &items[i].body);
            let reply = match case {
                0 => items_message(false, &[]),
                1 => items_message(false, &[item(1)]),
                2 => items_message(false, &[item(0), item(0)]),
                _ => m2.clone(),
            };
            let started = [p[0].nonces[0].name, p[0].nonces[1].name];
            let got = p[0].signing(&reply);
            if case < 3 {
                assert_eq!(got.err(), Some(Abort::Order), "case {case}");
                for n in started {
                    assert!(!holds(&p[0], &n), "case {case}: the nonce is dropped");
                }
            } else {
                assert!(got.is_ok());
            }
        }
        // An opened attempt needs its release, reject or skip: an empty reply to an opening is refused.
        for twin in [false, true] {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 16, old: Vec::new(), attempts: (0..16).collect() }, 1);
            let (m, m3) = until(&mut p, r, OPEN, "o");
            let m4 = p[1].cosign(&mut approval(m.as_bytes()), &m3).unwrap();
            let reply = if twin { m4 } else { items_message(false, &[]) };
            let got = p[0].signing(&reply);
            assert_eq!(got.err(), if twin { None } else { Some(Abort::Order) });
        }
    }

    #[test]
    fn the_batch_nonces_hedge_the_seed_with_the_clock_and_a_pair_key() {
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        let n1 = |p: &mut Vec<Party>, clock: u64| {
            let plan = p[0].plan(r, 1);
            let m0 = p[0].begin(plan, &bytes("n1", 0), clock).unwrap();
            p[0].abandon();
            engine::read_begin(&m0).unwrap().1
        };
        let (a, b, c) = (n1(&mut p, 1), n1(&mut p, 1), n1(&mut p, 2));
        assert!(a == b && a != c && a != bytes::<32>("n1", 0));
        assert_eq!(a, hash::hedge(&bytes("n1", 0), 1, &p[0].secret.pair[r.a()]));
        let plan = p[0].plan(r, 1);
        let m0 = p[0].begin(plan, &bytes("n1", 0), 1).unwrap();
        let n2 = p[1].join(r, &m0, &bytes("n2", 0), 7).unwrap();
        assert_eq!(n2[..32], hash::hedge(&bytes("n2", 0), 7, &p[1].secret.pair[r.b()]));
    }

    #[test]
    fn a_party_refuses_a_role_that_the_plan_does_not_give_it() {
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        batch(&mut p, Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] }, 0);
        let plan = Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] };
        assert_eq!(p[1].begin(plan.clone(), &bytes("n1", 4), 4).err(), Some(Abort::Order));
        assert_eq!(p[1].sign(r, b"", b"x", 1).err(), Some(Abort::Order));
        let m0 = p[0].begin(plan, &bytes("n1", 4), 4).unwrap();
        // E1 now has a batch in work, which join refuses first; the dealer has none, so only its role refuses it.
        assert_eq!(p[2].join(r, &m0, &bytes("n2", 4), 4).err(), Some(Abort::Order));
        assert!(p[1].join(r, &m0, &bytes("n2", 4), 4).is_ok());
    }

    #[test]
    fn an_old_nonce_named_under_other_roles_is_refused_and_not_dropped() {
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        batch(&mut p, Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] }, 0);
        let name = p[1].nonces[0].name;
        // Party 1 holds the nonce as E2 under r; a plan under other roles names it with party 1 as E1.
        let other = Roles::new(2, 1, 0).unwrap();
        let plan = Plan { roles: other, fresh: 0, old: vec![name], attempts: vec![0] };
        assert_eq!(p[1].begin(plan, &bytes("n1", 5), 5).err(), Some(Abort::Order));
        assert!(!p[1].nonces[0].spent, "a nonce of other roles is not the plan's to drop");
        // The twin: under its own roles the nonce is named again.
        let plan = Plan { roles: r, fresh: 0, old: vec![p[0].nonces[0].name], attempts: vec![0] };
        assert!(p[0].begin(plan, &bytes("n1", 6), 6).is_ok());
    }

    #[test]
    fn a_batch_that_ends_before_a_body_drops_nothing_unless_e2_gave_no_answer() {
        // Where it ends: 0, E1's begin refuses; 1, E2's join refuses; 2, E1's ask refuses; 3, E1's dealt refuses a
        // name that it has run; 4, E1 gives up after its request; 5, E2 gives up after its join; 6, E2 gets junk
        // after its join; 7, E1 gives up with no answer. Cases 2 and 7, where E1 has no answer, drop.
        for case in 0..8 {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 2, old: Vec::new(), attempts: vec![0, 1] }, 0);
            let names = [p[0].nonces[0].name, p[0].nonces[1].name];
            let plan = Plan { roles: r, fresh: 0, old: names.to_vec(), attempts: vec![0, 1] };
            let who = [0, 1, 0, 0, 0, 1, 1, 0][case];
            if case < 2 {
                p[who].nonces[1].spent = true;
            }
            if case == 3 {
                batch(&mut p, plan.clone(), 7);
            }
            let begun = p[0].begin(plan, &bytes("n1", 7), 7);
            if case == 0 {
                assert_eq!(begun.err(), Some(Abort::Used));
                assert!(holds(&p[0], &names[0]));
                continue;
            }
            let joined = p[1].join(r, &begun.unwrap(), &bytes("n2", 7), 7);
            match case {
                1 => assert_eq!(joined.err(), Some(Abort::Used)),
                2 => assert_eq!(p[0].ask(&[0u8; 32]).err(), Some(Abort::Malformed)),
                3 => {
                    let rq = p[0].ask(&joined.unwrap()).unwrap();
                    let reply = p[2].deal(r, &rq).unwrap();
                    assert_eq!(p[0].dealt(&reply).err(), Some(Abort::Used));
                }
                4 => {
                    p[0].ask(&joined.unwrap()).unwrap();
                    p[0].abandon();
                }
                5 => p[1].abandon(),
                6 => assert_eq!(p[1].exchange(&[0u8; 100]).err(), Some(Abort::Malformed)),
                _ => p[0].abandon(),
            }
            assert!(p[who].preparing.is_none(), "case {case}");
            assert_eq!(holds(&p[who], &names[0]), case != 2 && case != 7, "case {case}");
        }
    }

    #[test]
    fn a_tags_section_of_the_wrong_length_stores_nothing() {
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        let prepared = |tags: Vec<u8>| Prepared {
            sid: [7; 64],
            plan: Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] },
            rounding: vec![vec![0; NONCE_LEN]],
            masked: vec![vec![0; COMMIT_LEN]],
            tags,
        };
        let right = tags::KEY_TAGS * TAG_BYTES + tags::FIELD_BYTES + 2 * TAG_BYTES;
        let stored = |p: &Party| (p.nonces.len(), p.attempts.len(), p.batches.len());
        for wrong in [100, right - 1, right + 1] {
            assert_eq!(p[0].keep(prepared(vec![0; wrong])).err(), Some(Abort::Malformed), "{wrong} bytes");
            assert_eq!(stored(&p[0]), (0, 0, 0), "{wrong} bytes");
        }
        assert!(p[0].keep(prepared(vec![0; right])).is_ok());
        assert_eq!(stored(&p[0]), (1, 1, 1));
    }

    #[test]
    fn a_started_attempt_holds_its_nonce_and_a_session_left_in_flight_spends_it() {
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        batch(&mut p, Plan { roles: r, fresh: 2, old: Vec::new(), attempts: vec![0, 1] }, 0);
        let m1 = p[0].sign(r, b"", b"x", 1).unwrap();
        assert!(p[0].nonces[0].busy && !p[0].nonces[0].spent && !p[0].nonces[1].busy);
        p[1].cosign(&mut approval(b"x"), &m1).unwrap();
        assert!(p[1].nonces[0].busy && !p[1].nonces[0].spent);
        let names = [p[1].nonces[0].name, p[1].nonces[1].name];
        // A new session at each signer leaves the first attempt in flight, and its nonce is spent.
        p[0].sign(r, b"", b"y", 1).unwrap();
        assert!(p[0].nonces[0].spent && !p[0].nonces[0].busy);
        assert!(p[1].cosign(&mut approval(b"z"), &items_message(true, &[])).is_err());
        assert!(!holds(&p[1], &names[0]) && holds(&p[1], &names[1]));
    }

    #[test]
    fn a_release_without_a_signature_or_a_reject_with_one_is_malformed_beside_twins() {
        // An item's kind is outside the MAC of the online messages.
        for (kind, wrong) in [(REJECT, true), (REJECT, false), (RELEASE, true), (RELEASE, false)] {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 32, old: Vec::new(), attempts: (0..32).collect() }, 0);
            let mut approved = approval(b"m");
            let mut m = p[0].sign(r, b"", b"m", 1).unwrap();
            let mut m4 = loop {
                let back = p[1].cosign(&mut approved, &m).unwrap();
                if back[5] == kind {
                    break back;
                }
                m = match p[0].signing(&back).unwrap() {
                    Signed::Send(next) => next,
                    // A release came before a reject: the message is signed again, under a new approval.
                    Signed::Signature(_) => {
                        approved = approval(b"m");
                        p[0].sign(r, b"", b"m", 1).unwrap()
                    }
                };
            };
            if wrong {
                m4[5] = RELEASE + REJECT - kind;
            }
            let got = p[0].signing(&m4);
            assert_eq!(got.err(), if wrong { Some(Abort::Malformed) } else { None }, "kind {kind}");
        }
    }

    #[test]
    fn e2_refuses_a_used_attempt_after_its_close_and_an_attempt_of_other_roles() {
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        batch(&mut p, Plan { roles: r, fresh: 16, old: Vec::new(), attempts: (0..16).collect() }, 0);
        // Party 1 is E2 under other roles too, with party 2 as E1.
        let other = Roles::new(0, 2, 1).unwrap();
        batch(&mut p, Plan { roles: other, fresh: 1, old: Vec::new(), attempts: vec![0] }, 1);
        let (m, m3) = until(&mut p, r, CLOSE, "u");
        let name = nonce_at(&p[1], 0);
        p[1].cosign(&mut approval(m.as_bytes()), &m3).unwrap();
        assert!(holds(&p[1], &name), "a close leaves the nonce unspent");
        // A copy of E1 starts the closed attempt again on another message: used, and then forgotten. The twin, an
        // unused attempt, is answered.
        let t = attempt(&p[0], &name.sid, name.number).unwrap();
        let again = items_message(true, &[start_item(&p[0], r, t, b"again")]);
        assert_eq!(p[1].cosign(&mut approval(b"again"), &again).err(), Some(Abort::Used));
        assert_eq!(p[1].cosign(&mut approval(b"again"), &again).err(), Some(Abort::Order));
        let twin = items_message(true, &[start_item(&p[0], r, 15, b"again")]);
        assert!(p[1].cosign(&mut approval(b"again"), &twin).is_ok());
        // An attempt of the other roles is out of order in this session and under an approval of these roles; under
        // an approval of its own roles it is answered.
        let (m, _) = until(&mut p, r, CLOSE, "v");
        let theirs = p[2].attempts.len() - 1;
        let start = start_item(&p[2], other, theirs, m.as_bytes());
        let mut approved = approval(m.as_bytes());
        let got = p[1].cosign(&mut approved, &items_message(false, std::slice::from_ref(&start)));
        assert_eq!(got.err(), Some(Abort::Order));
        let new = items_message(true, &[start]);
        assert_eq!(p[1].cosign(&mut approved, &new).err(), Some(Abort::Order));
        assert!(p[1].cosign(&mut approval_as(other, m.as_bytes()), &new).is_ok());
    }

    #[test]
    fn e2_refuses_a_message_of_its_session_under_another_approval_beside_a_twin() {
        // 0: another message; 1: other roles; 2: another key; 3: the party's own approval of the message.
        for case in 0..4 {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 16, old: Vec::new(), attempts: (0..16).collect() }, 1);
            let (m, m3) = until(&mut p, r, OPEN, "w");
            let roles = if case == 1 { Roles::new(0, 2, 1).unwrap() } else { r };
            let message = if case == 0 { b"another" } else { m.as_bytes() };
            let mut approved = p[1].approve(roles, b"", message).unwrap();
            approved.tr[0] ^= (case == 2) as u8;
            let got = p[1].cosign(&mut approved, &m3);
            assert_eq!(got.err(), if case < 3 { Some(Abort::Order) } else { None }, "case {case}");
        }
    }

    #[test]
    fn only_a_first_byte_of_1_from_e1_begins_a_session() {
        assert!(read_items(&[0, 0, 0, 0, 0], false).unwrap().is_empty());
        assert!(read_items(&[1, 0, 0, 0, 0], true).unwrap().is_empty());
        assert_eq!(read_items(&[2, 0, 0, 0, 0], true).err(), Some(Abort::Malformed));
        // 0: E1's first message under a 0, with no session; 1: E2's reply under a 1; 2: both as sent.
        for case in 0..3 {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] }, 0);
            let mut m1 = p[0].sign(r, b"", b"x", 1).unwrap();
            m1[0] = (case != 0) as u8;
            let got = p[1].cosign(&mut approval(b"x"), &m1);
            if case == 0 {
                assert_eq!(got.err(), Some(Abort::Order));
                assert!(!p[1].attempts[0].used);
                continue;
            }
            let mut m2 = got.unwrap();
            m2[0] = (case == 1) as u8;
            assert_eq!(p[0].signing(&m2).err(), if case == 1 { Some(Abort::Malformed) } else { None });
        }
    }

    #[test]
    fn each_signer_reads_only_the_kinds_that_the_other_sends_and_no_trailing_byte() {
        let from_first = items_message(false, &[make_item(OPEN, 0, b"")]);
        assert!(read_items(&from_first, true).is_ok());
        assert_eq!(read_items(&from_first, false).err(), Some(Abort::Malformed));
        let from_second = items_message(false, &[make_item(ANSWER, 0, b"")]);
        assert!(read_items(&from_second, false).is_ok());
        assert_eq!(read_items(&from_second, true).err(), Some(Abort::Malformed));
        assert_eq!(read_items(&[&from_first[..], &[0]].concat(), true).err(), Some(Abort::Malformed));
    }

    #[test]
    fn a_party_answers_no_start_of_an_attempt_where_it_is_e1() {
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        batch(&mut p, Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] }, 0);
        let start = start_item(&p[0], r, 0, b"x");
        assert_eq!(
            p[0].cosign(&mut approval(b"x"), &items_message(true, std::slice::from_ref(&start))).err(),
            Some(Abort::Order)
        );
        assert!(p[1].cosign(&mut approval(b"x"), &items_message(true, &[start])).is_ok());
    }

    #[test]
    fn a_batch_cannot_name_a_nonce_with_an_attempt_in_flight_beside_twins() {
        let r = Roles::new(2, 0, 1).unwrap();
        let naming = |name: OldNonce| Plan { roles: r, fresh: 0, old: vec![name], attempts: vec![0] };
        // At E2, with the attempt answered, a corrupt E1 names its nonce. The refusal drops nothing, and the attempt,
        // which no batch has touched, is tested. The twin names an idle nonce.
        let mut p = parties();
        batch(&mut p, Plan { roles: r, fresh: 16, old: Vec::new(), attempts: (0..16).collect() }, 1);
        let (m, m3) = until(&mut p, r, OPEN, "b");
        let (busy, idle) = (nonce_at(&p[1], 0), p[1].nonces[15].name);
        let m0 = engine::begin(&naming(busy), &[3; 32]);
        assert_eq!(p[1].join(r, &m0, &bytes("n2", 1), 1).err(), Some(Abort::Used));
        assert!(holds(&p[1], &busy));
        let m0 = engine::begin(&naming(idle), &[3; 32]);
        assert!(p[1].join(r, &m0, &bytes("n2", 1), 1).is_ok());
        assert!(p[1].cosign(&mut approval(m.as_bytes()), &m3).is_ok());
        // At E1, with the attempt started.
        let mut p = parties();
        batch(&mut p, Plan { roles: r, fresh: 2, old: Vec::new(), attempts: vec![0, 1] }, 0);
        let (busy, idle) = (p[0].nonces[0].name, p[0].nonces[1].name);
        p[0].sign(r, b"", b"x", 1).unwrap();
        assert_eq!(p[0].begin(naming(busy), &bytes("n1", 1), 1).err(), Some(Abort::Used));
        assert!(holds(&p[0], &busy) && p[0].nonces[0].busy);
        assert!(p[0].begin(naming(idle), &bytes("n1", 1), 1).is_ok());
    }

    #[test]
    fn a_nonce_that_the_batch_in_work_names_takes_no_start_beside_twins() {
        // How far the batch has come: 0, E1 has begun and E2 joined; 1, E1 has asked; 2, both have sent a body, and
        // it stalls; 3, it has finished.
        for stage in 0..4 {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] }, 0);
            let name = p[0].nonces[0].name;
            let start = items_message(true, &[start_item(&p[0], r, 0, b"x")]);
            let plan = Plan { roles: r, fresh: 0, old: vec![name], attempts: vec![0] };
            let m0 = p[0].begin(plan, &bytes("n1", 1), 1).unwrap();
            let n2 = p[1].join(r, &m0, &bytes("n2", 1), 1).unwrap();
            let mut first = Vec::new();
            if stage >= 1 {
                let rq = p[0].ask(&n2).unwrap();
                first = p[2].deal(r, &rq).unwrap();
            }
            if stage >= 2 {
                let m = p[0].dealt(&first).unwrap();
                let back = p[1].exchange(&m).unwrap().unwrap();
                if stage == 3 {
                    exchange_from(&mut p, r, back);
                }
            }
            let own = p[0].sign(r, b"", b"x", 1).err();
            assert_eq!(own, if stage < 3 { Some(Abort::Used) } else { None }, "E1, stage {stage}");
            // A join binds E2 to nothing, since anyone can send one: E2 answers, and the batch then gives way.
            let got = p[1].cosign(&mut approval(b"x"), &start).err();
            assert_eq!(got, if stage == 2 { Some(Abort::Used) } else { None }, "E2, stage {stage}");
            assert!(holds(&p[1], &name) && p[1].attempts[0].used == (stage != 2), "stage {stage}");
            if stage == 1 {
                let m = p[0].dealt(&first).unwrap();
                assert_eq!(p[1].exchange(&m).err(), Some(Abort::Used));
                assert!(holds(&p[1], &name) && p[1].seen.len() == 1);
            }
        }
    }

    #[test]
    fn an_attempt_whose_nonce_is_dropped_in_flight_does_not_open_beside_twins() {
        // No public call drops a nonce and leaves its attempt in flight, so the mark is set here by hand.
        for dropped in [true, false] {
            let r = Roles::new(2, 0, 1).unwrap();
            let due = if dropped { Some(Abort::Used) } else { None };
            // At E2, before a test and before a skip.
            for skip in [false, true] {
                let mut p = parties();
                batch(&mut p, Plan { roles: r, fresh: 16, old: Vec::new(), attempts: (0..16).collect() }, 1);
                let (m, m3) = until(&mut p, r, OPEN, "d");
                let n = place(&p[1], &nonce_at(&p[1], 0));
                p[1].nonces[n].spent = dropped;
                let mut approved = approval(m.as_bytes());
                approved.released = skip;
                let got = p[1].cosign(&mut approved, &m3);
                // An approval that has released skips the opening, in a session that has not.
                if let Ok(m4) = &got {
                    assert_eq!(m4[5] == SKIP, skip);
                }
                assert_eq!(got.err(), due, "skip {skip}");
            }
            // At E1, on the answer.
            let mut p = parties();
            batch(&mut p, Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] }, 0);
            let m1 = p[0].sign(r, b"", b"x", 1).unwrap();
            let m2 = p[1].cosign(&mut approval(b"x"), &m1).unwrap();
            p[0].nonces[0].spent = dropped;
            assert_eq!(p[0].signing(&m2).err(), due);
        }
    }

    #[test]
    fn a_join_that_led_to_no_body_gives_way_to_a_new_join_or_begin() {
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        let plan = Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] };
        // A plan that anyone can send; the twin, a batch with a body sent, is case 3 of the batch that is left.
        let forged = engine::begin(&plan, &[9; 32]);
        p[1].join(r, &forged, &bytes("n2", 1), 1).unwrap();
        batch(&mut p, plan, 2);
        assert_eq!(p[1].attempts.len(), 1);
        p[1].join(r, &forged, &bytes("n2", 3), 3).unwrap();
        let other = Roles::new(2, 1, 0).unwrap();
        batch(&mut p, Plan { roles: other, fresh: 1, old: Vec::new(), attempts: vec![0] }, 4);
        assert_eq!(p[1].attempts.len(), 2);
    }

    #[test]
    fn e1_that_gets_no_answer_plans_without_the_nonce_that_e2_refused() {
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        batch(&mut p, Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] }, 0);
        // E1 closed the attempt, and E2, which never got the close, gave it up.
        p[0].attempts[0].used = true;
        p[1].nonces[0].spent = true;
        let plan = p[0].plan(r, 1);
        assert_eq!(plan.old.len(), 1);
        let m0 = p[0].begin(plan, &bytes("n1", 1), 1).unwrap();
        assert_eq!(p[1].join(r, &m0, &bytes("n2", 1), 1).err(), Some(Abort::Used));
        p[0].abandon();
        let plan = p[0].plan(r, 1);
        assert!(plan.old.is_empty());
        batch(&mut p, plan, 2);
    }

    #[test]
    fn join_deal_and_approve_take_the_roles_from_the_caller_beside_twins() {
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        let plan = Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] };
        let m0 = p[0].begin(plan, &bytes("n1", 1), 1).unwrap();
        let other = Roles::new(0, 2, 1).unwrap();
        assert_eq!(p[1].join(other, &m0, &bytes("n2", 1), 1).err(), Some(Abort::Order));
        let n2 = p[1].join(r, &m0, &bytes("n2", 1), 1).unwrap();
        let rq = p[0].ask(&n2).unwrap();
        assert_eq!(p[2].deal(Roles::new(2, 1, 0).unwrap(), &rq).err(), Some(Abort::Order));
        assert!(p[2].deal(r, &rq).is_ok());
        let twice = Roles { dealer: 2, first: 1, second: 1 };
        assert_eq!(p[1].approve(twice, b"", b"x").err(), Some(Abort::Malformed));
    }

    #[test]
    fn a_context_above_255_bytes_is_refused_beside_one_of_255() {
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        batch(&mut p, Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] }, 0);
        assert_eq!(p[1].approve(r, &[7; 256], b"x").err(), Some(Abort::Malformed));
        assert_eq!(p[0].sign(r, &[7; 256], b"x", 1).err(), Some(Abort::Malformed));
        let m1 = p[0].sign(r, &[7; 255], b"x", 1).unwrap();
        let mut approved = p[1].approve(r, &[7; 255], b"x").unwrap();
        assert!(p[1].cosign(&mut approved, &m1).is_ok());
    }

    #[test]
    fn e1_starts_a_set_on_distinct_idle_nonces_or_not_at_all() {
        let r = Roles::new(2, 0, 1).unwrap();
        let started = |m: &[u8]| -> Vec<u32> {
            read_items(m, true).unwrap().iter().map(|i| start_name(i, Abort::Order).unwrap().1).collect()
        };
        let mut p = parties();
        batch(&mut p, Plan { roles: r, fresh: 2, old: Vec::new(), attempts: vec![0, 0, 1, 1] }, 0);
        assert_eq!(p[0].sign(r, b"", b"x", 3).err(), Some(Abort::Used));
        // A nonce with an attempt in flight is passed over; no public call leaves one outside a session.
        p[0].nonces[0].busy = true;
        assert_eq!(p[0].sign(r, b"", b"x", 2).err(), Some(Abort::Used));
        p[0].nonces[0].busy = false;
        assert_eq!(started(&p[0].sign(r, b"", b"x", 2).unwrap()), [0, 2]);
    }

    #[test]
    fn an_abort_on_one_item_ends_e2s_session_and_drops_the_other_attempts_beside_a_twin() {
        for abort in [true, false] {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 4, old: Vec::new(), attempts: (0..4).collect() }, 0);
            let m1 = p[0].sign(r, b"", b"x", 2).unwrap();
            let m2 = p[1].cosign(&mut approval(b"x"), &m1).unwrap();
            let second = nonce_at(&p[1], 1);
            let items = read_items(&sent(p[0].signing(&m2)), true).unwrap();
            if abort {
                let close = items_message(false, &[make_item(CLOSE, 0, &[0; 32])]);
                assert_eq!(p[1].cosign(&mut approval(b"x"), &close).err(), Some(Abort::Mac));
            }
            assert_eq!(holds(&p[1], &second), !abort);
            let own = items_message(false, &[make_item(items[1].kind, 1, &items[1].body)]);
            let got = p[1].cosign(&mut approval(b"x"), &own).err();
            assert_eq!(got, if abort { Some(Abort::Order) } else { None });
        }
    }

    #[test]
    fn keeping_a_batch_checks_its_old_nonces_again_and_a_drop_reads_their_roles() {
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        batch(&mut p, Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] }, 0);
        let name = p[0].nonces[0].name;
        let plan = |roles: Roles| Plan { roles, fresh: 0, old: vec![name], attempts: vec![0] };
        let prepared = || Prepared {
            sid: [7; 64],
            plan: plan(r),
            rounding: Vec::new(),
            masked: vec![vec![0; COMMIT_LEN]],
            tags: vec![0; tags::KEY_TAGS * TAG_BYTES + tags::FIELD_BYTES + 2 * TAG_BYTES],
        };
        p[0].nonces[0].spent = true;
        assert_eq!(p[0].keep(prepared()).err(), Some(Abort::Used));
        assert_eq!(p[0].attempts.len(), 1);
        p[0].nonces[0].spent = false;
        assert!(p[0].keep(prepared()).is_ok());
        p[0].drop_plan(&plan(Roles::new(1, 0, 2).unwrap()));
        assert!(holds(&p[0], &name), "a plan under other roles drops nothing");
        p[0].drop_plan(&plan(r));
        assert!(!holds(&p[0], &name));
    }

    #[test]
    fn a_signer_forgets_what_it_cannot_use_and_its_store_counts_what_stays() {
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        let empty = p[0].store();
        let mut signed = 0;
        for n in 0..6 {
            let plan = p[0].plan(r, 8);
            batch(&mut p, plan, n);
            while sign(&mut p, r, format!("m{signed}").as_bytes()).is_ok() {
                signed += 1;
            }
            p[1].abandon();
            for i in 0..2 {
                // Every attempt is used: what stays is the names of the batches and the nonces that never opened.
                assert!(p[i].attempts.is_empty() && p[i].batches.is_empty(), "batch {n}, party {i}");
                assert!(p[i].nonces.len() <= 8 && p[i].nonces.iter().all(|m| !m.spent));
                assert_eq!(p[i].store(), empty + 64 * (n as usize + 1) + 549 * p[i].nonces.len());
            }
        }
        assert!(signed > 2, "signing goes on across the moves of places");
        // The twin: a batch with unused attempts stays whole, and counts its key tags.
        let (plan, before) = (p[0].plan(r, 8), p[0].store());
        let fresh = plan.fresh;
        batch(&mut p, plan, 6);
        assert_eq!((p[0].attempts.len(), p[0].batches.len()), (8, 1));
        assert_eq!(p[0].store(), before + 64 + 6977 + 549 * fresh + 8 * 862);
    }

    #[test]
    fn each_call_that_ends_work_forgets_and_later_batches_move_up() {
        // The call that ends work: 0, signing; 1, cosign; 2, exchange; 3, abandon.
        for call in 0..4 {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            let one = || Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] };
            batch(&mut p, one(), 0);
            batch(&mut p, one(), 1);
            let (live, who) = (p[0].store(), (call == 1) as usize);
            // The first batch has no usable attempt: the store leaves it out at once, and the call forgets it.
            p[0].nonces[0].spent = true;
            p[1].nonces[0].spent = true;
            assert_eq!(p[0].store(), live - 6977 - 549 - 862);
            match call {
                0 => {
                    batch(&mut p, one(), 2);
                    p[0].sign(r, b"", b"x", 1).unwrap();
                    p[1].nonces[0].spent = true;
                    assert!(p[0].signing(&[]).is_err());
                }
                1 => assert!(p[1].cosign(&mut approval(b"x"), &[]).is_err()),
                2 => batch(&mut p, one(), 2),
                _ => p[0].abandon(),
            }
            assert_eq!(p[who].batches.len(), 1 + (call == 2) as usize, "call {call}");
            // The batch that stays has moved up, and its attempt signs as before.
            let m1 = p[0].sign(r, b"", b"y", 1).unwrap();
            let m2 = p[1].cosign(&mut approval(b"y"), &m1).unwrap();
            assert!(p[0].signing(&m2).is_ok(), "call {call}");
        }
    }

    #[test]
    fn a_start_without_e1s_mac_builds_nothing_of_its_batch_beside_a_twin() {
        for forged in [true, false] {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] }, 0);
            let mut items = read_items(&p[0].sign(r, b"", b"x", 1).unwrap(), true).unwrap();
            items[0].body[3] ^= forged as u8;
            let approved = approval(b"x");
            let mut session = Signing {
                formatted: approved.formatted.clone(),
                width: 0,
                roles: r,
                steps: Vec::new(),
                key: p[1].key_held(r),
                batches: Vec::new(),
                released: false,
            };
            let got = p[1].answer_item(&mut session, &approved, &items[0], &mut Vec::new());
            assert_eq!(got.err(), if forged { Some(Abort::Mac) } else { None });
            assert_eq!(session.batches.len(), !forged as usize);
            // A frame that opens a session meets the MAC before all else: on an attempt marked used, Mac comes first.
            p[1].attempts[0].used = true;
            let mut item = vec![START];
            item.extend_from_slice(&p[1].batches[0].sid);
            item.extend_from_slice(&[0; 4]);
            put(&mut item, &items[0].body);
            let got = p[1].cosign(&mut approval(b"x"), &items_message(true, &[item])).err();
            assert_eq!(got, Some(if forged { Abort::Mac } else { Abort::Used }));
        }
    }

    #[test]
    fn a_join_from_anyone_does_not_hold_up_forgetting() {
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        let plan = Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] };
        batch(&mut p, plan.clone(), 0);
        p[1].join(r, &engine::begin(&plan, &[9; 32]), &bytes("n2", 1), 1).unwrap();
        let m1 = p[0].sign(r, b"", b"x", 1).unwrap();
        p[1].cosign(&mut approval(b"x"), &m1).unwrap();
        assert_eq!(p[1].batches.len(), 1, "kept while the session is open");
        assert!(p[1].cosign(&mut approval(b"x"), &[]).is_err());
        assert!(p[1].batches.is_empty() && p[1].preparing.is_some());
    }

    #[test]
    fn discard_forgets_all_under_its_roles_and_nothing_under_others() {
        let mut p = parties();
        let (r, other) = (Roles::new(2, 0, 1).unwrap(), Roles::new(0, 2, 1).unwrap());
        batch(&mut p, Plan { roles: r, fresh: 2, old: Vec::new(), attempts: vec![0, 1] }, 0);
        batch(&mut p, Plan { roles: other, fresh: 1, old: Vec::new(), attempts: vec![0] }, 1);
        // A lost start leaves E2 an attempt that E1 has dropped, which abandon does not reach.
        p[0].sign(r, b"", b"x", 1).unwrap();
        p[0].abandon();
        p[1].abandon();
        assert_eq!((p[0].ready(r), p[1].ready(r)), (1, 2));
        let m1 = p[0].sign(r, b"", b"y", 1).unwrap();
        p[1].cosign(&mut approval(b"y"), &m1).unwrap();
        p[1].discard(r);
        assert_eq!((p[1].batches.len(), p[1].nonces.len(), p[1].attempts.len()), (1, 1, 1));
        let m1 = p[2].sign(other, b"", b"z", 1).unwrap();
        assert!(p[1].cosign(&mut approval_as(other, b"z"), &m1).is_ok());
    }

    #[test]
    fn discard_leaves_a_session_under_other_roles_beside_a_twin_that_discards_those_roles() {
        for (which, ends) in [(0, false), (1, true)] {
            let mut p = parties();
            let (r, other) = (Roles::new(2, 0, 1).unwrap(), Roles::new(0, 2, 1).unwrap());
            batch(&mut p, Plan { roles: other, fresh: 1, old: Vec::new(), attempts: vec![0] }, 1);
            let name = p[1].nonces[0].name;
            let m1 = p[2].sign(other, b"", b"z", 1).unwrap();
            p[1].cosign(&mut approval_as(other, b"z"), &m1).unwrap();
            p[1].discard([r, other][which]);
            assert_eq!(holds(&p[1], &name), !ends, "discard of roles {which}");
            assert_eq!(p[1].signing.is_some(), !ends, "discard of roles {which}");
        }
    }

    /// A batch in work under other roles survives a discard; the twin that discards those roles ends it.
    #[test]
    fn discard_leaves_a_batch_under_other_roles_beside_a_twin_that_discards_those_roles() {
        for (which, ends) in [(0, false), (1, true)] {
            let mut p = parties();
            let (r, other) = (Roles::new(2, 0, 1).unwrap(), Roles::new(2, 1, 0).unwrap());
            let plan = p[1].plan(other, 1);
            p[1].begin(plan, &[7; 32], 1).unwrap();
            assert!(p[1].preparing.is_some());
            p[1].discard([r, other][which]);
            assert_eq!(p[1].preparing.is_some(), !ends, "discard of roles {which}");
        }
    }

    /// A start whose MAC fails, after a true one in the same frame or in a later frame, marks nothing: its attempt
    /// stays unused and its nonce idle. The twin is the true start of that attempt, which E2 then answers.
    #[test]
    fn a_forged_start_after_a_true_one_marks_nothing_beside_its_true_twin() {
        for inside in [false, true] {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 2, old: Vec::new(), attempts: vec![0, 1] }, 0);
            let (good, mut bad) = (start_item(&p[0], r, 0, b"x"), start_item(&p[0], r, 1, b"x"));
            let own = bad.clone();
            let name = p[1].nonces[1].name;
            let end = bad.len();
            bad[end - 40] ^= 1;
            let got = if inside {
                p[1].cosign(&mut approval(b"x"), &items_message(true, &[good])).unwrap();
                p[1].cosign(&mut approval(b"x"), &items_message(false, &[bad])).err()
            } else {
                p[1].cosign(&mut approval(b"x"), &items_message(true, &[good, bad])).err()
            };
            assert_eq!(got, Some(Abort::Mac), "inside {inside}");
            assert!(
                holds(&p[1], &name) && !p[1].nonces[place(&p[1], &name)].busy,
                "nonce idle, inside {inside}"
            );
            assert!(p[1].cosign(&mut approval(b"x"), &items_message(true, &[own])).is_ok(), "attempt unused");
        }
    }

    /// A second start on a nonce is answered after E1's close of the first attempt, in one frame or in two. With no
    /// close, or before it, the start is refused, and the end of the session drops the nonce alone.
    #[test]
    fn only_a_close_frees_a_busy_nonce_for_a_second_start() {
        for case in 0..4 {
            let mut p = parties();
            let r = Roles::new(2, 0, 1).unwrap();
            batch(&mut p, Plan { roles: r, fresh: 2, old: Vec::new(), attempts: vec![0, 0, 1] }, 0);
            let (first, second) = (start_item(&p[0], r, 0, b"x"), start_item(&p[0], r, 1, b"x"));
            let name = p[1].nonces[0].name;
            let m1 = items_message(true, &[first]);
            let m2 = p[1].cosign(&mut approval(b"x"), &m1).unwrap();
            let close = close_of(&p[0], b"x", &m1, &m2)[5..].to_vec();
            let mut send =
                |items: &[Vec<u8>]| p[1].cosign(&mut approval(b"x"), &items_message(false, items)).err();
            let got = match case {
                0 => send(&[close, second]),
                1 => send(&[close]).or(send(&[second])),
                2 => send(&[second]),
                _ => send(&[second, close]),
            };
            assert_eq!(got, (case > 1).then_some(Abort::Used), "case {case}");
            assert_eq!(holds(&p[1], &name), case < 2, "case {case}");
            assert!(case < 2 || p[1].nonces.len() == 1 && !p[1].nonces[0].busy && !p[1].nonces[0].spent);
        }
    }

    #[test]
    fn forgetting_waits_for_the_session_and_the_batch_in_work() {
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        batch(&mut p, Plan { roles: r, fresh: 2, old: Vec::new(), attempts: vec![0, 1] }, 0);
        p[0].nonces[0].spent = true;
        // The session holds place 1, which forgetting would move.
        let m1 = p[0].sign(r, b"", b"x", 1).unwrap();
        p[0].forget();
        assert_eq!(p[0].attempts.len(), 2);
        let m2 = p[1].cosign(&mut approval(b"x"), &m1).unwrap();
        assert!(p[0].signing(&m2).is_ok());
        p[0].end_session();
        let plan = Plan { roles: r, fresh: 1, old: Vec::new(), attempts: vec![0] };
        p[0].begin(plan, &bytes("n1", 1), 1).unwrap();
        p[0].forget();
        assert_eq!(p[0].attempts.len(), 2);
        p[0].abandon();
        assert!(p[0].attempts.is_empty() && p[0].batches.is_empty());
    }

    #[test]
    fn items_widths_and_plans_have_bounds_beside_twins_at_them() {
        let frame = |count: usize| items_message(false, &vec![make_item(CLOSE, 0, b""); count]);
        assert_eq!(read_items(&frame(MOST_ITEMS + 1), true).err(), Some(Abort::Malformed));
        assert_eq!(read_items(&frame(MOST_ITEMS), true).unwrap().len(), MOST_ITEMS);
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        assert_eq!(p[0].sign(r, b"", b"x", 33).err(), Some(Abort::Malformed));
        assert_eq!(p[0].sign(r, b"", b"x", 32).err(), Some(Abort::Used));
        for count in [engine::MOST + 1, usize::MAX] {
            let plan = p[0].plan(r, count);
            assert!(plan.attempts.is_empty());
            assert_eq!(p[0].begin(plan, &bytes("n1", 1), 1).err(), Some(Abort::Malformed));
        }
        let plan = p[0].plan(r, engine::MOST);
        assert!(p[0].begin(plan, &bytes("n1", 1), 1).is_ok());
    }

    #[test]
    fn a_length_past_the_end_is_refused_before_it_is_added() {
        let mut at = 1;
        assert_eq!(read(&[0; 4], &mut at, usize::MAX).err(), Some(Abort::Malformed));
        assert_eq!(read(&[0; 4], &mut at, 4).err(), Some(Abort::Malformed));
        assert_eq!(read(&[0, 1, 2, 3], &mut at, 3), Ok(&[1u8, 2, 3][..]));
        assert_eq!(read(&[0; 2], &mut at, 0).err(), Some(Abort::Malformed));
    }

    /// A mark has no padding, which would take bytes of the stack into the list of attempts.
    #[test]
    fn the_fields_of_a_mark_fill_it() {
        let tags = Box::new(AttemptTags { eta: [0; tags::FIELD_BYTES], nonce: [0; 9], commit: [0; 9] });
        let mark = AttemptMark {
            batch: 0,
            number: 0,
            nonce: 0,
            masked: Vec::new(),
            tags,
            used: false,
            _fill: [0; 3],
        };
        let AttemptMark { batch, number, nonce, masked, tags, used, _fill } = &mark;
        let places = size_of_val(batch) + size_of_val(number) + size_of_val(nonce);
        let values = size_of_val(masked) + size_of_val(tags) + size_of_val(used);
        assert_eq!(places + values + size_of_val(_fill), size_of_val(&mark));
    }

    /// Joined holds a plan and two boxes. The other states hold a plan, one box and the word that names the state.
    #[test]
    fn each_state_of_a_batch_in_work_fills_the_value() {
        assert_eq!(size_of::<Preparing>(), size_of::<Plan>() + 2 * size_of::<usize>());
    }

    /// A party from a share keeps the share's salts and the seal of the piece that it lacks; a party made by new has
    /// neither.
    #[test]
    fn a_party_from_a_share_keeps_its_salts_and_seal() {
        let made = parties();
        let share = crate::keygen::Share {
            party: 0,
            keys: Box::new(made[0].secret.pair),
            s1: made[0].secret.s1.clone(),
            s2: made[0].secret.s2.clone(),
            pk: made[0].pk.clone(),
            t0: made[0].t0.clone(),
            salts: Box::new([[0; 32], [1; 32], [2; 32]]),
            seal: Box::new([5; SEAL]),
        };
        let party = Party::from_share(&share).unwrap();
        assert_eq!(party.secret.salts, *share.salts);
        assert_eq!(party.seal(), share.seal());
        assert_eq!((made[0].secret.salts, *made[0].seal), ([[0; 32]; 3], [0; SEAL]));
        assert_eq!(party.store(), crate::store::STORED_LEN);
    }

    #[test]
    fn a_party_refuses_a_value_of_q_or_more_in_its_key_beside_a_twin_at_q_less_one() {
        let made = parties();
        let p = &made[0];
        for place in 0..3 {
            for (value, taken) in [(Q - 1, true), (Q, false), (u32::MAX, false)] {
                let (mut s1, mut s2, mut t0) = (p.secret.s1.clone(), p.secret.s2.clone(), p.t0.clone());
                match place {
                    0 => s1[1][NONCE_LEN - 1] = value,
                    1 => s2[2][0] = value,
                    _ => t0[7] = value,
                }
                let got = Party::new(0, p.secret.pair, s1, s2, p.pk.clone(), t0);
                assert_eq!(got.is_some(), taken, "place {place}, value {value}");
            }
        }
    }

    /// Each search over a list finds an entry that is not the last, also if it stands twice.
    #[test]
    fn searches_over_lists_find_an_early_entry_and_one_that_stands_twice() {
        assert!(any_above(&[Q - 1, Q - 1]) == 0 && any_above(&[Q, Q]) == 1);
        let mut p = parties();
        let r = Roles::new(2, 0, 1).unwrap();
        let (mut s1, s2) = (p[0].secret.s1.clone(), p[0].secret.s2.clone());
        (s1[1][0], s1[2][0]) = (Q, Q);
        assert!(Party::new(0, p[0].secret.pair, s1, s2, p[0].pk.clone(), p[0].t0.clone()).is_none());
        batch(&mut p, Plan { roles: r, fresh: 2, old: Vec::new(), attempts: vec![0, 0, 1] }, 0);
        assert!(p[0].has_ready(0) && p[0].has_ready(1) && !p[0].has_ready(2));
        let [a, b, c] = [1, 2, 3].map(|k| OldNonce { sid: [k; 64], number: 0 });
        let plan = Plan { roles: r, fresh: 0, old: vec![a, a, b], attempts: Vec::new() };
        assert!(names(&plan, &a) && !names(&plan, &c));
        p[0].seen = vec![a.sid, a.sid, b.sid];
        assert!(p[0].saw(&a.sid) && !p[0].saw(&c.sid));
        p[0].sign(r, b"", b"x", 2).unwrap();
        let steps = &mut p[0].signing.as_mut().unwrap().steps;
        steps[1] = Step::Done;
        assert!(!idle(steps) && idle(&steps[1..]));
        let item = |pos: usize| Item { kind: ANSWER, pos, name: None, body: Vec::new() };
        assert!(answers_all(steps, &[item(0)]) && !answers_all(steps, &[item(1), item(0)]));
    }
}
