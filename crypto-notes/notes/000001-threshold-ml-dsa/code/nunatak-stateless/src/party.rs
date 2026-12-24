//! A party: its stored keys and a cache of the session it is in (specification, sections 6.3, 9 and 10).
//!
//! A party keeps no state between requests but its keys. It answers each request of the coordinator with the next
//! round of one session, as a function of its keys, the session, the facts it was given and the deliveries so far.
//! The run of a session that it holds in memory is a cache: a party that lost it is sent the session whole
//! ([Request::Replay]) and computes the same replies again, and a party that is asked again on a changed input
//! answers under fresh masks: masks, pads and shares of a round read the view. Pieces and tag masks do not.
//!
//! With E the exchanges of the plan, the replies are: 0, D deals; 1 to E, the evaluators open values and D deals the
//! products on their masks; E + 1, the top bits under the top masks eta and the three proofs, with D's tags and its
//! MACs on eta, and under named keys the hash of each evaluator's key tags; E + 2, the verdicts; E + 3, the
//! evaluators send their halves of eta. A session for nonces reports the roundings g in E + 4. A session for attempts
//! goes on: E + 4, E2 shows psi' (step 6); E + 5, E1 tests, answers and reports (step 7); E + 6, E2 tests, releases
//! or refuses, and reports (step 8); E + 7, E1 forms the signature and reports (step 9).
use crate::Abort;
use crate::adder::{Adder, DEALER, FIRST, Role, SECOND, plan_of, slice};
use crate::check::{self, FIELD_BYTES};
use crate::code;
use crate::keys::{Keys, put_tags};
use crate::link::{
    self, Delivery, Fact, Given, Kind, Proof, Reply, Reported, Request, Session, UNNAMED, decrypt_named,
    encrypt_named, pack, read, read_byte, read_key, read_u32, read_view, read_words, slot_hash, slot_place,
    unpack, words_bytes,
};
use crate::oracle::{Key, View, derive, item_mask, view};
use crate::params::{COMMIT_LEN, LIMIT, MASK_LOW, MASK_VALUES, NONCE_LEN, PARTIES, Q, T3_END, T3_LOW};
use crate::pieces::{Masks, Nonce, commit_piece, commit_xi, index, shift};
use crate::sign::{self, Low};
use crate::tags::{self, TAG_BYTES, Tag};
use crate::wiped::{Bytes, Values, Words};
use mldsa::Poly;
use mldsa::ring::{add, mul};
use nunatak::field::Gf256;
use zeroize::Zeroize;

#[cfg(feature = "cheat")]
mod cheat;
#[cfg(feature = "cheat")]
pub use cheat::Lie;
#[cfg(test)]
mod tests;

/// Bits of a value below q in a message.
const WIDE: u32 = 23;
/// The most bytes of an entry on psi' in steps 6 and 7: a kind, a polynomial's number, the values and a tag.
const LOW_ENTRY: usize = 2 + 4416 + TAG_BYTES;
/// The most bytes on one nonce in steps 7 and 8: a release.
const HIGH_ENTRY: usize = 5472;
/// The most bytes of a verdict, of an evaluator's message to D or of the input of a hash on coins: two views, a length
/// and the coins.
const COINS_ROOM: usize = 360;

/// Bytes of the stack that an answer clears when it ends, more than its deepest step uses.
const STACK: usize = 1 << 17;

/// A party.
pub struct Party {
    keys: Keys,
    /// In a box, so that taking it out for a round leaves no copy of its secrets in the party.
    cache: Option<Box<Run>>,
    #[cfg(feature = "cheat")]
    lie: Option<Lie>,
}

impl Party {
    /// A party with its stored keys, which no call changes. New stored keys make a new party, which holds no session,
    /// so nothing drawn from an old pair key, such as the salt of a proof, serves under a new one.
    fn new(keys: Keys) -> Party {
        Party {
            keys,
            cache: None,
            #[cfg(feature = "cheat")]
            lie: None,
        }
    }

    /// A party from its encoded keys, which is the one way to make it, so that its keys pass the tests of decode.
    pub fn decode(bytes: &[u8]) -> Result<Party, Abort> {
        Ok(Party::new(Keys::decode(bytes)?))
    }

    /// The stored keys.
    pub fn keys(&self) -> &Keys {
        &self.keys
    }

    /// The notice of a refusal to the other parties, for a coordinator that is one of them: for each other party,
    /// a MAC under their pair key on the hash of the request and the reason (specification, section 6.3), and zeros
    /// where it lacks that key.
    pub fn stop_notice(&self, request: &[u8], reason: Abort) -> [[u8; 32]; PARTIES] {
        ct::wiped!(1 << 14, {
            let mut out = [[0u8; 32]; PARTIES];
            let mut input = Vec::new();
            code::fixed(&mut input, &self.keys.kd);
            code::string(&mut input, request);
            let digest = view(b"request", &input);
            let mut notice = Vec::new();
            code::fixed(&mut notice, &digest);
            code::number(&mut notice, self.keys.me as u32);
            code::number(&mut notice, reason as u32);
            for x in 0..PARTIES {
                if x != self.keys.me && !self.keys.lacks[x] {
                    out[x] = crate::oracle::mac(&self.keys.pair[x], b"stop", &notice);
                }
            }
            out
        })
    }

    /// Drops the cached session, as a restart would.
    pub fn forget(&mut self) {
        self.cache = None;
    }

    /// Answers one request as [Party::answer] does, but a refusal names the digest of the request, as a party that
    /// answers over a network does.
    pub fn answer_named(
        &mut self,
        request: &[u8],
        ctx: &[u8],
        message: &[u8],
    ) -> Result<Vec<u8>, link::Stop> {
        match self.answer(request, ctx, message) {
            Ok(reply) => Ok(reply),
            Err(reason) => Err(link::Stop { reason, answers: link::answers(&self.keys.kd, request) }),
        }
    }

    /// Answers one request: the next reply of its session, as bytes. The caller passes the context and the message
    /// that it approves. The party forms M' from them ([link::formatted]), and refuses a session on any other bytes.
    /// A refusal drops the cache, except on a request that does not decode, names another message or needs a state
    /// which the party lacks ([Abort::Cache]), and on a context and message with no form ([Abort::Unapproved]).
    pub fn answer(&mut self, request: &[u8], ctx: &[u8], message: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let req = Request::decode(request)?;
            let formed = link::formatted(ctx, message).ok_or(Abort::Unapproved)?;
            let approved: &[u8] = &formed;
            let named = match &req {
                Request::Start(s, _) | Request::Replay(s, _, _) => Some(s.message.clone()),
                Request::Next(_, _) => None,
            };
            if let Some(m) = named {
                let approved_it = m == approved;
                if !approved_it {
                    return Err(Abort::Unapproved);
                }
            } else {
                // A request for the next round names no message: if the cache holds a session on another one, the
                // party lacks the state that the request needs, and the coordinator replays the session, naming it.
                let same = match &self.cache {
                    Some(run) => run.session.message == approved,
                    None => true,
                };
                if !same {
                    return Err(Abort::Cache);
                }
            }
            #[cfg(feature = "cheat")]
            if self.muted(&req) {
                return Err(Abort::Order);
            }
            match self.handle(req) {
                Ok(mut reply) => {
                    reply.answers = link::answers(&self.keys.kd, request);
                    #[cfg(feature = "cheat")]
                    self.name_other(&mut reply);
                    Ok(reply.encode())
                }
                Err(Abort::Cache) => Err(Abort::Cache),
                Err(e) => {
                    self.cache = None;
                    Err(e)
                }
            }
        })
    }

    /// The reply to a request whose message the caller approved.
    fn handle(&mut self, req: Request) -> Result<Reply, Abort> {
        #[cfg(feature = "cheat")]
        if self.lingers(&req) {
            return Ok(self.lied(Reply::default()));
        }
        let reply = self.handle_true(req)?;
        #[cfg(feature = "cheat")]
        let reply = self.lied(reply);
        self.drop_finished();
        Ok(reply)
    }

    /// Drops the cached session once the party's part in it has ended. No request reads it again: a request for its
    /// next round is refused with Cache, whether the party holds it or not.
    fn drop_finished(&mut self) {
        let done = match &self.cache {
            Some(run) => run.done,
            None => false,
        };
        #[cfg(feature = "cheat")]
        let done = done && self.lie.is_none();
        if done {
            self.cache = None;
        }
    }

    /// The next reply of a session: it starts, goes on from the cache, or runs again from its start.
    fn handle_true(&mut self, req: Request) -> Result<Reply, Abort> {
        match req {
            Request::Start(session, given) => {
                let (run, reply) = Run::start(&self.keys, session, &given)?;
                #[cfg(feature = "cheat")]
                let run = run.lying(&self.lie);
                self.cache = Some(Box::new(run));
                Ok(reply)
            }
            Request::Next(v, delivery) => {
                if !self.follows(&v, &delivery) {
                    return Err(Abort::Cache);
                }
                let mut run = self.cache.take().ok_or(Abort::Cache)?;
                let reply = run.step(&self.keys, &delivery)?;
                self.cache = Some(run);
                Ok(reply)
            }
            Request::Replay(session, given, deliveries) => {
                self.cache = None;
                let (run, first) = Run::start(&self.keys, session, &given)?;
                #[cfg(feature = "cheat")]
                let run = run.lying(&self.lie);
                let (run, reply) = replay(run, &self.keys, &deliveries, first)?;
                self.cache = Some(Box::new(run));
                Ok(reply)
            }
        }
    }

    /// Whether the cached session is open and a request for its next round names the view after this delivery,
    /// which the cached view and the slots fix.
    fn follows(&self, v: &View, delivery: &Delivery) -> bool {
        match &self.cache {
            Some(run) => link::next_view(&run.view, &delivery.slots) == *v && !run.done,
            None => false,
        }
    }
}

/// A session run again through all its deliveries, with the reply to the last one (first if there is none). A
/// delivery after the end of the party's part is refused, by the round that it would start.
fn replay(mut run: Run, keys: &Keys, deliveries: &[Delivery], first: Reply) -> Result<(Run, Reply), Abort> {
    let mut reply = first;
    let (mut ok, mut why) = (true, Abort::Order);
    for i in 0..deliveries.len() {
        if ok {
            let step = run.step_into(keys, &deliveries[i], &mut reply);
            if let Err(e) = step {
                ok = false;
                why = e;
            }
        }
    }
    if !ok {
        return Err(why);
    }
    Ok((run, reply))
}

/// What an evaluator holds of one attempt after the rounding of w.
struct Attempt {
    nu: u32,
    a: u32,
    /// The place of its nonce in the list of nonces.
    nonce: usize,
    w1: Vec<u8>,
    c_tilde: Vec<u8>,
    c: Poly,
    ct0: Vec<i32>,
    /// psi' of the piece that the other evaluator lacks, which this one shows.
    show2: Vec<u32>,
    /// The sum of psi' over the three pieces that this one holds, with the shift.
    own2: Vec<u32>,
}

impl Drop for Attempt {
    fn drop(&mut self) {
        self.show2.zeroize();
        self.own2.zeroize();
    }
}

/// What a party holds of one listed nonce.
struct NonceHeld {
    nu: u32,
    /// The rounding g, for an evaluator in a session for attempts.
    g: Vec<u8>,
    /// Y_j, xi_j and u_j of each held seed j (empty for the seed it lacks).
    y: [Vec<u32>; PARTIES],
    xi: [Vec<u32>; PARTIES],
    dither: [Vec<u8>; PARTIES],
}

impl Drop for NonceHeld {
    fn drop(&mut self) {
        for j in 0..PARTIES {
            self.y[j].zeroize();
            self.xi[j].zeroize();
            self.dither[j].zeroize();
        }
    }
}

/// A party's session in progress: a cache that the party may lose.
pub struct Run {
    session: Session,
    role: Role,
    me: usize,
    /// The parties in the roles D, E1, E2.
    parties: [usize; 3],
    mu: [u8; 64],
    /// The view after the last delivery.
    view: View,
    /// The reply that the party gave last.
    round: usize,
    exchanges: usize,
    words: usize,
    adder: Adder,
    /// The encrypted messages of the last reply, to each role.
    sent: [Option<Vec<u8>>; 3],
    /// Their plain text, for a test's lie.
    #[cfg(feature = "cheat")]
    plain_sent: [Vec<u8>; 3],
    done: bool,
    nonces: Vec<NonceHeld>,
    /// xi'_j of each item and held seed.
    xi2: Vec<[Vec<u32>; PARTIES]>,
    top_view: View,
    /// The salt of the evaluators' proofs, Key(K_{E1,E2}; "proof-salt", V_0), which D lacks.
    salt: Key,
    /// The salt of D's proof, Key(k_E1; "proof-salt", V_0), which E1 lacks.
    dealer_salt: Key,
    /// The second verifier's pair, coins and view on the other evaluator's proof; this one's pair on D's proof and
    /// the coins it used.
    other_pair: (Gf256, Gf256),
    other_coins: Bytes,
    other_view: View,
    dealer_pair: (Gf256, Gf256),
    dealer_coins: Bytes,
    eta_mac: [u8; 32],
    dealer_tags: Vec<Tag>,
    attempts: Vec<Attempt>,
    /// For E1: the place of the passing attempt of each nonce, if any.
    passes: Vec<Option<usize>>,
    /// A test's lie inside a step.
    #[cfg(feature = "cheat")]
    lie: Option<Lie>,
    report: Vec<Fact>,
    /// The facts of report that earlier replies gave.
    reported_until: usize,
    signature: Option<Vec<u8>>,
}

impl Drop for Run {
    fn drop(&mut self) {
        self.xi2.zeroize();
        self.salt.zeroize();
        self.dealer_salt.zeroize();
        self.other_pair.0.zeroize();
        self.other_pair.1.zeroize();
        self.other_view.zeroize();
        self.dealer_pair.0.zeroize();
        self.dealer_pair.1.zeroize();
        self.eta_mac.zeroize();
        self.dealer_tags.zeroize();
        #[cfg(feature = "cheat")]
        self.plain_sent.zeroize();
    }
}

/// Planes as the bytes of a message, with room for more bytes after them. The planes are wiped.
fn plane_bytes(mut words: Vec<u64>, more: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 * words.len() + more);
    words_bytes(&words, &mut out);
    words.zeroize();
    out
}

/// The role's place: 0 for D, 1 for E1, 2 for E2.
fn place(role: Role) -> usize {
    crate::adder::role_place(role)
}

/// The code of an item for the masks of tags: attempts and nonces apart.
fn item_code(nu: u32, a: Option<u32>) -> Vec<u8> {
    let mut out = Vec::new();
    match a {
        Some(a) => {
            code::number(&mut out, 0);
            code::number(&mut out, nu);
            code::number(&mut out, a);
        }
        None => {
            code::number(&mut out, 1);
            code::number(&mut out, nu);
        }
    }
    out
}

/// V_P of D's proof: G'("prover", 0, V) for the view V of the round of the proofs.
fn dealer_prover_view(v: &View) -> View {
    let mut input = Vec::new();
    code::number(&mut input, 0);
    code::fixed(&mut input, v);
    view(b"prover", &input)
}

/// V_P of an evaluator's proof: G'("prover", its place, V, the salt, its top shares).
fn evaluator_prover_view(place: u32, v: &View, salt: &Key, top: &[u8]) -> View {
    let mut input = Vec::with_capacity(4 + 64 + 32 + 8 + top.len());
    code::number(&mut input, place);
    code::fixed(&mut input, v);
    code::fixed(&mut input, salt);
    code::string(&mut input, top);
    let out = view(b"prover", &input);
    input.zeroize();
    out
}

/// The hash of D's verdict on an evaluator's proof: G'("verdict", kd, V_P, the coins).
fn verdict_hash(kd: &View, pv: &View, coins: &[u8]) -> View {
    let mut input = Bytes(Vec::with_capacity(COINS_ROOM));
    code::fixed(&mut input.0, kd);
    code::fixed(&mut input.0, pv);
    code::string(&mut input.0, coins);
    view(b"verdict", &input.0)
}

/// The hash of the coins that a verifier used on D's proof: G'("coins-used", kd, the coins).
fn coins_used(kd: &View, coins: &[u8]) -> View {
    let mut input = Bytes(Vec::with_capacity(COINS_ROOM));
    code::fixed(&mut input.0, kd);
    code::string(&mut input.0, coins);
    view(b"coins-used", &input.0)
}

/// The hash of the set of key tags with which an evaluator proves: G'("held-set", V, the set).
fn set_hash(v: &View, set: &[Tag]) -> View {
    let mut input = Bytes(Vec::with_capacity(64 + TAG_BYTES * tags::LASTING));
    code::fixed(&mut input.0, v);
    put_tags(set, &mut input.0);
    view(b"held-set", &input.0)
}

/// Whether an evaluator's message to D in reply E + 1 ends with the hash of its set, on the link with this peer. A
/// repair can bring another set under the same names, and the slot of this message makes each later view fix it. D
/// gave the set or can form it, so the hash shows it nothing. Dealt keys have no names and never change.
fn hashes_set(keys: &Keys, session: &Session, peer: usize) -> bool {
    session.kind == Kind::Attempts && keys.names[peer] != UNNAMED
}

/// Appends X = 8 Y + u of each coordinate of a nonce's piece.
fn widen_piece(y: &[u32], dither: &[u8], out: &mut Vec<u64>) {
    for c in 0..NONCE_LEN {
        let x = 8 * y[c] as u64 + dither[c] as u64;
        out.push(x);
    }
}

/// Values mod q of one piece: xi + f times a product with c, for f = 8 or q - 16.
fn with_product(xi: &[u32], product: &[u32], f: u32) -> Vec<u32> {
    let mut out = vec![0u32; xi.len()];
    for i in 0..xi.len() {
        out[i] = add(xi[i], mul(f, product[i]));
    }
    out
}

/// a + b mod q, value by value.
fn plus(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = vec![0u32; a.len()];
    for i in 0..a.len() {
        out[i] = add(a[i], b[i]);
    }
    out
}

/// The 256 values of polynomial p.
fn poly(v: &[u32], p: usize) -> Vec<u32> {
    v[256 * p..256 * (p + 1)].to_vec()
}

/// Whether one polynomial of psi fails (T3).
fn t3_fails(values: &[u32]) -> bool {
    let mut bad = 0u32;
    for i in 0..values.len() {
        bad |= ((values[i] < T3_LOW) | (values[i] >= T3_END)) as u32;
    }
    ct::open(bad != 0)
}

/// Reads count values below q.
fn read_values(bytes: &[u8], at: &mut usize, count: usize) -> Result<Values, Abort> {
    let v = Values(unpack(bytes, at, count, WIDE)?);
    let mut bad = false;
    for i in 0..count {
        bad |= v.0[i] >= Q;
    }
    if bad { Err(Abort::Malformed) } else { Ok(v) }
}

/// Reads a tag of nine values below q.
fn read_tag(bytes: &[u8], at: &mut usize) -> Result<Tag, Abort> {
    let b = read(bytes, at, TAG_BYTES)?;
    tags::decode(b, 0).ok_or(Abort::Malformed)
}

/// Reads count tags.
fn read_tags(bytes: &[u8], at: &mut usize, count: usize) -> Result<Vec<Tag>, Abort> {
    let mut out = Vec::with_capacity(count);
    let (mut ok, mut why) = (true, Abort::Malformed);
    for _ in 0..count {
        if ok {
            let step = read_tag_into(bytes, at, &mut out);
            if let Err(e) = step {
                ok = false;
                why = e;
            }
        }
    }
    if !ok {
        out.zeroize();
        return Err(why);
    }
    Ok(out)
}

/// Reads one tag onto a list, as one pass of [read_tags].
fn read_tag_into(bytes: &[u8], at: &mut usize, out: &mut Vec<Tag>) -> Result<(), Abort> {
    let tag = read_tag(bytes, at)?;
    out.push(tag);
    Ok(())
}

/// Reads a verdict on a proof, which fills its message: a pair of field elements and a hash.
fn read_verdict(bytes: &[u8]) -> Result<((Gf256, Gf256), View), Abort> {
    let mut at = 0;
    let pair = check::pair_from(read(bytes, &mut at, 2 * FIELD_BYTES)?)?;
    let hash = read_view(bytes, &mut at)?;
    if at != bytes.len() {
        return Err(Abort::Malformed);
    }
    Ok((pair, hash))
}

/// The proof of the evaluator in a place (1 for E1, 2 for E2), among the relations of the adder.
fn proof_of(place: usize) -> usize {
    if place == 1 { FIRST } else { SECOND }
}

/// Whether a slot holds the hash of a message, or is empty where there is no message.
fn slot_names(kd: &View, message: &Option<Vec<u8>>, slot: &Option<View>) -> bool {
    match message {
        Some(m) => *slot == Some(slot_hash(kd, m)),
        None => slot.is_none(),
    }
}

/// The planes of the indices I_b of the first n values of a piece, width planes of them.
fn index_planes(x: &[u64], n: usize, b: usize, width: usize) -> Vec<Vec<u64>> {
    let mut v = vec![0u32; n];
    for c in 0..n {
        v[c] = index(x[c], b);
    }
    let planes = slice(&v, width);
    v.zeroize();
    planes
}

/// Whether the party holds the pair key of each party of the session, whose links and facts rest on these keys.
fn paired(keys: &Keys, session: &Session) -> bool {
    let r = session.roles;
    !keys.lacks[r[0]] && !keys.lacks[r[1]] && !keys.lacks[r[2]]
}

/// Whether the party holds the key tags that it will prove with: an evaluator of attempts needs the dealer's set.
fn tagged(keys: &Keys, session: &Session, role: Role) -> bool {
    let r = session.roles;
    let shown = if role == Role::First { r[2] } else { r[1] };
    session.kind != Kind::Attempts || role == Role::Dealer || !keys.key_tags[shown][r[0]].is_empty()
}

impl Run {
    /// Starts a session: checks its rules, keys and the facts it needs, and gives the reply of round 0.
    fn start(keys: &Keys, session: Session, given: &[Given]) -> Result<(Run, Reply), Abort> {
        if !session.valid() {
            return Err(Abort::Order);
        }
        let role = session.role_of(keys.me).ok_or(Abort::Order)?;
        let plan = session.adder_plan().ok_or(Abort::Order)?;
        if !paired(keys, &session) || !tagged(keys, &session, role) {
            return Err(Abort::Key);
        }
        let mu = sign::mu(&keys.tr(), &session.message);
        let first_view = session.first_view(&keys.kd, &mu);
        let parties = session.roles;
        let listed = session.nonces();
        let mut gs = Vec::with_capacity(listed.len());
        if session.kind == Kind::Attempts && role != Role::Dealer {
            gs = needed_facts(keys, &session, &mu, given)?;
        }
        let per = if session.kind == Kind::Nonces { NONCE_LEN } else { COMMIT_LEN };
        let words = session.items.len() * per / 64;
        let mut nonces = Vec::with_capacity(listed.len());
        for i in 0..listed.len() {
            let g = if gs.is_empty() { Vec::new() } else { gs[i].clone() };
            nonces.push(hold_nonce(keys, &mu, listed[i], g));
        }
        let salt = if role == Role::Dealer {
            [0u8; 32]
        } else {
            let other = if role == Role::First { parties[2] } else { parties[1] };
            derive(&keys.pair[other], b"proof-salt", &first_view)
        };
        let dealer_salt = if role == Role::First {
            [0u8; 32]
        } else {
            derive(&keys.seeds[session.roles[1]], b"proof-salt", &first_view)
        };
        let mut run = Run {
            dealer_salt,
            adder: Adder::new(plan, role, words, [0; 32], [0; 32], Vec::new(), Vec::new(), Vec::new()),
            session,
            role,
            me: keys.me,
            parties,
            mu,
            view: first_view,
            round: 0,
            exchanges: plan_of(plan).exchanges(),
            words,
            sent: [None, None, None],
            #[cfg(feature = "cheat")]
            plain_sent: [Vec::new(), Vec::new(), Vec::new()],
            done: false,
            nonces,
            xi2: Vec::new(),
            top_view: [0; 64],
            salt,
            other_pair: (Gf256([0; 4]), Gf256([0; 4])),
            other_coins: Bytes(Vec::new()),
            other_view: [0; 64],
            dealer_pair: (Gf256([0; 4]), Gf256([0; 4])),
            dealer_coins: Bytes(Vec::new()),
            eta_mac: [0; 32],
            dealer_tags: Vec::new(),
            attempts: Vec::new(),
            passes: Vec::new(),
            #[cfg(feature = "cheat")]
            lie: None,
            report: Vec::new(),
            reported_until: 0,
            signature: None,
        };
        run.adder = run.make_adder(keys, plan);
        let mut out: [Vec<u8>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        let mut due = [false; 3];
        if role == Role::Dealer {
            run.adder.deal_round(&first_view);
            out[2] = plane_bytes(run.adder.dealt(), 0);
            due[2] = true;
        }
        let reply = run.encrypt_reply(keys, out, due);
        Ok((run, reply))
    }

    /// The adder with this role's index planes and seeds.
    fn make_adder(&mut self, keys: &Keys, which: usize) -> Adder {
        let plan = plan_of(which);
        let [_, e1, e2] = self.parties;
        let width = plan.width();
        let b = plan.low;
        let n = 64 * self.words;
        let mut ia = Vec::new();
        let mut ib = Vec::new();
        let mut r = Vec::new();
        let mut xs: [Vec<u64>; PARTIES] =
            [Vec::with_capacity(n), Vec::with_capacity(n), Vec::with_capacity(n), Vec::with_capacity(n)];
        let mut shifts = Vec::new();
        if self.session.kind == Kind::Attempts {
            self.xi2 = Vec::with_capacity(self.session.items.len());
            for i in 0..self.session.items.len() {
                self.commit_summands(keys, i, &mut xs, &mut shifts);
            }
        } else {
            for i in 0..self.session.items.len() {
                self.nonce_summands(i, &mut xs);
            }
        }
        if self.role != Role::Second {
            ia = index_planes(&xs[e2], n, b, width);
        }
        if self.role != Role::First {
            ib = index_planes(&xs[e1], n, b, width);
        }
        if self.role != Role::Dealer {
            r = self.shared_planes(&xs, &shifts, b, width);
        }
        for j in 0..PARTIES {
            xs[j].zeroize();
        }
        let seed_a = if self.role != Role::Second { keys.seeds[e2] } else { [0; 32] };
        let seed_b = if self.role != Role::First { keys.seeds[e1] } else { [0; 32] };
        Adder::new(which, self.role, self.words, seed_a, seed_b, ia, ib, r)
    }

    /// Appends the summands of attempt i to those of the session: X'_j of each held seed j, and the shift X'_sh at
    /// an evaluator. It keeps xi'_j for D's tags and for the steps after the rounding.
    fn commit_summands(
        &mut self,
        keys: &Keys,
        i: usize,
        xs: &mut [Vec<u64>; PARTIES],
        shifts: &mut Vec<u64>,
    ) {
        let (nu, a) = self.session.items[i];
        let k = self.nonce_place(nu);
        let mut xi2: [Vec<u32>; PARTIES] = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
        for j in 0..PARTIES {
            if j != self.me {
                let nonce = Nonce::expand(&keys.seeds[j], &keys.kd, &self.mu, nu);
                let masks = Masks::expand(&keys.seeds[j], &keys.kd, &self.mu, nu, a);
                let mut x = commit_piece(&keys.public.a, &nonce, &masks);
                xi2[j] = commit_xi(&x);
                xs[j].extend_from_slice(&x);
                x.zeroize();
            }
        }
        self.xi2.push(xi2);
        if self.role != Role::Dealer {
            let s = shift(&keys.public.a, &self.nonces[k].g);
            shifts.extend_from_slice(&s);
        }
    }

    /// Appends the summands of nonce item i to those of the session: X_j = 8 Y_j + u_j of each held seed j.
    fn nonce_summands(&self, i: usize, xs: &mut [Vec<u64>; PARTIES]) {
        let k = self.nonce_place(self.session.items[i].0);
        for j in 0..PARTIES {
            if j != self.me {
                widen_piece(&self.nonces[k].y[j], &self.nonces[k].dither[j], &mut xs[j]);
            }
        }
    }

    /// The planes of r, which both evaluators know: the indices of the pieces of D and of the fourth party, of the
    /// shift in a session for attempts, and the constant, modulo 2 to the width.
    fn shared_planes(
        &self,
        xs: &[Vec<u64>; PARTIES],
        shifts: &[u64],
        b: usize,
        width: usize,
    ) -> Vec<Vec<u64>> {
        let d = self.parties[0];
        let f = self.session.fourth();
        let attempts = self.session.kind == Kind::Attempts;
        let constant = if attempts { 2 } else { 1 };
        let mask = (1u64 << width) - 1;
        let n = 64 * self.words;
        let mut v = vec![0u32; n];
        for c in 0..n {
            let mut sum = index(xs[d][c], b) as u64 + index(xs[f][c], b) as u64 + constant;
            if attempts {
                sum += index(shifts[c], b) as u64;
            }
            v[c] = (sum & mask) as u32;
        }
        let planes = slice(&v, width);
        v.zeroize();
        planes
    }

    /// The place of nonce nu in the list of nonces.
    fn nonce_place(&self, nu: u32) -> usize {
        let mut k = 0;
        for i in 0..self.nonces.len() {
            if self.nonces[i].nu == nu {
                k = i;
            }
        }
        k
    }

    /// Encrypts the plain messages of a reply under the current view, to each role marked due.
    fn encrypt_reply(&mut self, keys: &Keys, mut out: [Vec<u8>; 3], due: [bool; 3]) -> Reply {
        let mut reply = Reply::default();
        self.sent = [None, None, None];
        for l in 0..3 {
            #[cfg(feature = "cheat")]
            self.keep_plain(l, &out[l]);
            if due[l] {
                let to = self.parties[l];
                let encrypted =
                    encrypt_named(&keys.pair[to], &keys.names[to], &self.view, self.me, to, &out[l]);
                self.sent[l] = Some(encrypted.clone());
                reply.out[l] = Some(encrypted);
            }
        }
        out.zeroize();
        reply
    }

    /// Who must send to this party in the round whose delivery comes next.
    fn due_from(&self) -> [bool; 3] {
        let x = self.exchanges;
        let r = self.round;
        let attempts = self.session.kind == Kind::Attempts;
        match self.role {
            Role::Dealer => [false, r == x + 1, r == x + 1],
            Role::First => {
                let from_d = r == x + 1 || r == x + 2;
                let from_e2 = (r >= 1 && r <= x + 3) || (attempts && (r == x + 4 || r == x + 6));
                [from_d, false, from_e2]
            }
            Role::Second => {
                let from_d = r <= x || r == x + 1 || r == x + 2;
                let from_e1 = (r >= 1 && r <= x + 3) || (attempts && r == x + 5);
                [from_d, from_e1, false]
            }
        }
    }

    /// Checks the slots against what this party sent and received, and opens what it received.
    fn open_delivery(&self, keys: &Keys, d: &Delivery) -> Result<[Vec<u8>; 3], Abort> {
        let me = place(self.role);
        let due = self.due_from();
        let mut plain: [Vec<u8>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        if d.inbox[me].is_some() {
            return Err(Abort::Link);
        }
        let (mut ok, mut why) = (true, Abort::Link);
        for l in 0..3 {
            if ok && l != me {
                let step = self.open_from(keys, d, l, due[l], &mut plain);
                if let Err(e) = step {
                    ok = false;
                    why = e;
                }
            }
        }
        if !ok {
            plain.zeroize();
            return Err(why);
        }
        Ok(plain)
    }

    /// The links with the role in place l: both slots must name what was sent, and a message comes from it if and
    /// only if one is due.
    fn open_from(
        &self,
        keys: &Keys,
        d: &Delivery,
        l: usize,
        due: bool,
        plain: &mut [Vec<u8>; 3],
    ) -> Result<(), Abort> {
        let me = place(self.role);
        if !slot_names(&keys.kd, &self.sent[l], &d.slots[slot_place(me, l)]) {
            return Err(Abort::Link);
        }
        if !slot_names(&keys.kd, &d.inbox[l], &d.slots[slot_place(l, me)]) {
            return Err(Abort::Link);
        }
        match &d.inbox[l] {
            Some(m) => {
                if !due {
                    return Err(Abort::Link);
                }
                let from = self.parties[l];
                plain[l] = decrypt_named(&keys.pair[from], &keys.names[from], &self.view, from, self.me, m)?;
                Ok(())
            }
            None => {
                if due {
                    return Err(Abort::Link);
                }
                Ok(())
            }
        }
    }

    /// One delivery of a replay, with the next reply in place of the last.
    fn step_into(&mut self, keys: &Keys, d: &Delivery, reply: &mut Reply) -> Result<(), Abort> {
        *reply = self.step(keys, d)?;
        Ok(())
    }

    /// One delivery, and the next reply.
    fn step(&mut self, keys: &Keys, d: &Delivery) -> Result<Reply, Abort> {
        if self.done {
            return Err(Abort::Order);
        }
        let mut plain = self.open_delivery(keys, d)?;
        let sent_view = self.view;
        self.view = link::next_view(&self.view, &d.slots);
        let made = match self.role {
            Role::Dealer => self.dealer_round(keys, &plain),
            _ => self.evaluator_round(keys, &plain, &sent_view),
        };
        plain.zeroize();
        let (out, due) = made?;
        self.round += 1;
        let mut reply = self.encrypt_reply(keys, out, due);
        // The facts learned since the last reply go out now, so that a refusal in a later round loses none.
        reply.report = self.reported(keys);
        self.reported_until = self.report.len();
        if self.done {
            reply.done = true;
            reply.signature = self.signature.take();
        }
        Ok(reply)
    }

    /// The facts to report, each with the party's cookie and a directed MAC to each party whose pair key it holds.
    fn reported(&self, keys: &Keys) -> Vec<Reported> {
        let mut out = Vec::with_capacity(self.report.len());
        for i in self.reported_until..self.report.len() {
            let fact = &self.report[i];
            let mut directed = [[0u8; 32]; PARTIES];
            for x in 0..PARTIES {
                if x != self.me && !keys.lacks[x] {
                    directed[x] = link::directed(&keys.pair[x], &keys.kd, &self.mu, self.me, x, fact);
                }
            }
            let cookie = link::cookie(&keys.cookie, &keys.kd, &self.mu, fact);
            out.push(Reported { fact: fact.clone(), cookie, directed });
        }
        out
    }

    /// D's rounds after a delivery.
    fn dealer_round(
        &mut self,
        keys: &Keys,
        plain: &[Vec<u8>; 3],
    ) -> Result<([Vec<u8>; 3], [bool; 3]), Abort> {
        let x = self.exchanges;
        let r = self.round;
        let mut out: [Vec<u8>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        let mut due = [false; 3];
        if r >= 1 && r <= x {
            self.adder.hear(r, &[]);
        }
        if r < x {
            self.adder.open(r + 1, &self.view);
            self.adder.deal_products(r + 1);
            out[2] = plane_bytes(self.adder.dealt(), 0);
            due[2] = true;
        } else if r == x {
            let (to_first, to_second) = self.dealer_proof(keys)?;
            out[1] = to_first;
            out[2] = to_second;
            due = [false, true, true];
        } else if r == x + 1 {
            // The verdicts on the evaluators' proofs, as their first verifier: each goes to the other evaluator.
            let [_, e1, e2] = self.parties;
            let first = Bytes(self.dealer_verdict(keys, &plain[1], FIRST, e1, e2)?);
            out[1] = self.dealer_verdict(keys, &plain[2], SECOND, e2, e1)?;
            out[2] = first.0.clone();
            due = [false, true, true];
            self.done = true;
        } else {
            return Err(Abort::Order);
        }
        Ok((out, due))
    }

    /// D's round of the proofs: its proof (the coins to E1, the levels to E2), its MACs on eta, and in a session for
    /// attempts its tags. It gives the messages to E1 and to E2.
    fn dealer_proof(&mut self, keys: &Keys) -> Result<(Vec<u8>, Vec<u8>), Abort> {
        self.top_view = self.view;
        self.adder.top(&self.view);
        let [_, e1, e2] = self.parties;
        let pv = dealer_prover_view(&self.view);
        let a = &self.adder;
        let proof = check::prove(
            &a.rel[DEALER][0],
            &a.rel[DEALER][1],
            self.words,
            &keys.seeds[e2],
            &keys.seeds[e1],
            &self.dealer_salt,
            &pv,
        )?;
        let after = link::MAC_BYTES + TAG_BYTES * (6 * self.session.items.len() + 5 * self.nonces.len());
        let mut to_first = Vec::with_capacity(proof.coins.0.len() + after);
        let mut to_second = Vec::with_capacity(proof.levels.0.len() + after);
        to_first.extend_from_slice(&proof.coins.0);
        to_second.extend_from_slice(&proof.levels.0);
        let mut eta1 = plane_bytes(self.adder.eta_of(0), 0);
        let mut eta2 = plane_bytes(self.adder.eta_of(1), 0);
        to_first.extend_from_slice(&link::eta_mac(&keys.seeds[e1], &self.view, &eta1));
        to_second.extend_from_slice(&link::eta_mac(&keys.seeds[e2], &self.view, &eta2));
        eta1.zeroize();
        eta2.zeroize();
        if self.session.kind == Kind::Attempts {
            let mut t1 = self.dealer_tags_for(keys, e1, e2);
            let mut t2 = self.dealer_tags_for(keys, e2, e1);
            to_first.extend_from_slice(&t1);
            to_second.extend_from_slice(&t2);
            t1.zeroize();
            t2.zeroize();
        }
        Ok((to_first, to_second))
    }

    /// D's verdict on the proof of evaluator from, on its message (its view of the proof, the coins and any hash of
    /// its set, which D passes over) under the seed that the other evaluator lacks: D's pair and the hash of the view
    /// and the coins.
    fn dealer_verdict(
        &self,
        keys: &Keys,
        bytes: &[u8],
        which: usize,
        from: usize,
        seed: usize,
    ) -> Result<Vec<u8>, Abort> {
        let hash_len = if hashes_set(keys, &self.session, from) { 64 } else { 0 };
        let mut at = 0;
        let pv = read_view(bytes, &mut at)?;
        let coins = Bytes(read(bytes, &mut at, check::COINS_LEN)?.to_vec());
        read(bytes, &mut at, hash_len)?;
        if at != bytes.len() {
            return Err(Abort::Malformed);
        }
        let pair = check::first(&self.adder.rel[which][0], self.words, &keys.seeds[seed], &pv, &coins.0)?;
        let mut out = Vec::with_capacity(COINS_ROOM);
        out.extend_from_slice(&check::pair_bytes(&pair));
        out.extend_from_slice(&verdict_hash(&keys.kd, &pv, &coins.0));
        Ok(out)
    }

    /// D's tags for a prover toward a verifier, on the piece that the verifier lacks: for each item, polynomials 5
    /// to 10 (xi'); then for each listed nonce, polynomials 0 to 4 (xi). The key chi and the masks come from the
    /// seed that the prover lacks.
    fn dealer_tags_for(&self, keys: &Keys, prover: usize, verifier: usize) -> Vec<u8> {
        let (chi, mut key_masks) = tags::lasting(&keys.seeds[prover], &keys.kd, keys.rules, verifier);
        key_masks.zeroize();
        let mut out = Vec::with_capacity(TAG_BYTES * (6 * self.session.items.len() + 5 * self.nonces.len()));
        for i in 0..self.session.items.len() {
            let (nu, a) = self.session.items[i];
            let code = item_code(nu, Some(a));
            for p in 0..6 {
                let mut low = poly(&self.xi2[i][verifier], p);
                let t = tags::poly_tag(&chi, 5 + p, &low);
                low.zeroize();
                let k = item_mask(
                    &keys.seeds[prover],
                    &keys.kd,
                    &self.mu,
                    &code,
                    (5 + p) as u32,
                    verifier as u32,
                );
                tags::encode(&tags_plus(&t, &k), &mut out);
            }
        }
        for i in 0..self.nonces.len() {
            let code = item_code(self.nonces[i].nu, None);
            for p in 0..5 {
                let mut high = poly(&self.nonces[i].xi[verifier], p);
                let t = tags::poly_tag(&chi, p, &high);
                high.zeroize();
                let k = item_mask(&keys.seeds[prover], &keys.kd, &self.mu, &code, p as u32, verifier as u32);
                tags::encode(&tags_plus(&t, &k), &mut out);
            }
        }
        out
    }
}

/// a + b for tags.
fn tags_plus(a: &Tag, b: &Tag) -> Tag {
    nunatak::tags::plus(a, b)
}

/// The facts that an evaluator needs before a session for attempts, checked: the rounding g of each listed nonce,
/// the failure of every attempt below each interval, and the failure of each unlisted nonce below the greatest
/// listed one. It gives the roundings in the order of the listed nonces.
fn needed_facts(
    keys: &Keys,
    session: &Session,
    mu: &[u8; 64],
    given: &[Given],
) -> Result<Vec<Vec<u8>>, Abort> {
    let others = others_of(session, keys.me);
    // Every given fact must hold: a false one is refused, not skipped, so that one request tests one guess at most.
    if !all_hold(keys, mu, &others, given) {
        return Err(Abort::Fact);
    }
    let listed = session.nonces();
    let mut gs = Vec::with_capacity(listed.len());
    let mut ok = true;
    for i in 0..listed.len() {
        if ok {
            ok = nonce_facts(keys, session, mu, &others, given, listed[i], &mut gs);
        }
    }
    if !ok {
        return Err(Abort::Fact);
    }
    if !lower_nonces_failed(keys, mu, &others, given, &listed) {
        return Err(Abort::Fact);
    }
    Ok(gs)
}

/// The two other parties of a session in which party me has a role, in the order of their roles.
fn others_of(session: &Session, me: usize) -> [usize; 2] {
    let mut others = [0usize; 2];
    let mut k = 0;
    for i in 0..3 {
        if session.roles[i] != me {
            others[k] = session.roles[i];
            k += 1;
        }
    }
    others
}

/// Whether every given fact holds; the test stops at the first that fails.
fn all_hold(keys: &Keys, mu: &[u8; 64], others: &[usize; 2], given: &[Given]) -> bool {
    let mut ok = true;
    for j in 0..given.len() {
        if ok {
            ok = holds(keys, mu, others, &given[j]);
        }
    }
    ok
}

/// Whether the facts of listed nonce nu are given: its rounding, which goes onto gs, and the failure of every
/// attempt below its interval.
fn nonce_facts(
    keys: &Keys,
    session: &Session,
    mu: &[u8; 64],
    others: &[usize; 2],
    given: &[Given],
    nu: u32,
    gs: &mut Vec<Vec<u8>>,
) -> bool {
    let found = rounding_place(keys, mu, others, given, nu);
    if found == given.len() {
        return false;
    }
    gs.push(rounding_of(&given[found].fact));
    lower_attempts_failed(keys, mu, others, given, nu, first_attempt(session, nu))
}

/// The place of the first given rounding of nonce nu that holds, or the number of given facts if there is none.
fn rounding_place(keys: &Keys, mu: &[u8; 64], others: &[usize; 2], given: &[Given], nu: u32) -> usize {
    let mut found = given.len();
    for j in 0..given.len() {
        if found == given.len() && gives_rounding(keys, mu, others, &given[j], nu) {
            found = j;
        }
    }
    found
}

/// Whether a given fact is a rounding of nonce nu that holds.
fn gives_rounding(keys: &Keys, mu: &[u8; 64], others: &[usize; 2], g: &Given, nu: u32) -> bool {
    match &g.fact {
        Fact::Rounding(n, _) => *n == nu && holds(keys, mu, others, g),
        _ => false,
    }
}

/// The values of a rounding, and none for another fact.
fn rounding_of(fact: &Fact) -> Vec<u8> {
    match fact {
        Fact::Rounding(_, g) => g.clone(),
        _ => Vec::new(),
    }
}

/// The first listed attempt of nonce nu.
fn first_attempt(session: &Session, nu: u32) -> u32 {
    let mut first = LIMIT;
    for j in 0..session.items.len() {
        if session.items[j].0 == nu && session.items[j].1 < first {
            first = session.items[j].1;
        }
    }
    first
}

/// Whether the failure of every attempt of nonce nu below first is given.
fn lower_attempts_failed(
    keys: &Keys,
    mu: &[u8; 64],
    others: &[usize; 2],
    given: &[Given],
    nu: u32,
    first: u32,
) -> bool {
    let mut ok = true;
    for a in 0..first {
        if ok {
            ok = has_fact(keys, mu, others, given, &Fact::Low(nu, a));
        }
    }
    ok
}

/// Whether the failure of each unlisted nonce below the greatest listed one is given.
fn lower_nonces_failed(
    keys: &Keys,
    mu: &[u8; 64],
    others: &[usize; 2],
    given: &[Given],
    listed: &[u32],
) -> bool {
    let greatest = listed[listed.len() - 1];
    let mut ok = true;
    for nu in 0..greatest {
        if ok && !lists(listed, nu) {
            ok = has_fact(keys, mu, others, given, &Fact::High(nu));
        }
    }
    ok
}

/// Whether nonce nu is listed.
fn lists(listed: &[u32], nu: u32) -> bool {
    let mut found = false;
    for i in 0..listed.len() {
        if listed[i] == nu {
            found = true;
        }
    }
    found
}

/// Whether a fact is given and holds.
fn has_fact(keys: &Keys, mu: &[u8; 64], others: &[usize; 2], given: &[Given], fact: &Fact) -> bool {
    let mut ok = false;
    for j in 0..given.len() {
        if !ok && given[j].fact == *fact {
            ok = holds(keys, mu, others, &given[j]);
        }
    }
    ok
}

/// Whether a given fact carries this party's own cookie, or directed MACs of both other parties of the session.
fn holds(keys: &Keys, mu: &[u8; 64], others: &[usize; 2], g: &Given) -> bool {
    match &g.proof {
        Proof::Cookie(c) => code::same(c, &link::cookie(&keys.cookie, &keys.kd, mu, &g.fact)),
        Proof::Pair(a, b) => {
            let x = link::directed(&keys.pair[others[0]], &keys.kd, mu, others[0], keys.me, &g.fact);
            let y = link::directed(&keys.pair[others[1]], &keys.kd, mu, others[1], keys.me, &g.fact);
            let first = code::same(a, &x);
            let second = code::same(b, &y);
            first && second
        }
    }
}

/// What a party holds of one nonce: xi_j and u_j of each seed it holds.
fn hold_nonce(keys: &Keys, mu: &[u8; 64], nu: u32, g: Vec<u8>) -> NonceHeld {
    let mut held =
        NonceHeld { nu, g, y: Default::default(), xi: Default::default(), dither: Default::default() };
    for j in 0..PARTIES {
        if j != keys.me {
            let n = Nonce::expand(&keys.seeds[j], &keys.kd, mu, nu);
            held.xi[j] = n.xi();
            held.y[j] = n.y.clone();
            held.dither[j] = n.dither.clone();
        }
    }
    held
}

/// Bytes as words, or Malformed.
fn words_of(bytes: &[u8]) -> Result<Vec<u64>, Abort> {
    if !bytes.len().is_multiple_of(8) {
        return Err(Abort::Malformed);
    }
    let mut at = 0;
    read_words(bytes, &mut at, bytes.len() / 8)
}

impl Run {
    /// Which seed the other evaluator lacks (the piece that this one shows), and the other's place.
    fn other(&self) -> (usize, usize) {
        if self.role == Role::First { (self.parties[2], 2) } else { (self.parties[1], 1) }
    }

    /// E2 takes D's dealt halves of a round.
    fn receive_dealt(&mut self, bytes: &[u8]) -> Result<(), Abort> {
        let words = words_of(bytes)?;
        self.adder.receive(words);
        if self.adder.malformed {
            return Err(Abort::Malformed);
        }
        Ok(())
    }

    fn open_bytes(&mut self, e: usize) -> Vec<u8> {
        let v = self.view;
        plane_bytes(self.adder.open(e, &v), 0)
    }

    /// An evaluator's rounds after a delivery.
    fn evaluator_round(
        &mut self,
        keys: &Keys,
        plain: &[Vec<u8>; 3],
        sent: &View,
    ) -> Result<([Vec<u8>; 3], [bool; 3]), Abort> {
        let x = self.exchanges;
        let r = self.round;
        let (_, other) = self.other();
        let first = self.role == Role::First;
        let attempts = self.session.kind == Kind::Attempts;
        let mut out: [Vec<u8>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        let mut due = [false; 3];
        if r == 0 {
            if !first {
                self.receive_dealt(&plain[0])?;
            }
            self.adder.deal_round(sent);
            if self.adder.malformed || (!first && !self.adder.all_taken()) {
                return Err(Abort::Malformed);
            }
            out[other] = self.open_bytes(1);
            due[other] = true;
        } else if r <= x {
            if !first {
                self.receive_dealt(&plain[0])?;
            }
            self.adder.deal_products(r);
            let theirs = Words(words_of(&plain[other])?);
            if !self.adder.hear(r, &theirs.0) || self.adder.malformed || (!first && !self.adder.all_taken()) {
                return Err(Abort::Malformed);
            }
            if r < x {
                out[other] = self.open_bytes(r + 1);
                due[other] = true;
            } else {
                let (to_other, to_dealer) = self.proof_round(keys)?;
                out[other] = to_other;
                out[0] = to_dealer;
                due = [true, false, false];
                due[other] = true;
            }
        } else if r == x + 1 {
            out[other] = self.hear_proofs(keys, plain)?;
            due[other] = true;
        } else if r == x + 2 {
            self.verdicts(keys, plain)?;
            let mut halves = plane_bytes(self.adder.eta_halves(), link::MAC_BYTES);
            halves.extend_from_slice(&self.eta_mac);
            out[other] = halves;
            due[other] = true;
        } else if r == x + 3 {
            let h = self.unmask(keys, &plain[other])?;
            if !attempts {
                self.record_roundings(&h);
                self.done = true;
            } else {
                self.prepare_attempts(keys, &h);
                if !first {
                    out[1] = self.step_six(keys);
                    due[1] = true;
                }
            }
        } else if attempts && r == x + 4 {
            if first {
                out[2] = self.step_seven(keys, &plain[2])?;
                due[2] = true;
            }
        } else if attempts && r == x + 5 {
            if !first {
                out[1] = self.step_eight(keys, &plain[1])?;
                due[1] = true;
                self.done = true;
            }
        } else if attempts && r == x + 6 {
            if first {
                self.step_nine(keys, &plain[2])?;
                self.done = true;
            }
        } else {
            return Err(Abort::Order);
        }
        Ok((out, due))
    }

    /// Records the rounding g of each nonce of a session for nonces, from the output h of the adder.
    fn record_roundings(&mut self, h: &[u32]) {
        for i in 0..self.session.items.len() {
            let mut g = vec![0u8; NONCE_LEN];
            for c in 0..NONCE_LEN {
                g[c] = h[NONCE_LEN * i + c] as u8;
            }
            let nu = self.session.items[i].0;
            self.report.push(Fact::Rounding(nu, g));
        }
    }

    /// The round of the proofs: the top bits under eta and this evaluator's proof. It gives the message to the
    /// other evaluator (top bits and the proof's levels) and to D (its view of the proof, the coins and, under named
    /// keys in a session for attempts, the hash of the set of key tags that it holds from D).
    fn proof_round(&mut self, keys: &Keys) -> Result<(Vec<u8>, Vec<u8>), Abort> {
        let [_, e1, e2] = self.parties;
        let first = self.role == Role::First;
        self.top_view = self.view;
        let v = self.view;
        let top = Bytes(plane_bytes(self.adder.top(&v), 0));
        let me = place(self.role) as u32;
        let pv = evaluator_prover_view(me, &v, &self.salt, &top.0);
        let which = if first { FIRST } else { SECOND };
        let with_dealer = if first { keys.seeds[e2] } else { keys.seeds[e1] };
        // The stream shared with the second verifier is F(K_{E1,E2}; "proof-v2", V_P).
        let with_other = if first { keys.pair[e2] } else { keys.pair[e1] };
        let a = &self.adder;
        let proof = check::prove(
            &a.rel[which][0],
            &a.rel[which][1],
            self.words,
            &with_dealer,
            &with_other,
            &self.salt,
            &pv,
        )?;
        let mut to_other = Vec::with_capacity(top.0.len() + proof.levels.0.len());
        to_other.extend_from_slice(&top.0);
        to_other.extend_from_slice(&proof.levels.0);
        let mut to_dealer = Vec::with_capacity(COINS_ROOM);
        to_dealer.extend_from_slice(&pv);
        to_dealer.extend_from_slice(&proof.coins.0);
        self.put_set_hash(keys, &mut to_dealer);
        Ok((to_other, to_dealer))
    }

    /// Appends the hash of the set that this evaluator holds from D, where [hashes_set] asks for it.
    fn put_set_hash(&self, keys: &Keys, out: &mut Vec<u8>) {
        let (shown, _) = self.other();
        let dealer = self.parties[0];
        if hashes_set(keys, &self.session, dealer) {
            out.extend_from_slice(&set_hash(&self.view, &keys.key_tags[shown][dealer]));
        }
    }

    /// Takes the other evaluator's top bits and proof, and D's proof, MAC and tags. It verifies its part of both
    /// proofs, and gives its pair on D's proof with the hash of the coins it used, for the other evaluator.
    fn hear_proofs(&mut self, keys: &Keys, plain: &[Vec<u8>; 3]) -> Result<Vec<u8>, Abort> {
        let (_, other) = self.other();
        self.hear_other(keys, &plain[other])?;
        let mut at = 0;
        self.hear_dealer(keys, &plain[0], &mut at)?;
        self.eta_mac = read_key(&plain[0], &mut at)?;
        if self.session.kind == Kind::Attempts {
            let count = 6 * self.session.items.len() + 5 * self.nonces.len();
            self.dealer_tags = read_tags(&plain[0], &mut at, count)?;
        }
        if at != plain[0].len() {
            return Err(Abort::Malformed);
        }
        let mut out = Vec::with_capacity(COINS_ROOM);
        out.extend_from_slice(&check::pair_bytes(&self.dealer_pair));
        out.extend_from_slice(&coins_used(&keys.kd, &self.dealer_coins.0));
        Ok(out)
    }

    /// Takes the other evaluator's top bits, and verifies its proof as the second verifier.
    fn hear_other(&mut self, keys: &Keys, bytes: &[u8]) -> Result<(), Abort> {
        let (_, other) = self.other();
        let which = proof_of(other);
        let top_words = self.adder.plan().top * self.words;
        let mut at = 0;
        let theirs = Words(read_words(bytes, &mut at, top_words)?);
        let levels = read(bytes, &mut at, bytes.len() - 8 * top_words)?;
        if !self.adder.hear_top(&theirs.0) {
            return Err(Abort::Malformed);
        }
        let mut top = Bytes(Vec::with_capacity(bytes.len()));
        words_bytes(&theirs.0, &mut top.0);
        let ov = evaluator_prover_view(other as u32, &self.top_view, &self.salt, &top.0);
        let with_other = keys.pair[self.parties[other]];
        let (pair, coins) =
            check::second(&self.adder.rel[which][1], self.words, &with_other, &self.salt, &ov, levels)?;
        self.other_pair = pair;
        self.other_coins = coins;
        self.other_view = ov;
        Ok(())
    }

    /// Verifies this evaluator's part of D's proof, from place at of D's message: E1 on the coins, as the first
    /// verifier, and E2 on the levels, as the second.
    fn hear_dealer(&mut self, keys: &Keys, bytes: &[u8], at: &mut usize) -> Result<(), Abort> {
        let [_, e1, e2] = self.parties;
        let dv = dealer_prover_view(&self.top_view);
        if self.role == Role::First {
            let coins = Bytes(read(bytes, at, check::COINS_LEN)?.to_vec());
            self.dealer_pair =
                check::first(&self.adder.rel[DEALER][0], self.words, &keys.seeds[e2], &dv, &coins.0)?;
            self.dealer_coins = coins;
            return Ok(());
        }
        let len = check::levels_bytes(&self.adder.rel[DEALER][1], self.words);
        let levels = read(bytes, at, len)?;
        let (pair, coins) = check::second(
            &self.adder.rel[DEALER][1],
            self.words,
            &keys.seeds[e1],
            &self.dealer_salt,
            &dv,
            levels,
        )?;
        self.dealer_pair = pair;
        self.dealer_coins = coins;
        Ok(())
    }

    /// Tests both proofs: D's verdict on the other evaluator's proof, and the other's pair on D's proof. Both
    /// comparisons and both tests are made and joined in one word, so that only the one verdict shows.
    fn verdicts(&mut self, keys: &Keys, plain: &[Vec<u8>; 3]) -> Result<(), Abort> {
        let (_, other) = self.other();
        let (pair, hash) = read_verdict(&plain[0])?;
        let other_fails = self.other_proof_fails(keys, &pair, &hash);
        let (theirs, used) = read_verdict(&plain[other])?;
        let dealer_fails = self.dealer_proof_fails(keys, &theirs, &used);
        if ct::open((other_fails | dealer_fails) == 0) { Ok(()) } else { Err(Abort::Proof) }
    }

    /// Zero exactly if the other evaluator's proof passes, on D's pair and D's hash of the view and the coins that
    /// it used.
    fn other_proof_fails(&self, keys: &Keys, pair: &(Gf256, Gf256), hash: &View) -> u64 {
        let expected = verdict_hash(&keys.kd, &self.other_view, &self.other_coins.0);
        check::differs(hash, &expected) | check::misses(pair.0, self.other_pair.0, pair.1, self.other_pair.1)
    }

    /// Zero exactly if D's proof passes, on the other evaluator's pair and its hash of the coins that it used.
    fn dealer_proof_fails(&self, keys: &Keys, theirs: &(Gf256, Gf256), hash: &View) -> u64 {
        let mine = self.dealer_pair;
        let used = coins_used(&keys.kd, &self.dealer_coins.0);
        let unlike = check::differs(hash, &used);
        if self.role == Role::First {
            unlike | check::misses(mine.0, theirs.0, mine.1, theirs.1)
        } else {
            unlike | check::misses(theirs.0, mine.0, theirs.1, mine.1)
        }
    }

    /// Checks D's MAC on the other's halves of eta and gives the rounding of every coordinate.
    fn unmask(&mut self, keys: &Keys, bytes: &[u8]) -> Result<Vec<u32>, Abort> {
        let (other_seed, _) = self.other();
        let top_words = self.adder.plan().top * self.words;
        let mut at = 0;
        let halves = read(bytes, &mut at, 8 * top_words)?;
        let tag = read_key(bytes, &mut at)?;
        if at != bytes.len() {
            return Err(Abort::Malformed);
        }
        if !code::same(&link::eta_mac(&keys.seeds[other_seed], &self.top_view, halves), &tag) {
            return Err(Abort::Tag);
        }
        let words = Words(words_of(halves)?);
        // The roundings g and w1 are public once both halves of eta are known.
        let out = self.adder.output(&words.0).ok_or(Abort::Malformed)?;
        ct::open_slice(&out);
        Ok(out)
    }

    /// After the rounding of w: the challenge of each attempt, and psi' of the pieces that this evaluator holds.
    fn prepare_attempts(&mut self, keys: &Keys, h: &[u32]) {
        self.attempts = Vec::with_capacity(self.session.items.len());
        for i in 0..self.session.items.len() {
            let attempt = self.prepare_attempt(keys, h, i);
            self.attempts.push(attempt);
        }
        self.passes = vec![None; self.nonces.len()];
    }

    /// What this evaluator holds of item i after the rounding of w.
    fn prepare_attempt(&self, keys: &Keys, h: &[u32], i: usize) -> Attempt {
        let (shown, _) = self.other();
        let (nu, a) = self.session.items[i];
        let k = self.nonce_place(nu);
        let mut w1 = vec![0u8; COMMIT_LEN];
        for c in 0..COMMIT_LEN {
            w1[c] = h[COMMIT_LEN * i + c] as u8;
        }
        let (c_tilde, c) = sign::challenge(&self.mu, &w1);
        let ct0 = sign::ct0(&c, &keys.t0);
        let mut own2 = link_commit_xi(&shift(&keys.public.a, &self.nonces[k].g));
        let mut show2 = Vec::new();
        for j in 0..PARTIES {
            if j != self.me {
                let (mut cs1, mut cs2) = sign::times_c(&c, &keys.pieces[j]);
                let mut psi2 = with_product(&self.xi2[i][j], &cs2, Q - 16);
                cs1.zeroize();
                cs2.zeroize();
                let sum = plus(&own2, &psi2);
                own2.zeroize();
                own2 = sum;
                if j == shown {
                    show2 = psi2.clone();
                }
                psi2.zeroize();
            }
        }
        Attempt { nu, a, nonce: k, w1, c_tilde, c, ct0, show2, own2 }
    }

    /// psi of a nonce under an attempt's challenge: the sum over the held pieces, and the piece this one shows. The
    /// caller wipes both.
    fn nonce_side(&self, keys: &Keys, i: usize) -> (Vec<u32>, Vec<u32>) {
        let (shown, _) = self.other();
        let k = self.attempts[i].nonce;
        let mut own = vec![0u32; NONCE_LEN];
        let mut show = Vec::new();
        for j in 0..PARTIES {
            if j != self.me {
                let (mut cs1, mut cs2) = sign::times_c(&self.attempts[i].c, &keys.pieces[j]);
                let mut psi = with_product(&self.nonces[k].xi[j], &cs1, 8);
                cs1.zeroize();
                cs2.zeroize();
                let sum = plus(&own, &psi);
                own.zeroize();
                own = sum;
                if j == shown {
                    show = psi;
                } else {
                    psi.zeroize();
                }
            }
        }
        (own, show)
    }

    /// The prover's tag on the listed polynomials of one item, from D's tags and the key tags that D gave.
    fn show_tag(&self, keys: &Keys, i: usize, polys: &[usize]) -> Tag {
        let (shown, _) = self.other();
        let t = &self.attempts[i];
        let items = self.session.items.len();
        let mut base = Vec::with_capacity(polys.len());
        for q in 0..polys.len() {
            let p = polys[q];
            let at = if p >= 5 { 6 * i + p - 5 } else { 6 * items + 5 * t.nonce + p };
            base.push(self.dealer_tags[at]);
        }
        let tag = tags::prove(&base, &keys.key_tags[shown][self.parties[0]], &t.c, polys);
        base.zeroize();
        tag
    }

    /// The verifier's check of a tag on the listed polynomials of one item, shown by the other evaluator.
    fn check_tag(
        &self,
        keys: &Keys,
        i: usize,
        polys: &[usize],
        values: &[u32],
        tag: &Tag,
    ) -> Result<(), Abort> {
        let (_, other) = self.other();
        let prover = self.parties[other];
        let t = &self.attempts[i];
        let (chi, mut key_masks) = tags::lasting(&keys.seeds[prover], &keys.kd, keys.rules, self.me);
        let mut masks = Vec::with_capacity(polys.len());
        for q in 0..polys.len() {
            let code = if polys[q] >= 5 { item_code(t.nu, Some(t.a)) } else { item_code(t.nu, None) };
            masks.push(item_mask(
                &keys.seeds[prover],
                &keys.kd,
                &self.mu,
                &code,
                polys[q] as u32,
                self.me as u32,
            ));
        }
        let want = tags::expect(&chi, &masks, &key_masks, &t.c, polys, values);
        masks.zeroize();
        key_masks.zeroize();
        if tags::same(&want, tag) { Ok(()) } else { Err(Abort::Tag) }
    }

    /// Step 6, E2: psi' of the piece that E1 lacks, for every item, with its tag.
    fn step_six(&self, keys: &Keys) -> Vec<u8> {
        let mut out = Vec::with_capacity(LOW_ENTRY * self.attempts.len());
        let all = [5usize, 6, 7, 8, 9, 10];
        for i in 0..self.attempts.len() {
            pack(&self.attempts[i].show2, WIDE, &mut out);
            tags::encode(&self.show_tag(keys, i, &all), &mut out);
        }
        out
    }

    /// Step 7, E1: checks step 6, then tests the attempts of each nonce in order. A failing attempt gets its first
    /// failing polynomial of psi'_E2 (or all six if (T2) fails), and the first passing one gets psi'_E2 and psi_E2;
    /// later attempts of that nonce get nothing.
    fn step_seven(&mut self, keys: &Keys, bytes: &[u8]) -> Result<Vec<u8>, Abort> {
        // The verdicts in the messages of steps 6 to 8 are open (section 5.3 of the specification), and each party
        // sends, receives or can form their values and tags from its stored keys once c is known.
        ct::open_slice(bytes);
        let mut at = 0;
        let mut psi2 = Vec::with_capacity(self.attempts.len());
        let (mut ok, mut why) = (true, Abort::Malformed);
        for i in 0..self.attempts.len() {
            if ok {
                let step = self.check_six(keys, i, bytes, &mut at, &mut psi2);
                if let Err(e) = step {
                    ok = false;
                    why = e;
                }
            }
        }
        if !ok {
            psi2.zeroize();
            return Err(why);
        }
        if at != bytes.len() {
            psi2.zeroize();
            return Err(Abort::Malformed);
        }
        let mut out = Vec::with_capacity(LOW_ENTRY * self.attempts.len() + HIGH_ENTRY * self.nonces.len());
        for i in 0..self.attempts.len() {
            self.seven_item(keys, i, &psi2[i], &mut out);
        }
        psi2.zeroize();
        Ok(out)
    }

    /// Checks the entry of step 6 for item i, and keeps the whole psi' of the item.
    fn check_six(
        &self,
        keys: &Keys,
        i: usize,
        bytes: &[u8],
        at: &mut usize,
        psi2: &mut Vec<Vec<u32>>,
    ) -> Result<(), Abort> {
        let all = [5usize, 6, 7, 8, 9, 10];
        let values = read_values(bytes, at, COMMIT_LEN)?;
        let tag = read_tag(bytes, at)?;
        self.check_tag(keys, i, &all, &values.0, &tag)?;
        psi2.push(plus(&values.0, &self.attempts[i].own2));
        Ok(())
    }

    /// The entry of step 7 for item i, from its whole psi'; none once an earlier attempt of its nonce has passed.
    fn seven_item(&mut self, keys: &Keys, i: usize, psi2: &[u32], out: &mut Vec<u8>) {
        let k = self.attempts[i].nonce;
        if self.passes[k].is_some() {
            return;
        }
        let all = [5usize, 6, 7, 8, 9, 10];
        let high = [0usize, 1, 2, 3, 4];
        let verdict = sign::low_test(psi2, &self.attempts[i].w1, &self.attempts[i].ct0);
        #[cfg(feature = "cheat")]
        let verdict = cheat::low_verdict(&self.lie, verdict);
        match verdict {
            Low::Window(p) => {
                out.push(0);
                out.push(p as u8);
                let mut part = poly(&self.attempts[i].show2, p);
                pack(&part, WIDE, out);
                part.zeroize();
                tags::encode(&self.show_tag(keys, i, &[5 + p]), out);
                self.fail_low(i);
            }
            Low::Hints => {
                out.push(1);
                pack(&self.attempts[i].show2, WIDE, out);
                tags::encode(&self.show_tag(keys, i, &all), out);
                self.fail_low(i);
            }
            Low::Pass => {
                out.push(2);
                pack(&self.attempts[i].show2, WIDE, out);
                tags::encode(&self.show_tag(keys, i, &all), out);
                let (mut own, mut show) = self.nonce_side(keys, i);
                pack(&show, WIDE, out);
                own.zeroize();
                show.zeroize();
                tags::encode(&self.show_tag(keys, i, &high), out);
                self.passes[k] = Some(i);
            }
        }
    }

    /// Records that attempt i failed (T1) or (T2); the last attempt below 1024 ends its nonce.
    fn fail_low(&mut self, i: usize) {
        let (nu, a) = (self.attempts[i].nu, self.attempts[i].a);
        self.report.push(Fact::Low(nu, a));
        if a + 1 == LIMIT {
            self.report.push(Fact::High(nu));
        }
    }

    /// Whether this session found that every attempt of nonce k below 1024 failed (T1) or (T2).
    fn failed_all(&self, k: usize) -> bool {
        let mut last = false;
        for i in 0..self.attempts.len() {
            if self.attempts[i].nonce == k && self.attempts[i].a + 1 == LIMIT {
                last = true;
            }
        }
        last && self.passes[k].is_none() && self.recorded(&Fact::High(self.nonces[k].nu))
    }

    /// Whether this session has recorded a fact.
    fn recorded(&self, fact: &Fact) -> bool {
        let mut found = false;
        for i in 0..self.report.len() {
            if self.report[i] == *fact {
                found = true;
            }
        }
        found
    }

    /// Step 8, E2: checks each entry of step 7 in order, and for each nonce refuses on (T3), releases, waits or
    /// finds no pass. An entry is due for each listed attempt up to the first pass of its nonce.
    fn step_eight(&mut self, keys: &Keys, bytes: &[u8]) -> Result<Vec<u8>, Abort> {
        // Open as in step 7.
        ct::open_slice(bytes);
        let mut at = 0;
        let mut out = Vec::with_capacity(HIGH_ENTRY * self.nonces.len());
        let mut free = true;
        let (mut ok, mut why) = (true, Abort::Malformed);
        for k in 0..self.nonces.len() {
            if ok {
                let step = self.eight_nonce(keys, k, bytes, &mut at, &mut free, &mut out);
                if let Err(e) = step {
                    ok = false;
                    why = e;
                }
            }
        }
        if !ok {
            out.zeroize();
            return Err(why);
        }
        if at != bytes.len() {
            out.zeroize();
            return Err(Abort::Malformed);
        }
        Ok(out)
    }

    /// Step 8 on nonce k: the entries of its attempts up to the first pass, and the decision. A nonce is free to be
    /// released while every lower listed nonce has failed.
    fn eight_nonce(
        &mut self,
        keys: &Keys,
        k: usize,
        bytes: &[u8],
        at: &mut usize,
        free: &mut bool,
        out: &mut Vec<u8>,
    ) -> Result<(), Abort> {
        let mut pass: Option<usize> = None;
        let (mut ok, mut why) = (true, Abort::Malformed);
        for i in 0..self.attempts.len() {
            if ok && pass.is_none() && self.attempts[i].nonce == k {
                let step = self.eight_item(keys, i, bytes, at, &mut pass);
                if let Err(e) = step {
                    ok = false;
                    why = e;
                }
            }
        }
        if !ok {
            return Err(why);
        }
        match pass {
            Some(i) => {
                let refused = self.eight_decision(keys, i, bytes, at, *free, out)?;
                if !refused {
                    *free = false;
                }
                Ok(())
            }
            None => {
                out.push(0);
                if !self.failed_all(k) {
                    *free = false;
                }
                Ok(())
            }
        }
    }

    /// Checks E1's entry for item i up to its claim on (T1) and (T2): a true failure is recorded, and a true pass is
    /// noted in pass.
    fn eight_item(
        &mut self,
        keys: &Keys,
        i: usize,
        bytes: &[u8],
        at: &mut usize,
        pass: &mut Option<usize>,
    ) -> Result<(), Abort> {
        let kind = read_byte(bytes, at)?;
        if kind == 0 {
            return self.check_window(keys, i, bytes, at);
        }
        if kind != 1 && kind != 2 {
            return Err(Abort::Malformed);
        }
        let all = [5usize, 6, 7, 8, 9, 10];
        let values = read_values(bytes, at, COMMIT_LEN)?;
        let tag = read_tag(bytes, at)?;
        self.check_tag(keys, i, &all, &values.0, &tag)?;
        let full = Values(plus(&values.0, &self.attempts[i].own2));
        let verdict = sign::low_test(&full.0, &self.attempts[i].w1, &self.attempts[i].ct0);
        match verdict {
            Low::Pass => {
                if kind == 1 {
                    return Err(Abort::Claim);
                }
                *pass = Some(i);
                Ok(())
            }
            _ => {
                if kind == 2 {
                    return Err(Abort::Claim);
                }
                self.fail_low(i);
                Ok(())
            }
        }
    }

    /// Checks E1's claim that item i fails (T1) on one polynomial of psi', and records the failure.
    fn check_window(&mut self, keys: &Keys, i: usize, bytes: &[u8], at: &mut usize) -> Result<(), Abort> {
        let p = read_byte(bytes, at)? as usize;
        if p >= 6 {
            return Err(Abort::Malformed);
        }
        let values = read_values(bytes, at, 256)?;
        let tag = read_tag(bytes, at)?;
        self.check_tag(keys, i, &[5 + p], &values.0, &tag)?;
        let mut part = poly(&self.attempts[i].own2, p);
        let full = Values(plus(&values.0, &part));
        part.zeroize();
        if !sign::window_fails(&full.0) {
            return Err(Abort::Claim);
        }
        self.fail_low(i);
        Ok(())
    }

    /// The decision on the nonce of item i, which passed (T1) and (T2): a refusal on the first polynomial of psi
    /// that fails (T3), the release if the nonce is free, or else a wait. It gives whether the nonce was refused.
    fn eight_decision(
        &mut self,
        keys: &Keys,
        i: usize,
        bytes: &[u8],
        at: &mut usize,
        free: bool,
        out: &mut Vec<u8>,
    ) -> Result<bool, Abort> {
        let high = [0usize, 1, 2, 3, 4];
        let values = read_values(bytes, at, NONCE_LEN)?;
        let tag = read_tag(bytes, at)?;
        self.check_tag(keys, i, &high, &values.0, &tag)?;
        let (mut own, mut show) = self.nonce_side(keys, i);
        let mut psi = plus(&values.0, &own);
        let verdict = sign::high_test(&psi);
        own.zeroize();
        psi.zeroize();
        #[cfg(feature = "cheat")]
        let verdict = cheat::high_verdict(&self.lie, verdict);
        #[cfg(feature = "cheat")]
        let free = cheat::releases(&self.lie, free);
        match verdict {
            Some(p) => {
                let (nu, a) = (self.attempts[i].nu, self.attempts[i].a);
                out.push(1);
                out.extend_from_slice(&a.to_le_bytes());
                out.push(p as u8);
                let mut part = poly(&show, p);
                pack(&part, WIDE, out);
                part.zeroize();
                show.zeroize();
                tags::encode(&self.show_tag(keys, i, &[p]), out);
                self.report.push(Fact::High(nu));
                Ok(true)
            }
            None => {
                if free {
                    self.release(keys, i, &show, out);
                } else {
                    out.push(0);
                }
                show.zeroize();
                Ok(false)
            }
        }
    }

    /// The release of item i: psi of the piece that E1 lacks with its tag, then that piece's dithers and masks.
    fn release(&self, keys: &Keys, i: usize, show: &[u32], out: &mut Vec<u8>) {
        let (shown, _) = self.other();
        let high = [0usize, 1, 2, 3, 4];
        let (nu, a, k) = (self.attempts[i].nu, self.attempts[i].a, self.attempts[i].nonce);
        out.push(2);
        out.extend_from_slice(&a.to_le_bytes());
        pack(show, WIDE, out);
        tags::encode(&self.show_tag(keys, i, &high), out);
        let mut u = vec![0u32; NONCE_LEN];
        for c in 0..NONCE_LEN {
            u[c] = self.nonces[k].dither[shown][c] as u32;
        }
        pack(&u, 3, out);
        let masks = Masks::expand(&keys.seeds[shown], &keys.kd, &self.mu, nu, a);
        let mut m = vec![0u32; NONCE_LEN];
        for c in 0..NONCE_LEN {
            m[c] = (masks.mask[c] - MASK_LOW) as u32;
        }
        pack(&m, 8, out);
        u.zeroize();
        m.zeroize();
    }

    /// Step 9, E1: checks each decision of step 8, and forms the signature from the release.
    fn step_nine(&mut self, keys: &Keys, bytes: &[u8]) -> Result<(), Abort> {
        // Open as in step 7.
        ct::open_slice(bytes);
        let mut at = 0;
        let mut free = true;
        let (mut ok, mut why) = (true, Abort::Malformed);
        for k in 0..self.nonces.len() {
            if ok {
                let step = self.nine_nonce(keys, k, bytes, &mut at, &mut free);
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
        Ok(())
    }

    /// Step 9 on nonce k: a wait is false if the nonce passed, is free and nothing is signed yet; a refusal or a
    /// release must name the attempt that passed, and a release needs a free nonce.
    fn nine_nonce(
        &mut self,
        keys: &Keys,
        k: usize,
        bytes: &[u8],
        at: &mut usize,
        free: &mut bool,
    ) -> Result<(), Abort> {
        let kind = read_byte(bytes, at)?;
        if kind == 0 {
            if *free && self.passes[k].is_some() && self.signature.is_none() {
                return Err(Abort::Claim);
            }
            if !self.failed_all(k) {
                *free = false;
            }
            return Ok(());
        }
        let a = read_u32(bytes, at)?;
        let i = self.passing(k, a)?;
        if kind == 1 {
            return self.check_refusal(keys, i, bytes, at);
        }
        if kind != 2 || !*free || self.signature.is_some() {
            return Err(Abort::Claim);
        }
        self.take_release(keys, i, bytes, at)?;
        *free = false;
        Ok(())
    }

    /// The item that passed on nonce k, if its attempt is a, and else Claim.
    fn passing(&self, k: usize, a: u32) -> Result<usize, Abort> {
        let pass = self.passes[k];
        match pass {
            Some(i) => {
                if self.attempts[i].a == a {
                    Ok(i)
                } else {
                    Err(Abort::Claim)
                }
            }
            None => Err(Abort::Claim),
        }
    }

    /// Checks E2's claim that the nonce of item i fails (T3) on one polynomial of psi, and records the failure.
    fn check_refusal(&mut self, keys: &Keys, i: usize, bytes: &[u8], at: &mut usize) -> Result<(), Abort> {
        let p = read_byte(bytes, at)? as usize;
        if p >= 5 {
            return Err(Abort::Malformed);
        }
        let values = read_values(bytes, at, 256)?;
        let tag = read_tag(bytes, at)?;
        self.check_tag(keys, i, &[p], &values.0, &tag)?;
        let (mut own, mut show) = self.nonce_side(keys, i);
        let mut part = poly(&own, p);
        let full = Values(plus(&values.0, &part));
        own.zeroize();
        show.zeroize();
        part.zeroize();
        if !t3_fails(&full.0) {
            return Err(Abort::Claim);
        }
        let nu = self.attempts[i].nu;
        self.report.push(Fact::High(nu));
        Ok(())
    }

    /// Checks E2's release of item i, and keeps the signature that it gives.
    fn take_release(&mut self, keys: &Keys, i: usize, bytes: &[u8], at: &mut usize) -> Result<(), Abort> {
        let high = [0usize, 1, 2, 3, 4];
        let values = read_values(bytes, at, NONCE_LEN)?;
        let tag = read_tag(bytes, at)?;
        self.check_tag(keys, i, &high, &values.0, &tag)?;
        let u = Values(unpack(bytes, at, NONCE_LEN, 3)?);
        let m = Values(unpack(bytes, at, NONCE_LEN, 8)?);
        let signature = self.assemble(keys, i, &values.0, &u.0, &m.0)?;
        self.signature = Some(signature);
        Ok(())
    }

    /// The signature of a released attempt: psi from the shown piece and the held ones, then z and the hints.
    fn assemble(&self, keys: &Keys, i: usize, shown: &[u32], u: &[u32], m: &[u32]) -> Result<Vec<u8>, Abort> {
        let (mut own, mut show) = self.nonce_side(keys, i);
        let mut psi = plus(shown, &own);
        own.zeroize();
        show.zeroize();
        if sign::high_test(&psi).is_some() {
            psi.zeroize();
            return Err(Abort::Claim);
        }
        if !masks_fit(m) {
            psi.zeroize();
            return Err(Abort::Malformed);
        }
        let (mut dithers, mut masks) = self.four_pieces(keys, i, u, m);
        let t = &self.attempts[i];
        let response = sign::response(&psi, &self.nonces[t.nonce].g, &dithers, &masks);
        psi.zeroize();
        dithers.zeroize();
        masks.zeroize();
        let z = response.ok_or(Abort::Verify)?;
        // The response z is the signature's, and public.
        ct::open_slice(&z);
        sign::signature(&keys.public, &t.c_tilde, &t.c, &z, &t.w1).ok_or(Abort::Verify)
    }

    /// The four pieces' dithers and masks on item i, piece j at 1280 j: the released piece is the one this party
    /// lacks.
    fn four_pieces(&self, keys: &Keys, i: usize, u: &[u32], m: &[u32]) -> (Vec<u32>, Vec<i32>) {
        let (nu, a, k) = (self.attempts[i].nu, self.attempts[i].a, self.attempts[i].nonce);
        let mut dithers = vec![0u32; PARTIES * NONCE_LEN];
        let mut masks = vec![0i32; PARTIES * NONCE_LEN];
        for j in 0..PARTIES {
            if j == self.me {
                put_released(j, u, m, &mut dithers, &mut masks);
            } else {
                let mj = Masks::expand(&keys.seeds[j], &keys.kd, &self.mu, nu, a);
                put_held(j, &self.nonces[k].dither[j], &mj.mask, &mut dithers, &mut masks);
            }
        }
        (dithers, masks)
    }
}

/// Whether each released mask, shifted to start at 0, is one of the 252 values of a mask.
fn masks_fit(m: &[u32]) -> bool {
    let mut fit = true;
    for c in 0..NONCE_LEN {
        if m[c] >= MASK_VALUES {
            fit = false;
        }
    }
    fit
}

/// Writes the released dithers and masks as piece j.
fn put_released(j: usize, u: &[u32], m: &[u32], dithers: &mut [u32], masks: &mut [i32]) {
    for c in 0..NONCE_LEN {
        let mask = m[c] as i32 + MASK_LOW;
        dithers[j * NONCE_LEN + c] = u[c];
        masks[j * NONCE_LEN + c] = mask;
    }
}

/// Writes the dithers and masks of a held seed as piece j.
fn put_held(j: usize, dither: &[u8], mask: &[i32], dithers: &mut [u32], masks: &mut [i32]) {
    for c in 0..NONCE_LEN {
        dithers[j * NONCE_LEN + c] = dither[c] as u32;
        masks[j * NONCE_LEN + c] = mask[c];
    }
}

/// xi'_sh = X'_sh mod q, for the shift X'_sh.
fn link_commit_xi(x: &[u64]) -> Vec<u32> {
    commit_xi(x)
}
