//! The honest coordinator (specification, section 11), as a state machine on bytes: it gives the requests of each
//! round, takes the replies, and decides the next session.
//!
//! It holds a jar of facts for each party: the party's own cookies, and the directed MACs that other parties gave
//! it. A fact counts for an evaluator if the evaluator reported it itself, or if both other parties of the triple
//! reported it and directed a MAC to it; the coordinator sends the value of a fact from those reports alone. For
//! one triple at a time it lists the least nonces that have not failed, rounds the new ones, and lists the next
//! attempts of each. Each reply is tested as it arrives: a signature that verifies ends the signing, and a reply
//! that does not fit its round (Algorithm 23, step 3) fails the triple. A session that stops, or that ends with no
//! signature where its evaluators report unlike facts, owe a signature or add no fact that counts for both, fails its
//! triple, and the coordinator goes on to the next.
use crate::Abort;
use crate::adder::plan_of;
use crate::link::{
    Delivery, Fact, Given, Kind, Proof, Reply, Reported, Request, Session, Slots, Stop, answers, boxed,
    formatted, next_view, slot_hash, slot_place, stamp,
};
use crate::oracle::{Key, View};
use crate::params::{DRAWS, LIMIT, NONCE_SPAN, PARTIES};
use crate::sign;
use mldsa::{PublicKey, Set};
use zeroize::Zeroize;

/// Where a signing stands.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Status {
    /// Sessions go on.
    Going,
    /// A signature that verifies.
    Signed(Vec<u8>),
    /// No signature: the passes over the order ran out, every nonce below 1024 failed, or as many triples in a row as
    /// the order holds, and one more, started no session.
    Failed,
}

/// One fact with its proofs in the jars of all parties: the cookie of party x at place x, and at from[x][y] the MAC
/// that party y directed to party x.
struct Holding {
    fact: Fact,
    cookie: [Option<[u8; 32]>; PARTIES],
    from: [[Option<[u8; 32]>; PARTIES]; PARTIES],
}

/// The session in progress.
struct Current {
    session: Session,
    given: [Vec<Given>; 3],
    /// The exchanges E of the session's plan.
    exchanges: usize,
    /// The facts that each place has reported in this session.
    told: [Vec<Fact>; 3],
    /// The round whose replies come next.
    round: usize,
    view: View,
    deliveries: [Vec<Delivery>; 3],
    done: [bool; 3],
    replies: [Option<Reply>; 3],
    asked: [bool; 3],
    /// The digest of the request that each asked party was sent.
    sent: [View; 3],
    replay: [bool; 3],
}

impl Current {
    /// Whether the party in place m is owed a request now: it is live, and neither asked nor heard in this round.
    fn owed(&self, m: usize) -> bool {
        !self.done[m] && self.replies[m].is_none() && !self.asked[m]
    }

    /// The request to the party in place m: the start, the whole session if it lost its state, or the next round.
    fn request(&self, m: usize) -> Request {
        if self.round == 0 {
            Request::Start(self.session.clone(), self.given[m].clone())
        } else if self.replay[m] {
            Request::Replay(self.session.clone(), self.given[m].clone(), self.deliveries[m].clone())
        } else {
            let last = self.deliveries[m].len() - 1;
            Request::Next(self.view, self.deliveries[m][last].clone())
        }
    }

    /// The place of a party in the triple, or 3 if it has none.
    fn place_of(&self, party: usize) -> usize {
        match self.session.role_of(party) {
            Some(role) => crate::adder::role_place(role),
            None => 3,
        }
    }

    /// The reply in which the party in place m finishes: E + 2 for D, E + 4 for an evaluator of nonces, and for
    /// attempts E + 7 for E1 and E + 6 for E2.
    fn last_reply(&self, m: usize) -> usize {
        if m == 0 {
            self.exchanges + 2
        } else if self.session.kind == Kind::Nonces {
            self.exchanges + 4
        } else if m == 1 {
            self.exchanges + 7
        } else {
            self.exchanges + 6
        }
    }

    /// Whether the party in place m may report in this round: an evaluator in its last reply, and E1 also in step 7.
    fn may_report(&self, m: usize) -> bool {
        let seventh = m == 1 && self.session.kind == Kind::Attempts && self.round == self.exchanges + 5;
        m > 0 && (self.round == self.last_reply(m) || seventh)
    }

    /// Notes the facts that place m reports, and says whether an honest party could report them now: in a round in
    /// which it reports, on listed items, and on no item twice in the session.
    fn note(&mut self, m: usize, report: &[Reported]) -> bool {
        let mut ok = report.is_empty() || self.may_report(m);
        for i in 0..report.len() {
            if ok {
                ok = self.note_one(m, &report[i].fact);
            }
        }
        ok
    }

    /// Notes one fact of place m, and says whether it is on a listed item that the place has not yet reported on.
    fn note_one(&mut self, m: usize, fact: &Fact) -> bool {
        let listed = listed_fact(&self.session, fact);
        let again = decided(&self.told[m], fact);
        self.told[m].push(fact.clone());
        listed && !again
    }

    /// Tests whether the reply of place m fits this round: no message to itself, facts that [Current::note] takes,
    /// and the end of its part in its last reply alone. The receivers test which messages are due.
    fn admit(&mut self, m: usize, r: &Reply) -> Result<(), Abort> {
        if r.out[m].is_some() || !self.note(m, &r.report) {
            return Err(Abort::Malformed);
        }
        if r.done != (self.round == self.last_reply(m)) {
            return Err(Abort::Order);
        }
        Ok(())
    }

    /// Whether the two evaluators reported the same facts in this session, as honest ones do once it has ended.
    fn agreed(&self) -> bool {
        let mut same = self.told[1].len() == self.told[2].len();
        for i in 0..self.told[1].len() {
            if same {
                same = among(&self.told[2], &self.told[1][i]);
            }
        }
        same
    }

    /// Whether the reported facts show a release: the first listed nonce that did not fail has a listed attempt that
    /// did not fail, so that E2 released it in step 8 and E1 owes the signature.
    fn owes_signature(&self) -> bool {
        let listed = self.session.nonces();
        let mut free = self.session.kind == Kind::Attempts;
        let mut owed = false;
        for i in 0..listed.len() {
            if free && !among(&self.told[2], &Fact::High(listed[i])) {
                owed = self.passed(listed[i]);
                free = false;
            }
        }
        owed
    }

    /// Whether a listed attempt of nonce nu was not reported as failed.
    fn passed(&self, nu: u32) -> bool {
        let mut found = false;
        for i in 0..self.session.items.len() {
            let (n, a) = self.session.items[i];
            if n == nu && !among(&self.told[2], &Fact::Low(n, a)) {
                found = true;
            }
        }
        found
    }

    /// Whether every live party has replied in this round.
    fn all_replied(&self) -> bool {
        let mut all = true;
        for m in 0..3 {
            if !self.done[m] && self.replies[m].is_none() {
                all = false;
            }
        }
        all
    }

    /// The slot of the message from place i to place l in this round.
    fn slot(&self, kd: &View, i: usize, l: usize) -> Option<View> {
        match &self.replies[i] {
            Some(r) => match &r.out[l] {
                Some(m) => Some(slot_hash(kd, m)),
                None => None,
            },
            None => None,
        }
    }

    /// The six slots of this round.
    fn slots(&self, kd: &View) -> Slots {
        let mut slots: Slots = [None; 6];
        for i in 0..3 {
            for l in 0..3 {
                if l != i {
                    let slot = self.slot(kd, i, l);
                    slots[slot_place(i, l)] = slot;
                }
            }
        }
        slots
    }

    /// Whether the reply of place m in this round ends its part.
    fn finishes(&self, m: usize) -> bool {
        match &self.replies[m] {
            Some(r) => r.done,
            None => false,
        }
    }

    /// The message from place l to place m in this round, if any.
    fn message(&self, l: usize, m: usize) -> Option<Vec<u8>> {
        match &self.replies[l] {
            Some(r) => r.out[m].clone(),
            None => None,
        }
    }

    /// The messages of this round to place m.
    fn inbox(&self, m: usize) -> [Option<Vec<u8>>; 3] {
        let mut inbox: [Option<Vec<u8>>; 3] = [None, None, None];
        for l in 0..3 {
            if l != m {
                let message = self.message(l, m);
                inbox[l] = message;
            }
        }
        inbox
    }

    /// Ends the round: a delivery for each party that goes on, and the next view.
    fn deliver(&mut self, slots: &Slots) {
        for m in 0..3 {
            if self.finishes(m) {
                self.done[m] = true;
            }
            if !self.done[m] {
                let inbox = self.inbox(m);
                self.deliveries[m].push(Delivery { inbox, slots: *slots });
            }
        }
        self.view = next_view(&self.view, slots);
        self.replies = [None, None, None];
        self.round += 1;
    }
}

/// Counts of one signing.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Sessions started.
    pub sessions: usize,
    /// Sessions for nonces.
    pub nonce_sessions: usize,
    /// Rounds of all sessions.
    pub rounds: usize,
    /// Attempts listed.
    pub attempts: usize,
    /// Triples that failed.
    pub failed_triples: usize,
    /// Requests that replayed a whole session to a party that had lost it.
    pub replays: usize,
}

/// The coordinator of one message.
pub struct Coordinator {
    kd: View,
    mu: [u8; 64],
    message: Vec<u8>,
    public: PublicKey,
    plan: u8,
    live: usize,
    spare: usize,
    attempts: usize,
    order: Vec<[usize; 3]>,
    triple: usize,
    sessions_in_triple: usize,
    jars: Vec<Holding>,
    current: Option<Current>,
    before: usize,
    status: Status,
    failed: Vec<[usize; 3]>,
    refusals: Vec<(usize, Abort)>,
    sessions_cap: usize,
    passes: usize,
    /// The caller's fresh bytes, in a box, and the number of requests sent, which give each request its stamp.
    fresh: Box<Key>,
    stamped: u64,
    /// At place [i][x], the highest draw number of party x that has counted for party i ([Coordinator::rekeyed]).
    draws: [[u8; PARTIES]; PARTIES],
    counts: Counts,
}

impl Drop for Coordinator {
    fn drop(&mut self) {
        self.fresh.zeroize();
    }
}

/// The most sessions of one triple before it counts as failed. No cap is needed: each session must add a fact that
/// counts for both evaluators, and a message has at most 1024 roundings, 1024 failed nonces and 1024 failed attempts a
/// nonce, so the rule of progress bounds the sessions. The value is that bound.
const SESSIONS_CAP: usize = 1024 * 1026;
/// The times that the coordinator goes through its order of triples before the signing fails, or 0 for no limit: a
/// triple that failed on a late answer of an honest party gets another turn, and the caller's timer, which grows,
/// decides when a silent party counts as late. Progress then needs that honest answers come within this timer from
/// some pass on. As many triples in a row as the order holds, and one more, that start no session fail the signing.
const PASSES: usize = 0;
/// The refusals that the coordinator keeps: the latest ones.
const REFUSALS_CAP: usize = 64;

/// Whether each triple holds three distinct parties below 4.
fn triples_fit(order: &[[usize; 3]]) -> bool {
    let mut fit = true;
    for i in 0..order.len() {
        let r = order[i];
        let known = r[0] < PARTIES && r[1] < PARTIES && r[2] < PARTIES;
        if !known || r[0] == r[1] || r[0] == r[2] || r[1] == r[2] {
            fit = false;
        }
    }
    fit
}

/// An answer as read. Bytes that do not decode as a reply count as a refusal of the request whose digest they start
/// with, so old bytes of an honest party that come again as a reply name no later request.
fn read_answer(reply: Result<Vec<u8>, Stop>) -> Result<Reply, Stop> {
    match reply {
        Ok(bytes) => match Reply::decode(&bytes) {
            Ok(r) => Ok(r),
            Err(reason) => Err(Stop { reason, answers: leading(&bytes) }),
        },
        Err(stop) => Err(stop),
    }
}

/// The first 64 bytes, where a reply names its request, or zeros if there are fewer.
fn leading(bytes: &[u8]) -> View {
    let mut out = [0u8; 64];
    if bytes.len() >= 64 {
        out.copy_from_slice(&bytes[..64]);
    }
    out
}

/// The digest of the request that an answer names.
fn named(answer: &Result<Reply, Stop>) -> View {
    match answer {
        Ok(r) => r.answers,
        Err(stop) => stop.answers,
    }
}

/// The proof that a holding gives a party: its own cookie, or the MACs of both other parties of the triple.
fn proof_in(holding: &Holding, party: usize, others: &[usize; 2]) -> Option<Proof> {
    let (first, second) = (holding.from[party][others[0]], holding.from[party][others[1]]);
    let own = holding.cookie[party];
    match own {
        Some(c) => Some(Proof::Cookie(c)),
        None => match (first, second) {
            (Some(a), Some(b)) => Some(Proof::Pair(a, b)),
            _ => None,
        },
    }
}

/// Whether a party's jar holds a proof of the fact: its own cookie, or a MAC from another party.
fn in_jar(holding: &Holding, party: usize) -> bool {
    let mut found = holding.cookie[party].is_some();
    for y in 0..PARTIES {
        if holding.from[party][y].is_some() {
            found = true;
        }
    }
    found
}

/// The two other parties of a triple than the one in place m, in the order of their roles.
fn others_of(roles: &[usize; 3], m: usize) -> [usize; 2] {
    let mut others = [0usize; 2];
    let mut k = 0;
    for i in 0..3 {
        if i != m {
            others[k] = roles[i];
            k += 1;
        }
    }
    others
}

/// Whether a triple holds a party.
fn member(roles: &[usize; 3], party: usize) -> bool {
    roles[0] == party || roles[1] == party || roles[2] == party
}

/// Whether a fact is among some facts.
fn among(facts: &[Fact], fact: &Fact) -> bool {
    let mut found = false;
    for i in 0..facts.len() {
        if facts[i] == *fact {
            found = true;
        }
    }
    found
}

/// Whether some facts already decide what a fact speaks of: they hold it, or another rounding of its nonce.
fn decided(facts: &[Fact], fact: &Fact) -> bool {
    match fact {
        Fact::Rounding(nu, _) => {
            let mut found = false;
            for i in 0..facts.len() {
                if rounds(&facts[i], *nu) {
                    found = true;
                }
            }
            found
        }
        _ => among(facts, fact),
    }
}

/// Whether a session can find a fact: the rounding of a listed nonce in a session for nonces, and the failure of a
/// listed attempt or nonce in a session for attempts.
fn listed_fact(session: &Session, fact: &Fact) -> bool {
    let attempts = session.kind == Kind::Attempts;
    match fact {
        Fact::Rounding(nu, _) => !attempts && lists(&session.nonces(), *nu),
        Fact::Low(nu, a) => attempts && lists_item(session, *nu, *a),
        Fact::High(nu) => attempts && lists(&session.nonces(), *nu),
    }
}

/// Whether a session lists the item (nu, a).
fn lists_item(session: &Session, nu: u32, a: u32) -> bool {
    let mut found = false;
    for i in 0..session.items.len() {
        if session.items[i].0 == nu && session.items[i].1 == a {
            found = true;
        }
    }
    found
}

/// Whether a fact is a rounding of nonce nu.
fn rounds(fact: &Fact, nu: u32) -> bool {
    match fact {
        Fact::Rounding(n, _) => *n == nu,
        _ => false,
    }
}

/// The least listed attempt of nonce nu, or 1024 if none is listed.
fn first_listed(session: &Session, nu: u32) -> u32 {
    let mut first = LIMIT;
    for j in 0..session.items.len() {
        if session.items[j].0 == nu && session.items[j].1 < first {
            first = session.items[j].1;
        }
    }
    first
}

/// Whether nu is among the listed nonces.
fn lists(listed: &[u32], nu: u32) -> bool {
    let mut found = false;
    for i in 0..listed.len() {
        if listed[i] == nu {
            found = true;
        }
    }
    found
}

impl Coordinator {
    /// A coordinator for one context and message ([formatted]) under a public key and the key's digest, with 32
    /// fresh secret bytes for the stamps of its requests (a repeat or a leak costs progress alone), a plan of the
    /// adder (0 or 1), the nonces to keep live at once (1 to 4), spare nonces to round ahead of them (so that a
    /// failed nonce's successor is ready), the attempts a nonce in each session (1 to 16), and the triples
    /// (D, E1, E2) in the order to try, each of three distinct parties.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        pk: &[u8],
        kd: View,
        ctx: &[u8],
        message: &[u8],
        fresh: &Key,
        plan: u8,
        live: usize,
        spare: usize,
        attempts: usize,
        order: Vec<[usize; 3]>,
    ) -> Result<Coordinator, Abort> {
        let public = PublicKey::expand(Set::MlDsa65, pk).ok_or(Abort::Key)?;
        let span = NONCE_SPAN as usize;
        if live == 0
            || live > span
            || spare > 8
            || live + spare > 8
            || attempts == 0
            || attempts > 16
            || order.is_empty()
        {
            return Err(Abort::Order);
        }
        if !triples_fit(&order) {
            return Err(Abort::Order);
        }
        // Every party refuses another plan at once, so the signing would never end. Anyone can guess fresh zeros.
        if plan > 1 || crate::code::same(fresh, &[0; 32]) {
            return Err(Abort::Order);
        }
        let message = formatted(ctx, message).ok_or(Abort::Order)?;
        let mu = sign::mu(&public.tr, &message);
        Ok(Coordinator {
            kd,
            mu,
            message,
            public,
            plan,
            live,
            spare,
            attempts,
            order,
            triple: 0,
            sessions_in_triple: 0,
            jars: Vec::new(),
            current: None,
            before: 0,
            status: Status::Going,
            failed: Vec::new(),
            refusals: Vec::new(),
            sessions_cap: SESSIONS_CAP,
            passes: PASSES,
            fresh: boxed(fresh),
            stamped: 0,
            draws: [[0; PARTIES]; PARTIES],
            counts: Counts::default(),
        })
    }

    /// Where the signing stands.
    pub fn status(&self) -> &Status {
        &self.status
    }

    /// The requests to send now, to each listed party: the start of the next session, the next round, or a whole
    /// session to a party that lost its state. It is empty once the signing has ended, and also while each party
    /// still due in the round has been asked and some request is open (see [Coordinator::open]).
    pub fn requests(&mut self) -> Vec<(usize, Vec<u8>)> {
        let mut going = self.status == Status::Going;
        let mut tries = 0;
        while going && self.current.is_none() {
            // No fact comes in meanwhile, so a whole turn through the order, and one more triple, that start no
            // session would repeat with no end, or until a large number of passes ran out.
            if tries > self.order.len() {
                self.status = Status::Failed;
            } else {
                self.plan_session();
            }
            tries += 1;
            going = self.status == Status::Going;
        }
        if !going {
            return Vec::new();
        }
        let mut cur = match self.current.take() {
            Some(c) => c,
            None => return Vec::new(),
        };
        let mut out = Vec::new();
        for m in 0..3 {
            if cur.owed(m) {
                out.push(self.ask(&mut cur, m));
            }
        }
        self.current = Some(cur);
        out
    }

    /// Asks the party in place m: the party and the bytes of its request under a new stamp, whose digest the reply
    /// must name.
    fn ask(&mut self, cur: &mut Current, m: usize) -> (usize, Vec<u8>) {
        if cur.round > 0 && cur.replay[m] {
            self.counts.replays += 1;
        }
        let bytes = cur.request(m).encode(&stamp(&self.fresh, &self.kd, &self.mu, self.stamped));
        self.stamped = self.stamped.wrapping_add(1);
        cur.asked[m] = true;
        cur.sent[m] = answers(&self.kd, &bytes);
        (cur.session.roles[m], bytes)
    }

    /// Takes one party's reply to a request, or its refusal or silence, and says whether it was taken. A reply to
    /// another request than the last one sent to that party, such as a late one from a session that has ended, is
    /// dropped (false). The caller starts a timer with each request that it sends, and a new request to a party
    /// stops its old timer; a timer also stops once an answer to its request is taken or the party leaves
    /// [Coordinator::open], and if it runs out first the caller reports the party's silence as a refusal (Link)
    /// that names the request.
    pub fn take(&mut self, party: usize, request: &[u8], reply: Result<Vec<u8>, Abort>) -> bool {
        let digest = answers(&self.kd, request);
        let named = match reply {
            Ok(bytes) => Ok(bytes),
            Err(reason) => Err(Stop { reason, answers: digest }),
        };
        self.take_named(party, named)
    }

    /// Takes one party's reply or refusal as it came over a network, each naming the request that it answers. An
    /// answer to another request than the last one sent to that party, such as a late one from a session that has
    /// ended, is dropped, and the last request to that party stays as it was. A caller whose timer runs out on a
    /// request reports that party's silence as a refusal (Link) that names it. It returns true if the answer was
    /// taken: a reply, which ends the session if it does not decode, does not fit its round or carries a signature;
    /// Cache in answer to Next, after which the party is sent the whole session; or any other refusal, Cache in
    /// answer to Start or Replay among them, which ends the session. It returns false if the answer was dropped: it
    /// named another request (bytes that do not decode name one by their first 64), or came from a party with no
    /// open request in the session in progress.
    pub fn take_named(&mut self, party: usize, reply: Result<Vec<u8>, Stop>) -> bool {
        let mut cur = match self.current.take() {
            Some(c) => c,
            None => return false,
        };
        let m = cur.place_of(party);
        if m == 3 || !cur.asked[m] {
            self.current = Some(cur);
            return false;
        }
        let answer = read_answer(reply);
        if named(&answer) != cur.sent[m] {
            self.current = Some(cur);
            return false;
        }
        cur.asked[m] = false;
        match answer {
            Ok(r) => self.take_reply(cur, m, r),
            Err(stop) => self.take_refusal(cur, m, stop.reason),
        }
        true
    }

    /// Takes the reply of place m as it arrives. Its facts are filed if the reply fits its round. A
    /// signature that verifies ends the signing, whatever else the reply or the round holds, and one that does not
    /// fails the triple.
    fn take_reply(&mut self, mut cur: Current, m: usize, r: Reply) {
        let party = cur.session.roles[m];
        let admitted = cur.admit(m, &r);
        if admitted.is_ok() {
            self.file(party, &r.report);
        }
        if r.signature.is_some() {
            if !self.signs(r.signature) {
                self.refused(party, Abort::Verify);
            }
            return;
        }
        match admitted {
            Ok(()) => {
                cur.replay[m] = false;
                cur.replies[m] = Some(r);
                self.advance(cur);
            }
            Err(e) => self.refused(party, e),
        }
    }

    /// Takes the refusal of place m. A party that lacks its state is sent the session whole, once; any other refusal
    /// ends the triple. A party that refuses its facts loses the proofs that it was given: if it is honest, one is
    /// false and would be given again.
    fn take_refusal(&mut self, mut cur: Current, m: usize, reason: Abort) {
        if reason == Abort::Cache && !cur.replay[m] && cur.round > 0 {
            cur.replay[m] = true;
            self.current = Some(cur);
            return;
        }
        if reason == Abort::Fact {
            for i in 0..cur.given[m].len() {
                self.unfile(m, &cur.given[m][i].fact);
            }
        }
        self.refused(cur.session.roles[m], reason);
    }

    /// Notes a refusal, in place of the oldest one if the list is full, and ends the triple.
    fn refused(&mut self, party: usize, reason: Abort) {
        if self.refusals.len() < REFUSALS_CAP {
            self.refusals.push((party, reason));
        } else {
            for i in 1..REFUSALS_CAP {
                let later = self.refusals[i];
                self.refusals[i - 1] = later;
            }
            self.refusals[REFUSALS_CAP - 1] = (party, reason);
        }
        self.fail_triple();
    }

    /// Once every live party has replied: the slots and deliveries of the round, and the end of the session.
    fn advance(&mut self, mut cur: Current) {
        if !cur.all_replied() {
            self.current = Some(cur);
            return;
        }
        let slots = cur.slots(&self.kd);
        cur.deliver(&slots);
        self.counts.rounds += 1;
        if cur.done[0] && cur.done[1] && cur.done[2] {
            self.end_session(&cur);
        } else {
            self.current = Some(cur);
        }
    }

    /// Ends the signing if a signature came and verifies, and says so.
    fn signs(&mut self, signature: Option<Vec<u8>>) -> bool {
        match signature {
            Some(sig) => {
                if !self.public.verify_mu(&self.mu, &sig) {
                    return false;
                }
                self.counts.rounds += 1;
                self.status = Status::Signed(sig);
                self.forget_triple();
                self.current = None;
                true
            }
            None => false,
        }
    }

    /// Files the facts of a report: the cookie in the reporter's jar, and each directed MAC in its receiver's.
    fn file(&mut self, reporter: usize, report: &[Reported]) {
        for i in 0..report.len() {
            self.file_one(reporter, &report[i]);
        }
    }

    /// Files one reported fact. An entry of zeros stands for no MAC, since its reporter lacks that pair key.
    fn file_one(&mut self, reporter: usize, r: &Reported) {
        let at = self.holding(&r.fact);
        self.jars[at].cookie[reporter] = Some(r.cookie);
        for x in 0..PARTIES {
            if x != reporter && !crate::code::same(&r.directed[x], &[0; 32]) {
                self.jars[at].from[x][reporter] = Some(r.directed[x]);
            }
        }
    }

    /// Takes a fact that was given to the party in place m out of its jar. The failure of a nonce takes that of its
    /// last attempt along, so that a nonce whose every attempt failed is listed again and found to fail.
    fn unfile(&mut self, m: usize, fact: &Fact) {
        self.drop_proofs(m, fact);
        if let Fact::High(nu) = fact {
            self.drop_proofs(m, &Fact::Low(*nu, LIMIT - 1));
        }
    }

    /// Drops the proofs of a fact that could count for the party in place m of the triple: its own cookie, and the
    /// MACs of the two other parties.
    fn drop_proofs(&mut self, m: usize, fact: &Fact) {
        let roles = self.roles();
        let (party, others) = (roles[m], others_of(&roles, m));
        let at = self.place_in_jars(fact);
        if at < self.jars.len() {
            self.jars[at].cookie[party] = None;
            self.jars[at].from[party][others[0]] = None;
            self.jars[at].from[party][others[1]] = None;
        }
    }

    /// The place of a fact in the jars, or their length if it is not there.
    fn place_in_jars(&self, fact: &Fact) -> usize {
        let mut at = self.jars.len();
        for i in 0..self.jars.len() {
            if self.jars[i].fact == *fact {
                at = i;
            }
        }
        at
    }

    /// The place of a fact in the jars, where it is filed with no proof if it was not there.
    fn holding(&mut self, fact: &Fact) -> usize {
        let at = self.place_in_jars(fact);
        if at == self.jars.len() {
            let from = [[None; PARTIES]; PARTIES];
            self.jars.push(Holding { fact: fact.clone(), cookie: [None; PARTIES], from });
        }
        at
    }

    /// The proof of the fact at place at of the jars that counts for the party in place m of the triple, if any.
    fn proof_at(&self, m: usize, at: usize) -> Option<Proof> {
        let roles = self.roles();
        proof_in(&self.jars[at], roles[m], &others_of(&roles, m))
    }

    /// The proof of a fact that counts for the party in place m of the triple, if any.
    fn proof_of(&self, m: usize, fact: &Fact) -> Option<Proof> {
        let at = self.place_in_jars(fact);
        if at == self.jars.len() { None } else { self.proof_at(m, at) }
    }

    /// Whether a fact counts for both evaluators of the triple.
    fn both(&self, fact: &Fact) -> bool {
        self.proof_of(1, fact).is_some() && self.proof_of(2, fact).is_some()
    }

    /// The rounding of a nonce that counts for the party in place m, with its proof.
    fn rounding(&self, m: usize, nu: u32) -> Option<Given> {
        let mut found = None;
        for i in 0..self.jars.len() {
            if found.is_none() && rounds(&self.jars[i].fact, nu) {
                found = self.given_at(m, i);
            }
        }
        found
    }

    /// The fact at place at of the jars with its proof, if it counts for the party in place m.
    fn given_at(&self, m: usize, at: usize) -> Option<Given> {
        match self.proof_at(m, at) {
            Some(proof) => Some(Given { fact: self.jars[at].fact.clone(), proof }),
            None => None,
        }
    }

    /// A fact with its proof, if it counts for the party in place m.
    fn given(&self, m: usize, fact: &Fact) -> Option<Given> {
        match self.proof_of(m, fact) {
            Some(proof) => Some(Given { fact: fact.clone(), proof }),
            None => None,
        }
    }

    /// Appends a fact with its proof, if it counts for the party in place m.
    fn give(&self, m: usize, fact: &Fact, out: &mut Vec<Given>) {
        if let Some(g) = self.given(m, fact) {
            out.push(g);
        }
    }

    /// Whether a rounding of nonce nu counts for both evaluators.
    fn has_rounding(&self, nu: u32) -> bool {
        self.rounding(1, nu).is_some() && self.rounding(2, nu).is_some()
    }

    /// How many facts count for both evaluators: the measure of progress.
    fn progress(&self) -> usize {
        let mut n = 0;
        for i in 0..self.jars.len() {
            if self.proof_at(1, i).is_some() && self.proof_at(2, i).is_some() {
                n += 1;
            }
        }
        n
    }

    /// Takes the triple now in use out of the memory of failed triples, once it has signed.
    fn forget_triple(&mut self) {
        let roles = self.roles();
        let mut kept = Vec::with_capacity(self.failed.len());
        for i in 0..self.failed.len() {
            if self.failed[i] != roles {
                kept.push(self.failed[i]);
            }
        }
        self.failed = kept;
    }

    /// The triple now in use: the order is gone through again and again, or up to passes times if they are set.
    fn roles(&self) -> [usize; 3] {
        self.order[self.triple % self.order.len()]
    }

    /// Whether the order has been gone through as many times as the passes allow, if they are set.
    fn out_of_passes(&self) -> bool {
        self.passes > 0 && self.triple / self.order.len() >= self.passes
    }

    /// Ends the triple now in use. The memory of failed triples only orders later messages: a failed triple goes
    /// last, none is left out, and a triple that signs leaves the memory. It names no party as a cheater.
    fn fail_triple(&mut self) {
        self.current = None;
        self.counts.failed_triples += 1;
        let roles = self.roles();
        if !self.has_failed(&roles) {
            self.failed.push(roles);
        }
        self.triple += 1;
        self.sessions_in_triple = 0;
        if self.out_of_passes() {
            self.status = Status::Failed;
        }
    }

    /// Whether a triple is among the failed ones.
    fn has_failed(&self, roles: &[usize; 3]) -> bool {
        let mut found = false;
        for i in 0..self.failed.len() {
            if self.failed[i] == *roles {
                found = true;
            }
        }
        found
    }

    /// After a session with no signature: its triple fails if the evaluators reported unlike facts, if their facts
    /// show a release, or if no new fact counts for both.
    fn end_session(&mut self, cur: &Current) {
        if !cur.agreed() || cur.owes_signature() || self.progress() <= self.before {
            self.fail_triple();
        }
    }

    /// Plans the next session of the current triple.
    fn plan_session(&mut self) {
        if self.out_of_passes() {
            self.status = Status::Failed;
            return;
        }
        if self.sessions_in_triple >= self.sessions_cap {
            self.fail_triple();
            return;
        }
        let base = self.least_open();
        if base == LIMIT {
            self.status = Status::Failed;
            return;
        }
        let live = self.live_nonces(base);
        let mut kind = Kind::Nonces;
        let mut items = self.unrounded(base, &live);
        if items.is_empty() {
            kind = Kind::Attempts;
            items = self.next_attempts(&live);
        }
        // The failure of every attempt of the live nonces counts for both evaluators, yet the failure of a nonce does
        // not: this triple has nothing to list.
        if items.is_empty() {
            self.fail_triple();
            return;
        }
        if kind == Kind::Nonces {
            self.counts.nonce_sessions += 1;
        } else {
            self.counts.attempts += items.len();
        }
        let session =
            Session { kind, plan: self.plan, roles: self.roles(), message: self.message.clone(), items };
        let mut given: [Vec<Given>; 3] = [Vec::new(), Vec::new(), Vec::new()];
        if session.kind == Kind::Attempts {
            for m in 1..3 {
                given[m] = self.facts_for(m, &session);
            }
        }
        let view = session.first_view(&self.kd, &self.mu);
        // The plan is 0 or 1, as new checked.
        let exchanges = plan_of(session.adder_plan().unwrap_or(0)).exchanges();
        self.before = self.progress();
        self.sessions_in_triple += 1;
        self.counts.sessions += 1;
        self.current = Some(Current {
            session,
            given,
            exchanges,
            told: [Vec::new(), Vec::new(), Vec::new()],
            round: 0,
            view,
            deliveries: [Vec::new(), Vec::new(), Vec::new()],
            done: [false; 3],
            replies: [None, None, None],
            asked: [false; 3],
            sent: [[0; 64]; 3],
            replay: [false; 3],
        });
    }

    /// The least nonce whose failure does not count for both evaluators, or 1024 if there is none.
    fn least_open(&self) -> u32 {
        let mut base = LIMIT;
        for nu in 0..LIMIT {
            if base == LIMIT && !self.both(&Fact::High(nu)) {
                base = nu;
            }
        }
        base
    }

    /// The live nonces: those from base on, within the number to keep live, that have not failed.
    fn live_nonces(&self, base: u32) -> Vec<u32> {
        let mut live = Vec::new();
        for nu in base..(base + self.live as u32).min(LIMIT) {
            if !self.both(&Fact::High(nu)) {
                live.push(nu);
            }
        }
        live
    }

    /// Nonces to round: the live ones that lack a rounding, and, with them, the spare nonces that follow.
    fn unrounded(&self, base: u32, live: &[u32]) -> Vec<(u32, u32)> {
        let mut fresh = Vec::new();
        for i in 0..live.len() {
            if !self.has_rounding(live[i]) {
                fresh.push((live[i], 0u32));
            }
        }
        if !fresh.is_empty() {
            let end = (base + (self.live + self.spare) as u32).min(LIMIT);
            for nu in base + self.live as u32..end {
                if !self.both(&Fact::High(nu)) && !self.has_rounding(nu) {
                    fresh.push((nu, 0));
                }
            }
        }
        fresh
    }

    /// The least attempt of nonce nu whose failure does not count for both evaluators, or 1024.
    fn next_attempt(&self, nu: u32) -> u32 {
        let mut next = 0;
        while next < LIMIT && self.both(&Fact::Low(nu, next)) {
            next += 1;
        }
        next
    }

    /// The next attempts of each live nonce.
    fn next_attempts(&self, live: &[u32]) -> Vec<(u32, u32)> {
        let mut items = Vec::new();
        for i in 0..live.len() {
            let next = self.next_attempt(live[i]);
            for a in next..(next + self.attempts as u32).min(LIMIT) {
                items.push((live[i], a));
            }
        }
        items
    }

    /// The facts that the evaluator in place m needs for a session for attempts, with their proofs.
    fn facts_for(&self, m: usize, session: &Session) -> Vec<Given> {
        let mut out = Vec::new();
        let listed = session.nonces();
        let mut greatest = 0;
        for i in 0..listed.len() {
            self.facts_of_nonce(m, session, listed[i], &mut out);
            greatest = listed[i];
        }
        for nu in 0..greatest {
            if !lists(&listed, nu) {
                self.give(m, &Fact::High(nu), &mut out);
            }
        }
        out
    }

    /// Appends the rounding of a listed nonce and the failures of its attempts below the listed ones.
    fn facts_of_nonce(&self, m: usize, session: &Session, nu: u32, out: &mut Vec<Given>) {
        if let Some(g) = self.rounding(m, nu) {
            out.push(g);
        }
        for a in 0..first_listed(session, nu) {
            self.give(m, &Fact::Low(nu, a), out);
        }
    }

    /// Files a fact that a party reported earlier, with its cookie, as a coordinator that resumes from stored reports
    /// would. The coordinator cannot test the cookie, so the fact counts for that party as filed. A cookie that the
    /// party refuses, such as one from another dealing or version of the rules, fails one triple and is dropped.
    ///
    /// For progress the caller files before the first request, and files the failure of a nonce's last attempt only
    /// beside the failure of the nonce. A fact of another form (a rounding that is not 1280 values below 8) is dropped.
    pub fn file_cookie(&mut self, party: usize, fact: Fact, cookie: [u8; 32]) {
        // A fact of another form is dropped: the caller's input is not trusted to be well formed.
        if party < PARTIES && fact.well_formed() {
            let at = self.holding(&fact);
            self.jars[at].cookie[party] = Some(cookie);
        }
    }

    /// Takes a party's report that its stored keys have changed, as in a repair, with the draw numbers on its disk of
    /// key generation: its own at its own place, and at place x that of the part from x (0 for none). Only a number
    /// below [DRAWS] and above all that have counted for this party at this place counts, so a report that comes again
    /// does nothing. A new draw of the party drops its cookies and each MAC to or from it, and one of x the MACs
    /// between the two. A triple at work that holds the party and the one that drew fails, so a cheater's draws fail
    /// its own triples alone.
    /// The numbers start at 0, so the caller hands in the highest below [DRAWS] that it keeps for this kd before the
    /// first request and before file_cookie. A number that counts closes the party's open request or fails the triple,
    /// so the caller calls requests after each report, but not between the kept numbers.
    pub fn rekeyed(&mut self, party: usize, draws: &[u8; PARTIES]) {
        if party >= PARTIES || self.status != Status::Going {
            return;
        }
        let mut touched = false;
        for x in 0..PARTIES {
            touched = self.take_draw(party, x, draws[x]) || touched;
        }
        if touched && self.sessions_in_triple > 0 {
            self.fail_triple();
        }
    }

    /// Takes the draw number of x that a party reports, if key generation has such a number and it has risen, and says
    /// whether the triple holds both.
    fn take_draw(&mut self, party: usize, x: usize, draw: u8) -> bool {
        if draw >= DRAWS || draw <= self.draws[party][x] {
            return false;
        }
        self.draws[party][x] = draw;
        for i in 0..self.jars.len() {
            self.drop_replaced(i, party, x);
        }
        self.ask_again(party);
        let roles = self.roles();
        member(&roles, party) && member(&roles, x)
    }

    /// Closes the open request of a party, so that it is asked anew: a reply on its way may hold MACs under an old key.
    fn ask_again(&mut self, party: usize) {
        let mut cur = match self.current.take() {
            Some(c) => c,
            None => return,
        };
        let m = cur.place_of(party);
        if m < 3 {
            cur.asked[m] = false;
        }
        self.current = Some(cur);
    }

    /// Drops the proofs of the fact at place i of the jars that rest on a key of the party which a draw of x replaced.
    fn drop_replaced(&mut self, i: usize, party: usize, x: usize) {
        for y in 0..PARTIES {
            if x == party || x == y {
                self.drop_between(i, party, y);
            }
        }
        if x == party {
            self.jars[i].cookie[party] = None;
        }
    }

    /// Drops the two MACs between a party and y on the fact at place i of the jars.
    fn drop_between(&mut self, i: usize, party: usize, y: usize) {
        self.jars[i].from[party][y] = None;
        self.jars[i].from[y][party] = None;
    }

    /// Sets the most sessions of a triple in one turn, after which the triple counts as failed.
    pub fn with_sessions(mut self, sessions: usize) -> Coordinator {
        self.sessions_cap = sessions;
        self
    }

    /// Sets how many times the coordinator goes through its order before the signing fails, or 0 for no limit. With
    /// either, as many triples in a row as the order holds, and one more, that start no session fail the signing.
    pub fn with_passes(mut self, passes: usize) -> Coordinator {
        self.passes = passes;
        self
    }

    /// The counts so far. A caller reads them and cannot write them:
    ///
    /// ~~~compile_fail,E0616
    /// fn set(c: &mut nunatak_stateless::coordinator::Coordinator) {
    ///     c.counts.rounds = usize::MAX;
    /// }
    /// ~~~
    pub fn counts(&self) -> Counts {
        self.counts
    }

    /// The facts that a party reported itself, with its own cookie.
    pub fn cookies_of(&self, party: usize) -> Vec<Fact> {
        let mut out = Vec::new();
        if party < PARTIES {
            for i in 0..self.jars.len() {
                if self.jars[i].cookie[party].is_some() {
                    out.push(self.jars[i].fact.clone());
                }
            }
        }
        out
    }

    /// The facts filed in a party's jar, with its own cookie or with a MAC from another party.
    pub fn facts_of(&self, party: usize) -> Vec<Fact> {
        let mut out = Vec::new();
        if party < PARTIES {
            for i in 0..self.jars.len() {
                if in_jar(&self.jars[i], party) {
                    out.push(self.jars[i].fact.clone());
                }
            }
        }
        out
    }

    /// The last 64 refusals that ended sessions, in order: the party and its reason (a reply that does not decode,
    /// does not fit its round or carries a false signature counts as one). They are no blame: an honest party that is
    /// late, or that refuses a message that a cheater spoiled, is listed too.
    pub fn refusals(&self) -> &[(usize, Abort)] {
        &self.refusals
    }

    /// The triples that failed in this signing, in order, less one that signed. A caller that signs many messages
    /// tries these last next time; the list names no party as a cheater.
    pub fn failed(&self) -> &[[usize; 3]] {
        &self.failed
    }

    /// The parties whose last request in the session in progress is open: sent, not yet answered by an answer that was
    /// taken, and not closed by [Coordinator::rekeyed]. A caller's timer runs on each, and reports a silent one as a
    /// refusal (Link).
    pub fn open(&self) -> Vec<usize> {
        let mut out = Vec::new();
        if let Some(cur) = &self.current {
            for m in 0..3 {
                if cur.asked[m] {
                    out.push(cur.session.roles[m]);
                }
            }
        }
        out
    }

    /// The triple that signed, once the signing has ended with a signature.
    pub fn signer(&self) -> Option<[usize; 3]> {
        match self.status {
            Status::Signed(_) => Some(self.roles()),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests;
