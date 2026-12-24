//! The honest coordinator of key generation (proofs/stateless-keygen.md, section 2, "The coordinator"), as a state
//! machine on bytes: it gives the requests of each round, takes the replies, and decides the next round.
//!
//! It waits for no particular party. In each round it sends each party the next step that this party can take, or a
//! service that another party waits for, and it goes on as soon as enough replies are in. A reply that fails its tests
//! on receipt, or is of another kind, counts as late: it is dropped, nobody is accused, and the request is sent again.
//! A party is named only if it is proved false or caught in a lie, and is asked nothing from then on.
//!
//! Part A: it keeps the hello of the highest draw of each party and the items of all dealings, and lists f + 1 dealers
//! from whom N - f parties have an item. It lists anew after a complaint has proved a listed dealer false while it
//! holds fewer than 2 f + 1 accepts, and it moves to a list on which a party shows Q commits, or, after it took over, a
//! mark. Part B: each round of products is cut into windows, ranges of products with three parties each, whose points
//! give the opened values. The parties of the windows prove their points, all parties give their ends of these proofs,
//! and ends and openings count once three vectors fit one line. A party that is named, or leaves its next step of the
//! products or the check open, leaves the windows while the list stays, and a late party takes the steps up to the
//! present one. It delivers at 2 f + 1 final signatures, and repairs the other parties when its caller asks.
//!
//! It signs one certificate for a purpose. Its caller writes [Coordinator::disk] after each call of
//! [Coordinator::requests] and before the requests leave, and [Coordinator::restart] reads it back. A party that once
//! fails a request which rests on its memory gets each later one with the whole transcript, so neither a restart nor
//! another sender's requests hold it up again.
//!
//! One request is open for each party. Each request and delivery bears a stamp of its own, so an answer to an earlier
//! one is dropped, and progress needs honest answers to come, in the end, before the caller asks for the next round.
mod circuit;
mod ending;
mod lists;
mod stored;

use super::Published;
use super::key::{self, RHO_VALUES, VALUES};
use super::seeds::{
    self, COMMITS, Certificate, Complaint, DEAL_BODY, Dealing, FAULTS, Forward, Header, Hello, Item, Listed,
    Purpose, QUORUM, signed,
};
use super::wire::{self, Delivery, Given, Reply, Request, Signatures, TAG, Tags};
use crate::Abort;
use crate::bytes::Code;
use crate::code::same;
use crate::engine::{self, END_VALUES, Proof, Window};
use crate::ext;
use crate::extension::Fq16;
use crate::link::boxed;
use crate::oracle::{Key, View, derive};
use crate::params::{COMMIT_LEN, PARTIES};
use zeroize::Zeroize;

/// Where key generation stands.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    /// Rounds go on.
    Going,
    /// The last delivery is due ([Coordinator::deliveries]).
    Deliver,
    /// The run or the repair has ended, and no delivery is due.
    Done,
    /// The parties that answered made no key within the bound on rounds, or nobody can be asked
    /// ([Coordinator::resume]).
    Failed,
}

/// The part of the work whose requests the coordinator sends next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Stage {
    Run,
    Deliver,
    Tags,
    RepairHello,
    RepairDeal,
    RepairForward,
    RepairOpen,
    RepairPair,
    Done,
    Failed,
}

/// What a party was asked, so that its reply is tested against the request.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ask {
    Marks,
    Hello,
    Deal,
    /// The list, with the windows of the squares if true.
    List(bool),
    /// A forward to this party.
    Forward(usize),
    /// The commit, with the windows of the cubes if true.
    Commit(bool),
    Prove,
    Ends,
    Sign,
    Cubes,
    Key,
    Final,
    /// Key tags in full for a prover about a verifier.
    Tags(usize, usize),
    Repair,
    Pair,
}

/// Counts of one key generation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    /// Lists shown.
    pub lists: usize,
    /// Times that the windows were cut anew after a lie or a silence.
    pub repeats: usize,
    /// Complaints judged.
    pub complaints: usize,
}

/// A bound on the rounds of one run, delivery or repair, so that one that is stuck returns to the caller.
const ROUND_CAP: usize = 200;
/// The rounds after which a run asks all parties for their marks again. Windows can swing between two parties that
/// fail, so a run can move without end while final states lie unseen.
const MARKS_EVERY: usize = 16;
/// Tries of one last delivery, so that a party that never takes it holds nothing up.
const DELIVERIES: usize = 3;
/// Rounds of forwards in one repair.
const REPAIR_FORWARDS: usize = 2;
/// The most refusals that are kept.
const REFUSALS: usize = 256;
/// Kinds of request whose failures are counted apart.
const SLOTS: usize = 16;

/// A party has taken no step on the present list.
const NEW: u8 = 0;
/// It accepted the list.
const ACCEPTED: u8 = 1;
/// It took the opened squares.
const COMMITTED: u8 = 2;
/// It took the opened cubes and the windows.
const PROVED: u8 = 3;
/// It gave its ends.
const ENDED: u8 = 4;
/// It gave its vector of the cubes.
const CUBED: u8 = 5;
/// It gave its vector of t.
const KEYED: u8 = 6;
/// It signed kd.
const SIGNED: u8 = 7;

/// A vector with its MACs from each party that gave one.
type Vectors = [Option<(Vec<u32>, Tags)>; 4];
/// A signature from each party that gave one.
type Signed = [Option<Vec<u8>>; 4];
/// The points of each party that sent them, one list for each of its windows.
type Points = [Option<Vec<Vec<u32>>>; 4];

/// Hellos and dealings, which outlast a list.
#[derive(Default)]
struct Dealt {
    hellos: [Option<Hello>; 4],
    /// Parties that may have drawn anew: they lack bytes though all items for them went out, or their hello is from disk.
    hello_due: [bool; 4],
    /// How often each party's kept hello has changed.
    version: [usize; 4],
    /// At [i][j], the version of j's hello that dealer i was shown in a request that it answered.
    served: [[usize; 4]; 4],
    /// Each dealer's last header.
    headers: [Option<Header>; 4],
    /// At [i][j], dealer i's items under j's kept hello, one for each of a few tables.
    items: [[Vec<(Header, Item)>; 4]; 4],
    /// Whether the items or forwards for a party changed after the last list that it answered.
    fresh: [bool; 4],
    /// At [j][i], whether party j has yet to be handed an item of dealer i, and so may lack its part. At [j][j],
    /// whether j was sent to repair and has not signed in one since, and so may lack any part.
    unseen: [[bool; 4]; 4],
    /// Whether N - f hellos came, so that dealers are asked.
    open: bool,
}

/// The present list, dropped whole when the list changes.
#[derive(Default)]
struct Chosen {
    list: Listed,
    accepts: Signed,
    /// The certificate of the list, signed here or taken from a mark, and whether it was shown.
    certificate: Option<Box<Certificate>>,
    shown: bool,
    commits: Signed,
    /// Whether a party showed Q commits of this list, which keeps it too.
    bound: bool,
    /// The kd of each party's final state on this list, with the final signatures on it that the party showed.
    endings: [Option<(View, Signed)>; 4],
    /// Whether 2 f + 1 final signatures on one such kd were shown, so that only repairs are left.
    ended: bool,
    /// Whether a complaint proved a listed dealer false.
    refuted: bool,
    /// Parties that accepted the list, committed to it or finished on it, and so hold its bytes.
    holders: [bool; 4],
    /// Parties that lack bytes of the list.
    missing: [bool; 4],
    forwards: [Vec<Forward>; 4],
    /// At [h][j], whether holder h answered the request to forward to j's kept hello.
    forwarded: [[bool; 4]; 4],
}

/// The check on the present windows, dropped whole when they change.
#[derive(Default)]
struct Check {
    proofs: [Option<(Proof, Tags)>; 4],
    sigs: Signed,
    /// At [j][h], whether party j complained of prover h's MAC.
    waits: [[bool; 4]; 4],
    ends: Vectors,
    /// For each party, whether its ends, its cubes and its t are asked for again, since it was handed a new part.
    again: [[bool; 3]; 4],
    passed: bool,
}

/// Part B on the present list.
#[derive(Default)]
struct Circuit {
    windows: [Vec<Window>; 2],
    points: [Points; 2],
    opened: [Vec<u32>; 2],
    /// Whether the opened values of a round belong to its present windows.
    stands: [bool; 2],
    /// Whether a check passed, which shows both opened vectors true, so that they never change again.
    trusted: bool,
    /// Whether the windows were cut after a passed check, so that no points were asked for them.
    bare: bool,
    check: Check,
    cubes: Vectors,
    tees: Vectors,
    /// The parties whose vectors lie on the line of the cubes, and of t.
    on_line: [[bool; 4]; 2],
    o3: Vec<u32>,
    tee: Vec<u32>,
    finals: Signed,
}

/// The last delivery and the key tags.
#[derive(Default)]
struct Ending {
    given: Vec<Given>,
    /// Sets in full that are still to be asked for: giver, prover and verifier.
    wanted: Vec<(usize, usize, usize)>,
    due: [bool; 4],
    /// Parties that took the last delivery that was due to them, and were not sent to repair since.
    held: [bool; 4],
    /// At [g][p], whether prover p can lack a set of giver g, which left a request unanswered or could not be asked.
    short: [[bool; 4]; 4],
    /// Whether the givers of a party were asked for their sets, which happens once for each delivery.
    asked: [bool; 4],
    tries: [usize; 4],
    repairing: Option<usize>,
    forward_rounds: usize,
    /// Whether the repaired party gave key tags, which the others then take.
    gave: bool,
}

/// The source of stamps.
struct Stamps {
    /// The bytes that the caller gave at this start, in a box, and the number of stamps drawn from them.
    fresh: Box<Key>,
    count: u64,
    /// The digest of the open delivery to each party, which its outcome names.
    awaited: [Option<View>; 4],
}

impl Stamps {
    /// The message under the next stamp, which no other message bears and nobody can tell ahead.
    fn put(&mut self, pi: &View, message: &[u8]) -> Vec<u8> {
        ct::wiped!(1 << 13, {
            let place = Code::new().fixed(pi).fixed(&self.count.to_le_bytes());
            let stamp = derive(&self.fresh, b"keygen-stamp", &place.bytes);
            ct::open_slice(&stamp);
            self.count = self.count.wrapping_add(1);
            wire::stamped(&stamp, message)
        })
    }

    /// Closes the open delivery to a party if the digest names it; false otherwise.
    fn close(&mut self, party: usize, names: &View) -> bool {
        let named = self.awaited[party] == Some(*names);
        if named {
            self.awaited[party] = None;
        }
        named
    }
}

/// The coordinator of one purpose.
pub struct Coordinator {
    ids: [Vec<u8>; 4],
    pi: View,
    /// Its identity key pair, and the names of all named coordinators, its own among them.
    key: Vec<u8>,
    secret: Vec<u8>,
    coordinators: Vec<View>,
    stage: Stage,
    /// The stage at which rounds stopped.
    paused: Stage,
    asked: [Option<Ask>; 4],
    /// The digest of the last request to each party, which its reply names.
    sent: [View; 4],
    /// Whether that request held the whole transcript.
    sent_whole: [bool; 4],
    replies: [Option<Reply>; 4],
    /// The hellos shown in the last round, with the versions of all kept hellos then.
    shown: Vec<Hello>,
    shown_version: [usize; 4],
    /// Parties whose marks and commits are still to come.
    marks_due: [bool; 4],
    /// Whether the coordinator took over, and so takes a list from marks.
    took_over: bool,
    /// Lambda of the first list that each party showed as its mark; an honest party has one.
    marks: [Option<View>; 4],
    /// Parties proved false or caught in a lie.
    named: [bool; 4],
    /// The kinds of request of the products or their check that each party has left open.
    open: [[bool; SLOTS]; 4],
    /// Parties that failed a request which rests on their memory, and get whole requests from then on.
    whole: [bool; 4],
    /// How often each party left a request of the products or their check open.
    misses: [usize; 4],
    /// How often each kind of request to each party failed on the present list.
    fails: [[usize; SLOTS]; 4],
    /// The last step that each party took on the present view.
    level: [u8; 4],
    /// The highest level of each party since the windows were cut. A step above it counts as new.
    best: [u8; 4],
    /// Whether the replies of the last round brought anything new.
    moved: bool,
    /// Whether the run stands still: the last round brought nothing new, or nobody could be asked.
    idle: bool,
    /// The digest of the present list, or zeros.
    lambda: View,
    dealt: Dealt,
    chosen: Chosen,
    circuit: Circuit,
    ending: Ending,
    rounds: usize,
    refusals: Vec<(usize, Abort)>,
    stamps: Stamps,
    counts: Counts,
}

impl Drop for Coordinator {
    fn drop(&mut self) {
        self.secret.zeroize();
        self.stamps.fresh.zeroize();
    }
}

/// The place at which the failures of a kind of request are counted.
fn slot(ask: Ask) -> usize {
    match ask {
        Ask::Marks => 0,
        Ask::Hello => 1,
        Ask::Deal => 2,
        Ask::List(_) => 3,
        Ask::Commit(_) => 4,
        Ask::Prove => 5,
        Ask::Ends => 6,
        Ask::Sign => 7,
        Ask::Cubes => 8,
        Ask::Key => 9,
        Ask::Final => 10,
        Ask::Forward(to) => 11 + to,
        _ => SLOTS - 1,
    }
}

/// Whether a reply is weighed in the second pass of a round, since it changes what the requests of the first pass
/// were built from.
fn second_pass(ask: Ask, reply: &Option<Reply>) -> bool {
    matches!(ask, Ask::Marks | Ask::Hello | Ask::Deal | Ask::Forward(_) | Ask::Sign)
        || matches!(reply, Some(Reply::Marks { .. }))
}

/// Whether a request belongs to the products or their check, so that a party that leaves it open stays out of the
/// windows. An honest party may refuse a forward to a faulty hello, or an opening whose MACs are still absent.
fn of_products(ask: Ask) -> bool {
    matches!(ask, Ask::List(_) | Ask::Commit(_) | Ask::Prove | Ask::Ends | Ask::Sign)
}

/// How many steps of the transcript come before a request: none for one that a party answers from the request and
/// its disk alone.
fn rests_on(ask: Ask) -> usize {
    match ask {
        Ask::Forward(_) | Ask::Commit(_) => 1,
        Ask::Prove => 2,
        Ask::Ends | Ask::Sign => 3,
        Ask::Cubes => 4,
        Ask::Key => 5,
        Ask::Final => 6,
        _ => 0,
    }
}

/// Whether some window holds the party.
fn member(windows: &[Window], j: usize) -> bool {
    let mut found = false;
    for k in 0..windows.len() {
        found = found || windows[k].has(j);
    }
    found
}

/// Whether a party's points have the number and the lengths of the windows that hold it.
fn shaped(windows: &[Window], j: usize, points: &[Vec<u32>]) -> bool {
    let mut seen = 0;
    let mut ok = true;
    for k in 0..windows.len() {
        if windows[k].has(j) {
            ok = ok && seen < points.len() && points[seen].len() == windows[k].hi - windows[k].lo;
            seen += 1;
        }
    }
    ok && seen == points.len()
}

/// Windows of one round of products over the parties that are marked.
fn cut(parties: &[bool; 4], segment: usize) -> Vec<Window> {
    let mut active = Vec::new();
    for j in 0..PARTIES {
        if parties[j] {
            active.push(j);
        }
    }
    let mut w = engine::windows_for(&active, &[VALUES]);
    for k in 0..w.len() {
        w[k].segment = segment;
    }
    w
}

/// The values at 0 of one window, from the points that its parties sent at the given places.
fn open_one(w: &Window, points: &Points, at: &[usize; 4]) -> Vec<u32> {
    let (a, b, c) = (w.parties[0], w.parties[1], w.parties[2]);
    match (&points[a], &points[b], &points[c]) {
        (Some(x), Some(y), Some(z)) => engine::open_window(w, &[&x[at[a]][..], &y[at[b]][..], &z[at[c]][..]]),
        _ => vec![0u32; w.hi - w.lo],
    }
}

/// The values of all windows at 0, in order: each party's points are taken in the order of its windows.
fn open_all(windows: &[Window], points: &Points) -> Vec<u32> {
    let mut out = vec![0u32; VALUES];
    let mut seen = [0usize; 4];
    for k in 0..windows.len() {
        let w = windows[k];
        out[w.lo..w.hi].copy_from_slice(&open_one(&w, points, &seen));
        for e in 0..3 {
            seen[w.parties[e]] += 1;
        }
    }
    out
}

/// How many parties signed.
fn signers(sigs: &Signed) -> usize {
    let mut n = 0;
    for j in 0..PARTIES {
        if sigs[j].is_some() {
            n += 1;
        }
    }
    n
}

/// The first count signatures with their signers. A signature stays valid when its signer is named.
fn first_signatures(sigs: &Signed, count: usize) -> Signatures {
    let mut out = Vec::new();
    for j in 0..PARTIES {
        if let Some(s) = &sigs[j]
            && out.len() < count
        {
            out.push((j, s.clone()));
        }
    }
    out
}

/// The vectors without their MACs.
fn values_of(v: &Vectors) -> [Option<Vec<u32>>; 4] {
    let mut out = [None, None, None, None];
    for j in 0..PARTIES {
        if let Some((values, _)) = &v[j] {
            out[j] = Some(values.clone());
        }
    }
    out
}

/// Whether given tags come from this giver, name three distinct parties and have the length of their kind.
fn given_fits(g: &Given, from: usize) -> bool {
    let body = key::given_len(g.full);
    g.from == from && g.to != from && g.about != from && g.about != g.to && g.body.len() == body + TAG
}

impl Coordinator {
    /// The first coordinator of a purpose, with the identity key pair by which the callers named it, and 32 secret
    /// bytes for its stamps, which the caller draws anew for each start. Abort::Key if this code does not serve the
    /// purpose, the secret does not fit the key, or the fresh bytes are zeros.
    pub fn new(purpose: &Purpose, key: &[u8], secret: &[u8], fresh: &Key) -> Result<Coordinator, Abort> {
        let name = ext::identity_hash(key);
        if !purpose.well_formed() || key.len() != ext::ID_PK_LEN || ext::secret_hash(secret) != Some(name) {
            return Err(Abort::Key);
        }
        if same(fresh, &[0; 32]) {
            return Err(Abort::Key);
        }
        Ok(Coordinator {
            ids: purpose.identities.clone(),
            pi: purpose.digest(),
            key: key.to_vec(),
            secret: secret.to_vec(),
            coordinators: vec![name],
            stage: Stage::Run,
            paused: Stage::Run,
            asked: [None; 4],
            sent: [[0; 64]; 4],
            sent_whole: [false; 4],
            replies: [None, None, None, None],
            shown: Vec::new(),
            shown_version: [0; 4],
            marks_due: [false; 4],
            took_over: false,
            marks: [None; 4],
            named: [false; 4],
            open: [[false; SLOTS]; 4],
            whole: [false; 4],
            misses: [0; 4],
            fails: [[0; SLOTS]; 4],
            level: [NEW; 4],
            best: [NEW; 4],
            moved: false,
            idle: false,
            lambda: [0; 64],
            dealt: Dealt::default(),
            chosen: Chosen::default(),
            circuit: Circuit::default(),
            ending: Ending::default(),
            rounds: 0,
            refusals: Vec::new(),
            stamps: Stamps { fresh: boxed(fresh), count: 0, awaited: [None; 4] },
            counts: Counts::default(),
        })
    }

    /// A coordinator that takes over a purpose and holds nothing of it, with fresh bytes as for [Coordinator::new] and
    /// the keys of the coordinators that were named before it. It first asks each party for its mark, commits and final
    /// state, so that a key that was opened is finished on its own list.
    pub fn take_over(
        purpose: &Purpose,
        key: &[u8],
        secret: &[u8],
        fresh: &Key,
        earlier: &[Vec<u8>],
    ) -> Result<Coordinator, Abort> {
        let mut c = Coordinator::new(purpose, key, secret, fresh)?;
        for k in 0..earlier.len() {
            c.coordinators.push(ext::identity_hash(&earlier[k]));
        }
        c.marks_due = [true; 4];
        c.took_over = true;
        Ok(c)
    }

    /// The key with the final signatures at hand, once f + 1 are in.
    pub fn published(&self) -> Option<Published> {
        if signers(&self.circuit.finals) <= FAULTS {
            return None;
        }
        let replies = self.replies();
        let (kd, _) = super::ending(&self.pi, &self.lambda, &replies)?;
        Some(Published::of(&kd, &replies, &first_signatures(&self.circuit.finals, PARTIES)))
    }

    /// Where key generation stands.
    pub fn status(&self) -> Status {
        match self.stage {
            Stage::Deliver => Status::Deliver,
            Stage::Done => Status::Done,
            Stage::Failed => Status::Failed,
            _ => Status::Going,
        }
    }

    /// The parties proved false or caught in a lie.
    pub fn named(&self) -> [bool; 4] {
        self.named
    }

    /// Counts of this key generation. A caller reads them and cannot write them:
    ///
    /// ~~~compile_fail,E0616
    /// fn set(c: &mut nunatak_stateless::keygen::coordinator::Coordinator) {
    ///     c.counts.lists = usize::MAX;
    /// }
    /// ~~~
    pub fn counts(&self) -> Counts {
        self.counts
    }

    /// The latest refusals that parties gave, with the party.
    pub fn refusals(&self) -> &[(usize, Abort)] {
        &self.refusals
    }

    /// Whether a request or a delivery to this party is open, since no reply or outcome that names it was taken. The
    /// caller waits on the party so long, or until its timer runs out.
    pub fn awaits(&self, party: usize) -> bool {
        if party >= PARTIES {
            return false;
        }
        let request = self.asked[party].is_some() && self.replies[party].is_none();
        let delivery = self.ending.due[party] && self.stamps.awaited[party].is_some();
        request || delivery
    }

    /// The requests of the next round, after the replies of the last one are weighed. If nobody can be asked, all
    /// wait for the signature of a named prover, and the windows are cut without it, or the run stands still.
    pub fn requests(&mut self) -> Vec<(usize, Vec<u8>)> {
        self.advance();
        self.rounds += 1;
        if self.rounds > ROUND_CAP {
            self.pause();
        }
        if self.rounds.is_multiple_of(MARKS_EVERY) && signers(&self.circuit.finals) <= FAULTS {
            self.marks_due = [true; 4];
        }
        let mut out = self.build();
        if out.is_empty() && self.stage == Stage::Run && signers(&self.circuit.finals) <= FAULTS {
            self.mend_windows(true);
            out = self.build();
        }
        if out.is_empty() && self.stage == Stage::Run {
            self.idle = true;
            out = self.build();
        }
        if out.is_empty() {
            self.pause();
        }
        out
    }

    /// Stops rounds that are going on, and keeps their stage for [Coordinator::resume].
    fn pause(&mut self) {
        if self.status() == Status::Going {
            self.paused = self.stage;
            self.stage = Stage::Failed;
        }
    }

    /// Goes on after [Status::Failed] with all that the coordinator holds, for as many rounds again. The caller does
    /// so if it still waits for late parties. False in any other status.
    pub fn resume(&mut self) -> bool {
        if self.stage != Stage::Failed {
            return false;
        }
        self.stage = self.paused;
        self.rounds = 0;
        true
    }

    /// Takes a party's reply, or its refusal. A reply that names another party, or another request than the last one
    /// sent to that party, such as a late or an old one, is dropped, and the request stays open. A refusal is kept for
    /// the caller and weighs no more than silence, so it need not name its request.
    pub fn take(&mut self, party: usize, reply: Result<Vec<u8>, Abort>) {
        if party >= PARTIES || self.asked[party].is_none() {
            return;
        }
        let read = match reply {
            Ok(bytes) => Reply::decode_named(&bytes),
            Err(e) => Err(e),
        };
        match read {
            Ok((answers, r)) if answers == self.sent[party] => self.replies[party] = Some(r),
            Ok(_) => {}
            Err(e) => self.keep_refusal(party, e),
        }
    }

    /// Picks, encodes and stamps one request for each party that has one, and notes what each was shown.
    fn build(&mut self) -> Vec<(usize, Vec<u8>)> {
        self.shown = Vec::new();
        for j in 0..PARTIES {
            if let Some(h) = &self.dealt.hellos[j]
                && !self.named[j]
            {
                self.shown.push(h.clone());
            }
        }
        self.shown_version = self.dealt.version;
        let mut out = Vec::new();
        for j in 0..PARTIES {
            self.asked[j] = None;
            self.replies[j] = None;
            if let Some(ask) = self.ask_for(j)
                && let Some(r) = self.request(j, ask)
            {
                let bytes = self.stamps.put(&self.pi, &r.encode());
                self.asked[j] = Some(ask);
                self.sent_whole[j] = matches!(r, Request::Whole(_));
                self.sent[j] = wire::answers(&self.pi, j, &bytes);
                out.push((j, bytes));
            }
        }
        out
    }

    /// What a party is asked at the present stage, if anything. A named party is asked nothing.
    fn ask_for(&self, j: usize) -> Option<Ask> {
        if self.named[j] {
            return None;
        }
        let repaired = self.ending.repairing == Some(j);
        match self.stage {
            Stage::Run => self.run_ask(j),
            Stage::Tags => self.tags_ask(j),
            Stage::RepairHello if repaired || self.dealt.hellos[j].is_none() => Some(Ask::Hello),
            Stage::RepairDeal if self.owes_deal(j) => Some(Ask::Deal),
            Stage::RepairForward => self.repair_forward_ask(j),
            Stage::RepairOpen if repaired => Some(Ask::Repair),
            Stage::RepairPair if self.pair_item(j).is_some() => Some(Ask::Pair),
            _ => None,
        }
    }

    /// What a party is asked in the run. Marks, a hello and a first dealing come first, since no honest party
    /// refuses them. Among the rest it is the request that failed least often, so that each is sent again.
    fn run_ask(&self, j: usize) -> Option<Ask> {
        if self.marks_due[j] {
            return Some(Ask::Marks);
        }
        if self.dealt.hellos[j].is_none() || self.dealt.hello_due[j] {
            return Some(Ask::Hello);
        }
        if self.dealt.headers[j].is_none() {
            return if self.owes_deal(j) { Some(Ask::Deal) } else { None };
        }
        let choices = self.choices(j);
        let mut best = None;
        let mut least = usize::MAX;
        for k in 0..choices.len() {
            let failed = self.fails[j][slot(choices[k])];
            if failed < least {
                least = failed;
                best = Some(choices[k]);
            }
        }
        best
    }

    /// The requests that a party could be sent, in order: its next step, then the services that others wait for. The
    /// list comes last while no windows are cut, since it will be shown again with them. While the run stands still
    /// short of f + 1 final signatures, a party with no step due, or one that it keeps failing, is asked for its
    /// marks again, since it may have written commits or a final state that the coordinator has not seen. Beside a
    /// step this request takes one round in four.
    fn choices(&self, j: usize) -> Vec<Ask> {
        let mut out = Vec::new();
        let step = self.next_step(j);
        let early = step == Some(Ask::List(false)) && self.circuit.windows[0].is_empty();
        if let Some(s) = step
            && !early
        {
            out.push(s);
        }
        if self.signature_due(j) {
            out.push(Ask::Sign);
        }
        if self.owes_deal(j) {
            out.push(Ask::Deal);
        }
        for to in 0..PARTIES {
            if self.owes_forward(j, to) && self.chosen.missing[to] && self.level[to] == NEW {
                out.push(Ask::Forward(to));
            }
        }
        if early || (self.level[j] >= ACCEPTED && self.dealt.fresh[j]) {
            out.push(Ask::List(false));
        }
        let (steps, levels) = ([Ask::Ends, Ask::Cubes, Ask::Key], [ENDED, CUBED, KEYED]);
        for k in 0..3 {
            let held = self.waits(j) && (k == 0 || self.whole[j]);
            if self.circuit.check.again[j][k] && self.level[j] >= levels[k] && !held {
                out.push(steps[k]);
            }
        }
        let stalls = match step {
            Some(s) => self.fails[j][slot(s)] > 3 * (1 + self.fails[j][slot(Ask::Marks)]),
            None => true,
        };
        if stalls && self.idle && signers(&self.circuit.finals) <= FAULTS {
            out.push(Ask::Marks);
        }
        out
    }

    /// The next step of a party on the present view, if what it needs is at hand. Once f + 1 parties signed the key,
    /// each other party is repaired unless its last step can go, which also serves a party that lost its writes. A
    /// party that lacks bytes is asked again when more come for it, or when the run stands still.
    fn next_step(&self, j: usize) -> Option<Ask> {
        let (c, level) = (&self.circuit, self.level[j]);
        if self.chosen.list.is_empty() {
            return None;
        }
        if level == NEW && self.chosen.missing[j] && !self.dealt.fresh[j] && !self.idle {
            return None;
        }
        if signers(&c.finals) > FAULTS {
            let last = level == KEYED && !self.whole[j] && self.opening_request(j, 1).is_some();
            return if c.finals[j].is_some() {
                None
            } else if last {
                Some(Ask::Final)
            } else {
                Some(Ask::Repair)
            };
        }
        if level == NEW || self.points_due(0, j) {
            return Some(Ask::List(!c.stands[0] && !c.windows[0].is_empty()));
        }
        if !c.stands[0] || c.windows[1].is_empty() {
            return None;
        }
        if level == ACCEPTED || self.points_due(1, j) {
            return Some(Ask::Commit(!c.stands[1]));
        }
        if !c.stands[1] || (level >= ENDED && self.whole[j] && self.waits(j)) {
            return None;
        }
        match level {
            COMMITTED => Some(Ask::Prove),
            PROVED if self.all_proofs() && !self.waits(j) => Some(Ask::Ends),
            ENDED if c.check.passed && signers(&self.chosen.commits) >= COMMITS => Some(Ask::Cubes),
            CUBED if !c.o3.is_empty() => Some(Ask::Key),
            KEYED if !c.tee.is_empty() => Some(Ask::Final),
            _ => None,
        }
    }

    /// Whether a request of this kind goes to the party with the whole transcript. A holder for which the items at
    /// hand do not suffice is asked to forward alone, since it may still hold its bytes in memory.
    fn goes_whole(&self, j: usize, ask: Ask) -> bool {
        let alone = matches!(ask, Ask::Forward(_)) && self.chosen.missing[j];
        self.stage == Stage::Run && self.whole[j] && rests_on(ask) > 0 && !alone
    }

    /// The request of a kind with the steps on which it rests, for which no points are asked.
    fn whole_request(&self, j: usize, ask: Ask) -> Option<Request> {
        let before = [Ask::List(false), Ask::Commit(false), Ask::Prove, Ask::Ends, Ask::Cubes, Ask::Key];
        let mut steps = Vec::new();
        for k in 0..rests_on(ask) {
            steps.push(self.bare_request(j, before[k])?);
        }
        steps.push(self.bare_request(j, ask)?);
        Some(Request::Whole(steps))
    }

    /// The request of a kind for a party. A single step on a view names this view, so that a party that another
    /// request moved to another view refuses the step, and gives no values that would count against it.
    fn request(&self, j: usize, ask: Ask) -> Option<Request> {
        if self.goes_whole(j, ask) {
            return self.whole_request(j, ask);
        }
        let at = match ask {
            Ask::Commit(_) => self.view_after(0),
            Ask::Prove => self.view_after(1),
            Ask::Ends | Ask::Sign | Ask::Cubes => self.check_context().0,
            Ask::Key => self.view_after(2),
            Ask::Final => self.view_after(3),
            _ => return self.bare_request(j, ask),
        };
        match self.bare_request(j, ask) {
            Some(r) => Some(Request::At { at, request: Box::new(r) }),
            None => None,
        }
    }

    /// The request of a kind for a party, without its view.
    fn bare_request(&self, j: usize, ask: Ask) -> Option<Request> {
        let c = &self.circuit;
        match ask {
            Ask::Marks => Some(Request::Marks),
            Ask::Hello => Some(Request::Start),
            Ask::Deal => Some(Request::Hellos(self.shown.clone())),
            Ask::List(points) => Some(Request::List {
                list: self.chosen.list.clone(),
                deals: self.deals_for(j),
                forwards: self.chosen.forwards[j].clone(),
                windows: self.windows_sent(0, points),
            }),
            Ask::Forward(to) => self.forward_request(to),
            Ask::Commit(points) => Some(Request::Commit {
                certificate: self.certificate_sent(),
                opened: c.opened[0].clone(),
                windows: self.windows_sent(1, points),
            }),
            Ask::Prove => Some(Request::Prove { opened: c.opened[1].clone(), windows: self.all_windows() }),
            Ask::Ends => Some(self.ends_request(j)),
            Ask::Sign => Some(Request::SignProof),
            Ask::Cubes => Some(self.cubes_request(j)),
            Ask::Key => self.opening_request(j, 0),
            Ask::Final => self.opening_request(j, 1),
            Ask::Tags(to, about) => Some(Request::Tags { to, about }),
            Ask::Repair => Some(self.repair_request(j)),
            Ask::Pair => self.pair_request(j),
        }
    }

    /// Weighs the replies of the last round and picks the next stage; with no party asked, there is nothing to weigh.
    fn advance(&mut self) {
        let mut any = false;
        for j in 0..PARTIES {
            any = any || self.asked[j].is_some();
        }
        if !any {
            return;
        }
        match self.stage {
            Stage::Run => self.after_run(),
            Stage::Tags => self.after_tags(),
            Stage::RepairHello => self.after_repair_hello(),
            Stage::RepairDeal | Stage::RepairForward => self.after_repair_items(),
            Stage::RepairOpen => self.after_repair(),
            Stage::RepairPair => self.after_pairs(),
            _ => {}
        }
        self.asked = [None; 4];
    }

    /// One round of the run: takes the replies and draws what follows from them.
    fn after_run(&mut self) {
        self.moved = false;
        self.weigh_all(false);
        self.weigh_all(true);
        self.idle = !self.moved;
        self.settle(self.idle);
    }

    /// Weighs the replies of one pass, and counts each request that has no reply that passed its tests.
    fn weigh_all(&mut self, second: bool) {
        for j in 0..PARTIES {
            let asked = self.asked[j];
            if let Some(ask) = asked
                && second_pass(ask, &self.replies[j]) == second
            {
                self.weigh_one(j, ask, second);
            }
        }
    }

    /// Weighs the reply of one party, and counts its request if it did not pass.
    fn weigh_one(&mut self, j: usize, ask: Ask, second: bool) {
        self.asked[j] = None;
        let reply = self.replies[j].take();
        let passed = if self.sent_whole[j] {
            self.weigh_whole(j, ask, reply, second)
        } else {
            self.weigh(j, ask, reply)
        };
        if !passed {
            self.fails[j][slot(ask)] += 1;
            self.whole[j] = self.whole[j] || rests_on(ask) > 0;
        }
        if of_products(ask) {
            self.misses[j] += !passed as usize;
            self.open[j][slot(ask)] = !passed;
        }
    }

    /// Takes the reply to a whole request, which may be that of an earlier step. A party that passed the list took
    /// the items that went with it; in the second pass newer ones may have come, so they stay due.
    fn weigh_whole(&mut self, j: usize, ask: Ask, reply: Option<Reply>, second: bool) -> bool {
        match reply {
            Some(Reply::Complaint(c)) => self.take_complaint(j, &c),
            Some(Reply::Missing(_)) => self.take_missing(j),
            Some(r) => {
                if !second {
                    self.handed(j);
                }
                match r {
                    Reply::Complain(provers) if rests_on(ask) > 3 => self.take_complain(j, &provers),
                    other => self.weigh(j, ask, Some(other)),
                }
            }
            None => false,
        }
    }

    /// Keeps a refusal for the caller, and forgets the older half at the bound.
    fn keep_refusal(&mut self, party: usize, e: Abort) {
        if self.refusals.len() >= REFUSALS {
            self.refusals = self.refusals[REFUSALS / 2..].to_vec();
        }
        self.refusals.push((party, e));
    }

    /// Takes one reply if it is of the kind asked for and passes the tests on receipt; false otherwise.
    fn weigh(&mut self, j: usize, ask: Ask, reply: Option<Reply>) -> bool {
        match (ask, reply) {
            (_, Some(Reply::Marks { mark, commits, last })) => {
                let taken = self.take_marks(j, mark, commits);
                let before = signers(&self.circuit.finals);
                self.take_last(j, last) && (taken || signers(&self.circuit.finals) > before)
            }
            (Ask::Hello, Some(Reply::Hello(h))) => self.take_hello(j, h),
            (Ask::Deal, Some(Reply::Deal(d))) => self.take_deal(j, d),
            (Ask::List(with), Some(Reply::Accept { sig, points })) => self.take_accept(j, with, sig, points),
            (Ask::List(_) | Ask::Repair, Some(Reply::Complaint(c))) => self.take_complaint(j, &c),
            (Ask::List(_) | Ask::Repair, Some(Reply::Missing(_))) => self.take_missing(j),
            (Ask::Forward(to), Some(Reply::Forward(f))) => self.take_forward(j, to, f),
            (Ask::Commit(with), Some(Reply::Commit { sig, points })) => {
                self.take_commit(j, with, sig, points)
            }
            (Ask::Prove, Some(Reply::Proof { proof, tags })) => self.take_proof(j, proof, tags),
            (Ask::Ends, Some(Reply::Ends { ends, tags })) => self.take_ends(j, ends, tags),
            (Ask::Ends, Some(Reply::Complain(provers))) => self.take_complain(j, &provers),
            (Ask::Sign, Some(Reply::ProofSig(sig))) => self.take_signature(j, sig),
            (Ask::Cubes, Some(Reply::Vector { values, tags })) => self.take_vector(j, 0, values, tags),
            (Ask::Key, Some(Reply::Vector { values, tags })) => self.take_vector(j, 1, values, tags),
            (Ask::Final, Some(Reply::Final { sig, given })) => self.take_final(j, sig, given, false),
            (Ask::Repair, Some(Reply::Final { sig, given })) => self.take_final(j, sig, given, true),
            _ => false,
        }
    }

    /// Notes that a party took a step, which is new if it passes the party's highest level on these windows.
    fn reach(&mut self, j: usize, level: u8) {
        if self.level[j] < level {
            self.level[j] = level;
        }
        if self.best[j] < level {
            self.best[j] = level;
            self.moved = true;
        }
    }

    /// Lowers all parties to a level at most, since what they gave above it belongs to another view.
    fn cap_levels(&mut self, level: u8) {
        for j in 0..PARTIES {
            if self.level[j] > level {
                self.level[j] = level;
            }
            self.best[j] = self.level[j];
        }
    }

    /// Names a party that was proved false or caught in a lie.
    fn name(&mut self, j: usize) {
        self.moved = self.moved || !self.named[j];
        self.named[j] = true;
    }

    /// Draws what follows from the replies: the list, the opened values, the check, the windows and the end. If
    /// parties showed the finished key, only repairs are left.
    fn settle(&mut self, idle: bool) {
        self.list_if_due();
        if self.chosen.list.is_empty() {
            return;
        }
        if self.chosen.ended {
            self.stage = Stage::Done;
            return;
        }
        self.open_round(0);
        self.open_round(1);
        self.weigh_check();
        self.weigh_opening(0);
        self.weigh_opening(1);
        if signers(&self.circuit.finals) >= QUORUM {
            self.begin_delivery();
            return;
        }
        if signers(&self.circuit.finals) <= FAULTS {
            self.mend_windows(idle);
        }
    }
}

#[cfg(test)]
mod tests;
