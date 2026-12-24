//! An insider's lies behind valid MACs of the links. A corrupt party holds the pair keys of its links, so it can send
//! any plain message. Each message of recorded sessions is cut, extended or changed and encrypted again, and its
//! receiver must refuse it for the reason that the specification fixes. A changed bit that its receiver cannot see
//! at once is played on through its session, where a proof, the dealer's MAC or a tag must refuse it in its round.
//! No case may panic or give a signature.
#![cfg_attr(not(feature = "cheat"), allow(dead_code, unused_imports))]
mod common;

use common::{Approves, CALM, ENDS_NONCE, FAILS, SIGNS, STAMP, Schedule, World};
use harness::seed::Seeds;
use nunatak_stateless::Abort::{self, Claim, Malformed, Proof, Tag, Verify};
use nunatak_stateless::adder::{Role, plan_of};
use nunatak_stateless::check::COINS_LEN;
use nunatak_stateless::coordinator::Status;
use nunatak_stateless::keys::Keys;
use nunatak_stateless::link::{
    Delivery, Given, Kind, Reply, Request, Session, Slots, decrypt, encrypt, formatted, next_view, slot_hash,
    slot_place,
};
use nunatak_stateless::oracle::View;
use nunatak_stateless::params::Q;
#[cfg(feature = "cheat")]
use nunatak_stateless::party::Lie;
use nunatak_stateless::party::Party;
use nunatak_stateless::sign;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::sync::{Mutex, OnceLock};

/// A message on which attempts (0, 0) and (1, 0) fail, attempt (0, 1) passes but its nonce fails (T3), and attempt
/// (1, 1) signs, so that steps 7 and 8 hold a failure, a pass, a refusal and a release. A true failure of (T2) alone
/// is rare, and the tests check that both failures are on (T1).
fn message(world: &World) -> &'static [u8] {
    static FOUND: OnceLock<Vec<u8>> = OnceLock::new();
    let wanted = [(0, 1, ENDS_NONCE), (1, 1, SIGNS), (0, 0, FAILS), (1, 0, FAILS)];
    FOUND.get_or_init(|| world.message_with("insider", &wanted))
}

/// Two nonces at once on plan 1: the refusal and the release share one message.
const TOGETHER: Schedule = Schedule { plan: 1, nonces: 2, spare: 0, attempts: 2 };
/// One nonce and one attempt at a time on plan 0: two sessions end with no decision.
const APART: Schedule = Schedule { plan: 0, nonces: 1, spare: 0, attempts: 1 };

/// Bytes of one packed polynomial, of psi', of psi, and of a tag.
const POLY: usize = 736;
const LOW: usize = 6 * POLY;
const HIGH: usize = 5 * POLY;
const TAG: usize = 27;

/// The ordered pairs of places: sender and receiver.
const PAIRS: [(usize, usize); 6] = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)];

/// One session as the parties in places 0 to 2 were sent it. The triple is [0, 1, 2], so places are parties.
struct Record {
    session: Session,
    given: [Vec<Given>; 3],
    deliveries: [Vec<Delivery>; 3],
}

/// An honest signing, with what a test needs to play its sessions again.
struct Signing {
    stored: Vec<zeroize::Zeroizing<Vec<u8>>>,
    keys: [Keys; 4],
    approved: Vec<u8>,
    records: Vec<Record>,
    signature: Vec<u8>,
}

impl Signing {
    fn new(s: Schedule) -> Signing {
        let mut world = World::generate(Seeds::Run(41));
        let approved = formatted(b"", message(&world)).unwrap();
        let order = vec![[0, 1, 2]];
        let mut c =
            common::coordinator(&world.pk, world.kd, &approved, s.plan, s.nonces, s.spare, s.attempts, order)
                .unwrap();
        let mut records: Vec<Record> = Vec::new();
        while *c.status() == Status::Going {
            let mut replies = Vec::new();
            for (party, bytes) in c.requests() {
                match Request::decode(&bytes).unwrap() {
                    Request::Start(session, given) => {
                        if party == 0 {
                            let (facts, deliveries) = (Default::default(), Default::default());
                            records.push(Record { session, given: facts, deliveries });
                        }
                        records.last_mut().unwrap().given[party] = given;
                    }
                    Request::Next(_, d) => records.last_mut().unwrap().deliveries[party].push(d),
                    Request::Replay(..) => panic!("no replay is due"),
                }
                let reply = world.parties[party].answer_on(&bytes, &approved);
                replies.push((party, bytes, reply));
            }
            for (party, bytes, reply) in replies {
                c.take(party, &bytes, reply);
            }
        }
        let Status::Signed(signature) = c.status().clone() else { panic!("no signature") };
        assert_eq!(c.counts().failed_triples, 0);
        let keys = [0, 1, 2, 3].map(|i| Keys::decode(&world.stored[i]).unwrap());
        let signing = Signing { stored: world.stored.clone(), keys, approved, records, signature };
        // Table 11: one message in reply 0, three in each exchange, then six, four and two, and one in each step.
        for s in 0..signing.records.len() {
            let e = signing.exchanges(s);
            let found = |r| PAIRS.iter().filter(|&&(x, y)| signing.plain(s, r, x, y).is_some()).count();
            let steps = if signing.attempts(s) { 1 } else { 0 };
            let want = [vec![1], vec![3; e], vec![6, 4, 2], vec![steps; 3]].concat();
            assert_eq!((0..e + 7).map(found).collect::<Vec<_>>(), want, "session {s}");
        }
        signing
    }

    /// Whether session s is one for attempts.
    fn attempts(&self, s: usize) -> bool {
        self.records[s].session.kind == Kind::Attempts
    }

    /// The exchanges E of a session.
    fn exchanges(&self, s: usize) -> usize {
        plan_of(self.records[s].session.adder_plan().unwrap()).exchanges()
    }

    /// The first view of session s.
    fn first_view(&self, s: usize) -> View {
        let mu = sign::mu(&self.keys[0].tr(), &self.approved);
        self.records[s].session.first_view(&self.keys[0].kd, &mu)
    }

    /// The view under which the messages of reply r of session s are encrypted.
    fn view(&self, s: usize, r: usize) -> View {
        let mut v = self.first_view(s);
        for d in &self.records[s].deliveries[1][..r] {
            v = next_view(&v, &d.slots);
        }
        v
    }

    /// The plain message of reply r from one place to another, if there is one.
    fn plain(&self, s: usize, r: usize, from: usize, to: usize) -> Option<Vec<u8>> {
        let sent = self.records[s].deliveries[to].get(r)?.inbox[from].as_ref()?;
        Some(decrypt(&self.keys[from].pair[to], &self.view(s, r), from, to, sent).unwrap())
    }

    /// The session up to delivery r as one request to place to, with another plain message from place from.
    fn replay(&self, s: usize, r: usize, from: usize, to: usize, plain: &[u8]) -> Vec<u8> {
        let record = &self.records[s];
        let mut deliveries = record.deliveries[to][..=r].to_vec();
        let sent = encrypt(&self.keys[from].pair[to], &self.view(s, r), from, to, plain);
        deliveries[r].slots[slot_place(from, to)] = Some(slot_hash(&self.keys[0].kd, &sent));
        deliveries[r].inbox[from] = Some(sent);
        Request::Replay(record.session.clone(), record.given[to].clone(), deliveries).encode(&STAMP)
    }

    /// Plays session s with one party lying, up to the first round with a refusal. It gives the number of the last
    /// reply asked for, the refusals in its place, and any signature.
    #[cfg(feature = "cheat")]
    fn play(&self, s: usize, liar: usize, lie: Option<Lie>) -> (usize, Vec<(usize, Abort)>, Option<Vec<u8>>) {
        let record = &self.records[s];
        let mut parties = [0, 1, 2].map(|i| Party::decode(&self.stored[i]).unwrap());
        if let Some(lie) = lie {
            parties[liar].cheat(lie);
        }
        let mut requests =
            [0, 1, 2].map(|i| Some(Request::Start(record.session.clone(), record.given[i].clone())));
        let (mut view, mut refusals, mut signature) = (self.first_view(s), Vec::new(), None);
        let mut rounds = 0;
        while refusals.is_empty() && requests.iter().any(Option::is_some) {
            rounds += 1;
            let mut replies = [0, 1, 2].map(|_| Reply { done: true, ..Reply::default() });
            for i in 0..3 {
                if let Some(request) = &requests[i] {
                    match parties[i].answer_on(&request.encode(&STAMP), &self.approved) {
                        Ok(bytes) => replies[i] = Reply::decode(&bytes).unwrap(),
                        Err(reason) => refusals.push((i, reason)),
                    }
                }
            }
            let mut slots: Slots = [None; 6];
            for i in 0..3 {
                for l in 0..3 {
                    if let Some(m) = &replies[i].out[l] {
                        slots[slot_place(i, l)] = Some(slot_hash(&self.keys[0].kd, m));
                    }
                }
                signature = signature.or(replies[i].signature.clone());
            }
            view = next_view(&view, &slots);
            for l in 0..3 {
                let inbox = [0, 1, 2].map(|i| replies[i].out[l].clone());
                requests[l] = (!replies[l].done).then_some(Request::Next(view, Delivery { inbox, slots }));
            }
        }
        (rounds - 1, refusals, signature)
    }
}

/// Runs a check on each case, on several threads, and panics with the names of the cases that fail it or panic.
fn each<T: Sync>(
    cases: &[T],
    check: impl Fn(&T) -> Result<(), String> + Sync,
    name: impl Fn(&T) -> String + Sync,
) {
    let (next, faults) = (AtomicUsize::new(0), Mutex::new(Vec::new()));
    let threads = std::thread::available_parallelism().map_or(1, |n| n.get().min(8));
    std::thread::scope(|scope| {
        for _ in 0..threads {
            let work = || {
                while let Some(case) = cases.get(next.fetch_add(1, Relaxed)) {
                    match catch_unwind(AssertUnwindSafe(|| check(case))) {
                        Ok(Ok(())) => {}
                        Ok(Err(what)) => faults.lock().unwrap().push(format!("{}: {what}", name(case))),
                        Err(_) => faults.lock().unwrap().push(format!("{}: a panic", name(case))),
                    }
                }
            };
            std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(scope, work).unwrap();
        }
    });
    let faults = faults.into_inner().unwrap();
    assert!(faults.is_empty(), "{} of {} cases failed:\n{}", faults.len(), cases.len(), faults.join("\n"));
}

/// The changes of one plain message, each with its name and the reason for which its receiver refuses it, if any.
struct Changes<'a> {
    plain: &'a [u8],
    all: Vec<(String, Vec<u8>, &'static [Abort])>,
}

impl Changes<'_> {
    /// Writes bytes at a place.
    fn write(&mut self, what: &str, at: usize, bytes: &[u8], want: &'static [Abort]) {
        let mut changed = self.plain.to_vec();
        changed[at..at + bytes.len()].copy_from_slice(bytes);
        assert_ne!(changed, self.plain, "{what} at {at} changes nothing");
        self.all.push((format!("{what} at {at}"), changed, want));
    }

    /// Flips the lowest bit of a byte.
    fn flip(&mut self, at: usize, want: &'static [Abort]) {
        self.write("a flipped bit", at, &[self.plain[at] ^ 1], want);
    }

    /// Cuts and extensions, by a byte and by a word.
    fn lengths(&mut self) {
        let n = self.plain.len();
        for keep in [0, n.saturating_sub(8), n - 1] {
            self.all.push((format!("a cut to {keep} of {n}"), self.plain[..keep].to_vec(), &[Malformed]));
        }
        for more in [1, 8] {
            let long = [self.plain, &vec![0; more]].concat();
            self.all.push((format!("{more} bytes more"), long, &[Malformed]));
        }
    }

    /// Packed values of len bytes from a place, with their tag: q as the first and as the last value, a changed
    /// first and last polynomial, a changed tag, and a value of q in the tag.
    fn values(&mut self, at: usize, len: usize) {
        let q = Q.to_le_bytes();
        self.write("a value of q", at, &[q[0], q[1], q[2] | (self.plain[at + 2] & 0x80)], &[Malformed]);
        let last = (Q << 1 | (self.plain[at + len - 3] & 1) as u32).to_le_bytes();
        self.write("a last value of q", at + len - 3, &last[..3], &[Malformed]);
        self.flip(at, &[Tag]);
        if len > POLY {
            self.flip(at + len - POLY, &[Tag]);
        }
        self.flip(at + len, &[Tag]);
        self.write("a tag's value of q", at + len + TAG - 3, &q[..3], &[Malformed]);
    }

    /// The byte that names one of count polynomials: out of range, or another polynomial than the tag's.
    fn polynomial(&mut self, at: usize, count: u8) {
        self.write("a polynomial past the last", at, &[count], &[Malformed]);
        self.write("polynomial 255", at, &[255], &[Malformed]);
        self.write("another polynomial", at, &[(self.plain[at] + 1) % count], &[Tag]);
    }

    /// Coins from a place: a first and a last point that are nodes.
    fn coins(&mut self, at: usize) {
        let mut node = [0; 32];
        node[0] = 3;
        self.write("a node as the first point", at + 64, &node, &[Malformed]);
        self.write("a node as the last point", at + COINS_LEN - 32, &node, &[Malformed]);
    }

    /// The entries of step 7, and their kinds.
    fn step_seven(&mut self) -> Vec<u8> {
        let (mut at, mut kinds) = (0, Vec::new());
        while at < self.plain.len() {
            let kind = self.plain[at];
            kinds.push(kind);
            self.write("kind 3", at, &[3], &[Malformed]);
            self.write("kind 255", at, &[255], &[Malformed]);
            if kind == 0 {
                self.write("a failure read as six polynomials", at, &[1], &[Malformed]);
                self.write("a failure read as a pass", at, &[2], &[Malformed]);
                self.polynomial(at + 1, 6);
                self.values(at + 2, POLY);
                at += 2 + POLY + TAG;
            } else {
                assert_eq!(kind, 2);
                self.write("a pass claimed as a failure of (T2)", at, &[1], &[Claim]);
                self.write("six polynomials read as one", at, &[0], &[Malformed]);
                self.values(at + 1, LOW);
                self.values(at + 1 + LOW + TAG, HIGH);
                at += 1 + LOW + TAG + HIGH + TAG;
            }
        }
        kinds
    }

    /// The entries of step 8, and their kinds. An entry with no decision is a message of its own here.
    fn step_eight(&mut self) -> Vec<u8> {
        let (mut at, mut kinds) = (0, Vec::new());
        while at < self.plain.len() {
            let kind = self.plain[at];
            kinds.push(kind);
            if kind == 0 {
                // A decision on attempt 0 of a nonce with no pass, and one that stops after its kind.
                for other in [1, 2, 3] {
                    let named = [&self.plain[..at], &[other, 0, 0, 0, 0], &self.plain[at + 1..]].concat();
                    self.all.push((format!("decision {other} with no pass"), named, &[Claim]));
                    self.write("a decision with no attempt", at, &[other], &[Malformed]);
                }
                at += 1;
                continue;
            }
            self.write("no decision", at, &[0], &[Claim]);
            self.write("kind 3", at, &[3], &[Claim]);
            self.write("the other decision", at, &[3 - kind], &[Malformed]);
            self.flip(at + 1, &[Claim]);
            self.flip(at + 4, &[Claim]);
            if kind == 1 {
                self.polynomial(at + 5, 5);
                self.values(at + 6, POLY);
                at += 6 + POLY + TAG;
            } else {
                self.values(at + 5, HIGH);
                let (dithers, masks) = (at + 5 + HIGH + TAG, at + 5 + HIGH + TAG + 480);
                self.flip(dithers, &[Verify]);
                self.flip(masks - 1, &[Verify]);
                for place in [masks, masks + 1279] {
                    self.write("another mask", place, &[(self.plain[place] + 1) % 252], &[Verify]);
                    self.write("a mask of 252", place, &[252], &[Malformed]);
                    self.write("a mask of 255", place, &[255], &[Malformed]);
                }
                at = masks + 1280;
            }
        }
        kinds
    }
}

/// Changes every message of a signing from reply first on, and gives the kinds of entries that steps 7 and 8 held.
fn refused_at_once(signing: &Signing, first: impl Fn(usize) -> usize) -> (Vec<u8>, Vec<u8>) {
    let (mut cases, mut seven, mut eight) = (Vec::new(), Vec::new(), Vec::new());
    for s in 0..signing.records.len() {
        let (e, items) = (signing.exchanges(s), signing.records[s].session.items.len());
        for r in first(s)..e + 7 {
            for (from, to) in PAIRS {
                let Some(plain) = signing.plain(s, r, from, to) else { continue };
                let n = plain.len();
                let mut changes = Changes { plain: &plain, all: Vec::new() };
                changes.lengths();
                if r == e + 1 && to == 0 {
                    changes.coins(64);
                } else if r == e + 1 && from == 0 {
                    if to == 1 {
                        changes.coins(0);
                    }
                    if signing.attempts(s) {
                        changes.write("a tag's value of q", n - 3, &Q.to_le_bytes()[..3], &[Malformed]);
                    }
                } else if r == e + 2 {
                    [0, 33, 64, n - 1].into_iter().for_each(|at| changes.flip(at, &[Proof]));
                } else if r == e + 3 {
                    [0, n - 33, n - 1].into_iter().for_each(|at| changes.flip(at, &[Tag]));
                } else if r == e + 4 {
                    (0..items).for_each(|i| changes.values(i * (LOW + TAG), LOW));
                } else if r == e + 5 {
                    seven.extend(changes.step_seven());
                } else if r == e + 6 {
                    eight.extend(changes.step_eight());
                }
                // The twin: each party's last message, encrypted again unchanged, is taken and ends its part.
                if r + 1 == signing.records[s].deliveries[to].len() {
                    changes.all.push(("no change".to_string(), plain.clone(), &[]));
                }
                cases.extend(changes.all.into_iter().map(|change| ((s, r, from, to), change)));
            }
        }
    }
    each(
        &cases,
        |&((s, r, from, to), (_, ref plain, want))| {
            let mut party = Party::decode(&signing.stored[to]).unwrap();
            match party.answer_on(&signing.replay(s, r, from, to, plain), &signing.approved) {
                Err(reason) if want.contains(&reason) => Ok(()),
                Ok(reply) if want.is_empty() && Reply::decode(&reply).unwrap().done => Ok(()),
                Ok(_) => Err(format!("taken, where {want:?} is due")),
                Err(reason) => Err(format!("{reason:?}, where {want:?} is due")),
            }
        },
        |((s, r, from, to), (what, _, _))| format!("session {s}, reply {r}, {from} to {to}, {what}"),
    );
    (seven, eight)
}

#[test]
fn each_changed_message_on_plan_1_is_refused_for_its_reason() {
    let signing = Signing::new(TOGETHER);
    assert_eq!(signing.records.len(), 2);
    assert_eq!(refused_at_once(&signing, |_| 0), (vec![0, 2, 0, 2], vec![1, 2]));
}

#[test]
fn each_changed_message_on_plan_0_is_refused_for_its_reason() {
    let signing = Signing::new(APART);
    assert_eq!(signing.records.len(), 6);
    // The first two sessions from their first reply, and the later sessions for attempts from step 6.
    let kinds = refused_at_once(&signing, |s| if s < 2 { 0 } else { signing.exchanges(s) + 4 });
    assert_eq!(kinds, (vec![0, 2, 0, 2], vec![0, 1, 0, 2]));
}

#[cfg(feature = "cheat")]
#[test]
fn a_changed_bit_that_its_receiver_takes_is_refused_by_a_proof_a_mac_or_a_tag() {
    // On both plans with one nonce at a time: the session for nonce 1, and the one for attempts that signs.
    for (schedule, sessions) in [(CALM, [2, 3]), (APART, [3, 5])] {
        let signing = Signing::new(schedule);
        assert!(!signing.attempts(sessions[0]) && signing.records.len() == sessions[1] + 1);
        let mut cases = Vec::new();
        for s in sessions {
            let (e, session) = (signing.exchanges(s), &signing.records[s].session);
            let items = session.items.len();
            let tags = if signing.attempts(s) { TAG * (6 * items + 5 * session.nonces().len()) } else { 0 };
            for r in 0..e + 2 {
                for (from, to) in PAIRS {
                    let Some(plain) = signing.plain(s, r, from, to) else { continue };
                    let n = plain.len();
                    // A false value, level, view or coin fails a proof in place of reply E + 3: both evaluators
                    // refuse D's, and the other evaluator refuses an evaluator's.
                    let proof =
                        if from == 0 { vec![(1, Proof), (2, Proof)] } else { vec![(3 - from, Proof)] };
                    cases.push((s, r, from, to, 3, e + 3, proof.clone()));
                    if r == e + 1 && from != 0 {
                        cases.push((s, r, from, to, n - 1, e + 3, proof));
                    } else if r == e + 1 {
                        // An evaluator passes on D's false MAC on its masks, or a tag made from D's false tag on the
                        // attempt that passes (E2 in step 6, E1 in step 7), and the other evaluator refuses it.
                        cases.push((s, r, from, to, n - tags - 1, e + 4, vec![(3 - to, Tag)]));
                        if tags > 0 {
                            let at = n - tags + TAG * 6 * (items - 1);
                            cases.push((s, r, from, to, at, e + 7 - to, vec![(3 - to, Tag)]));
                        }
                    }
                }
            }
        }
        each(
            &cases,
            |&(s, round, from, to, at, due, ref want)| {
                let role = [Role::Dealer, Role::First, Role::Second][from];
                let kind = signing.records[s].session.kind;
                let lie = Lie::Flip { kind, role, round, to, at, bit: 2 };
                let (last, mut refusals, signature) = signing.play(s, from, Some(lie));
                // The liar's own refusals show nothing.
                refusals.retain(|refusal| refusal.0 != from);
                if last == due && refusals == *want && signature.is_none() {
                    Ok(())
                } else {
                    Err(format!("{refusals:?} at reply {last}, where {want:?} is due at {due}"))
                }
            },
            |(s, r, from, to, at, ..)| format!("session {s}, reply {r}, {from} to {to}, byte {at}"),
        );
        // The twin: with no lie both sessions end with no refusal, and the second gives the signature.
        let (e, f) = (signing.exchanges(sessions[0]), signing.exchanges(sessions[1]));
        assert_eq!(signing.play(sessions[0], 0, None), (e + 4, vec![], None));
        assert_eq!(signing.play(sessions[1], 0, None), (f + 7, vec![], Some(signing.signature.clone())));
    }
}
