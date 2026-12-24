//! Premises of the Lean ties, played against this crate (lean/LAWS.md). They reach private items, so they run as a
//! part of the module locks. The expected values are written from the text of Refine/Chain/Statement.lean and
//! Refine/ChainLocked/Statement/Holds.lean, with three stock verifiers for Verify.
use super::*;
use crate::ext::{Checks, Keys, Spread};
use crate::mocks::{Always, Dealt};
use crate::{Deliver, Inbox};
use bytes::Bytes;
use chain_scheme::{List, Plain, Signature, VoteKey, VoteSecret, Voters, mocks::parties};
use commonware_codec::{Copying, DecodeExt};
use commonware_cryptography::ed25519;
use commonware_p2p::{Message, Receiver};
use commonware_parallel::{Rayon, Sequential};
use commonware_utils::{ordered::Map, test_rng};
use freshet::Claim;
use futures::FutureExt;
use harness::{seed::fixed, stock};
use std::num::NonZeroUsize;
use std::sync::atomic::AtomicU64;

const SIGNATURE: usize = 3_309;

fn number(label: &str, index: u64) -> usize {
    u32::from_le_bytes(fixed(label, index)) as usize
}

/// A committee whose last member lists a blank key, under which stock verifiers take a signature from anyone.
struct Term {
    party: Party<ed25519::PublicKey, Plain>,
    keys: Vec<Vec<u8>>,
    signers: Vec<stock::Signer>,
}

impl Term {
    fn new(n: usize) -> Self {
        let who = parties::<Plain, _>(&mut test_rng(), b"laws", n as u32)
            .0
            .verifier
            .voters()
            .participants()
            .clone();
        let seeds = Vec::from_iter((0..n as u64 - 1).map(|i| fixed("seed", i)));
        let mut keys =
            Vec::from_iter(seeds.iter().map(|seed| VoteSecret::<Plain>::from_seed(seed).public().clone()));
        keys.push(VoteKey::decode(Copying(&[0; 1_952][..])).unwrap());
        let party = Party::verifier(Voters::new([5; 48], &Map::from_parts(who, keys).unwrap()).unwrap());
        let keys = party.voters().committee().members().iter().map(|member| member.key.to_vec()).collect();
        let signers = seeds.iter().map(|seed| stock::Signer::from_seed(stock::Set::MlDsa65, seed)).collect();
        Self { party, keys, signers }
    }

    fn string(i: usize, body: &[u8]) -> Vec<u8> {
        [&b"simplex-lists"[..], &[5; 48], &(i as u32).to_be_bytes(), body].concat()
    }

    fn sign(&self, i: usize, body: &[u8]) -> Vec<u8> {
        let string = Self::string(i, body);
        let blank = || stock::blank_signature(&self.keys[i], b"", &string);
        self.signers.get(i).map_or_else(blank, |signer| signer.sign(b"", &string))
    }

    /// SignedBy. All keys but the last pass the test on listed keys.
    fn signed_by(&self, body: &[u8], i: usize, signature: &[u8]) -> bool {
        i < self.signers.len() && stock::verifies(&self.keys[i], b"", &Self::string(i, body), signature)
    }

    /// encodeList.
    fn encode(n: usize, held: &[(usize, Vec<u8>)]) -> Vec<u8> {
        let byte = |k| (0..8).filter(|b| held.iter().any(|x| x.0 == 8 * k + b)).map(|b| 1u8 << b).sum::<u8>();
        let head = (n as u16).to_be_bytes().into_iter().chain((0..n.div_ceil(8)).map(byte));
        head.chain(held.iter().flat_map(|x| x.1.clone())).collect()
    }

    /// chunk.
    fn chunk(n: usize, j: usize, list: &[u8]) -> Vec<u8> {
        list.iter().skip(2 + n.div_ceil(8) + SIGNATURE * j).take(SIGNATURE).copied().collect()
    }

    /// Signs: some set of count members, with the chunks as their signatures, encodes to the list, and all stand.
    fn signs(&self, body: &[u8], count: usize, list: &[u8]) -> bool {
        let n = self.keys.len();
        (0..1usize << n).filter(|set| set.count_ones() as usize == count).any(|set| {
            let who = (0..n).filter(|i| set >> i & 1 == 1).enumerate();
            let held = Vec::from_iter(who.map(|(j, i)| (i, Self::chunk(n, j, list))));
            let listed = held.iter().all(|x| x.1.len() == SIGNATURE) && Self::encode(n, &held) == list;
            listed && held.iter().all(|x| self.signed_by(body, x.0, &x.1))
        })
    }

    /// Signs for a large committee. Only the set that the bitmap names can encode to the list.
    fn signs_named(&self, body: &[u8], count: usize, list: &[u8]) -> bool {
        let n = self.keys.len();
        let who = (0..n).filter(|i| list.get(2 + i / 8).is_some_and(|byte| byte >> (i % 8) & 1 == 1));
        let held = Vec::from_iter(who.enumerate().map(|(j, i)| (i, Self::chunk(n, j, list))));
        let listed = held.iter().all(|x| x.1.len() == SIGNATURE) && Self::encode(n, &held) == list;
        held.len() == count && listed && held.iter().all(|x| self.signed_by(body, x.0, &x.1))
    }

    /// A random set of count members without the last, with its signatures.
    fn signed(&self, body: &[u8], count: usize) -> Vec<(usize, Vec<u8>)> {
        let mut who = Vec::from_iter(0..self.signers.len());
        who.sort_by_key(|&i| number("order", (count * 1_024 + i) as u64));
        who.truncate(count);
        who.sort();
        who.into_iter().map(|i| (i, self.sign(i, body))).collect()
    }

    /// For each set of members its list on this body, and forms with a changed bit in the head, in a signature or at
    /// the end, with two signatures in turn, with another size, cut and longer.
    fn lists(&self, body: &[u8]) -> Vec<Vec<u8>> {
        let n = self.keys.len();
        let signed = Vec::from_iter((0..n).map(|i| (i, self.sign(i, body))));
        let forms = |set: usize| {
            let mut held = Vec::from_iter(signed.iter().filter(|x| set >> x.0 & 1 == 1).cloned());
            let list = Self::encode(n, &held);
            let flip = |at: usize| {
                let mut out = list.clone();
                out[at] ^= 1 << (set % 8);
                out
            };
            let (last, at, wider) =
                (list.len() - 1, number("place", set as u64) % list.len(), Self::encode(n + 1, &held));
            held.reverse();
            let (turned, cut) = (Self::encode(n, &held), list[..last].to_vec());
            [flip(1), flip(2), flip(at), flip(last), turned, wider, cut, [&list, &[0][..]].concat(), list]
        };
        (0..1 << n).flat_map(forms).chain([vec![], vec![0], vec![0, n as u8]]).collect()
    }
}

fn bodies() -> [Vec<u8>; 3] {
    [vec![], b"body".to_vec(), fixed::<64>("body", 0).repeat(2_000)]
}

/// Refine.ChainLocked.KeysAre, verify: true just if the signature is that of the named member on the body.
#[test]
fn law_keys_are_verify() {
    let term = Term::new(5);
    let mut passed = 0;
    // The second turn meets the memory of signatures that passed.
    for (_, i, signed) in
        (0..2).flat_map(|turn| (0..5).flat_map(move |i| bodies().map(|body| (turn, i, body))))
    {
        let signature = term.sign(i, &signed);
        let mut flipped = signature.clone();
        flipped[number("place", i as u64) % SIGNATURE] ^= 4;
        let longer = [&signature, &[0][..]].concat();
        for given in [&signature[..], &flipped, &signature[1..], &longer, &[]] {
            for (m, body) in [0, 1, 2, 3, 4, 5, 255, 1 << 16, u32::MAX as usize]
                .into_iter()
                .zip(bodies().iter().cycle())
                .chain([(i, &signed)])
                .chain((0..5).map(|m| (m, &signed)))
            {
                let verdict = Keys::verify(&term.party, m, body, given);
                assert_eq!(verdict, term.signed_by(body, m, given), "{i} {m}");
                passed += usize::from(verdict);
            }
        }
    }
    assert!(passed >= 2 * 4 * 3 * 2);
}

/// The same clause in the largest committee, on each signature at its own member and at six others.
#[test]
fn law_keys_are_verify_large() {
    let (term, places) = (Term::new(1_024), [0, 8, 255, 256, 1_022, 1_023, 1_024]);
    for (i, body) in places[..6].iter().zip(bodies().iter().cycle()) {
        let signature = term.sign(*i, body);
        for m in places {
            let verdict = Keys::verify(&term.party, m, body, &signature);
            assert_eq!(
                (verdict, verdict),
                (term.signed_by(body, m, &signature), m == *i && m < 1_023),
                "{i} {m}"
            );
        }
    }
}

/// Refine.ChainLocked.KeysAre, list: the list of the lowest quorum among the places that hold a signature, or none.
#[test]
fn law_keys_are_list() {
    for n in [1, 2, 4, 5, 7, 8, 9, 10, 128, 256, 1_024] {
        let party = parties::<Plain, _>(&mut test_rng(), b"laws", n as u32).0.verifier;
        for set in 0..1u64 << if n > 128 { 5 } else { n.min(10) } {
            let holds = |i: usize| {
                if n > 10 {
                    number("held", set << 10 | i as u64) % 16 < 8 + set as usize % 9
                } else {
                    set >> i & 1 == 1
                }
            };
            let held = Vec::from_iter((0..n).filter(|&i| holds(i)).map(|i| (i, vec![i as u8; SIGNATURE])));
            let places =
                (0..n).map(|i| holds(i).then(|| Signature::new(vec![i as u8; SIGNATURE].into()).unwrap()));
            let quorum = n - (n - 1) / 3;
            let due = (quorum <= held.len()).then(|| Term::encode(n, &held[..quorum]));
            assert_eq!(
                party.list(&Vec::from_iter(places)).map(|list| list.bytes().to_vec()),
                due,
                "{n} {set}"
            );
        }
    }
}

/// Refine.ChainLocked.ChecksAre, count: true just if the bytes are a list of valid signatures of exactly count members.
#[test]
fn law_checks_are_count() {
    let (term, mut passed) = (Term::new(5), 0);
    for (list, body) in term.lists(b"body").iter().flat_map(|list| [(list, &b"body"[..]), (list, b"other")]) {
        for count in [0, 1, 2, 3, 4, 5, 6, 1 << 32, usize::MAX] {
            let verdict = Spread(&term.party, &Sequential).count(body, count, list);
            assert_eq!(verdict, term.signs(body, count, list), "{count}");
            passed += usize::from(verdict);
        }
    }
    assert!(passed >= 16);
}

/// Refine.ChainLocked.ChecksAre, quorum: the same for a quorum, on each value of the type List.
#[test]
fn law_checks_are_quorum() {
    for (n, quorum) in [(4, 3), (5, 4), (7, 5)] {
        let (term, mut passed) = (Term::new(n), 0);
        for list in term.lists(b"body").into_iter().filter_map(|list| List::new(list.into())) {
            for body in [&b"body"[..], b"other"] {
                let verdict = Spread(&term.party, &Sequential).quorum(body, &list);
                assert_eq!(verdict, term.signs(body, quorum, list.bytes()));
                passed += usize::from(verdict);
            }
        }
        assert!(passed > 0);
    }
}

/// Refine.ChainLocked.ChecksAre, each: true just if signature j of the list is that of member who[j] on bodies[j].
#[test]
fn law_checks_are_each() {
    let (term, mut passed) = (Term::new(5), 0);
    let body = |i: usize| vec![i as u8; i];
    for k in 0..400u64 {
        let signers = [0, 1, 2, 3].map(|j| number("signer", 4 * k + j) % 5);
        let held = Vec::from_iter((0..4).map(|j| (j, term.sign(signers[j], &body(j)))));
        let list = List::new(Bytes::from(Term::encode(5, &held))).unwrap();
        let (mut who, mut bodies) =
            (signers[..k as usize % 5].to_vec(), Vec::from_iter((0..k as usize % 5).map(body)));
        match (k / 5 % 4, who.len()) {
            (1, 1..) => {
                who[number("at", k) % bodies.len()] = [0, 1, 4, 5, u32::MAX as usize][number("who", k) % 5]
            }
            (2, 1..) => bodies[number("at", k) % who.len()].push(0),
            (3, _) => who.reverse(),
            _ => {}
        }
        let verdict = Spread(&term.party, &Sequential).each(&who, &bodies, &list);
        let due =
            (0..who.len()).all(|j| term.signed_by(&bodies[j], who[j], &Term::chunk(5, j, list.bytes())));
        assert_eq!(verdict, due, "{k}");
        passed += usize::from(verdict && who.len() == 4);
    }
    assert!(passed > 0);
}

/// Refine.ChainLocked.ChecksAre, all three clauses in larger committees, on a body of 2,000 bytes, in turn and on four threads: lists of
/// random sets, whole and with one false signature, at each place in the small committees and at five places in the others.
#[test]
fn law_checks_are_large() {
    let threads = Rayon::new(NonZeroUsize::new(4).unwrap()).unwrap();
    let (body, other) = (&vec![7; 2_000], &[&[7; 1_999][..], &[8]].concat());
    for n in [9, 17, 128, 260] {
        let (term, quorum) = (Term::new(n), n - (n - 1) / 3);
        let checks: [&dyn Checks; 2] = [&Spread(&term.party, &Sequential), &Spread(&term.party, &threads)];
        for count in [1, n / 2, quorum, n - 1].into_iter().filter(|&count| n < 100 || count >= quorum) {
            let held = term.signed(body, count);
            let places = if n < 100 { Vec::from_iter(0..count) } else { vec![0, 5, 8, count / 2, count - 1] };
            for place in places.into_iter().map(Some).chain([None]) {
                let mut held = held.clone();
                place.into_iter().for_each(|j| held[j].1[number("place", j as u64) % SIGNATURE] ^= 1);
                let (bytes, who) = (Term::encode(n, &held), Vec::from_iter(held.iter().map(|x| x.0)));
                let due = term.signs_named(body, count, &bytes);
                assert_eq!(due, place.is_none());
                for check in checks {
                    assert_eq!(check.count(body, count, &bytes), due, "{n} {count} {place:?}");
                    assert!(!check.count(other, count, &bytes) && !check.count(body, count + 1, &bytes));
                    let Some(list) = List::new(bytes.clone().into()) else { continue };
                    assert_eq!(check.quorum(body, &list), due && count == quorum, "{n} {count} {place:?}");
                    assert_eq!(
                        check.each(&who, &vec![body.clone(); count], &list),
                        due,
                        "{n} {count} {place:?}"
                    );
                }
            }
        }
    }
}

/// The clause each on a list whose head names another size than the committee has: the places are those of the committee.
#[test]
fn law_checks_are_each_size() {
    let term = Term::new(9);
    let held = term.signed(b"body", 6);
    let (who, bodies) = (Vec::from_iter(held.iter().map(|x| x.0)), vec![b"body".to_vec(); 6]);
    let places = Vec::from_iter(held.into_iter().enumerate().map(|(j, x)| (j, x.1)));
    let list = List::new(Term::encode(8, &places).into()).unwrap();
    let due = (0..5).all(|j| term.signed_by(&bodies[j], who[j], &Term::chunk(9, j, list.bytes())));
    assert_eq!((Spread(&term.party, &Sequential).each(&who[..5], &bodies[..5], &list), due), (false, false));
}

/// A clock that moves at each reading, and a count of retirements.
#[derive(Default)]
struct Ticks(AtomicU64, AtomicU64);

impl Rule for Ticks {
    fn locked(&self, _: &[u8]) -> bool {
        true
    }

    fn stalled(&self, _: u64) {
        self.1.fetch_add(1, SeqCst);
    }

    fn now(&self) -> Duration {
        Duration::from_secs(self.0.fetch_add(1, SeqCst))
    }

    fn patience(&self) -> Duration {
        Duration::from_secs(3)
    }
}

/// A channel on which nothing comes.
#[derive(Debug)]
struct Quiet;

impl Receiver for Quiet {
    type Error = std::io::Error;
    type PublicKey = ed25519::PublicKey;

    async fn recv(&mut self) -> Result<Message<Self::PublicKey>, Self::Error> {
        std::future::pending().await
    }

    fn capacity(&self) -> NonZeroUsize {
        NonZeroUsize::MIN
    }
}

fn locks(epoch: u64, views: usize, rule: Arc<dyn Rule>, outbox: Option<Outbox>) -> Locks {
    let session = Dealt::new(4, &[5; 48], epoch, views, &[1; 32], |_, _| ()).session(None);
    Locks::new(Arc::new(session), &[5; 48], epoch, rule, outbox, [3; 32].into()).unwrap()
}

fn handed(inbox: Inbox) -> Vec<Vec<u8>> {
    let me = Term::new(4).party.voters().participants()[0].clone();
    let mut formed = Deliver::new(Quiet, me, inbox);
    std::iter::from_fn(|| Some(formed.recv().now_or_never()?.unwrap().1.as_ref().to_vec())).collect()
}

/// Refine.ChainLocked.host: fault sets the mark alone, and opened, open and settle are the calls of Notes, where settle
/// passes the one reading of the clock and the others do not read it. All notes are compared after each call.
#[test]
fn law_host_notes() {
    static MARK: AtomicBool = AtomicBool::new(false);
    let ticks = Arc::<Ticks>::default();
    let (locks, mut notes) = (locks(7, 1, ticks.clone(), None), Notes::new());
    let (setting, host) = (&locks.scope.session.setting, &mut Live(&locks, &MARK));
    let shown = |known: Option<Known>| known.map(|known| (known.message, known.head));
    for k in 0..4_000 {
        let base = [0, 250, 1 << 32, (1 << 61) - 30][k as usize / 1_000];
        let (view, now) = (base + k % 1_000 / 50 + number("view", k) as u64 % 5, ticks.now());
        let (message, head) = (k.to_le_bytes().to_vec(), vec![0; setting.claim_len()]);
        let known = Known { opened: Claim::read(setting, &message, &head).unwrap().accept(), message, head };
        let (call, next) = (number("call", k) % 8, now + Duration::from_secs(1));
        match call {
            0 => (host.settle(view), notes.settle(view, next)).0,
            1 => host.fault(),
            2..4 => (host.open(view, known.clone()), notes.open(view, known)).0,
            4..6 => assert_eq!(shown(host.opened(view)), shown(notes.opened(view))),
            _ => {
                let vote = |notes: &mut Notes| notes.votes_in(4, 1, view, call == 6, now, ticks.patience());
                assert_eq!(vote(&mut locks.notes.lock()), vote(&mut notes));
            }
        }
        assert_eq!(ticks.0.load(SeqCst), next.as_secs() + u64::from(call == 0));
        assert_eq!((MARK.swap(false, SeqCst), ticks.1.load(SeqCst)), (call == 1, 0));
        assert!(locks.notes.lock().shown() == notes.shown(), "{k}");
    }
}

/// Refine.ChainLocked.host: put hands each message over, in order, after the epoch as a varint if a multiplexer stands
/// above the channel, and leaves the mark, the notes and the clock alone.
#[test]
fn law_host_put() {
    static MARK: AtomicBool = AtomicBool::new(false);
    let messages = [vec![], vec![0], vec![9; 70_000], vec![0]];
    let epochs: [(u64, &[u8]); 4] =
        [(0, &[0]), (127, &[127]), (128, &[128, 1]), (1 << 21, &[128, 128, 128, 1])];
    for ((epoch, varint), multiplexed) in epochs.into_iter().flat_map(|epoch| [(epoch, false), (epoch, true)])
    {
        let ((outbox, inbox), ticks) = (Outbox::new(multiplexed), Arc::<Ticks>::default());
        let locks = locks(epoch, 1, ticks.clone(), Some(outbox));
        locks.notes.lock().settle(3, Duration::ZERO);
        let notes = locks.notes.lock().shown();
        messages.iter().for_each(|message| Live(&locks, &MARK).put(message));
        let due = messages.iter().map(|message| [if multiplexed { varint } else { &[] }, message].concat());
        assert_eq!(handed(inbox), Vec::from_iter(due));
        assert!(!MARK.load(SeqCst) && ticks.0.load(SeqCst) + ticks.1.load(SeqCst) == 0);
        assert!(locks.notes.lock().shown() == notes);
    }
}

/// Counts what the holder of votes puts.
struct Puts(usize);

impl Host for Puts {
    fn put(&mut self, _: &[u8]) {
        self.0 += 1;
    }

    fn fault(&mut self) {}

    fn opened(&mut self, _: u64) -> Option<Known> {
        None
    }

    fn open(&mut self, _: u64, _: Known) {}

    fn settle(&mut self, _: u64) {}
}

/// Refine.ChainLocked.host: the holder of votes of a node with no outbox does not call put, where that of a node
/// with an outbox does.
#[test]
fn law_host_put_needs_outbox() {
    let party = Term::new(4).party;
    let signature = || Signature::new(vec![1; SIGNATURE].into()).unwrap();
    let list = Certificate::List(
        party.list(&[Some(signature()), Some(signature()), Some(signature()), None]).unwrap(),
    );
    for outbox in [None, Some(Outbox::new(false).0)] {
        let (forms, mut puts) = (outbox.is_some(), Puts(0));
        let locks = locks(7, 1, Arc::<Always>::default(), outbox);
        for k in 0..2_000 {
            let payload = vec![number("block", k) as u8 % 2; 48];
            let p = Proposal { epoch: 7, view: k / 50 + number("view", k) as u64 % 3, parent: 0, payload };
            let (state, finalize) = (&mut *locks.state.lock(), number("kind", k).is_multiple_of(4));
            let votes = [(number("voter", k) % 4, Held::Plain(signature()))];
            match number("call", k) % 16 {
                0 => locks.scope.passed(state, &party, &mut puts, &p, b"head", finalize, &list, None),
                1 => state.again(&mut puts),
                _ => drop(locks.scope.hold(state, &party, &mut puts, &p, b"head", finalize, &votes)),
            }
        }
        assert_eq!(puts.0 > 0, forms);
    }
}
