//! Refusing paths for the check of constant time, shared by the examples ct-refusals of three crates. The variable PART
//! of the form k/n, with k from 0, runs each n-th case from number k on, so that n runs cover all cases. ONLY names one
//! section: keys, faults or sessions.
#![allow(dead_code, clippy::result_large_err)]
use crate::common::world::ids;
use crate::krate::{Abort, Committed, Flagged, Opened, Parties, Process, Refined, Revealed, Signer};
use crate::steps::*;
use harness::Meter;
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

thread_local! {
    static CASE: Cell<usize> = const { Cell::new(0) };
}
/// Whether the next case belongs to this run.
pub fn mine() -> bool {
    let part = std::env::var("PART").unwrap_or("0/1".into());
    let (k, n) = part.split_once('/').expect("k/n");
    let (k, n): (usize, usize) = (k.parse().expect("k"), n.parse().expect("n"));
    assert!(k < n, "k counts from 0");
    CASE.replace(CASE.get() + 1) % n == k
}
/// Runs the three sections.
pub fn sections(keys: fn(), faults: fn(), sessions: fn()) {
    let all = [("keys", keys), ("faults", faults), ("sessions", sessions)];
    let only = std::env::var("ONLY").ok();
    assert!(only.iter().all(|x| all.iter().any(|y| x == y.0)), "a section");
    all.iter().filter(|y| only.iter().all(|x| x == y.0)).for_each(|y| y.1());
}
/// The ends that the cases of one kind have met, with their counts.
#[derive(Default)]
pub struct Ends(BTreeMap<String, usize>);
impl Ends {
    pub fn add<T, E: std::fmt::Debug>(&mut self, end: Result<T, E>) {
        let name = end.map_or_else(|e| format!("{e:?}"), |_| "passed".into());
        *self.0.entry(name.split('[').next().unwrap_or("").replace('"', "")).or_default() += 1;
    }
    pub fn print(&self, what: &str) {
        println!("{what}: {:?}", self.0);
    }
}
/// The string with one bit changed at this eighth of its length, or in its last byte.
pub fn at_eighth(b: &[u8], eighth: usize) -> Vec<u8> {
    flipped(b, (b.len() * eighth / 8).min(b.len() - 1))
}
/// A copy that counts as public, such as the seed of a cheater.
pub fn public<const N: usize>(x: [u8; N]) -> [u8; N] {
    ct::open_slice(&x);
    x
}

/// Signs a changed body as a cheater would. It gets the messages that the party has received and sent, and whether
/// the body leaves the party.
pub type Sign = Rc<dyn Fn(&[Vec<u8>], &[Vec<u8>], bool, &[u8]) -> Option<Vec<u8>>>;
const SIGNATURE: usize = 4627;

/// Key generation with one bit changed in one message to or from a party, for each message and several places, and
/// again under the signature of a cheater where sign gives one. A whole run must meet the end that only such a
/// signature brings.
pub fn altered<T>(
    what: &str,
    n: usize,
    party: usize,
    (sign, must): (Sign, &str),
    run: impl Fn(&mut Meter) -> Result<T, String>,
) {
    let seen: Rc<RefCell<Vec<(bool, usize)>>> = Rc::default();
    let (mut meter, list) = (Meter::new(n), seen.clone());
    meter.tamper(move |hop, b| {
        if hop.party == party && !b.is_empty() {
            list.borrow_mut().push((hop.from_party, b.len()));
        }
        Some(b)
    });
    run(&mut meter).map(drop).expect("an honest run");
    let mut ends = Ends::default();
    for (number, &(from, len)) in seen.borrow().iter().enumerate() {
        let plain: &[usize] = if from { &[8] } else { &[2, 5, 7, 8] };
        let signed: &[usize] = if len > SIGNATURE { &[1, 4, 6, 8] } else { &[] };
        for (again, &place) in plain.iter().map(|x| (false, x)).chain(signed.iter().map(|x| (true, x))) {
            let empty = vec![Vec::new(); number + 1];
            if again && !signs(&sign, &seen.borrow()[..number], from, &empty) || !mine() {
                continue;
            }
            let (mut meter, sign, mut count) = (Meter::new(n), sign.clone(), 0);
            let (mut got, mut sent) = (Vec::new(), Vec::new());
            meter.tamper(move |hop, mut b| {
                if hop.party != party || b.is_empty() {
                    return Some(b);
                }
                if count == number && again {
                    let body = at_eighth(&b[..b.len() - SIGNATURE], place);
                    b = sign(&got, &sent, from, &body).expect("a signature");
                } else if count == number {
                    b = at_eighth(&b, place);
                }
                count += 1;
                if hop.from_party { &mut sent } else { &mut got }.push(b.clone());
                Some(b)
            });
            let end = run(&mut meter);
            assert!(end.is_err(), "{what} {number} {place}");
            ends.add(end);
        }
    }
    ends.print(what);
    assert!(std::env::var("PART").is_ok() || must.is_empty() || ends.0.contains_key(must), "{what}");
}
/// Whether a cheater signs the message after these ones. An empty body asks this alone.
fn signs(sign: &Sign, before: &[(bool, usize)], from: bool, empty: &[Vec<u8>]) -> bool {
    let got = before.iter().filter(|x| !x.0).count();
    sign(&empty[..got], &empty[..before.len() - got], from, &[]).is_some()
}
/// No message is signed again.
pub fn unsigned() -> (Sign, &'static str) {
    (Rc::new(|_, _, _, _| None), "")
}
/// Each entry of the rounds 1 to 7 is signed again.
pub fn entries(entry: impl Fn(&[Vec<u8>], &[u8]) -> Vec<u8> + 'static) -> Sign {
    Rc::new(move |got, _, from, body| {
        (from && got.len() < 7).then(|| if body.is_empty() { Vec::new() } else { entry(got, body) })
    })
}
/// The ask and the parcel are signed again.
pub fn deals(
    ask: impl Fn(&[u8]) -> Vec<u8> + 'static,
    parcel: impl Fn(&[u8], &[u8]) -> Vec<u8> + 'static,
) -> Sign {
    Rc::new(move |_, sent, from, body| {
        Some(match (body.is_empty(), from) {
            (true, _) => Vec::new(),
            (false, true) => ask(body),
            (false, false) => parcel(&sent[0], body),
        })
    })
}
/// A load on stored bytes with one bit changed, at each eighth.
pub fn stores<T>(what: &str, stored: &[u8], load: impl Fn(&[u8]) -> Result<T, Abort>) {
    let mut ends = Ends::default();
    for place in (0..9).filter(|_| mine()) {
        let end = load(&at_eighth(stored, place));
        assert!(end.is_err(), "{what} {place}");
        ends.add(end);
    }
    ends.print(what);
}
/// A call under each of these faults.
pub fn faults<T, E: std::fmt::Debug>(what: &str, numbers: &[u64], call: impl Fn(u64) -> Result<T, E>) {
    let mut ends = Ends::default();
    for &number in numbers.iter().filter(|_| mine()) {
        let end = call(number);
        assert!(end.is_err(), "{what} {number}");
        ends.add(end);
    }
    ends.print(what);
}

/// One step of all signers. What leaves a party is public.
fn shown<A, B>(d: &mut Desk, from: Vec<A>, r: &[Vec<u8>], step: One<A, B>) -> (Vec<B>, Vec<Vec<u8>>) {
    let next = each(d, from, r, step);
    next.1.iter().for_each(|m| ct::open_slice(m));
    next
}
type Before<A> = fn(&mut Desk) -> Step<A>;
type One<A, B> = fn(&mut Desk, usize, A, &[u8]) -> Next<B, A>;
fn to_open(d: &mut Desk) -> Step<Committed> {
    let (states, session, replies) = commits(d);
    replies.iter().for_each(|m| ct::open_slice(m));
    let (session, requests) = session.committed(&d.c, &replies).expect("requests");
    (states, session, requests)
}
fn to_refine(d: &mut Desk) -> Step<Opened> {
    let (states, session, requests) = to_open(d);
    let (states, replies) = shown(d, states, &requests, open_one);
    let (session, requests) = session.opened(&d.c, &replies).expect("requests");
    (states, session, requests)
}
fn to_reveal(d: &mut Desk) -> Step<Refined> {
    loop {
        let (states, session, requests) = to_refine(d);
        let (states, replies) = shown(d, states, &requests, refine_one);
        let session = session.refined(&d.c, &replies).expect("a session");
        if session.in_play() > 0 {
            let (session, requests) = session.reveal(&d.c, b"", b"m").expect("requests");
            return (states, session, requests);
        }
    }
}
fn to_sign(d: &mut Desk) -> Step<Revealed> {
    let (states, session, requests) = to_reveal(d);
    let (states, replies) = shown(d, states, &requests, reveal_one);
    let (session, requests) = session.revealed(&d.c, &replies).expect("requests");
    (states, session, requests)
}
fn to_respond(d: &mut Desk) -> Step<Flagged> {
    loop {
        let (states, session, requests) = to_sign(d);
        let (states, replies) = shown(d, states, &requests, sign_one);
        let session = session.flagged(&d.c, &replies).expect("a session");
        if let Some((session, requests)) = session.ask(&d.c) {
            return (states, session, requests);
        }
    }
}

/// What a crate gives for faults: changes of a key in memory, one that makes a mask short, one that makes the response
/// to an attempt too wide, and whether a new set meets the range test.
pub struct Faults<'a> {
    pub keys: &'a [&'a dyn Fn(&mut Signer)],
    pub short_mask: Option<fn(&mut Signer)>,
    pub wide: Option<fn(&mut Flagged, usize)>,
    pub range: bool,
}
#[derive(Clone, Copy)]
enum Case {
    Bit(usize),
    Cut,
    Longer,
    Key(usize),
    Set,
    At(usize),
    Past,
    Twice,
    Short,
}
/// One step on changed requests, struck keys and a struck set. Each signer of a session serves one case.
fn step<A, B>(
    d: &mut Desk,
    what: &str,
    (before, one): (Before<A>, One<A, B>),
    reset: Option<fn(&mut A, Parties, Parties)>,
    more: &[Case],
    faults: &Faults,
) {
    let mut cases: Vec<Case> = (0..9).map(Case::Bit).chain([Case::Cut, Case::Longer]).collect();
    cases.extend((0..faults.keys.len()).map(Case::Key).chain(reset.map(|_| Case::Set)).chain(more.to_vec()));
    let mut ends = Ends::default();
    for some in cases.chunks(d.t()).filter(|_| mine()) {
        let (states, _, requests) = before(d);
        for (l, (mut state, &case)) in states.into_iter().zip(some).enumerate() {
            let (r, mut sound) = (&requests[l], None);
            let request = match case {
                Case::Bit(place) => at_eighth(r, place),
                Case::Cut => r[..r.len() - 1].to_vec(),
                Case::Longer => [r, &[0][..]].concat(),
                Case::At(at) => flipped(r, at),
                Case::Past => [&r[..HEAD], &[3, 0]].concat(),
                Case::Twice => [r, &r[HEAD..HEAD + 2]].concat(),
                _ => r.clone(),
            };
            match case {
                Case::Key(x) => sound = Some(twin(d, l, faults.keys[x])),
                Case::Short => sound = Some(twin(d, l, &faults.short_mask.expect("a play"))),
                Case::Set => reset.expect("a play")(&mut state, d.set, d.set ^ 3),
                _ => (),
            }
            let end = one(d, l, state, &request).map(|x| ct::open_slice(&x.1)).map_err(why);
            match case {
                Case::Key(_) | Case::Set => assert_eq!(end, Err(Why::Ended(Abort::Fault)), "{what}"),
                Case::Short => assert_eq!(end, Err(NOBODY)),
                _ => (),
            }
            ends.add(end);
            if let Some(p) = sound {
                d.nodes[l].p = p;
            }
        }
    }
    ends.print(what);
}
/// Puts a process on a key that a fault has struck at the seat of a signer, and gives the sound one.
fn twin(d: &mut Desk, place: usize, fault: &dyn Fn(&mut Signer)) -> Process {
    let i = ids(d.set)[place];
    let mut s = d.signer(i);
    fault(&mut s);
    let mut p = Process::new(&[i as u8; 32], &[place as u8 + 1; 32]);
    p.admit(&LEAD);
    assert!(p.take_up(s, DATE));
    std::mem::replace(&mut d.nodes[place].p, p)
}
/// The five steps after Commit on a desk where a response costs nothing, a false tag at Sign, a wait, and tests on
/// nonces, rests and responses that fail.
pub fn sessions(at: (u8, Parties), tags: bool, faults: &Faults) {
    use crate::plays::{fail_fine, narrow, strike_kept};
    use crate::plays::{reset_flagged, reset_opened, reset_refined, reset_revealed};
    let (d, name) = (&mut Desk::sized(at, 0, 60, (3, 0, 16)), |x| format!("{} {x}", at.0));
    let more = [Case::At(HEAD), Case::At(HEAD + 64), Case::At(d.list()), Case::At(d.list() + 64)];
    step(d, &name("Open"), (to_open, open_one), None, &more, faults);
    step(d, &name("Refine"), (to_refine, refine_one), Some(reset_opened), &[], faults);
    step(d, &name("Reveal"), (to_reveal, reveal_one), Some(reset_refined), &[], faults);
    step(d, &name("Sign"), (to_sign, sign_one), Some(reset_revealed), &[], faults);
    let mut more = vec![Case::Past, Case::Twice];
    more.extend(faults.short_mask.map(|_| Case::Short));
    step(d, &name("Respond"), (to_respond, respond_one), Some(reset_flagged), &more, faults);
    if tags && mine() {
        let (mut states, _, r) = to_sign(d);
        assert_eq!(at_sign(d, states.remove(0), &at_eighth(&r[0], 8)), Err(NOBODY), "a false tag");
    }
    if mine() {
        let d = &mut Desk::sized(at, 0, 61, (3, 16, 16));
        let (mut states, _, r) = to_respond(d);
        let long = [&r[0][..HEAD], &[0, 0, 1, 0]].concat();
        assert!(matches!(at_respond(d, states.remove(0), &long), Err(Why::Wait(_))), "a wait");
    }
    if mine() {
        drop(to_refine(d));
        let (mut states, _, r) = to_open(d);
        strike_kept(&mut d.nodes[0].p, 3, 1);
        assert_eq!(at_open(d, states.remove(0), &r[0]), Err(Why::Ended(Abort::Fault)), "a kept share");
        strike_kept(&mut d.nodes[0].p, 3, 1);
    }
    if let Some(wide) = faults.wide.filter(|_| mine()) {
        let (mut states, _, r) = to_respond(d);
        wide(&mut states[0], r[0][HEAD].into());
        assert_eq!(at_respond(d, states.remove(0), &r[0]).expect("a reply")[ECHO..], [0], "too wide");
    }
    if mine() {
        d.change_first(fail_fine);
        let (mut states, _, r) = to_refine(d);
        assert_eq!(at_refine(d, states.remove(0), &r[0]).expect("a reply")[ECHO..], [0], "none kept");
        d.change_first(crate::no_nonce);
        let (r, fresh) = (d.c.begin(d.set, &[1; 32]).expect("requests").1, d.seeds.get("fresh", 0, 0));
        assert_eq!(d.nodes[0].p.commit(&LEAD, &fresh, &r[0]).err(), Some(Abort::Nobody), "no nonce");
    }
    if faults.range && mine() {
        d.change_first(|g| narrow(g, 1));
        let (mut states, _, r) = to_open(d);
        assert_eq!(at_open(d, states.remove(0), &r[0]), Err(Why::Ended(Abort::Fault)), "out of range");
    }
}
