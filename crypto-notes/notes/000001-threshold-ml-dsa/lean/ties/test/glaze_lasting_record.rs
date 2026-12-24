//! Writes runs of glaze-lasting-levers or glaze-lasting, call by call, for GlazeLastingRun.lean.
//! glaze-lasting-run.sh copies it into the tests of a crate for one run, with the crate's name and the lines marked for it.
#[allow(dead_code)]
mod common;
use common::keys::{Signing, Source};
use glaze_joined::form::Form as Kind;
use glaze_joined::keys::{Group, Key};
use glaze_lasting_levers::class::Class; // levers
use glaze_lasting_levers::coordinator::{self, Block};
use glaze_lasting_levers::error::Abort;
use glaze_lasting_levers::member::Member;
use glaze_lasting_levers::params::{COLUMNS, Form};
use glaze_lasting_levers::pool::Levers; // levers
use glaze_lasting_levers::pool::Request;
use glaze_lasting_levers::setup;
use glaze_lasting_levers::sign::{Approval, Signer, Step};
use glaze_lasting_levers::store::{self, Loaded, Write};
use glaze_lasting_levers::zq;
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Plain;
use std::fmt::Write as _;
use std::sync::Arc;

const FORM: Form = Form::SAMPLES; // levers
const FORM: Form = Form::LATE; // lasting
const DESIGN: u8 = 1; // levers
const DESIGN: u8 = 0; // lasting
const MESSAGE: &[u8] = b"a message";
type Each = Vec<Vec<u8>>;

fn line(out: &mut String, name: &str, bytes: &[u8]) {
    let hex: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
    writeln!(out, "{name} = {hex}").unwrap();
}
fn words(x: impl IntoIterator<Item = i64>) -> Vec<u8> {
    x.into_iter().flat_map(i64::to_le_bytes).collect()
}
fn strings(x: &[Vec<u8>]) -> Vec<u8> {
    x.iter().flat_map(|s| [&(s.len() as u32).to_le_bytes()[..], s].concat()).collect()
}
/// A result as bytes: 0 and the value, or 1 and the name of the refusal.
fn told(r: &Result<Vec<u8>, Abort>) -> Vec<u8> {
    match r {
        Ok(v) => [&[0][..], v].concat(),
        Err(why) => [&[1][..], format!("{why:?}").as_bytes()].concat(),
    }
}
fn some(x: &Option<Vec<u8>>) -> Vec<u8> {
    x.as_ref().map_or(vec![1], |v| [&[0][..], v].concat())
}
/// One call: its name, its two inputs and what it gave.
fn note(out: &mut String, call: &str, inputs: [&[u8]; 2], result: &[u8]) {
    line(out, "call", call.as_bytes());
    line(out, call, inputs[0]);
    line(out, &format!("{call} more"), inputs[1]);
    line(out, &format!("{call} gives"), result);
}

/// A run: row, listed set, blocks, groups, class (in glaze-lasting, 1 for a tossed key), tree, ahead, and the false tag: 0 is in the store at a load, and 1 (long)
/// and 2 (joined) are put into the loaded store before Prove.
#[derive(Clone, Copy)]
struct Case([usize; 8]);

struct Party {
    member: Member,
    store: Vec<u8>,
    marks: Vec<u8>,
    loaded: Option<Loaded>,
    owed: Option<Write>,
    signer: Signer,
    out: String,
    /// The record ends where the party cheats.
    cheats: bool,
}

impl Party {
    fn owe(&mut self, write: Write) -> Vec<u8> {
        self.marks = write.bytes().to_vec();
        self.owed = Some(write);
        self.marks.clone()
    }
    fn call(&mut self, call: &str, msg: &[u8], more: &[u8], request: &Request) -> Result<Vec<u8>, Abort> {
        let (s, fresh) = (&mut self.signer, <&[u8; 32]>::try_from(more).unwrap_or(&[0; 32]));
        let loaded = self.loaded.as_mut().expect("a load");
        let r = match call {
            "start" => {
                let count = u64::from_le_bytes(more[64..].try_into().unwrap());
                s.start(loaded, request, msg, count, more[..64].try_into().unwrap())
            }
            "round" => s.round(loaded, msg).map(|step| match step {
                Step::Send(m) => [&[0][..], &m].concat(),
                Step::Write(w) => [&[1][..], &self.owe(w)].concat(),
                Step::Ready => vec![2],
            }),
            "written" => loaded.written(self.owed.take().expect("a write")).map(|()| Vec::new()),
            "resume" => s.resume(loaded),
            "commit" => s.commit(loaded, msg, fresh),
            "reveal" => {
                let (key, set) = (s.key().group, s.key().set.clone());
                s.reveal(loaded, msg, &Approval { key: &key, set: &set, message: more })
            }
            "score" => s.score(loaded, msg, fresh),
            "prove" => s.prove(loaded, msg, fresh),
            "weigh" => s.weigh(loaded, msg),
            "fix" => s.fix(loaded, msg, fresh), // lasting
            "toss" => s.call(loaded, msg), // lasting
            "open" => s.open(loaded, msg), // lasting
            "answer" => s.answer(loaded, msg).map(|w| self.owe(w)),
            "retire" => s.retire(msg[0] as usize).map(|()| Vec::new()),
            _ => loaded.marked().map(|x| x.iter().map(|&j| j as u8).collect()),
        };
        if !self.cheats {
            note(&mut self.out, call, [msg, more], &told(&r));
        }
        r
    }
    /// A load of the store, with one bit changed under a true tag if a place is given.
    fn load(&mut self, change: Option<usize>) {
        let mut patch = Vec::new();
        if let Some(at) = change {
            self.store[at] ^= 1;
            store::lab::retag(&self.member, &mut self.store);
            patch = [&words([at as i64])[..], &self.store[self.store.len() - 32..]].concat();
        }
        let marks = self.marks.clone();
        let (loaded, write) = store::load(&self.member, &self.store, &marks).expect("a load");
        let gives = [&[0][..], loaded.name(), &self.owe(write)].concat();
        self.loaded = Some(loaded);
        note(&mut self.out, "load", [&marks, &patch], &gives);
    }
    /// The write that is owed, and the step that waits for it.
    fn resumed(&mut self, request: &Request) -> Result<Vec<u8>, Abort> {
        assert_eq!(self.call("resume", &[], &[], request), Err(Abort::Unwritten));
        self.call("written", &[], &[], request)?;
        self.call("resume", &[], &[], request)
    }
    fn round(&mut self, reply: &[u8], request: &Request) -> Result<Vec<u8>, Abort> {
        let step = self.call("round", reply, &[], request)?;
        if step[0] == 1 { self.resumed(request) } else { Ok(step[1..].to_vec()) }
    }
}

struct Run {
    group: Arc<Group>,
    request: Request,
    parties: Vec<Party>,
    hub: coordinator::Pool,
    waiting: Option<Each>, // lasting
    words: usize,
    checks: usize,
    bend: usize,
    /// The rounds until a bit of each reply is changed, and whether all parties meet the same change.
    change: Option<(usize, bool)>,
    /// Whether each value of 44 bits is still to be changed in the reply that rides with Prove.
    late: bool,
    out: String,
    seeds: Seeds,
    pool: u64,
}

impl Run {
    fn refused(&mut self, i: usize, call: &str, msg: &[u8], more: &[u8], why: Abort) {
        assert_eq!(self.parties[i].call(call, msg, more, &self.request), Err(why), "party {i}, {call}");
    }
    fn close(&mut self, messages: &Each) {
        let early = self.hub.close().map(|_| Vec::new());
        assert!(early == Err(Abort::State));
        note(&mut self.out, "close", [&[], &[]], &told(&early));
        for (p, m) in messages.iter().enumerate() {
            if p == 1 && !m.is_empty() {
                let short = self.hub.take(p, &m[1..]).map(|()| Vec::new());
                assert!(short.is_err());
                note(&mut self.out, "take", [&m[1..], &[p as u8]], &told(&short));
            }
            self.hub.take(p, m).expect("a message");
            note(&mut self.out, "take", [m, &[p as u8]], &[0]);
        }
        self.hub.close().expect("a round"); // levers
        note(&mut self.out, "close", [&[], &[]], &[0]); // levers
        let replies = self.hub.close().expect("a round"); // lasting
        note(&mut self.out, "close", [&[], &[]], &told(&Ok(strings(&replies)))); // lasting
        self.waiting = Some(replies); // lasting
    }
    fn ready(&mut self, b: usize) -> [bool; 2] {
        let h = &self.hub;
        let state = [h.ready(b), h.over(), h.waiting(), h.takes_word(), h.idle()]; // levers
        let state = [h.ready(), h.ready()]; // lasting
        note(&mut self.out, "state", [&[b as u8], &[]], &state.map(u8::from));
        [state[0], state[1]]
    }
    /// The replies that are due.
    fn due(&mut self) -> Option<Each> {
        let word = self.words > 0 && self.hub.takes_word(); // levers
        self.words -= word as usize; // levers
        let due = self.hub.waiting() && (word || !self.hub.idle()); // levers
        let replies = self.hub.replies(word && due); // levers
        note(&mut self.out, "replies", [&[(word && due) as u8], &[]], &told(&replies.clone().map(|x| strings(&x)))); // levers
        assert!(replies.is_ok() == due); // levers
        let replies = self.waiting.take().ok_or(()); // lasting
        replies.ok()
    }
    /// A round of the session if one is due, and then the call on each party. It gives the refusals if there are some.
    fn step(&mut self, call: &str, asks: &[Vec<u8>], b: usize) -> Result<Each, Vec<(usize, Abort)>> {
        let (mut session, mut sent, mut out, mut refusals) = (self.due(), Vec::new(), Vec::new(), Vec::new());
        if let Some(replies) = session.as_mut().filter(|_| self.late && (call == "prove" || call == "fix")) {
            for at in (0..replies.iter().map(Vec::len).min().unwrap_or(0) / 11).map(|j| 11 * j) {
                replies.iter_mut().for_each(|reply| (reply[at], reply[at + 5]) = (reply[at] ^ 4, reply[at + 5] ^ 0x40));
            }
            self.late = false;
        }
        if let (Some(replies), Some((left, same))) = (&mut session, self.change) {
            let (t, n) = (replies.len(), replies.iter().map(Vec::len).min().unwrap_or(0));
            for (i, reply) in replies.iter_mut().enumerate().filter(|_| left == 0 && n > 0) {
                let at = if same { n / 5 } else { (2 * i + 1) * reply.len() / (2 * t) };
                reply[at] ^= 4;
            }
            self.change = left.checked_sub(1).map(|x| (x, same));
        }
        for (i, p) in self.parties.iter_mut().enumerate() {
            let fresh: [u8; 32] = self.seeds.get(call, i, self.pool << 8 | b as u64);
            let more: &[u8] = match call {
                "reveal" => MESSAGE,
                "commit" | "score" | "prove" | "fix" => &fresh,
                _ => &[],
            };
            let mut one = || {
                if let Some(replies) = &session {
                    sent.push(p.round(&replies[i], &self.request)?);
                }
                if !asks.is_empty() {
                    let reply = p.call(call, &asks[i % asks.len()], more, &self.request)?;
                    out.push(if call == "answer" { p.resumed(&self.request)? } else { reply });
                }
                Ok(())
            };
            refusals.extend(one().err().map(|why| (i, why)));
        }
        if !refusals.is_empty() {
            return Err(refusals);
        }
        if session.is_some() && !self.ready(b)[1] {
            self.close(&sent);
        }
        Ok(out)
    }
    /// A pool, block by block, up to the calls that the ends name. An end takes the requests for Answer and tells whether it was met.
    fn pool(&mut self, ends: &[fn(&mut Run, &Block, usize, usize, Each) -> bool]) -> Result<bool, Vec<(usize, Abort)>> {
        let (g, (hub, task)) = (self.group.clone(), coordinator::Pool::new(&self.request));
        (self.hub, self.words, self.pool) = (hub, 0, self.pool + 1);
        self.waiting = None; // lasting
        note(&mut self.out, "pool", [&[], &[]], &task);
        let more = |i| [&self.seeds.get::<64>("pool", i, self.pool)[..], &self.pool.to_le_bytes()].concat();
        let more = Vec::from_iter((0..self.parties.len()).map(more));
        self.refused(1, "start", &task[1..], &more[1], Abort::Task);
        self.refused(2, "start", &task, &[&[0; 64], &more[2][64..]].concat(), Abort::Bytes);
        let start = |(p, more): (&mut Party, &Vec<u8>)| p.call("start", &task, more, &self.request).expect("a start");
        let first: Each = self.parties.iter_mut().zip(&more).map(start).collect();
        self.refused(3, "resume", &[], &[], Abort::State);
        self.refused(4, "retire", &[0], &[], Abort::State);
        self.close(&first);
        let public = self.hub.public();
        note(&mut self.out, "public", [&[], &[]], &public.sid);
        let (tossed, seeded) = (g.row.form.tossed(), 2);
        let seeded = seeded.max(self.request.seeded()); // lasting
        let [prove, weigh] = if tossed { ["fix", "toss"] } else { ["prove", "weigh"] };
        for _ in 0..seeded {
            self.step("", &[], 0)?;
        }
        let ([blocks, _], mut group) = (self.request.counts(), 0);
        for b in 0..blocks {
            let ask = coordinator::commit_request(&public, b);
            note(&mut self.out, "ask commit", [&[b as u8], &[]], &ask);
            self.refused(0, "reveal", &[&ask[..], &[0; 64]].concat()[..76], MESSAGE, Abort::State);
            let cells = self.step("commit", &[ask.clone()], b)?;
            self.refused(1, "commit", &ask, &[1; 32], Abort::State);
            let mut block = Block::new(&g, &public, b, &cells).expect("cells");
            let ask = block.reveal_request();
            note(&mut self.out, "cells", [&strings(&cells), &[b as u8]], &ask);
            let pads = self.step("reveal", &[ask], b)?;
            let mut wrong = pads.clone();
            wrong[2][5] ^= 1;
            assert!(!block.take_seeds(MESSAGE, &wrong) && block.take_seeds(MESSAGE, &pads));
            note(&mut self.out, "pads", [&strings(&wrong), MESSAGE], &[1]);
            let ask = block.score_request((0..g.row.core.per_block).map(|k| block.steer(k)).collect());
            note(&mut self.out, "pads", [&strings(&pads), MESSAGE], &some(&Some(ask.clone())));
            let scores = self.step("score", &[ask], b)?;
            assert!(block.take_scores(&scores));
            note(&mut self.out, "scores", [&strings(&scores), &[]], &[1]);
            while !self.ready(b)[0] {
                self.step("", &[], b)?;
            }
            let (passing, call) = (block.passing(&self.hub), block.call(&self.hub));
            let gives = Vec::from_iter(passing.iter().map(|&k| k as u8).chain([call.map_or(255, |k| k as u8)]));
            note(&mut self.out, "passing", [&[], &[]], &gives);
            self.words += 1;
            let Some(k) = call else {
                self.parties.iter_mut().for_each(|p| drop(p.call("retire", &[b as u8], &[], &self.request).expect("a block")));
                continue;
            };
            self.words -= 1;
            let ask = block.prove_request(k, group);
            note(&mut self.out, "ask prove", [&[k as u8], &[group as u8]], &ask);
            self.refused(2, prove, &ask[1..], &[1; 32], Abort::State);
            if self.bend > 0 {
                let tags = self.parties[0].loaded.as_mut().expect("a load").store().parts(public.set[1]).0;
                tags.long[0] += (self.bend == 1) as i32; // levers
                tags.joined[0] += zq::Zq::from_u64((self.bend == 2) as u64); // levers
                tags.tags.data[0] += zq::Zq::ONE; // lasting
                self.parties[0].cheats = true;
            }
            let proved = self.step(prove, &[ask.clone()], b)?;
            self.refused(3, prove, &ask, &[1; 32], Abort::State);
            let short = block.weigh_request(&self.hub, &proved[1..]);
            note(&mut self.out, "proofs", [&strings(&proved[1..]), &[]], &some(&short));
            let ask = block.weigh_request(&self.hub, &proved);
            note(&mut self.out, "proofs", [&strings(&proved), &[]], &some(&ask));
            let weighed = self.step(weigh, &[ask.expect("proofs")], b)?;
            let ask = tossed.then(|| block.open_request(&weighed)); // lasting
            ask.iter().for_each(|x| note(&mut self.out, "secrets", [&strings(&weighed), &[]], &some(x))); // lasting
            let weighed = if let Some(x) = ask { self.step("open", &[x.expect("secrets")], b)? } else { weighed }; // lasting
            self.checks = weighed[0].len();
            let each = block.answer_requests(&weighed); // levers
            let each = block.answer_requests(&self.hub, &weighed); // lasting
            note(&mut self.out, "checks", [&strings(&weighed), &[]], &some(&each.as_ref().map(|x| strings(x))));
            if !ends[group](self, &block, b, k, each.expect("checks")) {
                return Ok(false);
            }
            (group, self.words) = (group + 1, self.words + 1);
            if group == ends.len() {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// The call ends in a signature.
fn signs(r: &mut Run, block: &Block, b: usize, k: usize, each: Each) -> bool {
    let responses = r.step("answer", &each, b).expect("responses");
    r.refused(0, "answer", &each[0], &[], Abort::State);
    let mut wrong = responses.clone();
    wrong[0].pop();
    note(&mut r.out, "responses", [&strings(&wrong), &[k as u8]], &some(&block.combine(k, &wrong)));
    wrong[0] = responses[0].clone();
    wrong[1][9] ^= 0x10;
    note(&mut r.out, "responses", [&strings(&wrong), &[k as u8]], &some(&block.combine(k, &wrong)));
    let signature = block.combine(k, &responses);
    note(&mut r.out, "responses", [&strings(&responses), &[k as u8]], &some(&signature));
    signature.inspect(|s| harness::stock::assert_verifies(&r.group.public.pk, &[], MESSAGE, s)).is_some()
}

/// Parties 1 to 4 get a request with a changed check, listed part, handed part or length. Each refuses and marks nobody.
fn meets_changes(r: &mut Run, _: &Block, b: usize, _: usize, mut each: Each) -> bool {
    let (n, checks) = (each[3].len(), 12 + r.checks);
    each[1][20] ^= 1;
    each[2][checks + 100] ^= 1;
    each[3][n - 100] ^= 1;
    each[4].truncate(checks + 5);
    let refusals = r.step("answer", &each, b).expect_err("refusals");
    println!("changed requests: {refusals:?}");
    assert!(Vec::from_iter(refusals.iter().map(|x| x.0)) == [1, 2, 3, 4]);
    for i in 1..5 {
        r.refused(i, "commit", &each[i][..12], &[1; 32], Abort::State);
        assert_eq!(r.parties[i].call("marked", &[], &[], &r.request), Ok(Vec::new()));
    }
    true
}

fn ends_anyhow(r: &mut Run, _: &Block, b: usize, _: usize, each: Each) -> bool {
    println!("at Answer: {:?}", r.step("answer", &each, b).err());
    true
}

/// All parties refuse the false last opening, if the reply that held it rode with this call.
fn finds_openings(r: &mut Run, _: &Block, b: usize, _: usize, each: Each) -> bool {
    let all = Vec::from_iter((0..each.len()).map(|i| (i, Abort::LaneClass)));
    assert!(r.late || r.step("answer", &each, b).err() == Some(all));
    !r.late
}

fn marks_at_answer(r: &mut Run, _: &Block, b: usize, _: usize, each: Each) -> bool {
    assert_eq!(r.step("answer", &each, b).err(), Some(vec![(1, Abort::Column)]));
    true
}

fn head(g: &Group, key: &Signing, case: Case) -> String {
    let (mut out, p) = (String::new(), &g.public);
    line(&mut out, "case", &Vec::from_iter([DESIGN].into_iter().chain(case.0.map(|x| x as u8))));
    line(&mut out, "sets", &strings(&Vec::from_iter(key.sets.iter().map(|s| s.iter().map(|&i| i as u8).collect()))));
    line(&mut out, "rho", &p.rho);
    line(&mut out, "t1", &words(p.t1.iter().flatten().map(|&v| v as i64)));
    line(&mut out, "t0", &words(p.t0.iter().flatten().copied()));
    line(&mut out, "pk", &p.pk);
    line(&mut out, "file", common::base::REDUCED);
    line(&mut out, "centre", &words(g.centre.iter().flat_map(|u| u.iter().flatten().copied())));
    line(&mut out, "group", &g.digest);
    line(&mut out, "name", &g.name);
    out
}

fn key_lines(k: &Key) -> String {
    let mut out = String::new();
    line(&mut out, "numbers", &words([k.id as i64, k.scale]));
    line(&mut out, "share", &words(k.share.iter().flatten().copied()));
    line(&mut out, "rest", &words(k.tested.rest.x.iter().flatten().copied()));
    line(&mut out, "kappa", &words(k.kappa().map(i64::from)));
    line(&mut out, "pairs", &k.pairs.concat());
    line(&mut out, "inverse", &Vec::from_iter(k.tested.inverse.iter().chain(&k.tested.phi).flat_map(|v| v.to_le_bytes())));
    out
}

/// A pool that signs and then meets changed requests, pools that meet changed replies, and a pool in which the first party holds a false tag toward the second.
fn record(key: &Signing, stores: &[(Vec<u8>, Vec<u8>)], case: Case, number: usize, run: u64) -> Option<Vec<String>> {
    let ([_, s, blocks, groups, class, tree, ahead, bend], g) = (case.0, key.group.clone());
    let (set, head) = (&key.sets[s], head(&g, key, case));
    let party = |k: Key| {
        let (member, (store, marks)) = (Member::of(&g, &k).expect("a member"), stores[k.id].clone());
        let out = head.clone() + &key_lines(&k);
        let mut p = Party { member, store, marks, loaded: None, owed: None, signer: Signer::new(g.clone(), k), out, cheats: false };
        p.load(None);
        p
    };
    let parties = Vec::from_iter(key.keys(s).into_iter().map(party));
    let name = *parties[0].loaded.as_ref()?.name();
    let class = [Class::A, Class::B, Class::C, Class::HashedA, Class::HashedB, Class::HashedC][class]; // levers
    let last = Levers { class, tree: tree == 1, ahead: ahead == 1 }; // levers
    let (last, _) = (tree == 1, (class, ahead)); // lasting
    let request = Request::new(&g, &name, FORM, set, blocks, groups, last).expect("a request");
    let ((hub, task), mut out) = (coordinator::Pool::new(&request), head);
    line(&mut out, "store name", &name);
    // The model of i128::abs, which a pool reads only for a verdict.
    let sizes = [0, 1, -1, 1 << 64, -(1 << 64) - 3, i128::MAX, -i128::MAX, run as i128 - (1 << 100)];
    note(&mut out, "abs", [&sizes.map(i128::to_le_bytes).concat(), &[]], &sizes.map(|x| x.abs().to_le_bytes()).concat());
    let mut r = Run {
        group: g.clone(),
        request,
        parties,
        hub,
        waiting: None, // lasting
        words: 0,
        checks: 0,
        bend: 0,
        change: None,
        late: false,
        out,
        seeds: Seeds::Run(run),
        pool: 0,
    };
    r.refused(0, "start", &task, &[1; 72], Abort::Unwritten);
    r.refused(1, "marked", &[], &[], Abort::Unwritten);
    r.parties.iter_mut().for_each(|p| drop(p.call("written", &[], &[], &r.request).expect("a write")));
    r.refused(2, "round", &[0; 9], &[], Abort::State);
    r.pool(&[signs, meets_changes]).ok()?.then_some(())?;
    r.parties[0].load(None);
    r.refused(0, "commit", &[0; 12], &[1; 32], Abort::Task);
    r.parties[0].call("written", &[], &[], &r.request).expect("a write");
    // The first run of the crate with levers meets changes in each of six rounds, and the others in one.
    let changes = Vec::from_iter((0..12).map(|x| (x / 2, x % 2 == 1)));
    for &change in if DESIGN == 1 && number == 0 { &changes[..] } else { &changes[3 + number..4 + number] } {
        r.change = Some(change);
        println!("changed replies {change:?}: {:?}", r.pool(&[ends_anyhow]));
    }
    (r.change, r.late) = (None, true);
    r.pool(&[finds_openings]).ok()?.then_some(())?;
    // The first place of the tags toward the second party.
    let (first, partner) = (200 + zq::bytes(FORM.dealt()) + 2 * FORM.long(), 3 * COLUMNS * FORM.long()); // levers
    let at = first + (set[1] - 1) * 2 * (partner + zq::bytes(FORM.keyed()) + COLUMNS) + partner; // levers
    let size = |n| store::Store::size(&FORM, n); // lasting
    let at = size(1) - 32 + (set[1] - 1) * (size(2) - size(1)) + 32 * COLUMNS; // lasting
    if bend == 0 {
        r.parties[0].load(Some(at));
        r.parties[0].call("written", &[], &[], &r.request).expect("a write");
    }
    r.bend = bend;
    match r.pool(&[marks_at_answer]) {
        Ok(met) => met.then_some(())?,
        Err(refusals) => assert!(bend == 0 && refusals == [(1, Abort::Column)]),
    }
    assert_eq!(r.parties[1].call("marked", &[], &[], &r.request), Ok(vec![set[0] as u8]));
    r.refused(1, "start", &task, &[1; 72], Abort::Marked);
    r.parties[1].load(None);
    r.parties[1].call("written", &[], &[], &r.request).expect("a write");
    r.refused(1, "start", &task, &[1; 72], Abort::Marked);
    Some(r.parties.into_iter().map(|p| p.out).chain([r.out]).collect())
}

/// A set-up among four parties on the plain engine, and then one with changed replies for each named round.
fn set_up(form: Form, changes: &[usize]) -> Vec<String> {
    let (t, n, seeds, mut crs) = (3, 4, Seeds::Fixed("record"), Crs::new());
    let (key, mut outs) = (seeds.get("key", 0, 0), vec![String::new(); n + 1]);
    let pairs = |i: usize| Vec::from_iter((0..n).map(|j| seeds.get::<32>("pair", i.min(j), i.max(j) as u64)));
    let members = Vec::from_iter((0..n).map(|i| Member::made(key, i, t, &pairs(i)).expect("a member")));
    for (i, out) in outs.iter_mut().enumerate() {
        line(out, "setup", &[&[DESIGN, t as u8, n as u8, i as u8][..], &form.bytes()].concat());
        line(out, "key", &key);
        line(out, "pairs", &pairs(i).concat());
    }
    let request = setup::Request::new(&key, t, n, form).expect("a request");
    request.expand(&mut crs);
    for (count, change) in [None].into_iter().chain(changes.iter().map(Some)).enumerate() {
        let ((mut hub, task), mut runs, mut sent) = (setup::Coordinator::<Plain>::new(&request), Vec::new(), Vec::new());
        note(&mut outs[n], "hub", [&[], &[]], &task);
        for i in 0..n {
            let more = [&seeds.get::<64>("set-up", i, count as u64)[..], &(count as u64).to_le_bytes()].concat();
            let start = |task| setup::Party::<Plain>::start(&crs, &members[i], &request, task, count as u64, more[..64].try_into().unwrap());
            note(&mut outs[i], "begin", [&task[1..], &more], &told(&start(&task[1..]).map(|x| x.1)));
            let (run, message) = start(&task).expect("a start");
            note(&mut outs[i], "begin", [&task, &more], &told(&Ok(message.clone())));
            runs.push(run);
            sent.push(message);
        }
        for round in 0.. {
            for (i, m) in sent.iter().enumerate() {
                note(&mut outs[n], "take", [m, &[i as u8]], &told(&hub.take(i, m).map(|()| Vec::new())));
            }
            let (mut replies, name) = hub.close().expect("replies");
            note(&mut outs[n], "close", [&[], &[]], &[&[0][..], &strings(&replies), &name.map_or(vec![], |x| x.to_vec())].concat());
            for (i, reply) in replies.iter_mut().enumerate().filter(|_| change == Some(&round)) {
                let at = (2 * i + 1) * reply.len() / (2 * n);
                reply[at] ^= 4;
            }
            let next = |(run, reply): (&mut setup::Party<Plain>, &Vec<u8>)| {
                run.round(&crs, reply).map(|step| match step {
                    setup::Step::Send(m) => [&[0][..], &m].concat(),
                    setup::Step::Done(store) => [&[1][..], &{ let (a, b) = store.write(); [&a[..], &b].concat() }].concat(),
                })
            };
            let got = Vec::from_iter(runs.iter_mut().zip(&replies).map(next));
            (0..n).for_each(|i| note(&mut outs[i], "next", [&replies[i], &[]], &told(&got[i])));
            if name.is_some() || got.iter().any(|x| x.is_err()) {
                println!("set-up {change:?}, round {round}: {:?}", Vec::from_iter(got.iter().map(|x| x.as_ref().err())));
                assert!(change.is_some() == got.iter().any(|x| x.is_err()));
                break;
            }
            sent = got.into_iter().map(|x| x.unwrap()[1..].to_vec()).collect();
        }
    }
    outs
}

#[test]
fn record_runs() {
    let folder = std::env::var("GLAZE_RECORD").unwrap();
    for (p, text) in set_up(common::SMALL, &[1, 11, 12, 20, 22]).iter().enumerate() {
        std::fs::write(format!("{folder}/{DESIGN}-s-{p}.txt"), text).unwrap();
    }
    let cases = [[148, 0, 5, 2, 0, 1, 1, 0], [211, 0, 5, 2, 4, 1, 1, 1], [207, 0, 3, 2, 5, 0, 0, 2]]; // levers
    let cases = [&cases[..], &[[207, 0, 3, 2, 1, 0, 0, 0], [207, 0, 4, 2, 2, 1, 1, 1], [148, 1, 4, 2, 3, 1, 0, 0]]].concat(); // levers
    let cases = [[207, 0, 3, 2, 0, 1, 0, 0], [148, 1, 3, 2, 0, 0, 0, 2], [207, 0, 3, 2, 1, 1, 0, 2]]; // lasting
    for (number, case) in cases.into_iter().map(Case).enumerate() {
        let kind = if DESIGN == 0 && case.0[4] == 1 { Kind::TOSSED } else { Kind::PLAIN };
        let key = Signing::new(case.0[0] as u8, kind, Source::Quick, Seeds::Fixed("record"));
        let stores = glaze_lasting_levers::deal::stores(FORM, &key.members(), &[7; 32]).0;
        let stores = Vec::from_iter(stores.into_iter().map(|s| s.write()).map(|(a, b)| (a.to_vec(), b)));
        let files = (0..99).find_map(|run| record(&key, &stores, case, number, run)).expect("a run that signs");
        for (p, text) in files.iter().enumerate() {
            let name = format!("{folder}/{DESIGN}-{number}-{p}.txt");
            std::fs::write(&name, text).unwrap();
            if let Some(&i) = key.sets[case.0[1]].get(p) {
                std::fs::write(name + ".store", &stores[i].0).unwrap();
            }
        }
    }
}
