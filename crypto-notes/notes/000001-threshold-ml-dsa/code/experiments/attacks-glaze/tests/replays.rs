//! Table 4 of proofs/resets-glaze-requests.md: copies of one party replay a sealed session on their old bytes, under
//! all rules and with one rule dropped.
//!
//! The key is dealt at 5 of 7 on ML-DSA-65. Place 0 is hit, place 1 is good, and places 2 to 4 are corrupt. A first
//! session runs to a stock signature. In the plays on digests, tables, marks, approvals and coins, two copies of place
//! 0 then take its requests again. Copy A follows them up to Score on the first proved block, copy B does so with one
//! change, and both get a request of Prove on another attempt of this block, which the good signer never takes. The
//! coordinator reads tags, sealed replies and the keys of corrupt places alone. It wins if a second leaf of the block
//! opens, which the judge tests on the shares of E and mu that the engine delivered. The other plays say what they show.
#![cfg(feature = "engine")]

mod sealed;

use attacks_glaze::plain::{self, Scored, World, fp};
use attacks_glaze::report;
use glaze::params::P;
use glaze_engine::Pool;
use glaze_proof::Fp;
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Lattice;
use sealed::{Name, Node, Process, Reply, Request, Rule, Session, Tag, digest, tag, xor};
use std::sync::OnceLock;

/// The first session uses even blocks, so each has an unused neighbour in the tree of the pool.
const BLOCKS: usize = 12;
const MESSAGE: &[u8] = b"approved";
const HIT: usize = 0;
const GOOD: usize = 1;

fn session() -> &'static (Session, Crs) {
    static ONE: OnceLock<(Session, Crs)> = OnceLock::new();
    ONE.get_or_init(|| {
        let s = Session::new(World::big(5, 7, Seeds::Fixed("attacks-glaze/replays")), BLOCKS);
        let crs = s.tables();
        (s, crs)
    })
}

fn start(place: usize, dropped: Option<Rule>) -> Process<'static> {
    let s = &session().0;
    Process::open(s, place, s.world.bytes("source", place, 0), dropped)
}

/// One request of the first session, by place.
struct Taken {
    requests: Vec<Request>,
    nodes: Vec<Node>,
    replies: Vec<Reply>,
}

/// What the coordinator holds after the first session.
struct Record {
    steps: Vec<Taken>,
    /// The step of the first Prove, its block and attempt, and the reply of the hit party.
    prove: usize,
    block: usize,
    attempt: usize,
    proof: Vec<u8>,
    /// The request of Prove on another attempt of this block, with a score of a corrupt place that fits the window.
    branch: Request,
    other: usize,
}

/// The coordinator of the first session. It opens each seal with the tags that were sent.
struct Run {
    processes: Vec<Process<'static>>,
    steps: Vec<Taken>,
}

impl Run {
    /// Gives the bytes of the last part of each reply, with no verdict and no filling.
    fn ask(&mut self, requests: Vec<Request>) -> Vec<Vec<u8>> {
        let (s, crs) = session();
        let replies: Vec<Reply> = std::thread::scope(|scope| {
            let runs: Vec<_> = self
                .processes
                .iter_mut()
                .zip(&requests)
                .map(|(p, r)| scope.spawn(move || p.take(r, crs)))
                .collect();
            runs.into_iter()
                .map(|run| run.join().expect("a step ends").expect("a request is taken"))
                .collect()
        });
        let parent = |i: usize| self.steps.last().map(|t| t.nodes[i]);
        let nodes: Vec<Node> = requests.iter().enumerate().map(|(i, r)| s.node(parent(i), r, i)).collect();
        let name = requests[0].name;
        let open = |i: usize| {
            let tags: Vec<Tag> = replies.iter().map(|r| r.tags[i]).collect();
            let parts = s.seal(&nodes[i], i, &tags, &replies[i].sealed);
            assert_eq!(parts.len(), s.sealed_length(name), "Lemma 1 at {name:?}");
            let at = parts.len() - s.lengths(name).last().expect("a part");
            assert!(parts[0] == 1 && parts[at - 1] == 1, "each call passes at {name:?}");
            if name == Name::Prove { unfilled(&parts[at..]) } else { parts[at..].to_vec() }
        };
        let out = (0..requests.len()).map(open).collect();
        self.steps.push(Taken { requests, nodes, replies });
        out
    }

    fn ask_all(&mut self, name: Name, common: Vec<u8>) -> Vec<Vec<u8>> {
        self.ask(vec![Request::plain(name, common); self.processes.len()])
    }
}

fn unfilled(part: &[u8]) -> Vec<u8> {
    let at = session().0.before_proof();
    part[..at + u32::from_le_bytes(part[at - 4..at].try_into().expect("4 bytes")) as usize].to_vec()
}

/// The first session, in which all parties run with this rule dropped. It runs two blocks or more, until stock
/// verifiers have taken a signature.
fn record(dropped: Option<Rule>) -> Record {
    let (s, crs) = session();
    let (w, m) = (&s.world, s.signers());
    let mut run = Run { processes: (0..m).map(|i| start(i, dropped)).collect(), steps: Vec::new() };
    run.processes.iter_mut().for_each(|p| p.approve(MESSAGE));
    let strings = run.processes.iter().flat_map(|p| p.string).collect();
    let mut sent = run.ask_all(Name::Engine(0), strings);
    let (mut engine, _) = Pool::<Lattice>::coordinator(&s.request).expect("a task");
    let (id, first) = loop {
        sent.iter().enumerate().for_each(|(i, x)| engine.take(i, x).expect("a message"));
        let turn = engine.close(crs).expect("a round");
        let (name, common) = match turn.done {
            Some(id) => (Name::Pool1, plain::start(&id, &w.set, BLOCKS)),
            None => (Name::Engine(run.steps.len()), turn.replies.common(0).to_vec()),
        };
        let listed = !turn.replies.alike();
        let digests: Vec<Node> = (0..m).filter(|_| listed).map(|i| digest(turn.replies.private(i))).collect();
        let to = |i| Request {
            name,
            common: common.clone(),
            digests: digests.clone(),
            private: turn.replies.private(i).to_vec(),
        };
        sent = run.ask((0..m).map(to).collect());
        if let Some(id) = turn.done {
            break (id, sent);
        }
    };
    let secrets = run.ask_all(Name::Pool(2), first.concat());
    let shares = run.ask_all(Name::Pool(3), secrets.concat());
    let checks = run.ask_all(Name::Pool(4), plain::sum_links(&shares));
    let commits = run.ask_all(Name::Pool(5), checks.concat());
    let openings = run.ask_all(Name::Pool(6), commits.concat());
    let (mut found, mut signed) = (None, false);
    for b in (0..BLOCKS).step_by(2) {
        if signed && b > 2 {
            break;
        }
        let head = plain::head(&id, b);
        let commits = match b {
            0 => run.ask_all(Name::FirstCommit, [openings.concat(), head.clone()].concat()),
            _ => run.ask_all(Name::Commit, head.clone()),
        };
        let (reveal, sums) = plain::reveal(&w.group, &id, b, MESSAGE, &commits);
        let pads = run.ask_all(Name::Reveal, reveal.clone());
        let request = [head.clone(), pads.concat()].concat();
        let scores = run.ask_all(Name::Score, request.clone());
        let block = Scored { id, b, message: MESSAGE.to_vec(), commits, reveal, sums, pads, request, scores };
        let Some((k, pick, request)) = w.first_call(&block) else { continue };
        let at = run.steps.len();
        let proofs = run.ask_all(Name::Prove, request);
        let answer = |i: usize| Request {
            name: Name::Answer,
            common: head.clone(),
            digests: Vec::new(),
            private: [&digest(&proofs[i])[..], &plain::answer(&[], &proofs, i)].concat(),
        };
        let responses = run.ask((0..m).map(answer).collect());
        if found.is_none() {
            let other = (0..w.group.per_block())
                .find(|&x| x != k && w.pick(&block, x).is_some())
                .expect("an attempt");
            let mut listed: Vec<Fp> = block.scores.iter().map(|r| fp(&r[6 * other..])).collect();
            let middle = Fp::from_i64(w.group.derived().level + w.group.derived().window / 2);
            listed[m - 1] = listed[..m - 1].iter().fold(middle, |x, &y| x - y);
            let branch = Request::plain(Name::Prove, plain::prove(&id, b, other, &listed));
            found = Some((at, b, k, proofs[HIT].clone(), branch, other));
        }
        if let Some(signature) = plain::combine(&w.group, &pick, &responses) {
            assert!(harness::stock::verifies(&w.group.public().pk, b"", MESSAGE, &signature));
            signed = true;
        }
    }
    assert!(signed, "the first session signs");
    let (prove, block, attempt, proof, branch, other) = found.expect("a proof");
    Record { steps: run.steps, prove, block, attempt, proof, branch, other }
}

/// The first session under all rules. It also serves each rule that honest requests do not meet, and copy A tests this.
fn first() -> &'static Record {
    static ONE: OnceLock<Record> = OnceLock::new();
    ONE.get_or_init(|| record(None))
}

/// A change that the adversary makes before a request reaches a copy. It gives false to lend no reference string.
type Change<'a> = &'a dyn Fn(&mut Process, &mut Request) -> bool;

/// What the wire shows of a copy beside the first process of its party.
struct Copy {
    process: Process<'static>,
    /// The first request that it ignores, the first on which its tags differ, and the first on which only the seal does.
    ignored: Option<Name>,
    moved: Option<Name>,
    second: Option<Name>,
}

/// A new process on the old store and source takes the first count requests again.
fn replay(r: &Record, place: usize, dropped: Option<Rule>, count: usize, change: Change) -> Copy {
    let mut c = Copy { process: start(place, dropped), ignored: None, moved: None, second: None };
    let empty = Crs::new();
    for step in &r.steps[..count] {
        let (mut request, old) = (step.requests[place].clone(), &step.replies[place]);
        let lent = if change(&mut c.process, &mut request) { &session().1 } else { &empty };
        let seen = match c.process.take(&request, lent) {
            None => &mut c.ignored,
            Some(new) if new.tags != old.tags => &mut c.moved,
            Some(new) if new.sealed != old.sealed => &mut c.second,
            Some(_) => continue,
        };
        seen.get_or_insert(request.name);
    }
    c
}

fn approving(p: &mut Process, r: &mut Request) -> bool {
    if r.name == Name::Engine(0) {
        p.approve(MESSAGE);
    }
    true
}

/// Copy A, and its reply on the branch.
fn follower(r: &Record, dropped: Option<Rule>) -> (Process<'static>, Reply) {
    let mut a = replay(r, HIT, dropped, r.prove, &approving);
    assert!(a.ignored.or(a.moved).or(a.second).is_none(), "copy A sends the old bytes");
    let reply = a.process.take(&r.branch, &session().1).expect("the branch is taken");
    (a.process, reply)
}

fn follower_under_all_rules() -> &'static (Process<'static>, Reply) {
    static ONE: OnceLock<(Process<'static>, Reply)> = OnceLock::new();
    ONE.get_or_init(|| follower(first(), None))
}

/// The coordinator's tries at the reply of copy A on the branch: the sum with the reply of copy B, and the seal taken
/// off with the keys of corrupt places and each tag that the good signer has sent to the hit one.
fn tries(r: &Record, a: &Reply, b: Option<&Reply>, more: Option<Tag>) -> Vec<Vec<u8>> {
    let s = &session().0;
    let node = s.node(Some(r.steps[r.prove - 1].nodes[HIT]), &r.branch, HIT);
    let corrupt: Vec<Tag> = (2..s.signers()).map(|j| tag(&s.key(HIT, j), j, HIT, &node)).collect();
    let good = r.steps.iter().map(|t| t.replies[GOOD].tags[HIT]).chain(more);
    let opened = good.map(|t| s.seal(&node, HIT, &[&corrupt[..], &[t]].concat(), &a.sealed));
    opened.chain(b.map(|b| xor(&a.sealed, &b.sealed))).collect()
}

/// The judge. The last five values of a leaf are the shares of E and mu less the mask of the block.
fn second_leaf(r: &Record, a: &Process, guess: &[u8]) -> bool {
    let tail = |reply: &[u8], j: usize| {
        let mut x = [0; 8];
        x[..6].copy_from_slice(&reply[96 + 6 * (1030 + j)..][..6]);
        Fp::new(u64::from_le_bytes(x) % P)
    };
    let (coins, at) = (&a.held.as_ref().expect("coins").1, r.block * session().0.world.group.per_block());
    let (x, y) = (&coins[at + r.attempt], &coins[at + r.other]);
    let truth = |j: usize| if j == 0 { x.e - y.e } else { x.mu[j - 1] - y.mu[j - 1] };
    (0..5).all(|j| tail(&r.proof, j) - tail(&guess[1..], j) == truth(j))
}

fn words(b: &Copy, opens: bool) -> String {
    let at = |what: &str, name: Option<Name>| name.map_or(String::new(), |n| format!("{what} at {n:?}, "));
    let end = if opens { "a second leaf opens" } else { "no second leaf" };
    [at("ignores", b.ignored), at("another node", b.moved), at("two values", b.second), end.into()].concat()
}

/// The whole move, with copy B after it.
fn play(r: &Record, dropped: Option<Rule>, change: Change) -> (String, Copy) {
    let own = dropped.map(|_| follower(r, dropped));
    let (a, reply) = own.as_ref().unwrap_or_else(|| follower_under_all_rules());
    let mut b = replay(r, HIT, dropped, r.prove, change);
    let last = b.process.take(&r.branch, &session().1);
    let opens = tries(r, reply, last.as_ref(), None).iter().any(|guess| second_leaf(r, a, guess));
    (words(&b, opens), b)
}

/// The first hidden slot of place 0 enters a share of a MAC, which no message of the engine reads.
#[test]
fn the_digest_of_a_private_part() {
    let slot = |p: &mut Process, r: &mut Request| {
        if r.name == Name::Engine(4) {
            r.private[0] ^= 1;
        }
        approving(p, r)
    };
    let (outcome, b) = play(first(), Some(Rule::Digest), &slot);
    report("a changed slot, no test of the digest", &outcome, "two values at Pool(5), a second leaf opens");
    let ((id, coins), (old_id, old)) =
        (b.process.held.as_ref().unwrap(), follower_under_all_rules().0.held.as_ref().unwrap());
    let values = coins.iter().zip(old).all(|(x, y)| x.e == y.e && x.mu == y.mu && x.key == y.key);
    let macs = coins.iter().zip(old).all(|(x, y)| x.macs == y.macs);
    let held = format!("same pool id {}, same E, mu and keys {values}, same MACs {macs}", id == old_id);
    let expected = "same pool id true, same E, mu and keys true, same MACs false";
    report("what this copy holds after the final check", &held, expected);
    let kept = "ignores at Engine(4), another node at Engine(5), no second leaf";
    report("a changed slot, all rules", &play(first(), None, &slot).0, kept);
    let listed = |p: &mut Process, r: &mut Request| {
        slot(p, r);
        if r.name == Name::Engine(4) {
            r.digests[HIT] = digest(&r.private);
        }
        true
    };
    let moved = "another node at Engine(4), no second leaf";
    report("a changed slot with its digest, all rules", &play(first(), None, &listed).0, moved);
}

/// The caller lends the reference string to copy A and, in one round, none to copy B.
#[test]
fn own_tables() {
    let none = |p: &mut Process, r: &mut Request| approving(p, r) && r.name != Name::Engine(2);
    let (dropped, kept) = (play(first(), Some(Rule::OwnTables), &none).0, play(first(), None, &none).0);
    report(
        "no reference string is lent, without (R2)",
        &dropped,
        "two values at Engine(2), a second leaf opens",
    );
    report("no reference string is lent, all rules", &kept, "no second leaf");
}

/// The request for the last round of the program comes under the name of the next round, whose part is shorter. The
/// length then tells a live engine from an ended one. Here the coordinator ends it, so the verdict is no secret.
#[test]
fn turns() {
    let (r, (s, crs)) = (first(), session());
    let named = Request { name: Name::Engine(s.last() + 1), ..r.steps[s.last()].requests[HIT].clone() };
    let spoil = |_: &mut Process, r: &mut Request| {
        if r.name == Name::Engine(1) {
            r.common[64 * HIT] ^= 1;
        }
        true
    };
    let lengths = |dropped| {
        let length = |change: Change| {
            let mut copy = replay(r, HIT, dropped, s.last(), change);
            copy.process.take(&named, crs).expect("it is taken").sealed.len() - 1
        };
        format!("a live engine sends {} bytes, an ended one {}", length(&approving), length(&spoil))
    };
    let play = format!(
        "round {} is due, and the name {:?} fixes {} bytes",
        s.last(),
        named.name,
        s.lengths(named.name)[0]
    );
    let differ = "a live engine sends 528 bytes, an ended one 192";
    report(&format!("{play}, without (R4)"), &lengths(Some(Rule::Turns)), differ);
    report(&format!("{play}, all rules"), &lengths(None), "a live engine sends 192 bytes, an ended one 192");
}

#[test]
fn marks_before_the_tags() {
    let r = first();
    let retire = |p: &mut Process, q: &mut Request| {
        if q.name == Name::Score && q.block() == Some(r.block) {
            p.retire(r.block);
        }
        approving(p, q)
    };
    let (dropped, kept) = (play(r, Some(Rule::MarksFirst), &retire).0, play(r, None, &retire).0);
    report(
        "the block is retired, and the call refuses it",
        &dropped,
        "two values at Score, a second leaf opens",
    );
    report("the block is retired, all rules", &kept, "ignores at Score, no second leaf");
}

#[test]
fn approvals_before_the_tags() {
    let none = |_: &mut Process, _: &mut Request| true;
    let (dropped, kept) = (play(first(), Some(Rule::ApprovalsFirst), &none).0, play(first(), None, &none).0);
    report("no approval, which the call reads", &dropped, "two values at Reveal, a second leaf opens");
    report("no approval, all rules", &kept, "ignores at Reveal, another node at Score, no second leaf");
}

#[test]
fn coins_from_the_node() {
    let r = record(Some(Rule::NodeCoins));
    let other = |r: &Record, p: &mut Process, q: &mut Request| {
        if q.name == Name::Score && q.block() == Some(r.block) {
            p.source = [7; 32];
        }
        approving(p, q)
    };
    let dropped = play(&r, Some(Rule::NodeCoins), &|p, q| other(&r, p, q)).0;
    report(
        "other bytes at Score, taken from the source",
        &dropped,
        "two values at Score, a second leaf opens",
    );
    let kept = play(first(), None, &|p, q| other(first(), p, q)).0;
    report("other bytes at Score, all rules", &kept, "no second leaf");
}

/// A copy retires each unused block, one before the pool is ready and the others after.
#[test]
fn nothing_left_out() {
    let r = first();
    let spare = |p: &mut Process, q: &mut Request| {
        if q.name == Name::Engine(0) {
            p.retire(r.block + 1);
        }
        if q.name == Name::Reveal && q.block() == Some(0) {
            (1..BLOCKS).step_by(2).for_each(|b| p.retire(b));
        }
        approving(p, q)
    };
    let b = replay(r, HIT, None, r.steps.len(), &spare);
    let same = format!("same bytes {}", b.ignored.or(b.moved).or(b.second).is_none());
    report("other blocks are retired, all steps of the session", &same, "same bytes true");
}

/// A copy of place 1 tags the branch.
#[test]
fn no_good_signer() {
    let (r, (a, reply)) = (first(), follower_under_all_rules());
    let mut copy = replay(r, GOOD, None, r.prove, &approving);
    let tags = copy.process.take(&r.branch, &session().1).expect("the branch is taken").tags;
    let opens = tries(r, reply, None, Some(tags[HIT])).iter().any(|guess| second_leaf(r, a, guess));
    report("place 1 is copied too, all rules", &words(&copy, opens), "a second leaf opens");
}
