//! Refusals, and what they spend. vectors/refusals.txt is a script of honest runs that stop before a step, and of calls on
//! edited, repeated and late requests, each with its verdict. reference/check.py plays the script again.
#[allow(dead_code)]
mod common;

use common::{keys, pools};
use harness::seed::Seeds;
use harness::vectors::{Vectors, digest};
use harness::{Meter, hex};
use ogive::Form::{Pairs, Slots, Three};
use ogive::{Abort, Coordinator, Form, Keeper, KeyGen, Keying, Made, Making, Name, Next, Parties, Plan};
use ogive::{PoolRelay, Relay, Signer, description_id, group};
use std::collections::BTreeMap;

const SEEDS: Seeds = Seeds::Fixed("refusals");
type Reply = Result<Vec<u8>, Abort>;

/// An edit of a request. Places count from the end if they are negative.
#[derive(Clone, Copy)]
enum Edit<'a> {
    Same,
    Flip(isize),
    /// Sets the highest bit of a byte.
    Top(isize),
    Cut(usize),
    Add,
    Put(usize, &'a [u8]),
    /// Replaces some bytes by others of any length.
    Splice(usize, usize, &'a [u8]),
}
use Edit::*;

/// The edited request, and the edit as a place, a length and new bytes.
fn edited(x: &[u8], e: Edit) -> (Vec<u8>, String) {
    let from = |at: isize| at.rem_euclid(x.len() as isize) as usize;
    let (at, len, new) = match e {
        Same => (0, 0, vec![]),
        Flip(at) => (from(at), 1, vec![x[from(at)] ^ 1]),
        Top(at) => (from(at), 1, vec![x[from(at)] | 128]),
        Cut(len) => (x.len() - len, len, vec![]),
        Add => (x.len(), 0, vec![0]),
        Put(at, new) => (at, new.len(), new.to_vec()),
        Splice(at, len, new) => (at, len, new.to_vec()),
    };
    ([&x[..at], &new, &x[at + len..]].concat(), format!("{at} {len} x{}", hex(&new)))
}

fn verdict(r: &Reply) -> String {
    r.as_ref().map_or("refused".into(), |x| hex(&digest(x)[..8]))
}

/// The runs of parties that a step uses up, with their relay.
enum Runs {
    None,
    Keys(Box<Relay>, Vec<Option<Box<KeyGen>>>),
    Pool(Box<PoolRelay>, Vec<Option<Making>>),
}

struct Play<'a> {
    v: &'a mut Vectors,
    form: Form,
    own: Vec<[u8; 32]>,
    description: Vec<u8>,
    data: Vec<u8>,
    ks: Vec<Keeper>,
    sets: BTreeMap<Parties, (Coordinator, Vec<Name>)>,
    /// The set, its parties by place (from 0), the requests at which the last run stopped, and the replies to them.
    set: Parties,
    ids: Vec<usize>,
    asks: Vec<Vec<u8>>,
    replies: Vec<Vec<u8>>,
    runs: Runs,
    lists: u8,
    refused: usize,
}

impl<'a> Play<'a> {
    fn new(v: &'a mut Vectors, form: Form, row: u8, t: u8, n: usize, team: Parties) -> Self {
        let w = keys::keygen(&mut Meter::new(n), form, row, t, n, team, SEEDS).unwrap();
        v.bytes(&format!("key {} {row} {t} {n} {team}", form as u8), &w.group.gid()[..16]);
        let (ks, sets) = (w.signers.into_iter().map(Keeper::new).collect(), BTreeMap::new());
        let (own, description, data, runs) = (w.seeds, w.description, w.data, Runs::None);
        let (ids, asks, replies) = (vec![], vec![], vec![]);
        Play {
            v,
            form,
            own,
            description,
            data,
            ks,
            sets,
            set: 0,
            ids,
            asks,
            replies,
            runs,
            lists: 0,
            refused: 0,
        }
    }
    fn on(&mut self, set: Parties) -> &mut (Coordinator, Vec<Name>) {
        let new = || (Coordinator::new(group(&self.description, &self.data).unwrap(), set).unwrap(), vec![]);
        let x = self.sets.entry(set).or_insert_with(new);
        (self.set, self.ids) = (set, x.0.places().iter().map(|&i| usize::from(i) - 1).collect());
        x
    }
    fn counts(&self, at: usize) -> String {
        let k = &self.ks[self.ids[at]];
        format!("{}/{}", k.free(), k.lists().len())
    }
    fn all_counts(&self) -> String {
        (0..self.ids.len()).map(|at| self.counts(at)).collect::<Vec<_>>().join(" ")
    }
    /// Makes a pool, and gives the pool of each place to the keeper that stands turn places later.
    fn pool(&mut self, set: Parties, attempts: u16, kits: u16, number: u64, turn: usize) -> bool {
        self.on(set);
        let signers: Vec<&Signer> = self.ks.iter().map(Keeper::signer).collect();
        let (g, mut meter) = (self.sets[&set].0.group(), Meter::new(signers.len()));
        let (made, seen) =
            pools::pool(&mut meter, g, &signers, set, (attempts, kits), SEEDS, number).unwrap();
        let keep = |(at, p): (usize, _)| self.ks[self.ids[(at + turn) % self.ids.len()]].keep(p).is_ok();
        let kept: Vec<bool> = made.into_iter().enumerate().map(keep).collect();
        self.v.text(&format!("pool {set} {attempts} {kits} {number} {turn}"), &format!("{kept:?}"));
        let all = kept.iter().all(|&x| x);
        if all {
            let (c, names) = self.on(set);
            names.push(c.keep(seen).unwrap());
        }
        all
    }
    fn name(&self, set: Parties, at: usize) -> Name {
        self.sets[&set].1[at]
    }
    fn forget(&mut self, set: Parties, at: usize) {
        let (c, names) = self.on(set);
        let name = names.remove(at);
        c.forget(&name);
        self.ids.iter().for_each(|&i| self.ks[i].forget(&name));
        self.v.text(&format!("forget {set} {at}"), &self.all_counts());
    }
    fn approvers(&self) -> Parties {
        let t = self.sets[&self.set].0.group().approvers();
        (0..16).filter(|i| self.set >> i & 1 == 1).take(t).map(|i| 1 << i).sum()
    }
    fn call(&mut self, at: usize, call: &str, x: &[u8]) -> Reply {
        let (i, none) = (self.ids[at], |()| vec![]);
        let (mut did, mut gid) = (description_id(&self.description), *self.ks[i].signer().group().gid());
        did[0] ^= u8::from(call == "list-other-description");
        gid[0] ^= u8::from(call == "list-other-key");
        let (k, own, set, msg) = (&mut self.ks[i], i as u16 + 1, self.set, [self.lists]);
        let fresh: [u8; 96] = match call {
            "toss-zero" => std::array::from_fn(|m| u8::from(m >= 48)),
            "toss-zero-later" => std::array::from_fn(|m| u8::from(m < 48)),
            "toss-equal" => [1; 96],
            _ => SEEDS.get("pool", i, 99),
        };
        match call {
            "commit" => k.commit(x),
            "open" => k.open(x),
            "take" => k.take(x).map(none),
            "list" | "list-other-description" | "list-other-key" => {
                k.list(x, &did, &gid, own, set, b"c", &msg)
            }
            "list-other-party" => k.list(x, &did, &gid, own + 1, set, b"c", &msg),
            "list-other-set" => k.list(x, &did, &gid, own, set ^ 12, b"c", &msg),
            "help" => k.help(x),
            "decline" => k.decline(x).map(none),
            "score" => k.score(x),
            "release" => k.release(x),
            "reclaim" => k.reclaim(x).map(none),
            "flags" => k.flags(x),
            "call" | "free" => k.call(x),
            "start" => KeyGen::start(&self.own[i], x, &SEEDS.get("run", i, 99)).map(|r| r.1),
            "start-zero-seed" => KeyGen::start(&[0; 32], x, &SEEDS.get("run", i, 99)).map(|r| r.1),
            "start-zero" => KeyGen::start(&self.own[i], x, &[0; 32]).map(|r| r.1),
            "start-own" => KeyGen::start(&self.own[i], x, &self.own[i]).map(|r| r.1),
            "check" => group(&self.description, x).map(|g| g.gid().to_vec()),
            "recover" => Signer::recover(&self.own[i], &self.description, x).map(|s| vec![s.party() as u8]),
            "recover-stranger" => Signer::recover(&[7; 32], &self.description, x).map(|_| vec![]),
            "step" => match &mut self.runs {
                Runs::Keys(_, runs) => match runs[at].take().expect("a run").reply(x)? {
                    Keying::Round(run, m) => Ok((runs[at] = Some(run), m).1),
                    Keying::Certified(m) => Ok(m),
                },
                Runs::Pool(_, runs) => match runs[at].take().expect("a run").step(k.signer(), x)? {
                    Made::Round(run, m) => Ok((runs[at] = Some(*run), m).1),
                    Made::Kept(_) => Ok(vec![]),
                },
                Runs::None => panic!("no run"),
            },
            _ => k.signer().toss(x, &fresh).map(|r| r.1),
        }
    }
    /// A call on the edited request of a place.
    fn played(&mut self, at: usize, call: &str, e: Edit) -> Reply {
        let (x, words) = edited(&self.asks[at], e);
        let r = self.call(at, call, &x);
        self.v.text(&format!("try {at} {call} {words}"), &format!("{} {}", verdict(&r), self.counts(at)));
        r
    }
    /// A call that must end as the caller expects.
    #[track_caller]
    fn tried(&mut self, at: usize, call: &str, e: Edit, passes: bool) {
        let r = self.played(at, call, e);
        assert_eq!(r.is_ok(), passes, "{call} at place {at}");
        self.refused += usize::from(!passes);
        self.replies[at] = r.unwrap_or_default();
    }
    #[track_caller]
    fn no(&mut self, at: usize, call: &str, edits: &[Edit]) {
        edits.iter().for_each(|&e| self.tried(at, call, e, false));
    }
    #[track_caller]
    fn yes(&mut self, at: usize, call: &str, e: Edit) {
        self.tried(at, call, e, true);
    }
    /// A refusal that uses up the state, so that the true request is refused after it.
    #[track_caller]
    fn spends(&mut self, at: usize, call: &str, e: Edit, honest: &str) {
        self.tried(at, call, e, false);
        self.tried(at, honest, Same, false);
    }
    fn stop(&mut self, name: String, asks: Vec<Vec<u8>>) {
        self.v.bytes(&name, &digest(&asks.concat())[..8]);
        (self.replies, self.asks) = (vec![vec![]; asks.len()], asks);
    }
    /// All places take their requests, unless the run stops here.
    fn each(&mut self, step: &str, asks: &[Vec<u8>], stop: &mut (&str, usize)) -> Option<Vec<Vec<u8>>> {
        stop.1 -= usize::from(step == stop.0);
        if step == stop.0 && stop.1 == 0 {
            self.asks = asks.to_vec();
            return None;
        }
        let approves = |p: &Self, at: usize| step != "list" || p.approvers() >> p.ids[at] & 1 == 1;
        let one =
            |at: usize| self.call(at, if approves(self, at) { step } else { "help" }, &asks[at]).unwrap();
        Some((0..asks.len()).map(one).collect())
    }
    fn block(&mut self, count: usize, stop: &mut (&str, usize)) -> Option<()> {
        let (set, n) = (self.set, self.ids.len());
        let (c, names) = self.on(set);
        let (b, ask) = c.commit(names.last().unwrap(), count).unwrap();
        let r = self.each("commit", &vec![ask; n], stop)?;
        let (b, asks) = b.committed(&self.on(set).0, &r).unwrap();
        let r = self.each("open", &asks, stop)?;
        let ask = b.opened(&mut self.on(set).0, &r).unwrap();
        self.each("take", &vec![ask; n], stop).map(drop)
    }
    fn list(&mut self, plan: Plan, stop: &mut (&str, usize)) -> Option<()> {
        self.lists += 1;
        let (set, n, approvers, msg) = (self.set, self.ids.len(), self.approvers(), [self.lists]);
        let steps =
            if self.form == Three { ["score", "release", "reclaim"] } else { ["flags", "call", "free"] };
        let (c, names) = self.on(set);
        let (mut s, ask) = c.list(names.last().unwrap(), approvers, plan, b"c", &msg).unwrap();
        let mut r = self.each("list", &vec![ask; n], stop)?;
        loop {
            (s, r) = match s.step(&mut self.on(set).0, &r).unwrap() {
                Next::Test(s, x) => (s, self.each(steps[0], &x, stop)?),
                Next::Call(s, x) => (s, self.each(steps[1], &x, stop)?),
                Next::Released(_, x) => return self.each(steps[2], &x, stop).map(drop),
                Next::Spent(name) => {
                    self.ids.iter().for_each(|&i| self.ks[i].close(&name));
                    return Some(());
                }
            };
        }
    }
    /// Runs a block of this many attempts, or lists of this many places, up to the nth request for a step.
    fn reach(&mut self, set: Parties, step: &str, nth: usize, places: usize) {
        self.on(set);
        let plan = Plan { places, first: 2, later: 2, slots: if self.form == Slots { 2 } else { 0 } };
        if ["commit", "open", "take"].contains(&step) {
            self.block(places, &mut (step, nth));
        } else {
            loop {
                while self.on(set).0.free() < places {
                    self.block(6, &mut ("", 1));
                }
                if self.list(plan, &mut (step, nth)).is_none() {
                    break;
                }
            }
        }
        self.stop(format!("reach {set} {step} {nth} {places}"), self.asks.clone());
    }
    /// One whole block.
    fn stock(&mut self, set: Parties, count: usize) {
        self.on(set);
        self.block(count, &mut ("", 1));
        self.v.text(&format!("stock {set} {count}"), &self.all_counts());
    }
    /// Closes all lists and drops all blocks.
    fn end(&mut self) {
        for &i in &self.ids {
            self.ks[i].lists().iter().for_each(|name| self.ks[i].close(name));
            self.ks[i].drop_blocks();
        }
        self.v.text("end", &self.all_counts());
    }
    /// The same, and then the parties decline a list on the stock of the coordinator.
    fn spend(&mut self) {
        self.end();
        if self.sets[&self.set].0.free() > 0 {
            self.reach(self.set, "list", 1, self.sets[&self.set].0.free());
            (0..self.ids.len()).for_each(|at| self.yes(at, "decline", Same));
        }
    }
    fn next_asks(&mut self) -> Vec<Vec<u8>> {
        match &mut self.runs {
            Runs::Keys(relay, _) => relay.round(&self.replies).unwrap(),
            Runs::Pool(relay, _) => relay.round(&self.replies).unwrap(),
            Runs::None => panic!("no run"),
        }
    }
    /// Carries a run on, through this many rounds, and stops at the requests that follow.
    fn go(&mut self, rounds: usize) {
        let mut asks = self.next_asks();
        for _ in 1..rounds {
            self.replies = self.each("step", &asks, &mut ("", 1)).unwrap();
            asks = self.next_asks();
        }
        self.stop(format!("go {rounds}"), asks);
    }
    /// Stops at the first request of a pool of 16 attempts, and starts a run at each place.
    fn making(&mut self, set: Parties, number: u64) {
        let kits = if self.form == Three { 16 } else { 0 };
        let (relay, ask) = PoolRelay::begin(self.on(set).0.group(), set, 16, kits).unwrap();
        let toss = |&i: &usize| self.ks[i].signer().toss(&ask, &SEEDS.get("pool", i, number)).unwrap();
        let (runs, replies): (Vec<_>, Vec<_>) = self.ids.iter().map(toss).map(|(m, x)| (Some(m), x)).unzip();
        self.stop(format!("making {set} {number}"), vec![ask; runs.len()]);
        (self.runs, self.replies) = (Runs::Pool(Box::new(relay), runs), replies);
    }
    /// Stops at the description, and starts a run of key generation at each party.
    fn keying(&mut self, number: u64) {
        self.ids = (0..self.own.len()).collect();
        let start = |&i: &usize| KeyGen::start(&self.own[i], &self.description, &SEEDS.get("run", i, number));
        let both = self.ids.iter().map(|i| start(i).unwrap()).map(|(run, x)| (Some(Box::new(run)), x));
        let (runs, replies): (Vec<_>, Vec<_>) = both.unzip();
        self.stop(format!("keying {number}"), vec![self.description.clone(); runs.len()]);
        (self.runs, self.replies) =
            (Runs::Keys(Box::new(Relay::new(&self.description).unwrap()), runs), replies);
    }
    fn stored(&mut self) {
        self.ids = (0..self.own.len()).collect();
        self.stop("stored".into(), vec![self.data.clone(); self.own.len()]);
    }
}

/// Key generation among four parties.
fn keys(p: &mut Play) {
    let three = p.form == Three;
    p.keying(0);
    p.no(0, "start", &[Put(0, &[2]), Put(1, &[3]), Put(2, &[0]), Put(2, &[17]), Put(3, &[1]), Put(3, &[5])]);
    p.no(0, "start", &[Cut(1), Add, Flip(12), Splice(4, 1, &[5]), Put(5, &[5])]);
    let first = p.description[12..2604].to_vec();
    p.no(0, "start", &[Put(2604, &first)]);
    if three {
        p.no(0, "start", &[Put(1, &[1]), Put(2, &[1]), Put(2, &[13]), Put(3, &[4]), Put(6, &[3])]);
        p.yes(0, "start", Put(2, &[8]));
    } else {
        p.no(
            0,
            "start",
            &[Put(1, &[0]), Put(2, &[2]), Put(6, &[6]), Put(6, &[1]), Put(6, &[7]), Put(6, &[17])],
        );
        p.yes(0, "start", Put(6, &[9]));
        p.yes(0, "start", Put(3, &[4]));
    }
    p.no(1, "start-zero-seed", &[Same]);
    p.no(1, "start-zero", &[Same]);
    p.no(1, "start-own", &[Same]);
    p.yes(1, "start", Same);
    // Round 1: the own entry, the digest of an empty deal, lengths, and a reply of round 1 that comes again in round 2.
    p.keying(0);
    p.go(1);
    let entry = |i: isize| (0..i).map(|j| 32 + if three { 96 } else { 64 } + 64 * (3 - j)).sum::<isize>();
    p.no(0, "step", &[Flip(0)]);
    p.no(1, "step", &[Flip(entry(if three { 3 } else { 1 }) - 1)]);
    p.no(2, "step", &[Cut(1)]);
    p.no(3, "step", &[Add]);
    p.keying(0);
    p.go(1);
    p.yes(0, "step", Flip(entry(1)));
    p.no(0, "step", &[Same]);
    // Round 2: a signature, a key and a coin under it, and the own signature.
    p.keying(0);
    p.go(2);
    p.no(0, "step", &[Flip(-1)]);
    p.no(1, "step", &[Flip(0)]);
    p.no(2, "step", &[Flip(1599)]);
    p.no(3, "step", &[Flip(-1)]);
    // Round 3: a tag, a ciphertext and a deal. Identifiers and hidden images fail later.
    p.keying(0);
    p.go(3);
    p.yes(0, "step", Same);
    p.no(1, "step", &[Flip(0)]);
    p.no(2, "step", &[Flip(-1)]);
    p.no(3, "step", &[Flip(-1569)]);
    let (holder, places) = if three { (2, [192, 400, 3000]) } else { (1, [256, 460, 3000]) };
    for at in places {
        p.keying(0);
        p.go(3);
        (0..4).for_each(|x| p.yes(x, "step", if x == holder { Flip(at) } else { Same }));
        p.go(1);
        p.no(holder, "step", &[Same]);
        p.yes(0, "step", Same);
        p.no(3, "step", &[Flip(0)]);
    }
    // An honest run that ends at the key check.
    p.keying(if three { 27 } else { 64 });
    p.go(4);
    let refused = (0..4).filter(|&at| p.played(at, "step", Same).is_err()).count();
    assert!(refused > 0);
    p.refused += refused;
    p.stored();
    let len = p.description.len() as isize;
    p.no(
        0,
        "check",
        &[Flip(0), Flip(8), Flip(len + 4), Flip(len + 68), Flip(len + 170), Flip(-1), Flip(-4628)],
    );
    p.no(0, "check", &[Cut(1), Add, Put(len as usize + 3000, &[255; 6])]);
    p.yes(0, "check", Same);
    p.no(3, "recover", &[Flip(-4628), Flip(11)]);
    p.no(3, "recover-stranger", &[Same]);
    (0..4).for_each(|x| p.yes(x, "recover", Same));
}

fn tosses(p: &mut Play, set: Parties, without: Parties) {
    p.making(set, 50);
    let top = 1 << set.ilog2();
    let sets =
        [0, 3, set ^ 1, set ^ 4, set | without, without, set ^ top | 1 << 15].map(Parties::to_le_bytes);
    p.no(0, "toss", &[Flip(0), Cut(1), Add, Top(65), Put(66, &[0, 0]), Put(66, &[16, 16])]);
    sets.iter().for_each(|x| p.no(0, "toss", &[Put(64, x)]));
    p.no(0, "toss-zero", &[Same]);
    p.yes(0, "toss", Same);
    if p.form == Three {
        p.no(0, "toss", &[Put(66, &[17]), Put(68, &[17]), Put(66, &[32]), Put(66, &[16, 0, 16, 16])]);
        p.no(0, "toss", &[Put(66, &[17, 0, 32]), Put(66, &[17, 0, 17])]);
        p.no(0, "toss-zero-later", &[Same]);
        p.no(0, "toss-equal", &[Same]);
        p.yes(0, "toss", Put(66, &[0, 16, 0, 16]));
    } else {
        p.no(0, "toss", &[Put(64, &[0b11011]), Put(66, &[1, 16])]);
        p.yes(0, "toss", Put(66, &[0, 16]));
        p.yes(0, "toss", Put(66, &[1]));
        p.yes(0, "toss-equal", Same);
        p.making(set, 50);
        p.go(1);
        p.no(0, "step", &[Flip(0)]);
        p.no(1, "step", &[Cut(1)]);
        p.no(2, "step", &[Add]);
        p.yes(3, "step", Flip(0));
    }
}

/// The rounds of a pool of three signers on a circuit of 26 layers.
fn kits(p: &mut Play, set: Parties) {
    let cases = [
        (1, [Flip(0), Flip(255), Cut(1)]),
        (1, [Add, Flip(128), Flip(-1)]),
        (2, [Flip(0), Flip(0), Add]),
        (3, [Cut(1), Add, Cut(2)]),
        (29, [Flip(0), Flip(-1), Flip(-33)]),
        (29, [Flip(-417), Add, Cut(1)]),
        (30, [Flip(0), Flip(127), Flip(128)]),
        (30, [Flip(-1), Add, Flip(95)]),
        (31, [Flip(0), Flip(32), Flip(64)]),
        (31, [Flip(64), Flip(-1), Add]),
    ];
    for (round, edits) in cases {
        p.making(set, 50);
        p.go(round);
        (0..3).for_each(|at| p.no(at, "step", &edits[at..at + 1]));
    }
    // A changed string of a gate passes its layer, and fails the MACs on its link.
    p.making(set, 50);
    p.go(5);
    (0..3).for_each(|at| p.yes(at, "step", if at == 1 { Flip(0) } else { Same }));
    p.go(24);
    (0..3).for_each(|at| p.tried(at, "step", Same, at == 2));
    p.making(set, 50);
    p.go(31);
    (0..3).for_each(|at| p.yes(at, "step", Same));
}

fn blocks(p: &mut Play, set: Parties, attempts: u16) {
    let (n, end) = (p.on(set).0.places().len(), (attempts - 1).to_le_bytes());
    p.reach(set, "commit", 1, 2);
    p.no(0, "commit", &[Cut(1), Add, Flip(0), Put(18, &[0]), Put(18, &[65]), Put(16, &end)]);
    (0..n).for_each(|at| p.yes(at, "commit", Same));
    p.no(0, "commit", &[Same]);
    p.end();
    p.reach(set, "commit", 1, 1);
    let before = [p.asks[0][16] - 1];
    p.no(0, "commit", &[Put(16, &before)]);
    p.reach(set, "open", 1, 1);
    p.spends(0, "open", Flip(19), "open");
    p.spends(1, "open", Cut(1), "open");
    p.spends(2, "open", Put(18, &[2]), "open");
    p.end();
    p.reach(set, "open", 1, 1);
    let len = p.asks[0].len();
    p.yes(0, "open", Same);
    p.no(0, "open", &[Same]);
    p.spends(1, "take", Splice(19, len - 19, &vec![0; 48 * n]), "open");
    p.no(2, "open", &[Flip(0), Flip(16), Cut(len - 18)]);
    p.yes(2, "open", Flip(19));
    p.end();
    p.reach(set, "open", 1, 2);
    let one = [&[1][..], &p.asks[1][19..19 + 64 * n]].concat();
    p.spends(0, "open", Add, "open");
    p.spends(1, "open", Splice(18, one.len() + 1920, &one), "open");
    p.end();
    p.reach(set, "take", 1, 2);
    p.spends(0, "take", Flip(-1), "take");
    p.spends(1, "take", Flip(19 + 48), "take");
    p.spends(2, "take", Add, "take");
    p.spend();
    p.reach(set, "take", 1, 2);
    p.spends(0, "take", Put(18, &[1]), "take");
    p.yes(1, "take", Same);
    p.no(1, "take", &[Same]);
    p.spends(2, "open", Same, "take");
    p.spend();
    p.reach(set, "take", 1, 1);
    (0..2).for_each(|at| p.spends(at, "take", Flip(19), "take"));
    p.spend();
}

/// A list of two places on one pool. The last place helps, and place 0 has a free attempt on a pool of the other set.
fn lists(p: &mut Play, set: Parties, other: Parties) {
    let foreign = p.name(other, 0);
    p.reach(set, "list", 1, 2);
    let (ask, last, wrong) = (p.asks[0].clone(), p.ids.len() - 1, if p.form == Slots { 0 } else { 1 });
    let (own, first) = (&ask[..16], &ask[24..26]);
    let many = [&[65][..], &ask[23..26].repeat(65)].concat();
    let under = |name: &[u8], j: &[u8]| [&[1][..], name, &[2], &ask[23..26], &[1], j].concat();
    let helper = (1u16 << p.ids[last]).to_le_bytes();
    p.no(0, "list", &[Flip(0), Splice(22, 7, &[0]), Splice(22, 7, &many), Put(20, &[wrong]), Put(20, &[9])]);
    p.no(0, "list", &[Put(18, &[0]), Put(18, &set.to_le_bytes()), Top(19), Put(23, &[1]), Put(24, &[255])]);
    p.no(
        0,
        "list",
        &[Put(27, first), Splice(21, 8, &under(own, first)), Splice(21, 8, &under(&foreign, &[0, 0]))],
    );
    p.no(0, "list", &[Flip(-1), Flip(-2), Add, Put(29, &[9]), Cut(3), Put(21, &[9])]);
    p.no(0, "list-other-description", &[Same]);
    p.no(0, "list-other-key", &[Same]);
    p.no(0, "list-other-party", &[Same]);
    p.no(0, "list-other-set", &[Same]);
    p.no(0, "help", &[Same]);
    p.no(last, "help", &[Flip(16), Put(18, &helper), Splice(18, 2, &[p.approvers() as u8 & !1, 128])]);
    p.no(1, "decline", &[Splice(22, 7, &[0]), Splice(22, 7, &many), Cut(3)]);
    p.yes(1, "decline", Flip(16));
    p.yes(0, "list", Splice(21, 8, &under(own, &ask[27..29])));
    p.no(0, "list", &[Same]);
    p.yes(0, "decline", Same);
    p.yes(1, "decline", Splice(22, 7, &[&[1][..], first.len().to_le_bytes()[1..2].as_ref(), first].concat()));
    p.no(1, "list", &[Same]);
    p.yes(last, "help", Flip(-1));
    let sets = [other.to_le_bytes(), (other ^ 1).to_le_bytes()].concat();
    let under = |name: &[u8]| [name, &sets, &ask[20..21], &[1], &foreign, &[1, 1, 0, 0]].concat();
    p.no(0, "help", &[Splice(0, 29, &under(own))]);
    p.yes(0, "help", Splice(0, 29, &under(&foreign)));
    p.end();
}

fn three_signers(p: &mut Play, set: Parties, kits: u16) {
    p.reach(set, "score", 1, 2);
    p.spends(0, "score", Flip(19), "score");
    p.yes(1, "score", Flip(19 + 64));
    p.spends(2, "score", Cut(1), "score");
    p.end();
    p.reach(set, "score", 1, 2);
    p.no(0, "score", &[Flip(0), Cut(100)]);
    p.spends(0, "score", Put(16, &[0]), "score");
    p.spends(1, "score", Put(16, &[3]), "score");
    p.spends(2, "score", Put(17, &(kits - 1).to_le_bytes()), "score");
    p.reach(set, "score", 1, 2);
    p.spends(0, "release", Splice(16, 99, &[1]), "score");
    p.spends(1, "reclaim", Splice(16, 99, &[0; 32]), "score");
    p.spends(2, "flags", Splice(16, 35, &[0, 1]), "score");
    p.reach(set, "score", 1, 2);
    p.spends(0, "score", Flip(19 + 64), "score");
    p.spends(1, "score", Put(17, &[0]), "score");
    p.yes(2, "score", Same);
    p.no(2, "score", &[Same]);
    p.reach(set, "score", 1, 2);
    p.spends(0, "score", Add, "score");
    p.end();
    // The first Score again after Release, with the true coin, a further place and a new kit.
    p.reach(set, "score", 1, 3);
    let kit = p.asks[0][17] + 2;
    p.yes(0, "score", Same);
    p.yes(0, "release", Splice(16, 99, &[1, 0, 0]));
    p.no(0, "score", &[Put(16, &[1, kit])]);
    p.end();
    p.reach(set, "score", 2, 4);
    p.spends(0, "score", Top(-1), "score");
    p.spends(1, "score", Add, "score");
    p.yes(2, "score", Flip(-1));
    p.end();
    p.reach(set, "score", 2, 4);
    let below = [p.asks[0][17] - 1];
    p.spends(0, "score", Put(16, &[3]), "score");
    p.spends(1, "score", Put(17, &below), "score");
    p.spends(2, "call", Splice(16, 5, &[0; 33]), "score");
    p.reach(set, "release", 1, 6);
    p.spends(0, "release", Put(16, &[0]), "release");
    p.spends(1, "release", Put(16, &[3]), "release");
    p.spends(2, "release", Top(-1), "release");
    p.reach(set, "release", 1, 6);
    (0..3).for_each(|at| p.yes(at, "release", Same));
    p.no(0, "score", &[Splice(16, 1, &[1, kits as u8 - 1, 0])]);
    p.no(1, "release", &[Same]);
    p.no(2, "reclaim", &[Splice(16, 3, &[0; 32])]);
    p.reach(set, "reclaim", 1, 6);
    p.spends(0, "reclaim", Flip(-1), "reclaim");
    p.spends(1, "reclaim", Add, "reclaim");
    p.yes(2, "reclaim", Same);
    p.no(2, "reclaim", &[Same]);
    p.spend();
}

fn two_pairs(p: &mut Play, set: Parties) {
    let (slots, call) = if p.form == Slots { (true, "free") } else { (false, "call") };
    p.reach(set, "open", 1, 1);
    p.spends(0, "open", Flip(-1), "open");
    p.yes(1, "open", Same);
    p.end();
    p.reach(set, "flags", 1, 3);
    p.spends(0, "flags", Flip(18), "flags");
    p.yes(1, "flags", Flip(-1));
    p.spends(2, "flags", Put(16, &[1]), "flags");
    p.spends(3, "flags", Put(17, &[0]), "flags");
    p.end();
    p.reach(set, "flags", 1, 3);
    p.spends(0, "flags", Put(17, &[4]), "flags");
    p.spends(1, "flags", Cut(1), "flags");
    p.spends(2, "flags", Flip(-1), "flags");
    p.spends(3, "call", Splice(16, 66, &[0; 33]), "flags");
    p.reach(set, "flags", 1, 3);
    p.spends(0, "score", Splice(16, 2, &[[1].as_ref(), &[0; 34]].concat()), "flags");
    p.spends(1, "release", Splice(16, 66, &[1]), "flags");
    p.spends(2, "reclaim", Splice(16, 66, &[0; 32]), "flags");
    p.tried(3, "flags", Put(17, &[1]), !slots);
    p.end();
    p.reach(set, "flags", 1, 3);
    p.spends(0, "flags", Add, "flags");
    p.reach(set, "list", 1, 1);
    p.tried(0, "list", Put(20, &[1]), slots);
    p.tried(1, "list", Put(20, &[8]), slots);
    p.end();
    p.reach(set, "flags", 1, 3);
    (0..4).for_each(|at| p.yes(at, "flags", Same));
    p.no(0, "flags", &[Same]);
    p.no(1, "flags", &[Cut(64)]);
    p.tried(2, "flags", Splice(16, 66, &[2, 1]), !slots);
    p.no(3, "flags", &[Splice(16, 66, &[2, 2])]);
    p.end();
    p.reach(set, call, 1, 6);
    p.spends(0, call, Flip(-1), call);
    p.spends(1, call, Flip(16), call);
    p.spends(2, call, Add, call);
    p.yes(3, call, Same);
    p.no(3, call, &[Same]);
    p.spend();
}

/// Lists that name a new pool and hold attempts of the one before. Ending either pool ends such a list.
fn two_pools(p: &mut Play, set: Parties, step: &str) {
    p.stock(set, 6);
    p.reach(set, "list", 1, 1);
    let (ask, kits) = (p.asks[0].clone(), if p.form == Three { 16 } else { 0 });
    assert!(p.pool(set, 16, kits, 60, 0));
    let name = p.name(set, 1);
    let renamed = [&name[..], &ask[16..21], &[1], &ask[..16], &[1, 1], &ask[24..26]].concat();
    p.tried(0, "list", Splice(0, 26, &renamed), p.form == Three);
    p.end();
    p.stock(set, 1);
    p.reach(set, step, 1, 2);
    p.yes(0, step, Same);
    p.forget(set, 1);
    p.no(1, step, &[Same]);
    assert!(p.pool(set, 16, kits, 61, 0));
    p.stock(set, 3);
    p.reach(set, step, 1, 4);
    p.yes(0, step, Same);
    p.forget(set, 0);
    p.no(1, step, &[Same]);
    p.reach(set, "open", 1, 1);
    p.forget(set, 0);
    p.no(1, "open", &[Same]);
}

/// The caps on lists, blocks, attempts and pools, and the names of pools.
fn caps(p: &mut Play, set: Parties) {
    assert!(p.pool(set, 4096, 0, 70, 0));
    for count in 0..17 {
        p.reach(set, "list", 1, 1);
        p.tried(0, "list", Same, count < 16);
    }
    p.end();
    p.stock(set, 2);
    p.reach(set, "commit", 1, 1);
    let (first, free) = (u16::from(p.asks[0][16]), p.ks[p.ids[0]].free() as u8);
    let head = |a: u16, count: u8| [a as u8, (a >> 8) as u8, count];
    (0..17).for_each(|m| p.tried(0, "commit", Put(16, &head(first + m, 1)), m < 16));
    p.end();
    p.reach(set, "list", 1, 2);
    p.yes(0, "list", Same);
    p.reach(set, "commit", 1, 1);
    (1..16).for_each(|m| p.yes(0, "commit", Put(16, &head(64 * m, 64))));
    p.no(0, "commit", &[Put(16, &head(1024, 65 - free))]);
    p.yes(0, "commit", Put(16, &head(1024, 64 - free)));
    p.end();
    assert!(!p.pool(set, 1, 0, 71, 1) && !p.pool(set, 4096, 0, 70, 0));
    let mut number = 72;
    while p.pool(set, 1, 0, number, 0) {
        number += 1;
    }
    p.forget(set, 1);
    assert!(!p.pool(set, 1, 0, 72, 0) && p.pool(set, 1, 0, number + 1, 0) && number == 72 + 14);
}

/// Sums on the grids whose halves travel as digits: a group out of range, and a bit after the last group.
fn digits(p: &mut Play, half: usize) {
    assert!(p.pool(15, 4, 0, 0, 0));
    // A refused Open takes no link key.
    p.reach(15, "open", 1, 1);
    let link = 275 + 2 * half;
    let both = [p.asks[0][link - 1] | 128, p.asks[0][link] ^ 1];
    p.no(0, "open", &[Put(link - 1, &both)]);
    p.reach(15, "open", 1, 1);
    p.spends(0, "open", Put(275 + 384, &[255; 8]), "open");
    p.spends(1, "open", Top(275 + half as isize - 1), "open");
    p.no(2, "open", &[Put(275 + 2 * half - 3, &[255, 255, 3])]);
    p.yes(3, "open", Flip(275));
    p.reach(15, "open", 1, 1);
    p.yes(0, "open", Same);
}

#[test]
fn refusals_meet_their_vectors() {
    let head = "A script of runs and of calls on their requests, which tests/refusals.rs explains. An edit is a place, a\n\
                length and new bytes. A verdict is refused or a digest, with the free attempts and the open lists.";
    let mut v = Vectors::open(format!("{}/vectors/refusals.txt", env!("CARGO_MANIFEST_DIR")), head);
    let mut refused = 0;
    let mut p = Play::new(&mut v, Three, 2, 2, 4, 0);
    keys(&mut p);
    tosses(&mut p, 0b0111, 0b1110);
    kits(&mut p, 0b0111);
    assert!(p.pool(0b1011, 16, 16, 0, 0) && p.pool(0b0111, 128, 128, 1, 0));
    p.stock(0b1011, 1);
    blocks(&mut p, 0b0111, 128);
    lists(&mut p, 0b0111, 0b1011);
    three_signers(&mut p, 0b0111, 128);
    two_pools(&mut p, 0b0111, "score");
    refused += p.refused;
    let mut p = Play::new(&mut v, Pairs, 13, 3, 4, 0b0011);
    keys(&mut p);
    refused += p.refused;
    for (form, row) in [(Pairs, 13), (Slots, 14)] {
        let mut p = Play::new(&mut v, form, row, 3, 5, 0b00101);
        tosses(&mut p, 0b01111, 0b11010);
        assert!(p.pool(0b10111, 1, 0, 0, 0) && p.pool(0b01111, 200, 0, 1, 0));
        p.stock(0b10111, 1);
        blocks(&mut p, 0b01111, 200);
        lists(&mut p, 0b01111, 0b10111);
        two_pairs(&mut p, 0b01111);
        two_pools(&mut p, 0b01111, "flags");
        if form == Pairs {
            caps(&mut p, 0b01111);
        }
        refused += p.refused;
    }
    for (row, half) in [(15, 813), (16, 826)] {
        let mut p = Play::new(&mut v, Pairs, row, 2, 4, 0b1001);
        digits(&mut p, half);
        refused += p.refused;
    }
    v.text("refused", &refused.to_string());
    v.finish();
}
