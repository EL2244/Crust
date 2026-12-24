//! Dealt keys on each kind, and a block step by step, for tests that change a message or the order of steps.
use super::{Run, Source, keys};
use glaze_helped::coordinator::{Committed, Coordinator, Session};
use glaze_helped::key::{Key, Outside, Store};
use glaze_helped::rows::{Kind, Plan, find};
use glaze_helped::session::Pool;
use glaze_helped::{Abort, Layout};
use harness::Meter;
use harness::seed::Seeds;
use pingo::engine::Coins;
use pingo::field::Fe;
use pingo::hash::Digest;
use pingo::names;
use pingo::stream;
use pingo::wire::Reader;
use rayon::prelude::*;
use std::sync::{Arc, OnceLock};

pub const CTX: &[u8] = b"a context";
pub const MSG: &[u8] = b"a message";
pub const LAYOUT: Layout = Layout { blocks: 2, attempts: 2 };

/// A dealt key: the stores of all holders, the keys of one pool by place, and a set of approvers.
pub struct World {
    pub stores: Vec<Store>,
    pub keys: Vec<Arc<Key>>,
    pub v: u64,
    script: OnceLock<Script>,
}

/// The requests of block 0 of the pool passing, by place where they differ. The same seeds give the same messages.
pub struct Script {
    pub reveal: List,
    pub score: Vec<u8>,
    pub prove: Vec<u8>,
    pub answer: List,
}

/// Parties as a set.
pub fn set(parties: &[usize]) -> u64 {
    parties.iter().map(|i| 1 << i).sum()
}

/// x + P, the second string of 32 bytes for a field value.
pub fn second(x: &mut [u8]) {
    let mut carry = 0;
    for i in 0..32 {
        let sum = x[i] as u16 + [0xed, 0xff, 0x7f][(i > 0) as usize + (i == 31) as usize] + carry;
        (x[i], carry) = (sum as u8, sum >> 8);
    }
}

/// Runs work on threads of its own. A value that is made once must not wait for threads that wait for it.
fn apart<T: Send>(work: impl FnOnce() -> T + Send) -> T {
    let run = || rayon::ThreadPoolBuilder::new().build().expect("threads").install(work);
    std::thread::scope(|s| s.spawn(run).join().expect("the work ends"))
}

/// The first dealt key that passes its check on this pool.
pub fn world(plan: &Plan, signers: &[usize], active: &[usize], v: &[usize], label: &'static str) -> World {
    let one = |s: u64| {
        let stores = keys::deal(plan, &Seeds::Fixed(label).get("deal", 0, s)).ok()?.0;
        let order = stores[0].group().places(signers, active).expect("places");
        let key = |&i: &usize| stores[i].key(signers, active).ok().map(Arc::new);
        let keys = order.iter().map(key).collect::<Option<Vec<_>>>()?;
        Some(World { stores, keys, v: set(v), script: OnceLock::new() })
    };
    apart(|| (0..8).find_map(one).expect("a key passes its check"))
}

/// 3 of 5 on a ramp. In block 0 the places 0 and 1 are active approvers, 2 an active helper, 3 an idle approver and
/// 4 an idle helper.
pub fn ramp() -> &'static World {
    static W: OnceLock<World> = OnceLock::new();
    let plan = || keys::plan(&find(Kind::Ramp, false, 5, 3).unwrap());
    W.get_or_init(|| world(&plan(), &[0, 1, 2, 3, 4], &[], &[0, 1, 3], "ramp"))
}

/// 5 of 9 with seven active, so that the slots 5 and 6 hold no keeper. In block 0 the places 0, 2, 3 and 5 are active
/// approvers, 1, 4 and 6 active helpers, 7 an idle approver and 8 an idle helper.
pub fn wide() -> &'static World {
    static W: OnceLock<World> = OnceLock::new();
    let plan = || keys::plan(&find(Kind::Ramp, false, 9, 7).unwrap());
    W.get_or_init(|| world(&plan(), &[0, 1, 2, 3, 4, 5, 6, 7, 8], &[], &[0, 2, 3, 5, 7], "wide"))
}

/// 3 of 5 on stock pieces, for the pair {1, 3} and the triangle {0, 2, 4}. The places hold the parties 3 and 4 as
/// active approvers at 1 and 2, 0 as an active helper at 0, 1 as an idle approver at 3 and 2 as an idle helper at 4.
pub fn triangle() -> &'static World {
    static W: OnceLock<World> = OnceLock::new();
    let plan = || Plan::new(&find(Kind::Triangle, true, 5, 3).unwrap(), 3, &[0b01010, 0b10101]).unwrap();
    W.get_or_init(|| world(&plan(), &[0, 1, 2, 3, 4], &[0, 3, 4], &[1, 3, 4], "triangle"))
}

pub const SIGNERS: [usize; 9] = [0, 1, 5, 9, 10, 13, 17, 21, 24];
pub const ACTIVE: [usize; 6] = [1, 5, 9, 13, 17, 21];

/// Six teams among 25. The places hold the parties 1, 5, 9, 13, 17 (keepers), 21, then 0, 10 and 24. The keeper 5,
/// the active signer 21, the idle signer 10 and the holders 3 and 22 outside the signer set approve.
pub fn teams() -> &'static World {
    static W: OnceLock<World> = OnceLock::new();
    let plan = || keys::plan(&find(Kind::Teams, false, 25, 6).unwrap());
    W.get_or_init(|| world(&plan(), &SIGNERS, &ACTIVE, &[3, 5, 10, 21, 22], "six teams"))
}

/// The same teams at T_0 = f + 2, on an open key or a closed one. The keepers 5 and 13, the active signer 21 and the
/// idle signers 0, 10 and 24 approve.
pub fn six(closed: bool) -> &'static World {
    static W: [OnceLock<World>; 2] = [OnceLock::new(), OnceLock::new()];
    let row = find(Kind::Teams, false, 25, 6).unwrap();
    let plan = Plan::new(&row, 6, &keys::lists(&row)).unwrap();
    let plan = if closed { plan.close().unwrap() } else { plan };
    W[closed as usize].get_or_init(|| world(&plan, &SIGNERS, &ACTIVE, &[0, 5, 10, 13, 21, 24], "six approve"))
}

/// A ready pool with its approvers.
pub struct Rig {
    pub run: Run,
    pub w: &'static World,
    pub v: u64,
}

impl std::ops::Deref for Rig {
    type Target = Run;
    fn deref(&self) -> &Run {
        &self.run
    }
}

impl std::ops::DerefMut for Rig {
    fn deref_mut(&mut self) -> &mut Run {
        &mut self.run
    }
}

impl World {
    /// On given stores.
    pub fn on(stores: Vec<Store>, signers: &[usize], active: &[usize], v: &[usize]) -> World {
        World { keys: keys::keys(&stores, signers, active), stores, v: set(v), script: OnceLock::new() }
    }

    pub fn n(&self) -> usize {
        self.stores.len()
    }

    /// A ready pool, with dealt coins unless source names the engine.
    pub fn ready(&'static self, layout: Layout, source: Source, change: &dyn Fn(usize, &mut Pool)) -> Rig {
        let meter = &mut Meter::new(self.n());
        let run =
            super::pool(meter, &self.keys, layout, source, Seeds::Fixed("rig"), 0, change).expect("a pool");
        Rig { run, w: self, v: self.v }
    }

    /// A pool of two blocks of two attempts, each of which passes.
    pub fn passing(&'static self) -> Rig {
        self.ready(LAYOUT, Source::Middle(0), &|_, _| {})
    }

    pub fn script(&'static self) -> &'static Script {
        let make = || {
            let mut run = self.passing();
            let (mut s, reveal) = run.before_reveal(0);
            let sent = run.reveals(0, &reveal).unwrap();
            let score = run.coordinator.revealed(&mut s, &sent).unwrap();
            let sent = run.scores(0, &score).unwrap();
            let prove = run.coordinator.scored(&mut s, &sent).unwrap().unwrap().1;
            let proofs = run.proofs(0, &prove).unwrap();
            let answer = run.coordinator.proved(&mut s, &proofs).unwrap();
            Script { reveal, score, prove, answer }
        };
        self.script.get_or_init(|| apart(make))
    }

    /// The pool passing, in which one place has run its steps of block 0 before the step with this number: 0 Commit,
    /// 1 Reveal, 2 Score, 3 Prove, 4 Answer.
    pub fn before(&'static self, place: usize, step: usize) -> Rig {
        let mut run = self.passing();
        for s in run.steps_of(place).into_iter().filter(|&s| s < step) {
            run.step(place, s).expect("a step");
        }
        run
    }

    /// What a place says to a changed request of this step.
    pub fn changed(&'static self, place: usize, step: usize, change: &dyn Fn(&mut Vec<u8>)) -> Option<Abort> {
        let mut run = self.before(place, step);
        let mut request = run.request(place, step);
        change(&mut request);
        run.step_on(place, step, &request).err()
    }

    /// Approve from outside, on an approval for this key and party.
    pub fn outside(&self, party: usize, receivers: &[u8], ctx: &[u8], msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let (did, kid) = (self.keys[0].group().did, self.keys[0].group().kid);
        self.stores[party]
            .approve(receivers, &Outside { did, kid, party, ctx: ctx.to_vec(), message: msg.to_vec() })
    }

    /// The coordinator and the pools once all points of the toss are sent, with the list of Name, the requests of Toss
    /// and the points. change sees the coins of each place.
    pub fn tossed(&self, change: &dyn Fn(usize, &mut Coins)) -> (Coordinator, Vec<Pool>, Tossed) {
        let (keys, t) = (&self.keys, self.keys.len());
        let (mut c, request) =
            Coordinator::new(keys[0].group().clone(), keys[0].set(), keys[0].active(), LAYOUT).unwrap();
        let name = |p: usize| Pool::name(keys[p].clone(), &request, LAYOUT, &[p as u8; 64]).unwrap();
        let (mut pools, fresh): (Vec<_>, Vec<_>) = (0..t).map(name).unzip();
        let list = c.named(&fresh).unwrap();
        let pid = pools.iter_mut().map(|p| p.start_dealt(&list).unwrap()).last().unwrap();
        let masked = super::deal_coins(keys, &pid, LAYOUT, Source::Middle(0), &[0; 32]);
        let coins = |place| {
            let mut out = Coins { masked: masked.clone(), digest: [0; 64] };
            change(place, &mut out);
            out
        };
        c.coins_dealt(Coins { masked: masked.clone(), digest: [0; 64] });
        let plant = |(p, x): (usize, &mut Pool)| x.coins_dealt(coins(p), &[9; 32]).unwrap();
        let roots: Vec<_> = pools.iter_mut().enumerate().map(plant).collect();
        let lists = c.rooted(&roots).unwrap();
        let points = pools.iter_mut().zip(&lists).map(|(p, m)| p.toss(m).unwrap()).collect();
        (c, pools, Tossed { list, lists, points })
    }

    /// A rig on this coordinator and these pools.
    pub fn with(&'static self, coordinator: Coordinator, pools: Vec<Pool>) -> Rig {
        let mut rig = self.passing();
        rig.run.coordinator = coordinator;
        pools.into_iter().enumerate().for_each(|(place, pool)| *rig.at(place) = pool);
        rig
    }
}

pub struct Tossed {
    pub list: Vec<u8>,
    pub lists: Vec<Vec<u8>>,
    pub points: Vec<Vec<u8>>,
}

/// The end of a block.
pub struct End {
    /// Whether the sum toward each keeper is its key.
    pub opened: Vec<bool>,
    pub signature: Option<Vec<u8>>,
}

impl End {
    pub fn all(&self) -> bool {
        self.opened.iter().all(|&x| x)
    }
    pub fn none(&self) -> bool {
        self.opened.iter().all(|&x| !x) && self.signature.is_none()
    }
    pub fn signs(&self) -> bool {
        self.all() && self.signature.is_some()
    }
}

pub type List = Vec<Vec<u8>>;

impl Rig {
    pub fn at(&mut self, place: usize) -> &mut Pool {
        let party = self.order[place];
        self.pools[party].as_mut().unwrap()
    }

    pub fn approves(&self, place: usize) -> bool {
        (self.v >> self.order[place]) & 1 == 1
    }

    pub fn mu(&self, ctx: &[u8], msg: &[u8]) -> Digest {
        mldsa::hash::mu(&self.group.public.tr, ctx, msg).unwrap()
    }

    /// Reveal at an approver, on an approval for its key, set and party.
    pub fn approve(
        &mut self,
        place: usize,
        request: &[u8],
        ctx: &[u8],
        msg: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let approved = super::approval(&self.group, &self.set, self.order[place], ctx, msg);
        self.at(place).approve(request, &approved)
    }

    /// Reveal in the role that the rig's approvers give.
    pub fn reveal(&mut self, place: usize, request: &[u8]) -> Result<Vec<u8>, Abort> {
        if self.approves(place) {
            self.approve(place, request, CTX, MSG)
        } else {
            self.at(place).help(request)
        }
    }

    /// The steps of a place in block 0.
    pub fn steps_of(&self, place: usize) -> Vec<usize> {
        if self.group.slot(0, place).is_some() { vec![0, 1, 2, 3, 4] } else { vec![1, 4] }
    }

    pub fn request(&self, place: usize, step: usize) -> Vec<u8> {
        let s = self.w.script();
        [&vec![0, 0], &s.reveal[place], &s.score, &s.prove, &s.answer[place]][step].clone()
    }

    pub fn step_on(&mut self, place: usize, step: usize, request: &[u8]) -> Result<Vec<u8>, Abort> {
        let fresh = self.seeds.get(if step == 0 { "commit" } else { "score" }, self.order[place], 0);
        match step {
            0 => self.at(place).commit(request, &fresh),
            1 => self.reveal(place, request),
            2 => self.at(place).score(request, &fresh),
            3 => self.at(place).prove(request),
            _ => self.at(place).answer(request),
        }
    }

    pub fn step(&mut self, place: usize, step: usize) -> Result<Vec<u8>, Abort> {
        let request = self.request(place, step);
        self.step_on(place, step, &request)
    }

    /// One step at each listed place.
    pub fn each(
        &mut self,
        places: &[usize],
        step: impl Fn(usize, &mut Pool) -> Result<Vec<u8>, Abort> + Sync,
    ) -> Result<List, Abort> {
        let order = self.order.clone();
        let place = |i: usize| places.iter().position(|&p| order[p] == i);
        let all = self.pools.par_iter_mut().enumerate();
        let mut out: Vec<_> =
            all.filter_map(|(i, x)| place(i).map(|a| (a, step(places[a], x.as_mut().unwrap())))).collect();
        out.sort_by_key(|x| x.0);
        out.into_iter().map(|x| x.1).collect()
    }

    pub fn commits(&mut self, b: usize) -> List {
        let (request, seeds, order) = (self.coordinator.commit(b), self.seeds, self.order.clone());
        let step = |p: usize, x: &mut Pool| x.commit(&request, &seeds.get("commit", order[p], b as u64));
        let actives = self.coordinator.actives(b);
        self.each(&actives, step).expect("commit")
    }

    pub fn committed(&mut self, b: usize) -> Committed {
        let sent = self.commits(b);
        self.coordinator.committed(b, &sent).unwrap()
    }

    /// Commits, and gives the requests of Reveal by place.
    pub fn before_reveal(&mut self, b: usize) -> (Session, List) {
        let block = self.committed(b);
        self.coordinator.reveal(block, self.v, CTX, MSG).unwrap()
    }

    /// The replies of the approvers outside the signer set, by party.
    pub fn keys_from_outside(&self, b: usize) -> List {
        let away = |i: usize| (self.v >> i) & 1 == 1 && !self.set.contains(&i);
        let ask = |i| self.w.outside(i, &self.coordinator.keepers(b), CTX, MSG).unwrap();
        (0..self.w.n()).map(|i| if away(i) { ask(i) } else { Vec::new() }).collect()
    }

    /// The replies to Reveal and Approve, by party.
    pub fn reveals(&mut self, b: usize, each: &[Vec<u8>]) -> Result<List, Abort> {
        let mut out = self.keys_from_outside(b);
        for p in 0..each.len() {
            out[self.order[p]] = self.reveal(p, &each[p])?;
        }
        Ok(out)
    }

    pub fn before_score(&mut self, b: usize) -> (Session, Vec<u8>) {
        let (mut s, each) = self.before_reveal(b);
        let sent = self.reveals(b, &each).expect("reveal");
        let request = self.coordinator.revealed(&mut s, &sent).unwrap();
        (s, request)
    }

    pub fn scores(&mut self, b: usize, request: &[u8]) -> Result<List, Abort> {
        let (seeds, order, actives) = (self.seeds, self.order.clone(), self.coordinator.actives(b));
        self.each(&actives, |p, x| x.score(request, &seeds.get("score", order[p], b as u64)))
    }

    /// The first passing attempt from a number on, with the request of Prove.
    pub fn before_prove(&mut self, b: usize, from: usize) -> Option<(Session, usize, Vec<u8>)> {
        let (mut s, request) = self.before_score(b);
        let sent = self.scores(b, &request).expect("score");
        let (k, request) = self.coordinator.scored_from(&mut s, &sent, from).unwrap()?;
        Some((s, k, request))
    }

    pub fn proofs(&mut self, b: usize, request: &[u8]) -> Result<List, Abort> {
        let actives = self.coordinator.actives(b);
        self.each(&actives, |_, x| x.prove(request))
    }

    /// The proofs, and the requests of Answer by place.
    pub fn before_answer(&mut self, b: usize) -> (Session, List, List) {
        let (mut s, _, request) = self.before_prove(b, 0).expect("an attempt passes");
        let proofs = self.proofs(b, &request).expect("prove");
        let each = self.coordinator.proved(&mut s, &proofs).unwrap();
        (s, proofs, each)
    }

    pub fn answers(&mut self, each: &[Vec<u8>]) -> Result<List, Abort> {
        let all: Vec<usize> = (0..each.len()).collect();
        self.each(&all, |p, x| x.answer(&each[p]))
    }

    /// The sums toward the keepers.
    pub fn sums(&self, replies: &[Vec<u8>]) -> Vec<Fe> {
        let part = |r: &Vec<u8>, m: usize| Reader::new(&r[32 * m..]).field().unwrap();
        (0..self.group.d.row.f + 1).map(|m| replies.iter().fold(Fe::ZERO, |s, r| s + part(r, m))).collect()
    }

    /// The true keys of the keepers of a block under a view.
    pub fn lock_keys(&self, b: usize, view: &Digest) -> Vec<Fe> {
        let keepers = &self.coordinator.actives(b)[..self.group.d.row.f + 1];
        keepers.iter().map(|&p| self.keys[p].seeds().locks(view, keepers).own.unwrap()).collect()
    }

    /// What the replies to Answer give. A lock counts as open if the sum is its key under the coordinator's view or
    /// under one of the others. A signature must pass the stock verifiers.
    pub fn end_under(&self, b: usize, s: Session, replies: &[Vec<u8>], others: &[Digest]) -> End {
        let (sums, views) = (self.sums(replies), [&[*s.view()], others].concat());
        let keys: Vec<_> = views.iter().map(|vw| self.lock_keys(b, vw)).collect();
        let opened = (0..sums.len()).map(|m| keys.iter().any(|k| k[m] == sums[m])).collect();
        let signature = self.coordinator.answered(s, replies).unwrap();
        if let Some(sig) = &signature {
            harness::stock::assert_verifies(&self.group.public.pk, CTX, MSG, sig);
        }
        End { opened, signature }
    }

    pub fn end(&self, b: usize, s: Session, replies: &[Vec<u8>]) -> End {
        self.end_under(b, s, replies, &[])
    }

    /// A whole block in which an attempt passes.
    pub fn whole(&mut self, b: usize) -> End {
        let (s, _, each) = self.before_answer(b);
        let replies = self.answers(&each).expect("answer");
        self.end(b, s, &replies)
    }

    /// The pair key of two parties, of which i is a signer.
    pub fn link(&self, i: usize, j: usize) -> [u8; 32] {
        self.keys.iter().find(|k| k.party() == i).unwrap().links()[j]
    }

    /// The gate of j for the keeper i on a content, which a corrupt j computes at will.
    pub fn gate(&self, ct: &Digest, j: usize, i: usize) -> [u8; 32] {
        let mut out = [0; 32];
        stream::one("pingo/gate", &self.link(i, j), set(&[i, j]), &names::input(ct, &[j, i]))
            .squeeze(&mut out);
        out
    }

    /// Adds to the replies of the keepers the covers on what j is listed with, or takes them off: for keepers that
    /// added no cover for j, or whose sd the test knows.
    pub fn cover(&self, b: usize, ct: &Digest, j: usize, keepers: &[usize], sent: &mut List) {
        let parties: Vec<usize> = self.coordinator.actives(b).iter().map(|&p| self.order[p]).collect();
        for &i in keepers {
            let (slot, mut sd) =
                (parties.iter().position(|&x| x == i).unwrap(), sent[i][..].try_into().unwrap());
            names::cover(ct, j, i, &sent[j][32 * slot..32 * slot + 32], &mut sd);
            sent[i] = sd.to_vec();
        }
    }
}
