//! The run of one signature on a ready pool, shared by tests and the demo.
use glaze_joined::coordinator;
use glaze_joined::coordinator::Block;
use glaze_joined::form::Form;
use glaze_joined::keys::{Group, Key};
use glaze_joined::pool;
use glaze_joined::sign::{Abort, Approval, Signer};
use glaze_joined::wire;
use glaze_proof::Fp;
use harness::meter::{Meter, Phase, To, all};
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Engine;
use std::cell::RefCell;
use std::collections::VecDeque;
use std::sync::Arc;

/// Why a run ended with no signature.
#[derive(Debug)]
pub enum Fail {
    /// A party aborted or gave no reply: its number and what it said.
    Party(usize, String),
    /// The coordinator could not read the replies.
    Coordinator(&'static str),
    /// No block of the pool gave a signature.
    Exhausted,
}

pub fn replies<E: core::fmt::Debug>(
    set: &[usize],
    r: harness::meter::Replies<E>,
) -> Result<Vec<Vec<u8>>, Fail> {
    all(r).map_err(|(place, why)| Fail::Party(set[place], format!("{why:?}")))
}

/// Reveal, on an approval for the signer's own key and set.
pub fn reveal(s: &mut Signer, request: &[u8], message: &[u8]) -> Result<Vec<u8>, Abort> {
    let (key, set) = (s.key().group, s.key().set.clone());
    s.reveal(request, &Approval { key: &key, set: &set, message })
}

/// Blocks used, attempts that passed the joint test, calls, and the bytes of all proofs with their paths.
#[derive(Clone, Copy, Debug, Default)]
pub struct Counts {
    pub blocks: u64,
    pub passes: u64,
    pub calls: u64,
    pub proofs: u64,
    pub proof_bytes: u64,
}

/// How a block ended after its Commit.
pub enum Tried {
    Signed(Vec<u8>),
    /// No attempt passed, so the callers retire the block.
    Uncalled,
    /// The call gave no signature.
    Lost,
}

/// The number under which the calls on a block take their seeds.
pub fn numbered(sid: &[u8; 64], b: usize) -> u64 {
    (u32::from_le_bytes([sid[0], sid[1], sid[2], sid[3]]) as u64) << 24 | b as u64
}

/// Retires a block, if there is one.
fn retired(s: &mut Signer, spent: Option<usize>) -> Result<&mut Signer, Abort> {
    spent.map_or(Ok(()), |b| s.retire(b))?;
    Ok(s)
}

/// Commit on block b, once the block spent is retired.
fn commit<'a>(
    meter: &mut Meter,
    (g, pool): (&'a Group, &'a pool::Public),
    signers: &mut [Signer],
    (b, spent): (usize, Option<usize>),
    seeds: Seeds,
) -> Result<Block<'a>, Fail> {
    let (set, at) = (&pool.set[..], numbered(&pool.sid, b));
    let req = meter.coordinator(|| coordinator::commit_request(pool, b));
    let step = |i, s: &mut Signer, m: &[u8]| retired(s, spent)?.commit(m, &seeds.get("commit", i, at));
    let committed = replies(set, meter.round(set, signers, To::All(&req), step))?;
    meter.coordinator(|| Block::new(g, pool, b, &committed)).ok_or(Fail::Coordinator("cells"))
}

/// The steps after the message on block b, once the block spent is retired.
fn attempt(
    meter: &mut Meter,
    (g, pool): (&Group, &pool::Public),
    signers: &mut [Signer],
    (b, mut block, spent): (usize, Block, Option<usize>),
    (message, seeds): (&[u8], Seeds),
    counts: &mut Counts,
) -> Result<Tried, Fail> {
    let (set, per, at) = (&pool.set[..], g.row.core.per_block, numbered(&pool.sid, b));
    meter.begin(Phase::Online);
    let req = meter.coordinator(|| block.reveal_request());
    let step = |_, s: &mut Signer, m: &[u8]| reveal(retired(s, spent)?, m, message);
    let pads = replies(set, meter.round(set, signers, To::All(&req), step))?;
    let req = meter.coordinator(|| {
        if !block.take_seeds(message, &pads) {
            return None;
        }
        let picks = (0..per).map(|k| block.steer(k)).collect();
        Some(block.score_request(picks))
    });
    let req = req.ok_or(Fail::Coordinator("seeds"))?;
    let scores = replies(
        set,
        meter.round(set, signers, To::All(&req), |i, s, m| s.score(m, &seeds.get("score", i, at))),
    )?;
    if !meter.coordinator(|| block.take_scores(&scores)) {
        return Err(Fail::Coordinator("scores"));
    }
    let passing = block.passing().len() as u64;
    counts.passes += passing;
    meter.attempts(per as u64, passing);
    let Some(k) = meter.coordinator(|| block.call()) else { return Ok(Tried::Uncalled) };
    counts.calls += 1;
    let req = meter.coordinator(|| block.prove_request(k));
    let tossed = g.row.form.tossed();
    let first = |i, s: &mut Signer, m: &[u8]| {
        let fresh = seeds.get("prove", i, at);
        if tossed { s.fix(m, &fresh) } else { s.prove(m, &fresh) }
    };
    let mut proofs = replies(set, meter.round(set, signers, To::All(&req), first))?;
    if tossed {
        let req = meter.coordinator(|| block.call_request(&proofs)).ok_or(Fail::Coordinator("strings"))?;
        let secrets = replies(set, meter.round(set, signers, To::All(&req), |_, s, m| s.call(m)))?;
        let req = meter.coordinator(|| block.open_request(&secrets)).ok_or(Fail::Coordinator("secrets"))?;
        proofs = replies(set, meter.round(set, signers, To::All(&req), |_, s, m| s.open(m)))?;
    }
    counts.proofs += proofs.len() as u64;
    counts.proof_bytes += proofs.iter().map(|p| p.len() as u64).sum::<u64>();
    let last = || if tossed { block.opened_requests(&proofs) } else { block.answer_requests(&proofs) };
    let each = meter.coordinator(last).ok_or(Fail::Coordinator("proofs"))?;
    let responses = replies(set, meter.round(set, signers, To::Each(&each), |_, s, m| s.answer(m)))?;
    Ok(meter.coordinator(|| block.combine(k, &responses)).map_or(Tried::Lost, Tried::Signed))
}

/// Blocks in order, from next on, until one gives a signature. signers holds one signer for each number up to the
/// greatest of the set. The meter takes each Commit as offline, also one after the message, which a [Stock] does not.
#[allow(clippy::too_many_arguments)]
pub fn sign(
    meter: &mut Meter,
    g: &Group,
    signers: &mut [Signer],
    pool: &pool::Public,
    next: &mut usize,
    message: &[u8],
    seeds: Seeds,
    counts: &mut Counts,
) -> Result<Vec<u8>, Fail> {
    while *next < pool.blocks {
        let b = *next;
        *next += 1;
        counts.blocks += 1;
        meter.begin(Phase::Offline);
        let block = commit(meter, (g, pool), signers, (b, None), seeds)?;
        match attempt(meter, (g, pool), signers, (b, block, None), (message, seeds), counts)? {
            Tried::Signed(sig) => return Ok(sig),
            // The callers retire a block with no pass, so that its nonces do not stay.
            Tried::Uncalled => {
                for &i in &pool.set {
                    signers[i].retire(b).map_err(|why| Fail::Party(i, format!("{why:?}")))?;
                }
            }
            Tried::Lost => {}
        }
    }
    Err(Fail::Exhausted)
}

/// The blocks of one pool that stand committed before a message comes.
pub struct Stock<B> {
    size: usize,
    committed: usize,
    ready: VecDeque<(usize, B)>,
}

impl<B> Stock<B> {
    pub fn new(size: usize) -> Stock<B> {
        Stock { size, committed: 0, ready: VecDeque::new() }
    }

    /// The blocks that were committed so far, used or not.
    pub fn committed(&self) -> usize {
        self.committed
    }

    /// One signature on a pool of so many blocks. With ahead the message is yet to come, and the stock is first filled in
    /// the offline phase. All else is online: a Commit after the stock has run out, and the retiring of a block, which
    /// the signers do at the start of their next step (a last block goes with its pool). The two calls take the number
    /// of a block and the block to retire.
    pub fn sign(
        &mut self,
        meter: &mut Meter,
        (blocks, ahead): (usize, bool),
        mut commit: impl FnMut(&mut Meter, usize, Option<usize>) -> Result<B, Fail>,
        mut attempt: impl FnMut(&mut Meter, usize, B, Option<usize>) -> Result<Tried, Fail>,
    ) -> Result<Vec<u8>, Fail> {
        while ahead && self.ready.len() < self.size && self.committed < blocks {
            meter.begin(Phase::Offline);
            self.ready.push_back((self.committed, commit(meter, self.committed, None)?));
            self.committed += 1;
        }
        meter.begin(Phase::Online);
        let mut spent = None;
        loop {
            if self.ready.is_empty() && self.committed < blocks {
                self.ready.push_back((self.committed, commit(meter, self.committed, spent.take())?));
                self.committed += 1;
            }
            let (b, block) = self.ready.pop_front().ok_or(Fail::Exhausted)?;
            match attempt(meter, b, block, spent.take())? {
                Tried::Signed(sig) => return Ok(sig),
                Tried::Uncalled => spent = Some(b),
                Tried::Lost => {}
            }
        }
    }
}

/// The least stock under which a signature on this row waits for under 0.05 rounds of Commit in the mean, by the
/// computed attempts that tests/stored.rs lists.
pub fn least_stock(row: u8) -> usize {
    match row {
        144 | 145 | 204 | 207 => 3,
        212 => 5,
        213 => 6,
        _ => 4,
    }
}

/// The same as [sign] on a stock, as [Stock::sign] says.
pub fn sign_ahead<'a>(
    meter: &mut Meter,
    on: (&'a Group, &'a pool::Public),
    signers: &mut [Signer],
    (stock, ahead): (&mut Stock<Block<'a>>, bool),
    (message, seeds): (&[u8], Seeds),
    counts: &mut Counts,
) -> Result<Vec<u8>, Fail> {
    let signers = RefCell::new(signers);
    stock.sign(
        meter,
        (on.1.blocks, ahead),
        |meter, b, spent| commit(meter, on, &mut signers.borrow_mut(), (b, spent), seeds),
        |meter, b, block, spent| {
            counts.blocks += 1;
            attempt(meter, on, &mut signers.borrow_mut(), (b, block, spent), (message, seeds), counts)
        },
    )
}

/// The row of the short runs: 5 of 5 on ML-DSA-87.
pub const SMALL: u8 = 207;

/// A dealt key on that row under the matrix of the vectors' file, with blocks of this size. A threshold below five
/// makes each signer check fewer proofs, and puts the shares on the scale of such a key.
pub fn small(t: usize, per_block: usize, seed: u8) -> (Arc<Group>, Vec<Key>) {
    small_in(Form::PLAIN, t, per_block, seed)
}

/// The same in a form.
pub fn small_in(form: Form, t: usize, per_block: usize, seed: u8) -> (Arc<Group>, Vec<Key>) {
    let (group, mut keys) = super::keys::quick_in(form, SMALL, seed, 1);
    let mut group = Arc::into_inner(group).expect("one owner");
    (group.row.core.t, group.row.core.per_block) = (t, per_block);
    let scale = glaze::list::scale(&group.row.core);
    for k in keys.iter_mut() {
        k.share.iter_mut().flatten().for_each(|x| *x *= scale);
        k.scale = scale;
    }
    (Arc::new(group), keys)
}

/// A change of dealt coins that puts each E in the middle of the window, so that each attempt passes.
pub fn into_window(group: &Group) -> impl Fn(&mut [Fp]) {
    let middle = Fp::from_i64(group.follows.score.level + group.follows.score.window / 2);
    move |e| e.fill(middle)
}

/// Signers that hold these pools.
#[allow(clippy::vec_box)]
pub fn signers(group: &Arc<Group>, keys: Vec<Key>, ready: Vec<Box<pool::Ready>>) -> Vec<Signer> {
    let take = |(key, ready)| {
        let mut s = Signer::new(group.clone(), key);
        s.take(ready).expect("the pool fits");
        s
    };
    keys.into_iter().zip(ready).map(take).collect()
}

/// Five signers on a dealt pool whose attempts all pass, for tests that play the coordinator.
pub struct Desk {
    pub group: Arc<Group>,
    pub pool: pool::Public,
    pub signers: Vec<Signer>,
}

impl Desk {
    pub fn new(t: usize, per_block: usize, blocks: usize, label: &str) -> Desk {
        Desk::formed(Form::PLAIN, t, per_block, blocks, label)
    }

    /// The same in a form.
    pub fn formed(form: Form, t: usize, per_block: usize, blocks: usize, label: &str) -> Desk {
        let (group, keys) = small_in(form, t, per_block, 0);
        let seed = harness::seed::fixed(label, 0);
        let (ready, pool) = pool::dealt(&group, &keys, blocks, &seed, &into_window(&group)).expect("a pool");
        Desk { signers: signers(&group, keys, ready), group, pool }
    }

    /// One step at all signers, side by side.
    pub fn all(
        &mut self,
        step: impl Fn(&mut Signer) -> Result<Vec<u8>, Abort> + Sync,
    ) -> Result<Vec<Vec<u8>>, Abort> {
        let step = &step;
        std::thread::scope(|scope| {
            let running: Vec<_> = self.signers.iter_mut().map(|s| scope.spawn(move || step(s))).collect();
            running.into_iter().map(|t| t.join().expect("a signer ends")).collect()
        })
    }

    pub fn commit(&mut self, b: usize) -> Vec<Vec<u8>> {
        let request = coordinator::commit_request(&self.pool, b);
        self.all(|s| s.commit(&request, &[7; 32])).expect("commitments")
    }

    /// Reveal, and the request for Score.
    pub fn reveal(&mut self, block: &mut Block, message: &[u8]) -> Vec<u8> {
        let request = block.reveal_request();
        let seeds = self.all(|s| reveal(s, &request, message)).expect("seeds");
        assert!(block.take_seeds(message, &seeds));
        block.score_request((0..self.group.row.core.per_block).map(|k| block.steer(k)).collect())
    }

    pub fn score(&mut self, block: &mut Block, request: &[u8]) -> Vec<Vec<u8>> {
        let scores = self.all(|s| s.score(request, &[8; 32])).expect("scores");
        assert!(block.take_scores(&scores));
        scores
    }

    pub fn prove(&mut self, request: &[u8]) -> Result<Vec<Vec<u8>>, Abort> {
        self.all(|s| s.prove(request, &[9; 32]))
    }

    /// Block 0, where signer 2 adds this many units to its scores and proves from its true witness: why each other
    /// signer refuses to answer, if it does.
    pub fn cheated(&mut self, units: i64) -> Vec<Option<Abort>> {
        let (group, pool, committed) = (self.group.clone(), self.pool.clone(), self.commit(0));
        let mut block = Block::new(&group, &pool, 0, &committed).expect("sums");
        let request = self.reveal(&mut block, b"m");
        let mut scores = self.score(&mut block, &request);
        let own = wire::get_fps(&scores[2], group.row.core.per_block).expect("scores");
        scores[2] = wire::put_fps(&own.iter().map(|&o| o + Fp::from_i64(units)).collect::<Vec<_>>());
        assert!(block.take_scores(&scores));
        let (call, cheat) = (block.prove_request(0), self.signers.remove(2));
        let mut proofs = self.prove(&call).expect("proofs");
        proofs.insert(2, cheat.prove_listed(&call).expect("a proof"));
        let mut each = block.answer_requests(&proofs).expect("requests");
        each.remove(2);
        self.signers.iter_mut().zip(&each).map(|(s, r)| s.answer(r).err()).collect()
    }
}

/// A signature on a dealt pool of three blocks of two attempts that all pass, checked by the stock verifiers.
pub fn short(meter: &mut Meter, group: &Arc<Group>, keys: Vec<Key>, seeds: Seeds) -> Result<Vec<u8>, Fail> {
    let dealt = pool::dealt(group, &keys, 3, &seeds.get("coins", 0, 0), &into_window(group));
    let (ready, pool) = dealt.map_err(|_| Fail::Coordinator("no pool"))?;
    let mut signers = signers(group, keys, ready);
    let sig = sign(meter, group, &mut signers, &pool, &mut 0, b"m", seeds, &mut Counts::default())?;
    harness::stock::assert_verifies(&group.public.pk, &[], b"m", &sig);
    Ok(sig)
}

/// A signature on the coins of an engine, on pools of this many blocks until one gives it.
pub fn whole<E: Engine + Send>(
    meter: &mut Meter,
    group: &Arc<Group>,
    mut keys: Vec<Key>,
    blocks: usize,
    seeds: Seeds,
) -> Result<Vec<u8>, Fail> {
    let (request, mut crs) = (pool::Request::new(group, &keys[0].set, blocks), Crs::new());
    request.expand(&mut crs).map_err(|_| Fail::Coordinator("no layout"))?;
    for number in 0..8 {
        meter.begin(Phase::Offline);
        let made = super::pool::session::<E>(meter, &crs, &keys, &request, seeds, number);
        let (ready, pool) = made.map_err(|(place, _, why)| Fail::Party(place, format!("{why:?}")))?;
        let mut signers = signers(group, keys, ready);
        match sign(meter, group, &mut signers, &pool, &mut 0, b"m", seeds, &mut Counts::default()) {
            Err(Fail::Exhausted) => keys = signers.into_iter().map(Signer::into_key).collect(),
            Ok(sig) => {
                harness::stock::assert_verifies(&group.public.pk, &[], b"m", &sig);
                return Ok(sig);
            }
            other => return other,
        }
    }
    Err(Fail::Exhausted)
}
