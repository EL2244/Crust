//! The runs of the bound form, shared by tests and the examples.
use super::keys::{Listed, REDUCED};
use super::pool::Stop;
use super::run::{Counts, Fail, Stock, Tried, into_window, numbered, replies, small_in};
use glaze_joined::bound::coordinator::{Block, Public, Trunk};
use glaze_joined::bound::pool::{Party, Ready, Step, dealt};
use glaze_joined::bound::sign::Signer;
use glaze_joined::coordinator::commit_request;
use glaze_joined::form::Form;
use glaze_joined::keys::{Group, Key};
use glaze_joined::pool::Request;
use glaze_joined::sign::{Abort, Approval};
use harness::meter::{Meter, Phase, Silence, To, all};
use harness::seed::Seeds;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Engine;
use moulin_mpc::error::Abort as Ended;
use std::cell::RefCell;
use std::sync::Arc;

/// The digest of the build in tests.
pub const BUILD: [u8; 32] = [5; 32];

/// What a hostile coordinator may do in a pool: change the requests by place, in the round of this number. Round 0
/// brings the strings.
pub type Change<'a> = &'a mut dyn FnMut(usize, &mut [Vec<u8>]);

fn hub(round: usize, e: Ended) -> Stop {
    (usize::MAX, round, Silence::Aborted(e))
}

/// The session of one pool, for the keys of the request's set in its order. The number is the count of starts.
pub fn session<E: Engine + Send>(
    meter: &mut Meter,
    crs: &Crs,
    keys: &[Key],
    request: &Request,
    seeds: Seeds,
    number: u64,
) -> Result<(Vec<Ready>, Public), Stop> {
    changed::<E>(meter, crs, keys, request, seeds, number, &mut |_, _| ())
}

/// The same under a coordinator that changes its requests.
pub fn changed<E: Engine + Send>(
    meter: &mut Meter,
    crs: &Crs,
    keys: &[Key],
    request: &Request,
    seeds: Seeds,
    number: u64,
    change: Change,
) -> Result<(Vec<Ready>, Public), Stop> {
    let ids = request.setting().set.clone();
    let key = |id: usize| &keys[ids.iter().position(|&x| x == id).expect("a member")];
    let (mut trunk, task) = meter.coordinator(|| Trunk::<E>::new(request)).map_err(|e| hub(0, e))?;
    let open = |i: usize, (), task: &[u8]| {
        Party::<E>::open(key(i), request, task, &BUILD, number, &seeds.get::<64>("pool", i, number))
    };
    let opened = all(meter.round_by_value(&ids, vec![(); ids.len()], To::All(&task), open));
    let (mut parties, strings): (Vec<Party<E>>, Vec<Vec<u8>>) =
        opened.map_err(|(p, e)| (p, 0, e))?.into_iter().unzip();
    let first = meter.coordinator(|| trunk.strings(&strings)).map_err(|e| hub(0, e))?;
    let (mut requests, mut done) = (vec![first; ids.len()], None);
    for round in 0.. {
        change(round, &mut requests);
        let take = |_, party: &mut Party<E>, msg: &[u8]| Ok(((), party.take(msg)?));
        let gates = all(meter.round_by_value(&ids, parties.iter_mut().collect(), To::Each(&requests), take));
        let gates: Vec<Vec<u8>> = gates.map_err(|(p, e)| (p, round, e))?.into_iter().map(|x| x.1).collect();
        let sums = meter.coordinator(|| trunk.gates(&gates)).map_err(|e| hub(round, e))?;
        let sums: Vec<Vec<u8>> = meter.coordinator(|| sums.iter().map(|s| s.to_vec()).collect());
        if let Some(public) = done {
            let end = |_, party: &mut Party<E>, msg: &[u8]| match party.pass(crs, msg)? {
                Step::Done(ready) => Ok(ready),
                Step::Send(_) => Err(Ended::OutOfTurn),
            };
            let ready = all(meter.deliver_by_value(&ids, parties.iter_mut().collect(), To::Each(&sums), end));
            return Ok((ready.map_err(|(p, e)| (p, round, e))?, public));
        }
        let step = |i, party: &mut Party<E>, msg: &[u8]| match round {
            0 => Ok(((), party.start(crs, key(i), msg)?)),
            _ => match party.pass(crs, msg)? {
                Step::Send(message) => Ok(((), message)),
                Step::Done(_) => Err(Ended::OutOfTurn),
            },
        };
        let sent = all(meter.round_by_value(&ids, parties.iter_mut().collect(), To::Each(&sums), step));
        for (p, message) in sent.map_err(|(p, e)| (p, round, e))?.iter().enumerate() {
            meter.coordinator(|| trunk.take(p, &message.1)).map_err(|e| hub(round, e))?;
        }
        let turn = meter.coordinator(|| trunk.close(crs)).map_err(|e| hub(round, e))?;
        requests = meter.coordinator(|| (0..ids.len()).map(|p| turn.to(p)).collect());
        done = turn.done;
    }
    unreachable!()
}

/// Reveal, on an approval for the signer's own key and set.
pub fn reveal(s: &mut Signer, request: &[u8], message: &[u8]) -> Result<Vec<u8>, Abort> {
    let (key, set) = (s.key().group, s.key().set.clone());
    s.reveal(request, &Approval { key: &key, set: &set, message })
}

/// Retires a block, if there is one.
fn retired(s: &mut Signer, spent: Option<usize>) -> Result<&mut Signer, Abort> {
    spent.map_or(Ok(()), |b| s.retire(b))?;
    Ok(s)
}

/// Commit on block b, once the block spent is retired.
fn commit<'a>(
    meter: &mut Meter,
    (g, pool): (&'a Group, &'a Public),
    signers: &mut [Signer],
    (b, spent): (usize, Option<usize>),
    seeds: Seeds,
) -> Result<Block<'a>, Fail> {
    let (set, at) = (&pool.plain.set[..], numbered(&pool.plain.sid, b));
    let req = meter.coordinator(|| commit_request(&pool.plain, b));
    let step = |i, s: &mut Signer, m: &[u8]| retired(s, spent)?.commit(m, &seeds.get("commit", i, at));
    let committed = replies(set, meter.round(set, signers, To::All(&req), step))?;
    meter.coordinator(|| Block::new(g, pool, b, &committed)).ok_or(Fail::Coordinator("cells"))
}

/// The steps after the message on a block, once the block spent is retired.
fn attempt(
    meter: &mut Meter,
    (g, pool): (&Group, &Public),
    signers: &mut [Signer],
    (mut block, spent): (Block, Option<usize>),
    message: &[u8],
    counts: &mut Counts,
) -> Result<Tried, Fail> {
    let (set, per) = (&pool.plain.set[..], g.row.core.per_block);
    meter.begin(Phase::Online);
    let req = meter.coordinator(|| block.reveal_request());
    let step = |_, s: &mut Signer, m: &[u8]| reveal(retired(s, spent)?, m, message);
    let pads = replies(set, meter.round(set, signers, To::All(&req), step))?;
    let each = meter.coordinator(|| {
        if !block.take_seeds(message, &pads) {
            return None;
        }
        let picks = (0..per).map(|k| block.steer(k)).collect();
        Some(block.score_requests(picks))
    });
    let each = each.ok_or(Fail::Coordinator("seeds"))?;
    let scores = replies(set, meter.round(set, signers, To::Each(&each), |_, s, m| s.score(m)))?;
    if !meter.coordinator(|| block.take_scores(&scores)) {
        return Err(Fail::Coordinator("scores"));
    }
    let passing = block.passing().len() as u64;
    counts.passes += passing;
    meter.attempts(per as u64, passing);
    let Some(k) = meter.coordinator(|| block.call()) else { return Ok(Tried::Uncalled) };
    counts.calls += 1;
    let each = meter.coordinator(|| block.prove_requests(k));
    let proofs = replies(set, meter.round(set, signers, To::Each(&each), |_, s, m| s.prove(m)))?;
    counts.proofs += proofs.len() as u64;
    counts.proof_bytes += proofs.iter().map(|p| p.len() as u64).sum::<u64>();
    let each = meter.coordinator(|| block.answer_requests(&proofs)).ok_or(Fail::Coordinator("proofs"))?;
    let responses = replies(set, meter.round(set, signers, To::Each(&each), |_, s, m| s.answer(m)))?;
    Ok(meter.coordinator(|| block.combine(k, &responses)).map_or(Tried::Lost, Tried::Signed))
}

/// Blocks in order, from next on, until one gives a signature, as run::sign does in the plain form.
#[allow(clippy::too_many_arguments)]
pub fn sign(
    meter: &mut Meter,
    g: &Group,
    signers: &mut [Signer],
    pool: &Public,
    next: &mut usize,
    message: &[u8],
    seeds: Seeds,
    counts: &mut Counts,
) -> Result<Vec<u8>, Fail> {
    while *next < pool.plain.blocks {
        let b = *next;
        *next += 1;
        counts.blocks += 1;
        meter.begin(Phase::Offline);
        let block = commit(meter, (g, pool), signers, (b, None), seeds)?;
        match attempt(meter, (g, pool), signers, (block, None), message, counts)? {
            Tried::Signed(sig) => return Ok(sig),
            Tried::Uncalled => {
                for &i in &pool.plain.set {
                    signers[i].retire(b).map_err(|why| Fail::Party(i, format!("{why:?}")))?;
                }
            }
            Tried::Lost => {}
        }
    }
    Err(Fail::Exhausted)
}

/// The same on a stock, as run::sign_ahead does in the plain form.
pub fn sign_ahead<'a>(
    meter: &mut Meter,
    on: (&'a Group, &'a Public),
    signers: &mut [Signer],
    (stock, ahead): (&mut Stock<Block<'a>>, bool),
    (message, seeds): (&[u8], Seeds),
    counts: &mut Counts,
) -> Result<Vec<u8>, Fail> {
    let signers = RefCell::new(signers);
    stock.sign(
        meter,
        (on.1.plain.blocks, ahead),
        |meter, b, spent| commit(meter, on, &mut signers.borrow_mut(), (b, spent), seeds),
        |meter, _, block, spent| {
            counts.blocks += 1;
            attempt(meter, on, &mut signers.borrow_mut(), (block, spent), message, counts)
        },
    )
}

/// A key of a row in a form under the file REDUCED, with no test of the file.
pub fn dealt_key(form: Form, number: u8, seed: u8, threads: usize) -> (Listed, Group) {
    let key = Listed::passing_in(form, &[number], seed, threads).under_reduced();
    let group = key.group(number, REDUCED, key.assumed(number, REDUCED)).expect("a group");
    (key, group)
}

/// Signers that hold these pools.
pub fn signers(group: &Arc<Group>, keys: Vec<Key>, ready: Vec<Ready>) -> Vec<Signer> {
    let take = |(key, ready)| {
        let mut s = Signer::new(group.clone(), key);
        s.take(ready).expect("the pool fits");
        s
    };
    keys.into_iter().zip(ready).map(take).collect()
}

/// A signature on a dealt pool of three blocks whose attempts all pass, checked by the stock verifiers.
pub fn short(meter: &mut Meter, group: &Arc<Group>, keys: Vec<Key>, seeds: Seeds) -> Result<Vec<u8>, Fail> {
    let made = dealt(group, &keys, 3, &seeds.get("coins", 0, 0), &into_window(group));
    let (ready, pool) = made.map_err(|_| Fail::Coordinator("no pool"))?;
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
    let (request, mut crs) = (Request::new(group, &keys[0].set, blocks), Crs::new());
    request.expand(&mut crs).map_err(|_| Fail::Coordinator("no layout"))?;
    for number in 0..8 {
        meter.begin(Phase::Offline);
        let made = session::<E>(meter, &crs, &keys, &request, seeds, number);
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

/// Five signers on a dealt pool whose attempts all pass, for tests that play the coordinator. A second desk on the
/// same label holds copies of the five processes.
pub struct Desk {
    pub group: Arc<Group>,
    pub pool: Public,
    pub signers: Vec<Signer>,
}

impl Desk {
    pub fn new(form: Form, blocks: usize, label: &str) -> Desk {
        Desk::under(5, form, blocks, label)
    }

    /// The same under a threshold of t.
    pub fn under(t: usize, form: Form, blocks: usize, label: &str) -> Desk {
        let ((group, keys), seed) = (small_in(form, t, 2, 0), harness::seed::fixed(label, 0));
        let (ready, pool) = dealt(&group, &keys, blocks, &seed, &into_window(&group)).expect("a pool");
        Desk { signers: signers(&group, keys, ready), group, pool }
    }

    /// One step at all signers, side by side.
    pub fn all(
        &mut self,
        step: impl Fn(usize, &mut Signer) -> Result<Vec<u8>, Abort> + Sync,
    ) -> Result<Vec<Vec<u8>>, Abort> {
        let step = &step;
        std::thread::scope(|scope| {
            let each = self.signers.iter_mut().enumerate();
            let running: Vec<_> = each.map(|(i, s)| scope.spawn(move || step(i, s))).collect();
            running.into_iter().map(|t| t.join().expect("a signer ends")).collect()
        })
    }

    pub fn commit(&mut self, b: usize, bytes: u8) -> Vec<Vec<u8>> {
        let request = commit_request(&self.pool.plain, b);
        self.all(|_, s| s.commit(&request, &[bytes; 32])).expect("commitments")
    }

    /// Reveal: the replies, and the requests for Score.
    pub fn reveal(&mut self, block: &mut Block, message: &[u8]) -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
        let request = block.reveal_request();
        let seeds = self.all(|_, s| reveal(s, &request, message)).expect("seeds");
        assert!(block.take_seeds(message, &seeds));
        let picks = (0..self.group.row.core.per_block).map(|k| block.steer(k)).collect();
        (seeds, block.score_requests(picks))
    }

    pub fn score(&mut self, block: &mut Block, each: &[Vec<u8>]) -> Vec<Vec<u8>> {
        let scores = self.all(|i, s| s.score(&each[i])).expect("scores");
        assert!(block.take_scores(&scores));
        scores
    }

    pub fn prove(&mut self, each: &[Vec<u8>]) -> Vec<Vec<u8>> {
        self.all(|i, s| s.prove(&each[i])).expect("proofs")
    }
}
