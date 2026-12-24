//! A signer: the session of its pool and the steps of each block, as calls from bytes to bytes. Each call that sends
//! or tests takes the loaded store, so one value orders all column tests and marks. End and retire send nothing and take
//! none. A step takes the state of its block in one act, and a block never moves back.
use crate::check::{self, Call as Checking, Tested};
use crate::claims::Lanes;
use crate::error::{Abort, Wiped, WipedVec, check};
use crate::nonce;
use crate::pool::{Next, Request, Run};
use crate::relation::{self, Numbers, Statement};
use crate::store::{Loaded, Write};
use crate::strings::{self, SHORT};
use glaze::draw::Draw;
use glaze::fixed;
use glaze::latent::{self, Fixed, Latent, Toss};
use glaze::ring::{Int, N};
use glaze::score;
use glaze_joined::keys::{Group, Key, blank};
pub use glaze_joined::sign::Approval;
use glaze_joined::wire::{self, Digest, HEAD, LINK, prime};
use glaze_joined::{rotation, rows, steer, toss};
use glaze_proof::Fp;
use glaze_proof::pack::fp_bytes;
use moulin_mpc::wire::{Vector, fits, read_into, write_values};
use std::sync::Arc;
use zeroize::{Zeroize, Zeroizing};

#[cfg(feature = "lab")]
mod lab;
mod steps;
mod tossed;

/// Bytes of stack that a call on secrets overwrites when it ends.
const DEPTH: usize = 1 << 18;
/// The numbers of the calls that take fresh bytes, for the hedge.
const COMMIT: u8 = 2;
const SCORE: u8 = 3;
const PROVE: u8 = 4;

/// What a signer does after a reply of the session.
pub enum Step {
    /// It sends this message.
    Send(Vec<u8>),
    /// The host writes this list durably, hands it to Loaded::written, and calls Signer::resume.
    Write(Write),
    /// The pool is ready.
    Ready,
}

/// One attempt of a committed block.
struct Drawn {
    y: Vec<Int>,
    latent: Latent,
    radius: i64,
    fixed: Fixed,
}

impl Drop for Drawn {
    fn drop(&mut self) {
        self.y.zeroize();
        self.radius.zeroize();
    }
}

struct Committed {
    drawn: Vec<Drawn>,
    seed: Zeroizing<Vec<u8>>,
}

struct Bound {
    digest: Digest,
    content: Digest,
    mu: Digest,
}

struct Scored {
    c_tilde: Vec<Digest>,
    live: Vec<bool>,
    scores: Zeroizing<Vec<Fp>>,
}

/// What step 8 keeps.
struct Called {
    y: Zeroizing<Vec<Int>>,
    content: Digest,
    attempt: usize,
    group: usize,
    c_tilde: Digest,
    scores: Vec<Fp>,
    link: [Fp; 4],
    first: Digest,
    lanes: Lanes,
}

/// The second view, with the shares of the link that it hashes.
struct View {
    digest: Digest,
    links: Vec<[Fp; 4]>,
}

/// What Answer needs: the call, the view, and in the tossed form what Call toss and Open kept.
struct Weighed {
    called: Called,
    view: View,
    tossed: Option<tossed::Opened>,
}

/// The phase of one block.
enum Block {
    Fresh,
    Committed(Committed),
    Bound(Committed, Bound),
    Scored(Committed, Bound, Scored),
    Proved(Wiped<Called>),
    Fixed(Wiped<tossed::Held>),
    Tossed(Wiped<tossed::Held>, Wiped<tossed::Seen>),
    Weighed(Wiped<Weighed>, Wiped<Checking>),
    Spent,
}

/// The step that waits for a write of marks.
enum Waiting {
    Multiply,
    Answer(usize, Wiped<Weighed>, Wiped<Tested>, Vec<u8>),
}

struct Pool {
    run: Run,
    state: WipedVec<Block>,
    /// The first mark of each group.
    called: Vec<bool>,
    waiting: Option<Waiting>,
}

/// The name of a pool in a box, so that an absent name is one word that is set. The translation to Lean reads no box.
#[cfg(not(lean))]
type Name = Wiped<Digest>;
#[cfg(lean)]
type Name = Digest;

/// One signer, for one key, row and set.
pub struct Signer {
    group: Arc<Group>,
    key: Key,
    pool: Option<Wiped<Pool>>,
    /// The name of the last pool that had one.
    last: Option<Name>,
}

impl Signer {
    /// A signer on its key.
    pub fn new(group: Arc<Group>, key: Key) -> Signer {
        Signer { group, key, pool: None, last: None }
    }

    /// The signer's key.
    pub fn key(&self) -> &Key {
        &self.key
    }

    /// The key, once the pool is wiped.
    pub fn into_key(self) -> Key {
        self.key
    }

    /// Ends the pool and wipes it.
    pub fn end(&mut self) {
        ct::wiped!(DEPTH, { self.pool = None })
    }

    /// Round 0 of a new pool, which takes the place of the one before. The request is the caller's approval. The caller
    /// raises the count in lasting storage before each start under this key, and gives 64 fresh bytes.
    pub fn start(
        &mut self,
        loaded: &Loaded,
        request: &Request,
        task: &[u8],
        count: u64,
        fresh: &[u8; 64],
    ) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            let (run, message) = Run::start(&self.group, &self.key, loaded, request, task, count, fresh)?;
            let mut state = WipedVec::with_capacity(request.layout.blocks);
            for _ in 0..request.layout.blocks {
                state.push(Block::Fresh);
            }
            let called = vec![false; request.layout.groups];
            self.pool = Some(Wiped::new(Pool { run, state, called, waiting: None }));
            Ok(message)
        })
    }

    /// Whether the store admits a step on the pool and no verdict waits. A marked member ends the pool.
    fn admitted(&mut self, loaded: &Loaded) -> Result<(), Abort> {
        self.stored(loaded)?;
        check(Abort::State, !self.waits())
    }

    /// The same for the step that waits.
    fn stored(&mut self, loaded: &Loaded) -> Result<(), Abort> {
        let admits = match &self.pool {
            Some(p) => loaded.admits(&p.run.load, &p.run.request.set),
            None => Err(Abort::State),
        };
        if marked(&admits) {
            self.pool = None;
        }
        admits
    }

    /// Whether a step waits for a write.
    fn waits(&self) -> bool {
        match &self.pool {
            Some(p) => p.waiting.is_some(),
            None => false,
        }
    }

    /// Ends the pool if the step failed.
    fn or_end<T>(&mut self, step: Result<T, Abort>) -> Result<T, Abort> {
        if step.is_err() {
            self.pool = None;
        }
        step
    }

    /// Takes a reply of the session. A refusal ends the pool, unless no reply was due, a write is owed, a verdict waits
    /// or the load is another one.
    pub fn round(&mut self, loaded: &mut Loaded, reply: &[u8]) -> Result<Step, Abort> {
        ct::wiped!(DEPTH, {
            self.admitted(loaded)?;
            let next = match &mut self.pool {
                Some(p) if p.run.record.is_none() => p.round(&self.key, loaded, named!(self.last), reply),
                _ => return Err(Abort::State),
            };
            let (step, sid) = self.or_end(next)?;
            self.last = Some(held!(Name, sid));
            Ok(step)
        })
    }

    /// Goes on after the write: it gives the message of Multiply, or the response of Answer.
    pub fn resume(&mut self, loaded: &Loaded) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            // A mark from the own test is told as such.
            let own = self.waits();
            let stored = self.stored(loaded);
            if own && marked(&stored) {
                return Err(Abort::Column);
            }
            stored?;
            let (sent, ends) = match &mut self.pool {
                Some(p) => p.resume(&self.group, &self.key, loaded),
                None => (Err(Abort::State), false),
            };
            if ends {
                self.pool = None;
            }
            sent
        })
    }

    /// Spends a block that the caller will not use, and wipes what it holds. It waits for the toss seed, since List
    /// reads the seed of each block.
    pub fn retire(&mut self, block: usize) -> Result<(), Abort> {
        ct::wiped!(DEPTH, {
            match &mut self.pool {
                Some(p) if block < p.state.len() && p.run.toss.is_some() && p.waiting.is_none() => {
                    p.state[block] = Block::Spent;
                    p.wipe(block);
                    Ok(())
                }
                _ => Err(Abort::State),
            }
        })
    }

    /// Commit, once the toss seed stands. Request and reply are those of the joined form.
    pub fn commit(&mut self, loaded: &Loaded, msg: &[u8], fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            self.admitted(loaded)?;
            match &mut self.pool {
                Some(p) => p.commit(&self.group, &self.key, msg, fresh),
                None => Err(Abort::State),
            }
        })
    }

    /// Reveal, on the approved message. An approval for another key or set changes nothing.
    pub fn reveal(&mut self, loaded: &Loaded, msg: &[u8], approved: &Approval) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            self.admitted(loaded)?;
            check(Abort::Task, names(&self.key, approved.key, approved.set))?;
            match &mut self.pool {
                Some(p) => p.reveal(&self.group, msg, approved.message),
                None => Err(Abort::State),
            }
        })
    }

    /// Score.
    pub fn score(&mut self, loaded: &Loaded, msg: &[u8], fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            self.admitted(loaded)?;
            match &mut self.pool {
                Some(p) => p.score(&self.group, &self.key, msg, fresh),
                None => Err(Abort::State),
            }
        })
    }

    /// Prove. Request: that of the joined form and the group (2). Reply: the share of the link (22), the shares of the
    /// differences, the path of the leaf and the proof.
    pub fn prove(&mut self, loaded: &Loaded, msg: &[u8], fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            self.admitted(loaded)?;
            check(Abort::Task, !self.key.form.tossed())?;
            match &mut self.pool {
                Some(p) => p.prove(&self.group, &self.key, msg, fresh),
                None => Err(Abort::State),
            }
        })
    }

    /// Weigh. Request: the head, all shares of the link and the sums of the differences. Reply: the messages of Check.
    pub fn weigh(&mut self, loaded: &Loaded, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            self.admitted(loaded)?;
            match &mut self.pool {
                Some(p) => p.weigh(loaded, msg),
                None => Err(Abort::State),
            }
        })
    }

    /// Answer. Request: the head, the messages of Check from the other members, and for each of the T - 1 members before
    /// this one a length (2), its path and its proof. The response follows the write, from Signer::resume.
    pub fn answer(&mut self, loaded: &mut Loaded, msg: &[u8]) -> Result<Write, Abort> {
        ct::wiped!(DEPTH, {
            self.admitted(loaded)?;
            let b = match &self.pool {
                Some(p) => p.answering(msg)?,
                None => return Err(Abort::State),
            };
            let tested = match &mut self.pool {
                Some(p) => p.test(loaded, b, msg),
                None => Err(Abort::State),
            };
            self.or_end(tested)
        })
    }
}

impl Pool {
    /// The step after a reply of the session, and the name of the pool.
    fn round(
        &mut self,
        key: &Key,
        loaded: &mut Loaded,
        last: Option<Digest>,
        reply: &[u8],
    ) -> Result<(Step, Digest), Abort> {
        let step = match self.run.take(key, loaded, last, reply)? {
            Next::Send(message) => Step::Send(message),
            Next::Write(write) => {
                self.waiting = Some(Waiting::Multiply);
                Step::Write(write)
            }
            Next::Ready => Step::Ready,
        };
        Ok((step, *self.run.sid()))
    }

    /// The step that waits, and whether its refusal ends the pool.
    fn resume(&mut self, g: &Group, key: &Key, loaded: &Loaded) -> (Result<Vec<u8>, Abort>, bool) {
        match self.waiting.take() {
            None => (Err(Abort::State), false),
            Some(Waiting::Multiply) => {
                let sent = self.run.multiply(loaded);
                let ends = sent.is_err();
                (sent, ends)
            }
            Some(Waiting::Answer(b, weighed, tested, proofs)) => {
                let accepted = match &self.run.session {
                    Some(session) => session.accept(loaded, unboxed!(tested)),
                    None => Err(Abort::State),
                };
                match accepted {
                    Ok(()) => (self.respond(g, key, b, &weighed, &proofs), false),
                    Err(why) => (Err(why), true),
                }
            }
        }
    }

    /// The block that a request for Answer names, if it is in the state of this step.
    fn answering(&self, msg: &[u8]) -> Result<usize, Abort> {
        let b = self.block(msg)?;
        check(Abort::State, matches!(self.state[b], Block::Weighed(..)))?;
        Ok(b)
    }
}

/// Whether the store refused for a marked member.
fn marked(admits: &Result<(), Abort>) -> bool {
    matches!(admits, Err(Abort::Marked))
}

/// Whether an approval names this key and its set.
fn names(key: &Key, group: &[u8; 64], set: &[usize]) -> bool {
    *group == key.group && *set == key.set[..]
}

/// The hedged bytes of a call. Its request follows the context of its block.
fn hedged(key: &Key, step: u8, context: &[u8], msg: &[u8], fresh: &[u8]) -> Zeroizing<Vec<u8>> {
    let mut request = context.to_vec();
    request.extend_from_slice(msg);
    let wide = Zeroizing::new(key.hedge(step, &request, fresh));
    Zeroizing::new(wide[..32].to_vec())
}

/// The sent score of an attempt: the share of u plus the dithered score -<k, g> - t rho^2 / 2 + C_t.
fn sent_score(g: &Group, key: &Key, c: &Int, latent: &Latent, e: Fp, d: &mut Draw) -> Option<Fp> {
    let f = &g.follows;
    let (mut kc, _) = score::pad(&key.tested.kappa, c, f.numbers.b)?;
    let square = fixed::mul(latent.rho << (latent::BITS - fixed::FRAC), latent.rho);
    let wide =
        score::padded(&f.score, &kc, f.numbers.b, latent) + f.lift - fixed::mul_shift(square, f.half_t, 96);
    let units = score::dithered(d, wide);
    kc.zeroize();
    Some(e + Fp::from_i64(units))
}

/// The mask of a pair under a label: each value is an integer of 80 bits modulo the prime.
fn add_mask(masks: &mut [i64], pair: &[u8; 32], label: &Digest, up: bool) {
    let mut d = Draw::new("glaze-joined/mask", &[pair, label]);
    let (mut b, top) = ([0u8; 10], prime::reduce(1 << 40));
    for x in 0..masks.len() {
        d.fill(&mut b);
        let (mut low, mut high) = (0u64, 0u64);
        for i in 0..5 {
            low |= (b[i] as u64) << (8 * i);
            high |= (b[5 + i] as u64) << (8 * i);
        }
        let m = prime::mul(prime::reduce(high), top) as i64 + prime::reduce(low) as i64;
        masks[x] += if up { m } else { -m };
    }
    b.zeroize();
}

/// y + c share / scale + masks, modulo the prime.
fn response(g: &Group, key: &Key, label: &Digest, c: &Int, y: &[Int]) -> Vec<u8> {
    let l = g.row.core.format.l();
    let mut masks = Zeroizing::new(vec![0i64; l * N]);
    for i in 0..key.set.len() {
        let other = key.set[i];
        if other != key.id {
            add_mask(&mut masks, &key.pairs[other], label, other > key.id);
        }
    }
    let (inverse, mut vals) = (prime::inverse(key.scale), Vec::with_capacity(l * N));
    for j in 0..l {
        let mut cs = glaze::ring::mul_sparse(c, &key.share[j]);
        for i in 0..N {
            let share = prime::mul(prime::reduce_signed(cs[i]), inverse) as i64;
            vals.push(prime::reduce_signed(y[j][i] + share + masks[j * N + i]));
        }
        cs.zeroize();
    }
    let mut out = Vec::with_capacity(wire::response_bytes(g));
    wire::pack_bits(&vals, wire::RESPONSE_BITS, &mut out);
    out
}

/// A request for step 8, by its parts.
struct Asked {
    k: usize,
    group: usize,
    sum: Vec<u8>,
    path: Vec<Digest>,
    seeds: Vec<u8>,
    scores: Vec<Fp>,
}

fn read_call(g: &Group, msg: &[u8]) -> Option<Asked> {
    let (t, depth) = (g.row.core.signers, strings::depth(g.row.core.per_block));
    let sum_at = HEAD + 2;
    let path_at = sum_at + wire::cells_bytes(g);
    let seeds_at = path_at + 64 * depth;
    let scores_at = seeds_at + 32 * t;
    let end = scores_at + fp_bytes(t);
    if msg.len() != end + 2 {
        return None;
    }
    Some(Asked {
        k: u16::from_le_bytes([msg[HEAD], msg[HEAD + 1]]) as usize,
        group: u16::from_le_bytes([msg[end], msg[end + 1]]) as usize,
        sum: msg[sum_at..path_at].to_vec(),
        path: wire::arrays(&msg[path_at..seeds_at]),
        seeds: msg[seeds_at..scores_at].to_vec(),
        scores: wire::get_fps(&msg[scores_at..end], t)?,
    })
}

/// Where the count strings lie, each after its length (2) and the last at the end.
fn spans(msg: &[u8], count: usize) -> Option<Vec<(usize, usize)>> {
    let (mut out, mut at) = (Vec::with_capacity(count), 0);
    for _ in 0..count {
        if msg.len() < at + 2 {
            return None;
        }
        let end = at + 2 + u16::from_le_bytes([msg[at], msg[at + 1]]) as usize;
        out.push((at + 2, end));
        at = end;
    }
    if at == msg.len() { Some(out) } else { None }
}

/// The shares of the link, four values in 22 bytes for each member.
fn read_links(b: &[u8]) -> Option<Vec<[Fp; 4]>> {
    let mut out = Vec::with_capacity(b.len() / LINK);
    for i in 0..b.len() / LINK {
        let x = wire::get_fps(&b[i * LINK..(i + 1) * LINK], 4)?;
        out.push([x[0], x[1], x[2], x[3]]);
    }
    Some(out)
}

fn back(x: &[Fp; 4]) -> [moulin_core::field::Fp; 4] {
    let mut out = [moulin_core::field::Fp::ZERO; 4];
    for j in 0..4 {
        out[j] = moulin_core::field::Fp::reduce(x[j].to_u64());
    }
    out
}

/// A value, out of its box.
#[cfg(not(lean))]
macro_rules! unboxed {
    ($held:expr) => {
        $held.into_inner()
    };
}

#[cfg(lean)]
macro_rules! unboxed {
    ($held:expr) => {
        *$held
    };
}

/// A value in a holder that wipes it. The translation to Lean reads the value alone.
#[cfg(not(lean))]
macro_rules! held {
    ($holder:ident, $value:expr) => {
        $holder::new($value)
    };
}

#[cfg(lean)]
macro_rules! held {
    ($holder:ident, $value:expr) => {
        $value
    };
}

/// A copy of the name, if there is one.
#[cfg(not(lean))]
macro_rules! named {
    ($last:expr) => {
        $last.as_deref().copied()
    };
}

#[cfg(lean)]
macro_rules! named {
    ($last:expr) => {
        $last
    };
}
use {held, named, unboxed};
