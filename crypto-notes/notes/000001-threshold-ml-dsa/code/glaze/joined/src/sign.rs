//! The signer's steps on a ready pool, as calls from bytes to bytes: Commit before the message, then Reveal, Score,
//! Prove and Answer. A step takes the state of its block in one act, and a block never moves back.
use crate::blocks;
use crate::keys::{Group, Key, blank};
use crate::late;
use crate::nonce;
use crate::pool::Ready;
use crate::relation;
use crate::relation::Statement;
use crate::rotation;
use crate::rows;
use crate::steer;
use crate::toss;
use crate::wire;
use crate::wire::prime;
use crate::wire::{Digest, HEAD, LINK};
use glaze::draw::Draw;
use glaze::fixed;
use glaze::latent;
use glaze::latent::{Fixed, Latent, Toss};
use glaze::ring::{Int, N};
use glaze::score;
use glaze_proof::Fp;
use glaze_proof::pack::fp_bytes;
use moulin_mpc::channel::Wiped;
use std::sync::Arc;
use zeroize::{Zeroize, Zeroizing};

/// Bytes of stack that a call on secrets overwrites when it ends.
const DEPTH: usize = 1 << 18;
/// The numbers of the calls that take fresh bytes, for the hedge.
const COMMIT: u8 = 2;
const SCORE: u8 = 3;
const PROVE: u8 = 4;

/// Why a step refuses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Abort {
    /// Bytes do not decode, or have the wrong length.
    Malformed,
    /// The request does not fit the state, or changes what this party sent or bound.
    Coordinator,
    /// A proof fails. It names nobody, since the coordinator relays.
    Proof,
    /// A test failed that names nobody.
    Nobody,
    /// The key, the pool or the approval does not belong to the group, the row, the set or the party.
    Key,
    /// The fresh bytes of the call are all zero. The state stays.
    Bytes,
    /// The gates of the other signers on the step before are false. The state stays.
    Gates,
}

/// What an application approved: one message, for one key and signer set. It comes from the application's own record,
/// and no step spends it.
pub struct Approval<'a> {
    /// The digest of the public key.
    pub key: &'a [u8; 64],
    /// The signer set.
    pub set: &'a [usize],
    /// The message, which is signed under the empty context.
    pub message: &'a [u8],
}

/// One attempt of a committed block: the first part of its nonce, its latent until Score, its radius at 10 bits, and
/// what its leaf holds of it.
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

/// What Commit keeps. In the late form the root of the radii follows the seed.
struct Committed {
    drawn: Vec<Drawn>,
    seed: Zeroizing<Vec<u8>>,
    radii: late::Radii,
}

/// What Reveal binds.
struct Bound {
    digest: Digest,
    content: Digest,
    mu: Digest,
}

/// What Score keeps of each attempt: the sent hash, whether it is admissible, and the own score.
struct Scored {
    c_tilde: Vec<Digest>,
    live: Vec<bool>,
    scores: Zeroizing<Vec<Fp>>,
}

/// What Prove keeps for Answer.
struct Called {
    y: Zeroizing<Vec<Int>>,
    content: Digest,
    attempt: usize,
    c_tilde: Digest,
    scores: Vec<Fp>,
    seeds: Vec<u8>,
}

/// The phase of one block.
enum Block {
    Fresh,
    Committed(Committed),
    Bound(Committed, Bound),
    Scored(Committed, Bound, Scored),
    Proved(Called),
    Tossed(Wiped<tossed::Stage>),
    Spent,
}

/// A ready pool and the phases of its blocks.
struct Pool {
    ready: Box<Ready>,
    place: usize,
    state: Vec<Block>,
}

/// The unset bytes of a block can hold old bytes of the stack. The translation to Lean has no such bytes.
#[cfg(not(lean))]
impl Drop for Pool {
    fn drop(&mut self) {
        self.state.clear();
        self.state.spare_capacity_mut().zeroize();
    }
}

/// One signer.
pub struct Signer {
    group: Arc<Group>,
    key: Key,
    pool: Option<Pool>,
    /// The name of the last pool taken.
    last: Option<[u8; 64]>,
}

impl Signer {
    /// A signer on its key.
    pub fn new(group: Arc<Group>, key: Key) -> Signer {
        Signer { group, key, pool: None, last: None }
    }

    /// The signer's key, which the session of each pool reads.
    pub fn key(&self) -> &Key {
        &self.key
    }

    /// The key, once the pool is dropped and wiped.
    pub fn into_key(self) -> Key {
        self.key
    }

    /// Takes a ready pool under a key of a bare form, and wipes the one before. It refuses a pool for another
    /// party, set, key, row or file, or with the name of the last pool, and then keeps the pool it holds.
    pub fn take(&mut self, ready: Box<Ready>) -> Result<(), Abort> {
        ct::wiped!(DEPTH, { if self.key.form.bare() { self.accept(ready) } else { Err(Abort::Key) } })
    }

    /// The same for a key of any kind. The caller wipes the stack.
    pub(crate) fn accept(&mut self, ready: Box<Ready>) -> Result<(), Abort> {
        let (g, key, row) = (&self.group, &self.key, &self.group.row.core);
        let mut place = ready.set.len();
        for i in 0..ready.set.len() {
            if ready.set[i] == key.id {
                place = i;
            }
        }
        let fits = key.serves(g)
            && ready.party == key.id
            && ready.set == key.set
            && place < ready.set.len()
            && ready.group == key.group
            && *ready.name == g.name
            && ready.per_block == row.per_block
            && self.last != Some(ready.sid);
        if !fits {
            return Err(Abort::Key);
        }
        let mut state = Vec::with_capacity(ready.blocks);
        for _ in 0..ready.blocks {
            state.push(Block::Fresh);
        }
        self.last = Some(ready.sid);
        self.pool = Some(Pool { ready, place, state });
        Ok(())
    }

    /// Spends a block that the caller will not use, and wipes what it holds.
    pub fn retire(&mut self, block: usize) -> Result<(), Abort> {
        ct::wiped!(DEPTH, {
            match &mut self.pool {
                Some(p) if block < p.state.len() => {
                    p.state[block] = Block::Spent;
                    p.wipe(&self.group, block);
                    Ok(())
                }
                _ => Err(Abort::Coordinator),
            }
        })
    }

    /// Commit, one round for each block before the message. Request: the head. Reply: the commitment to the seed of
    /// the pads (64) and the padded cells of each attempt.
    pub fn commit(&mut self, msg: &[u8], fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, { self.commit_on(msg, fresh) })
    }

    /// Commit on bytes of any length. Here and in the three steps that open nothing, the caller wipes the stack.
    pub(crate) fn commit_on(&mut self, msg: &[u8], fresh: &[u8]) -> Result<Vec<u8>, Abort> {
        match &mut self.pool {
            Some(p) => p.commit(&self.group, &self.key, msg, fresh),
            None => Err(Abort::Coordinator),
        }
    }

    /// Reveal, on the approved message. Request: the head and the digest to bind (64). Reply: the seed of the pads.
    /// An approval for another key or set is refused and changes nothing.
    pub fn reveal(&mut self, msg: &[u8], approved: &Approval) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            let out = self.reveal_closed(msg, approved)?;
            self.open_sent(msg);
            ct::open_slice(&out);
            Ok(out)
        })
    }

    /// Reveal, with the seed still secret.
    pub(crate) fn reveal_closed(&mut self, msg: &[u8], approved: &Approval) -> Result<Vec<u8>, Abort> {
        let ours = names(&self.key, approved.key, approved.set);
        match &mut self.pool {
            Some(_) if !ours => Err(Abort::Key),
            Some(p) => p.reveal(&self.group, msg, approved.message),
            None => Err(Abort::Coordinator),
        }
    }

    /// Declares the seed and the scores public that the block of this head has sent so far.
    pub(crate) fn open_sent(&self, head: &[u8]) {
        if let Some(p) = &self.pool
            && let Ok(b) = p.block(head)
        {
            match &p.state[b] {
                Block::Bound(c, _) => ct::open_slice(&c.seed),
                Block::Scored(c, _, scored) => {
                    ct::open_slice(&c.seed);
                    ct::open_slice(&scored.scores);
                }
                _ => {}
            }
        }
    }

    /// Score. Request: the head and a commitment hash for each attempt. Reply: a score for each attempt, zero where
    /// the challenge is not admissible.
    pub fn score(&mut self, msg: &[u8], fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            let out = self.score_closed(msg, fresh)?;
            self.open_sent(msg);
            ct::open_slice(&out);
            Ok(out)
        })
    }

    /// Score, with the scores still secret.
    pub(crate) fn score_closed(&mut self, msg: &[u8], fresh: &[u8]) -> Result<Vec<u8>, Abort> {
        match &mut self.pool {
            Some(p) => p.score(&self.group, &self.key, msg, fresh),
            None => Err(Abort::Coordinator),
        }
    }

    /// Prove. Request: the head, the attempt (2), its padded sum with its path, all seeds of pads and all scores.
    /// Reply: the share of the link (22), the path of the leaf and the proof.
    pub fn prove(&mut self, msg: &[u8], fresh: &[u8; 32]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            let out = self.prove_closed(msg, fresh)?;
            ct::open_slice(&out);
            Ok(out)
        })
    }

    /// Prove, with the proof still secret. Seed and scores have been opened.
    pub(crate) fn prove_closed(&mut self, msg: &[u8], fresh: &[u8]) -> Result<Vec<u8>, Abort> {
        match &mut self.pool {
            Some(_) if self.key.form.tossed() => Err(Abort::Key),
            Some(p) => p.prove(&self.group, &self.key, msg, fresh),
            None => Err(Abort::Coordinator),
        }
    }

    /// Answer. Request: the head, all shares of the link, and for each of the T - 1 members before this one, the
    /// nearest first, a length (2), the path of its leaf and its proof. The tossed form sends no shares here. Reply: the
    /// masked response.
    pub fn answer(&mut self, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(DEPTH, {
            match &mut self.pool {
                Some(p) if self.key.form.tossed() => tossed::answer(p, &self.group, &self.key, msg),
                Some(p) => p.answer(&self.group, &self.key, msg),
                None => Err(Abort::Coordinator),
            }
        })
    }
}

/// What the forms with gates read of a signer.
impl Signer {
    pub(crate) fn group(&self) -> &Group {
        &self.group
    }

    /// The own place in the set of the pool.
    pub(crate) fn place(&self) -> Result<usize, Abort> {
        Ok(self.pool.as_ref().ok_or(Abort::Coordinator)?.place)
    }

    /// The block that the head of a request names.
    pub(crate) fn block(&self, msg: &[u8]) -> Result<usize, Abort> {
        self.pool.as_ref().ok_or(Abort::Coordinator)?.block(msg)
    }
}

/// Whether an approval names this key and its set.
fn names(key: &Key, group: &[u8; 64], set: &[usize]) -> bool {
    *group == key.group && *set == key.set[..]
}

/// The hedged bytes of a call, as many as the form takes. Its request follows the context of its block.
fn hedged(key: &Key, step: u8, context: &[u8], msg: &[u8], fresh: &[u8]) -> Zeroizing<Vec<u8>> {
    let mut request = context.to_vec();
    request.extend_from_slice(msg);
    let wide = Zeroizing::new(key.hedge(step, &request, fresh));
    Zeroizing::new(wide[..key.form.secret()].to_vec())
}

/// The score at 80 bits after the point: -<k, g> - t rho^2 / 2 + C_t.
fn widened(g: &Group, kc: &[i64; N], latent: &Latent) -> i128 {
    let f = &g.follows;
    let square = fixed::mul(latent.rho << (latent::BITS - fixed::FRAC), latent.rho);
    score::padded(&f.score, kc, f.numbers.b, latent) + f.lift - fixed::mul_shift(square, f.half_t, 96)
}

/// The sent score of an attempt with the challenge c: the share of E plus the dithered score.
fn sent_score(g: &Group, key: &Key, c: &Int, latent: &Latent, e: Fp, d: &mut Draw) -> Option<Fp> {
    let (mut kc, _) = score::pad(&key.tested.kappa, c, g.follows.numbers.b)?;
    let units = score::dithered(d, widened(g, &kc, latent));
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

/// y + c share / scale + masks, modulo the prime. The masks of a pair cancel in the sum.
fn respond(g: &Group, key: &Key, label: &Digest, c: &Int, y: &[Int]) -> Vec<u8> {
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

/// What a member claims for the called attempt.
struct Claim {
    party: usize,
    content: Digest,
    c_tilde: Digest,
    score: Fp,
    link: [Fp; 4],
    tie: [Fp; 4],
}

/// The statement of its proof, with what it reads of the pool and the toss.
fn statement(g: &Group, r: &Ready, b: usize, k: usize, claim: &Claim) -> Statement {
    let attempt = b * g.row.core.per_block + k;
    let c_tilde = &claim.c_tilde[..wire::hash_bytes(g)];
    let (l, t) = (claim.link, claim.tie);
    let values = wire::put_fps(&[claim.score, l[0], l[1], l[2], l[3], t[0], t[1], t[2], t[3]]);
    let (party, number) = ((claim.party as u16).to_le_bytes(), (k as u16).to_le_bytes());
    let parts: [&[u8]; 6] = [&claim.content, &party, &number, c_tilde, &values, &rows::record(&g.row)];
    Statement {
        context: toss::context(&r.sid, claim.party, b as u32),
        binding: wire::digest("glaze-joined/statement", &parts),
        attempt: attempt as u64,
        numbers: g.follows.numbers,
        c: wire::challenge(g, c_tilde),
        rotation: rotation::matrix(&r.toss, claim.party, late::turn(g, b, k)),
        shifts: toss::shifts(&r.toss, claim.party, attempt),
        lambda: toss::lambda(&r.toss),
        upsilon: toss::upsilon(&r.toss, claim.party),
        tie: claim.tie,
        score: claim.score,
        link: claim.link,
    }
}

/// Block b as its prover knows it.
fn held(st: &Statement, r: &Ready, key: &Key, b: usize) -> relation::Block {
    let (layout, context) = (st.numbers.layout, st.context);
    relation::Block { layout, context, seed: r.seeds[b], kappa: key.kappa(), nu: r.nu }
}

/// Appends the salt and the path of the radius of attempt k, in the late form.
fn add_radius(out: &mut Vec<u8>, g: &Group, radii: &late::Radii, context: &[u8], k: usize) {
    if late::serves(g) {
        out.extend_from_slice(&radii.open(g, context, k));
    }
}

/// A request for Prove, by its parts.
struct Call {
    k: usize,
    sum: Vec<u8>,
    path: Vec<Digest>,
    seeds: Vec<u8>,
    scores: Vec<Fp>,
}

fn read_call(g: &Group, msg: &[u8]) -> Option<Call> {
    let (t, depth) = (g.row.core.signers, blocks::depth(g.row.core.per_block));
    let sum_at = HEAD + 2;
    let path_at = sum_at + wire::cells_bytes(g);
    let seeds_at = path_at + 64 * depth;
    let scores_at = seeds_at + wire::seed_bytes(g) * t;
    if msg.len() != scores_at + fp_bytes(t) {
        return None;
    }
    Some(Call {
        k: u16::from_le_bytes([msg[HEAD], msg[HEAD + 1]]) as usize,
        sum: msg[sum_at..path_at].to_vec(),
        path: wire::arrays(&msg[path_at..seeds_at]),
        seeds: msg[seeds_at..scores_at].to_vec(),
        scores: wire::get_fps(&msg[scores_at..], t)?,
    })
}

/// Where the count strings lie that follow this place, each after its length (2) and the last at the end.
fn spans(msg: &[u8], from: usize, count: usize) -> Option<Vec<(usize, usize)>> {
    let (mut out, mut at) = (Vec::with_capacity(count), from);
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
fn read_links(b: &[u8], t: usize) -> Option<Vec<[Fp; 4]>> {
    let mut out = Vec::with_capacity(t);
    for i in 0..t {
        let x = wire::get_fps(&b[i * LINK..(i + 1) * LINK], 4)?;
        out.push([x[0], x[1], x[2], x[3]]);
    }
    Some(out)
}

impl Pool {
    /// The block that the head names.
    fn block(&self, msg: &[u8]) -> Result<usize, Abort> {
        if msg.len() < HEAD {
            return Err(Abort::Malformed);
        }
        let b = u32::from_le_bytes([msg[8], msg[9], msg[10], msg[11]]) as usize;
        if msg[..8] != self.ready.sid[..8] || b >= self.state.len() {
            return Err(Abort::Coordinator);
        }
        Ok(b)
    }

    /// Whether the block reads its seed, its cap and its quartets' shares of E and mu no more.
    fn closed(&self, b: usize) -> bool {
        b >= self.state.len() || matches!(self.state[b], Block::Proved(_) | Block::Tossed(_) | Block::Spent)
    }

    /// Wipes the seed of a closed block, frees its cap, and wipes the shares of quartets with no open block.
    fn wipe(&mut self, g: &Group, b: usize) {
        let per = g.row.core.per_block;
        self.ready.seeds[b].zeroize();
        core::mem::take(&mut self.ready.caps[b]).zeroize();
        for q in b * per / 4..((b + 1) * per).div_ceil(4) {
            let mut all = true;
            for other in 4 * q / per..(4 * q + 3) / per + 1 {
                all &= self.closed(other);
            }
            if all {
                self.ready.e[4 * q..4 * q + 4].zeroize();
                self.ready.mu[q].zeroize();
            }
        }
    }

    fn commit(&mut self, g: &Group, key: &Key, msg: &[u8], fresh: &[u8]) -> Result<Vec<u8>, Abort> {
        if blank(fresh) {
            return Err(Abort::Bytes);
        }
        let b = self.block(msg)?;
        if msg.len() != HEAD {
            return Err(Abort::Malformed);
        }
        if !matches!(self.state[b], Block::Fresh) {
            return Err(Abort::Coordinator);
        }
        let (r, row) = (&self.ready, &g.row.core);
        let context = toss::context(&r.sid, key.id, b as u32);
        let mut d =
            Draw::new("glaze-joined/commit", &[&context, &hedged(key, COMMIT, &context, msg, fresh)[..]]);
        let mut seed = Zeroizing::new(vec![0u8; wire::seed_bytes(g)]);
        let (at, late) = (seed.len() - late::root_bytes(g), late::serves(g));
        d.fill(&mut seed[..at]);
        let mut turn = rotation::expand(&r.toss, key.id, late::turn(g, b, 0));
        let (mut drawn, mut radii) = (Vec::with_capacity(row.per_block), late::Radii::new(row.per_block));
        let mut cells = Zeroizing::new(Vec::with_capacity(row.per_block * row.format.k()));
        let (rounder, cell) = (nonce::Rounder::new(), g.follows.score.cell);
        let hide = Zeroizing::new(if late { relation::radius_mask(&context, &r.seeds[b]) } else { Fp::ZERO });
        for k in 0..row.per_block {
            let attempt = b * row.per_block + k;
            if late && k > 0 {
                turn = rotation::expand(&r.toss, key.id, late::turn(g, b, k));
            }
            let mut fixed = blocks::fixed(&context, &r.seeds[b], attempt);
            let shifts = toss::shifts(&r.toss, key.id, attempt);
            let shifts = Toss { shift: shifts[0] as usize, shift2: shifts[1] as usize };
            let latent = latent::draw(&mut d, &fixed, &shifts, &turn);
            fixed.direction.zeroize();
            let down = fixed::FRAC - glaze::params::RADIUS_BITS;
            let radius = ((latent.rho + (1 << (down - 1))) >> down) as i64;
            let nonce = if late {
                let veil = late::veil(key, &r.sid, b, k, row.format.k());
                let nonce = late::nonce(&mut d, g, key, &latent.g[..N], &veil);
                radii.push(g, &context, &mut d, Fp::from_i64(radius) - *hide);
                nonce
            } else {
                nonce::build(&mut d, &g.samplers, &rounder, &g.public, cell, &key.tested, &latent.g[..N])
            };
            cells.extend_from_slice(&nonce.cells);
            drawn.push(Drawn { y: nonce.y[..row.format.l()].to_vec(), latent, radius, fixed });
        }
        if late {
            seed[at..].copy_from_slice(&radii.root(g, &context));
        }
        let mut out = Vec::with_capacity(64 + row.per_block * wire::cells_bytes(g));
        out.extend_from_slice(&ct::open(wire::pad_commit(&context, &seed)));
        let (count, mask) = (row.format.k() * N, (1u16 << row.cell_bits) - 1);
        for k in 0..row.per_block {
            let pad = Zeroizing::new(wire::cell_pad(&context, &seed, k, count, row.cell_bits));
            let mut vals = Vec::with_capacity(count);
            for x in 0..count {
                vals.push(((cells[(k * count + x) / N][x % N] + pad[x]) & mask) as u32);
            }
            wire::pack_bits(&vals, row.cell_bits, &mut out);
        }
        self.state[b] = Block::Committed(Committed { drawn, seed, radii });
        Ok(out)
    }

    fn reveal(&mut self, g: &Group, msg: &[u8], approved: &[u8]) -> Result<Vec<u8>, Abort> {
        let b = self.block(msg)?;
        if msg.len() != HEAD + 64 {
            return Err(Abort::Malformed);
        }
        if !matches!(self.state[b], Block::Committed(_)) {
            return Err(Abort::Coordinator);
        }
        let committed = match core::mem::replace(&mut self.state[b], Block::Spent) {
            Block::Committed(c) => c,
            _ => return Err(Abort::Coordinator),
        };
        let (r, mut digest) = (&self.ready, [0u8; 64]);
        digest.copy_from_slice(&msg[HEAD..]);
        let mu = glaze::fips::mu(&g.public, approved);
        let mut set = Vec::with_capacity(2 * r.set.len());
        for i in 0..r.set.len() {
            set.extend_from_slice(&(r.set[i] as u16).to_le_bytes());
        }
        let parts: [&[u8]; 6] = [&r.last, &r.toss, &(b as u32).to_le_bytes(), &set, &mu, &digest];
        let content = wire::digest("glaze-joined/content", &parts);
        let out = committed.seed.to_vec();
        self.state[b] = Block::Bound(committed, Bound { digest, content, mu });
        Ok(out)
    }

    fn score(&mut self, g: &Group, key: &Key, msg: &[u8], fresh: &[u8]) -> Result<Vec<u8>, Abort> {
        if blank(fresh) {
            return Err(Abort::Bytes);
        }
        let b = self.block(msg)?;
        let (per, bytes) = (g.row.core.per_block, wire::hash_bytes(g));
        if msg.len() != HEAD + per * bytes {
            return Err(Abort::Malformed);
        }
        if !matches!(self.state[b], Block::Bound(..)) {
            return Err(Abort::Coordinator);
        }
        // From here the block has met its challenges, whatever follows.
        let (mut committed, bound) = match core::mem::replace(&mut self.state[b], Block::Spent) {
            Block::Bound(c, bound) => (c, bound),
            _ => return Err(Abort::Coordinator),
        };
        let context = toss::context(&self.ready.sid, key.id, b as u32);
        let mut d =
            Draw::new("glaze-joined/score", &[&context, &hedged(key, SCORE, &context, msg, fresh)[..]]);
        let scores = Zeroizing::new(Vec::with_capacity(per));
        let mut scored = Scored { c_tilde: Vec::with_capacity(per), live: Vec::with_capacity(per), scores };
        let mut fit = true;
        for k in 0..per {
            let mut c_tilde = [0u8; 64];
            c_tilde[..bytes].copy_from_slice(&msg[HEAD + k * bytes..HEAD + (k + 1) * bytes]);
            let c = wire::challenge(g, &c_tilde[..bytes]);
            let live = glaze::steer::admissible(g.row.core.format, &c);
            let mut score = Fp::ZERO;
            if live && fit {
                let e = self.ready.e[b * per + k];
                match sent_score(g, key, &c, &committed.drawn[k].latent, e, &mut d) {
                    Some(o) => score = o,
                    None => fit = false,
                }
            }
            committed.drawn[k].latent.g.zeroize();
            committed.drawn[k].latent.rho.zeroize();
            committed.drawn[k].latent.shell.zeroize();
            scored.c_tilde.push(c_tilde);
            scored.live.push(live);
            scored.scores.push(score);
        }
        if !fit {
            self.wipe(g, b);
            return Err(Abort::Nobody);
        }
        let out = wire::put_fps(&scored.scores);
        self.state[b] = Block::Scored(committed, bound, scored);
        Ok(out)
    }

    fn prove(&mut self, g: &Group, key: &Key, msg: &[u8], fresh: &[u8]) -> Result<Vec<u8>, Abort> {
        if blank(fresh) {
            return Err(Abort::Bytes);
        }
        let b = self.block(msg)?;
        let call = read_call(g, msg).ok_or(Abort::Malformed)?;
        if call.k >= g.row.core.per_block || !matches!(self.state[b], Block::Scored(..)) {
            return Err(Abort::Coordinator);
        }
        // From here no other leaf of the block opens, whatever follows.
        let (mut committed, bound, scored) = match core::mem::replace(&mut self.state[b], Block::Spent) {
            Block::Scored(c, bound, scored) => (c, bound, scored),
            _ => return Err(Abort::Coordinator),
        };
        let context = toss::context(&self.ready.sid, key.id, b as u32);
        let (k, seed) = (call.k, hedged(key, PROVE, &context, msg, fresh));
        let made = match self.called(g, b, &committed, &bound, &scored, &call) {
            Ok(()) => self.open_leaf(g, key, b, k, &committed, &bound, &scored, &seed),
            Err(why) => Err(why),
        };
        self.wipe(g, b);
        let out = made?;
        let y = Zeroizing::new(core::mem::take(&mut committed.drawn[k].y));
        let (content, c_tilde) = (bound.content, scored.c_tilde[k]);
        let (scores, seeds) = (call.scores, call.seeds);
        self.state[b] = Block::Proved(Called { y, content, attempt: k, c_tilde, scores, seeds });
        Ok(out)
    }

    /// The tests of a call: seeds and sum are the bound ones, the own seed and score stand at the own place, the sum
    /// of the scores lies in the window, and the steering gives the challenge that the attempt met.
    fn called(
        &self,
        g: &Group,
        b: usize,
        committed: &Committed,
        bound: &Bound,
        scored: &Scored,
        call: &Call,
    ) -> Result<(), Abort> {
        let (r, size) = (&self.ready, wire::seed_bytes(g));
        let mut cms = Vec::with_capacity(r.set.len());
        for l in 0..r.set.len() {
            let seed = &call.seeds[size * l..size * (l + 1)];
            cms.push(wire::pad_commit(&toss::context(&r.sid, r.set[l], b as u32), seed));
        }
        let root = wire::sum_root(&wire::sum_leaf(&r.sid, b, call.k, &call.sum), call.k, &call.path);
        if wire::bound(&cms, &root) != bound.digest
            || call.seeds[size * self.place..size * (self.place + 1)] != committed.seed[..]
            || !scored.live[call.k]
            || call.scores[self.place] != scored.scores[call.k]
            || !wire::in_window(g, &call.scores)
        {
            return Err(Abort::Coordinator);
        }
        let cells = wire::open_sum(g, &r.sid, &r.set, b, call.k, &call.sum, &call.seeds);
        match steer::steer(&g.steering, &bound.mu, &cells.ok_or(Abort::Malformed)?) {
            Some(pick) if pick.c_tilde == scored.c_tilde[call.k] => Ok(()),
            _ => Err(Abort::Coordinator),
        }
    }

    /// The reply to Prove for attempt k of block b.
    #[allow(clippy::too_many_arguments)]
    fn open_leaf(
        &self,
        g: &Group,
        key: &Key,
        b: usize,
        k: usize,
        committed: &Committed,
        bound: &Bound,
        scored: &Scored,
        seed: &[u8],
    ) -> Result<Vec<u8>, Abort> {
        let r = &self.ready;
        let attempt = b * g.row.core.per_block + k;
        let claim = Claim {
            party: key.id,
            content: bound.content,
            c_tilde: scored.c_tilde[k],
            score: scored.scores[k],
            link: r.own_links[attempt / 4],
            tie: r.ties[self.place],
        };
        let (st, drawn) = (statement(g, r, b, k, &claim), &committed.drawn[k]);
        let mut pre = blocks::pre(&drawn.fixed, &r.e, &r.mu, attempt);
        let (layout, context, block) = (&g.follows.numbers.layout, &st.context, held(&st, r, key, b));
        let proof = relation::prove(&st, &block, &r.caps[b], &pre, drawn.radius, seed);
        blocks::wipe(&mut pre);
        let proof = proof.map_err(|_| Abort::Nobody)?;
        let proof = Zeroizing::new(proof);
        let front = LINK + 64 * blocks::depth(g.row.core.per_block) + late::path_bytes(g);
        let mut out = Vec::with_capacity(front + proof.len());
        out.extend_from_slice(&wire::put_fps(&claim.link));
        let size = layout.block.digest;
        let (_, path) = blocks::root_and_path(size, context, &blocks::shorts(size, &r.leaves[b]), k);
        ct::open_slice(&path);
        out.extend_from_slice(&blocks::held!(blocks::packed(size, &path)));
        add_radius(&mut out, g, &committed.radii, context, k);
        out.extend_from_slice(&proof);
        Ok(out)
    }

    /// Whether the path and the proof of the member at place l open to the node of its block, and in the late form
    /// its radius to the root that it opened.
    fn holds(&self, g: &Group, b: usize, called: &Called, l: usize, link: [Fp; 4], reply: &[u8]) -> bool {
        let (r, size) = (&self.ready, g.follows.numbers.layout.block.digest);
        let cut = size * blocks::depth(g.row.core.per_block);
        let start = cut + late::path_bytes(g);
        if reply.len() < start {
            return false;
        }
        let claim = Claim {
            party: r.set[l],
            content: called.content,
            c_tilde: called.c_tilde,
            score: called.scores[l],
            link,
            tie: r.ties[l],
        };
        let public = statement(g, r, b, called.attempt, &claim);
        match relation::verify(&public, &reply[start..]) {
            Some(opened) => {
                if late::serves(g) {
                    let end = wire::seed_bytes(g) * (l + 1);
                    let root = &called.seeds[end - size..end];
                    let masked = relation::sent_radius(&g.follows.numbers.layout, &reply[start..]);
                    if !late::bound(g, &public.context, called.attempt, masked, &reply[cut..start], root) {
                        return false;
                    }
                }
                let path = blocks::shorts(size, &reply[..cut]);
                let root = blocks::climb(size, &public.context, &opened.leaf, called.attempt, &path);
                let node = blocks::node(size, &public.context, &opened.block, &root);
                node[..size] == r.nodes[l][size * b..size * (b + 1)]
            }
            None => false,
        }
    }

    fn answer(&mut self, g: &Group, key: &Key, msg: &[u8]) -> Result<Vec<u8>, Abort> {
        let b = self.block(msg)?;
        if !matches!(self.state[b], Block::Proved(_)) {
            return Err(Abort::Coordinator);
        }
        // From here the block is spent, whatever follows.
        let called = match core::mem::replace(&mut self.state[b], Block::Spent) {
            Block::Proved(called) => called,
            _ => return Err(Abort::Coordinator),
        };
        let (r, t) = (&self.ready, self.ready.set.len());
        let end = HEAD + t * LINK;
        if msg.len() < end {
            return Err(Abort::Malformed);
        }
        let links = read_links(&msg[HEAD..end], t).ok_or(Abort::Malformed)?;
        let places = blocks::verified(self.place, t, g.row.core.t);
        let replies = spans(msg, end, places.len()).ok_or(Abort::Malformed)?;
        let quartet = (b * g.row.core.per_block + called.attempt) / 4;
        if links[self.place] != r.own_links[quartet] {
            return Err(Abort::Coordinator);
        }
        let mut sum = [Fp::ZERO; 4];
        for l in 0..t {
            for j in 0..4 {
                sum[j] += links[l][j];
            }
        }
        if sum != r.links[quartet] {
            return Err(Abort::Nobody);
        }
        for i in 0..places.len() {
            let l = places[i];
            if !self.holds(g, b, &called, l, links[l], &msg[replies[i].0..replies[i].1]) {
                return Err(Abort::Proof);
            }
        }
        let (number, scores) = ((called.attempt as u16).to_le_bytes(), wire::put_fps(&called.scores));
        let label = wire::digest("glaze-joined/label", &[&called.content, &number, &scores, &msg[HEAD..end]]);
        let c = wire::challenge(g, &called.c_tilde[..wire::hash_bytes(g)]);
        Ok(respond(g, key, &label, &c, &called.y))
    }
}

mod tossed;

/// For tests alone: a view of what a signer holds, and a prover of false scores.
#[cfg(feature = "lab")]
mod lab {
    use super::*;

    impl Signer {
        /// Copies of what the pool holds, and whether a value of a latent of the block is left.
        pub fn held(&self, block: usize) -> Option<(crate::pool::View, bool)> {
            let pool = self.pool.as_ref()?;
            let left = |d: &Drawn| !d.latent.g.is_empty() || d.latent.rho != 0 || d.latent.shell != 0;
            let left = match &pool.state[block] {
                Block::Committed(c) | Block::Bound(c, _) | Block::Scored(c, ..) => c.drawn.iter().any(left),
                _ => false,
            };
            Some((pool.ready.view(), left))
        }

        /// The first part of the nonce of attempt k, as a fall shows it.
        pub fn nonce(&self, block: usize, k: usize) -> Option<Vec<Int>> {
            match &self.pool.as_ref()?.state[block] {
                Block::Committed(c) | Block::Bound(c, _) | Block::Scored(c, ..) => Some(c.drawn[k].y.clone()),
                _ => None,
            }
        }

        /// What a signer that falls after Score can show for attempt k on its radius moved by step: the score, and a
        /// true proof of it. None if the radius leaves its shell.
        pub fn moved(&self, b: usize, k: usize, step: i64) -> Option<(Fp, Vec<u8>)> {
            let (g, pool) = (&self.group, self.pool.as_ref()?);
            let Block::Scored(committed, bound, scored) = &pool.state[b] else { return None };
            let (r, drawn, attempt) = (&pool.ready, &committed.drawn[k], b * g.row.core.per_block + k);
            let mut claim = Claim {
                party: self.key.id,
                content: bound.content,
                c_tilde: scored.c_tilde[k],
                score: scored.scores[k],
                link: r.own_links[attempt / 4],
                tie: r.ties[pool.place],
            };
            let (public, n) = (statement(g, r, b, k, &claim), g.follows.numbers);
            let (layout, context, block) = (&n.layout, &public.context, held(&public, r, &self.key, b));
            let pre = blocks::pre(&drawn.fixed, &r.e, &r.mu, attempt);
            let w = relation::lab::witness_of(&public, &block, &pre, drawn.radius).0;
            let n1 = w[relation::at::N1].centered();
            claim.score -= Fp::from_i64(step * (n.m0 * n1 + n.m1 * (2 * drawn.radius + step)));
            let st = statement(g, r, b, k, &claim);
            let proof = relation::prove(&st, &block, &r.caps[b], &pre, drawn.radius + step, &[9; 64]).ok()?;
            let size = layout.block.digest;
            let path = blocks::root_and_path(size, context, &blocks::shorts(size, &r.leaves[b]), k).1;
            let radius =
                if late::serves(g) { committed.radii.open(g, context, k).to_vec() } else { Vec::new() };
            Some((
                claim.score,
                [wire::put_fps(&claim.link), blocks::packed(size, &path), radius, proof].concat(),
            ))
        }

        /// A reply to Prove for the score that the request lists, from the witness of the score that was drawn.
        pub fn prove_listed(&self, msg: &[u8]) -> Option<Vec<u8>> {
            let (g, pool) = (&self.group, self.pool.as_ref()?);
            let (b, call, r) = (pool.block(msg).ok()?, read_call(g, msg)?, &pool.ready);
            let Block::Scored(committed, bound, scored) = &pool.state[b] else { return None };
            let (k, drawn) = (call.k, &committed.drawn[call.k]);
            let attempt = b * g.row.core.per_block + k;
            let claim = Claim {
                party: self.key.id,
                content: bound.content,
                c_tilde: scored.c_tilde[k],
                score: call.scores[pool.place],
                link: r.own_links[attempt / 4],
                tie: r.ties[pool.place],
            };
            let st = statement(g, r, b, k, &claim);
            let (layout, context, block) =
                (&g.follows.numbers.layout, &st.context, held(&st, r, &self.key, b));
            let (drew, pre) = (
                Statement { score: scored.scores[k], ..statement(g, r, b, k, &claim) },
                blocks::pre(&drawn.fixed, &r.e, &r.mu, attempt),
            );
            let (witness, _) = relation::lab::witness_of(&drew, &block, &pre, drawn.radius);
            let proof = relation::lab::prove(&st, &block, &witness, &Default::default()).1;
            let size = layout.block.digest;
            let path = blocks::root_and_path(size, context, &blocks::shorts(size, &r.leaves[b]), k).1;
            Some([wire::put_fps(&claim.link), blocks::packed(size, &path), proof].concat())
        }
    }
}
