//! The steps of a block: Commit, Reveal, Score, Prove and Answer.
use super::Pool;
use super::Ready;
use super::Rooted;
use super::Stage;
use super::TOWARD;
use super::digest_at;
use super::draws;
use super::first_twin;
use super::fix;
use super::read_dealt;
use crate::Abort;
use crate::Layout;
use crate::STACK;
use crate::dealt::attempt;
use crate::dealt::attempt::Fixed;
use crate::dealt::deal::Deal;
use crate::dealt::deal::Drafts;
use crate::dealt::deal::Made;
use crate::dealt::fp;
use crate::dealt::fp::Ext;
use crate::dealt::fp::Fp;
use crate::dealt::gf;
use crate::dealt::gf::Big;
use crate::dealt::names as own;
use crate::dealt::relation;
use crate::dealt::relation::MASKS;
use crate::dealt::relation::Numbers;
use crate::dealt::relation::Statement;
use crate::dealt::relation::Witness;
use crate::key::dealt::Key;
use crate::nonce;
use crate::session::Approval;
use core::mem::replace;
use glaze::latent::Latent;
use glaze::steer;
use glaze::steer::Pick;
use mldsa::keccak::Stream;
use mldsa::ring;
use mldsa::ring::Poly;
use pingo::hash::Digest;
use pingo::hash::Seed;
use pingo::latent;
use pingo::memory::Wiped;
use pingo::names;
use pingo::names::HASH;
use pingo::names::SD;
use pingo::params::KAPPA;
use pingo::params::SCORE_BITS;
use pingo::score;
use pingo::stream;
use pingo::tree;
use pingo::wire;
use pingo::wire::Reader;
use zeroize::Zeroizing;

/// What a signer fixes for a block before the toss.
pub(super) struct Early {
    /// The seed of the block, from which Commit draws directions and salts again.
    pub(super) seed: Box<Zeroizing<Seed>>,
    pub(super) made: Made,
    pub(super) nodes: Vec<Digest>,
}

/// What it draws at Commit.
pub(super) struct Drawn {
    fixed: Vec<Fixed>,
    salts: Zeroizing<Vec<[u8; 32]>>,
    void: Vec<bool>,
    latents: Vec<Latent>,
    /// The first part of each nonce, modulo q.
    nonces: Vec<Zeroizing<Vec<Poly>>>,
    sd: Box<Zeroizing<[u8; SD]>>,
    cm: Digest,
}

/// What it binds at Reveal.
pub(super) struct Bound {
    ct: Digest,
    mu: Digest,
    cms: Vec<u8>,
    padded: Vec<u8>,
}

/// Its scores: for each attempt that is not void the pick and the score, and for each attempt the value sent.
pub(super) struct Scored {
    picks: Vec<Option<Kept>>,
    scores: Zeroizing<Vec<i64>>,
    sent: Vec<u16>,
}

/// What it keeps from Prove to Answer.
pub(super) struct Proved {
    ct: Digest,
    k: usize,
    pick: Kept,
    sent: u16,
    /// What all read of its proof.
    proof: Vec<u8>,
    shifts: [u32; 2],
    matrix: Vec<i32>,
    made: Made,
    nonce: Zeroizing<Vec<Poly>>,
}

/// The same as a block holds it. Its padding keeps old bytes of the stack, so the whole box is wiped.
type Held = Wiped<Proved>;

pub(super) enum Block {
    Rooted(Box<Early>),
    Committed(Box<Early>, Box<Drawn>),
    Bound(Box<Early>, Box<Drawn>, Box<Bound>),
    Scored(Box<Early>, Box<Drawn>, Box<Digest>, Box<Scored>),
    Proved(Held),
    Used,
}

/// Reads the number of a block of a ready pool, and takes the block's state.
fn take(pool: &mut Rooted, r: &mut Reader) -> Result<(usize, Block), Abort> {
    let b = r.number()?;
    if b >= pool.blocks.len() {
        return Err(Abort::Refused);
    }
    // Drafts that were formed ahead for a block that failed go at the next step.
    for old in 0..pool.blocks.len() {
        if let Block::Used = pool.blocks[old] {
            pool.ahead[old].clear();
        }
    }
    let block = replace(&mut pool.blocks[b], Block::Used);
    Ok((b, block))
}

/// Reads the number of an attempt.
fn attempt_of(r: &mut Reader, layout: Layout) -> Result<usize, Abort> {
    let k = r.number()?;
    if k < layout.attempts { Ok(k) } else { Err(Abort::Refused) }
}

/// Reads one score for each signer.
fn scores(r: &mut Reader, t: usize) -> Result<Vec<u16>, Abort> {
    let mut out = Vec::with_capacity(t);
    for _ in 0..t {
        out.push(r.score()?);
    }
    Ok(out)
}

/// Reads count strings of N bytes.
fn arrays<const N: usize>(r: &mut Reader, count: usize) -> Result<Vec<[u8; N]>, Abort> {
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        out.push(r.array::<N>()?);
    }
    Ok(out)
}

/// Thirteen owned bits as a number, lowest first.
fn thirteen(bits: &[u8], from: usize) -> u16 {
    let mut out = 0;
    for l in 0..SCORE_BITS {
        out |= (bits[from + l] as u16) << l;
    }
    out
}

/// A pick as a block keeps it. With the box, an empty place of a list has no unset byte.
type Kept = Box<Pick>;

/// The pick on the cells of an attempt.
fn steered(key: &Key, mu: &Digest, cells: &[[u16; 256]]) -> Option<Kept> {
    steer::steer(&key.steering, mu, cells, key.group.d.row.t)
}

/// The pick of each attempt, and none for a void one.
fn steer_all(key: &Key, mu: &Digest, cells: &[[u16; 256]], void: &[bool]) -> Vec<Option<Kept>> {
    let mut out = Vec::with_capacity(void.len());
    for k in 0..void.len() {
        let mut pick = steered(key, mu, &cells[6 * k..6 * k + 6]);
        if void[k] {
            pick = None;
        }
        out.push(pick);
    }
    out
}

/// Reads the approvers, (A2) to (A4): T_0 holders, with this signer among them or not, as its role asks.
fn approvers(key: &Key, inside: bool, r: &mut Reader) -> Result<u64, Abort> {
    let set = crate::names::read_group(r)?;
    let mine = (set >> key.party()) & 1 == 1;
    let plan = &key.group.plan;
    if plan.approving(set, plan.all()) && mine == inside { Ok(set) } else { Err(Abort::Refused) }
}

/// Binds a committed block to its content, if the own cm stands at the own place, and gives sd.
fn bind(
    key: &Key,
    (pool, ready): (&mut Rooted, &Ready),
    (b, block): (usize, Block),
    (approvers, mu): (u64, Digest),
    (cms, padded): (&[u8], &[u8]),
) -> Result<Vec<u8>, Abort> {
    let Block::Committed(early, drawn) = block else { return Err(Abort::Refused) };
    if cms[64 * key.party()..64 * key.party() + 64] != drawn.cm[..] {
        return Err(Abort::Refused);
    }
    let sum = names::sum(&pool.pid, b, padded);
    let ct = crate::names::content(&ready.linked, b, &mu, approvers, cms, &sum);
    let out = drawn.sd.to_vec();
    let bound = Bound { ct, mu, cms: cms.to_vec(), padded: padded.to_vec() };
    pool.blocks[b] = Block::Bound(early, drawn, Box::new(bound));
    Ok(out)
}

impl Pool {
    /// Commit, ahead of the message. The request names a block. The reply is cm and the padded cells of each attempt.
    pub fn commit(&mut self, request: &[u8], fresh: &Seed) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, layout, me) = (&*self.key, self.layout, self.key.party());
            let Stage::Ready(pool, ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(pool, &mut r)?;
            let Block::Rooted(early) = block else { return Err(Abort::Refused) };
            r.done()?;
            let (g, bits) = (&*key.group, key.group.plan.row().cell);
            let (mut fixed, salts) = fix(key, &pool.pid, b, &early.seed, layout.attempts);
            #[cfg(feature = "lab")]
            self.cheat.before_toss(&mut fixed);
            let mut draw = draws(key, &pool.pid, b, 5, fresh);
            let mut sd = Box::new(Zeroizing::new([0u8; SD]));
            draw.fill(&mut sd[..]);
            let (cm, cells) = own::commit(g, layout, &names::input(&pool.pid, &[b, me]), &sd);
            let (cm, mut cells) = (ct::open(cm), Zeroizing::new(cells));
            let (mut void, mut nonces) = (Vec::new(), Vec::new());
            let mut latents = Vec::with_capacity(layout.attempts);
            for k in 0..layout.attempts {
                let twist = attempt::twist(&ready.tr, b, k, me);
                #[cfg(feature = "lab")]
                let twist = self.cheat.twist(twist, (b, k, me));
                void.push(twist.void());
                let latent = attempt::draw(&mut draw, &mut fixed[k], &twist);
                let nonce =
                    nonce::build(&mut draw, &g.samplers, &g.public, &key.turn.shape, &latent.g[..256]);
                for x in 0..names::CELLS {
                    let at = k * names::CELLS + x;
                    cells[at] = (cells[at] + nonce.cells[x / 256][x % 256] as u32) & ((1 << bits) - 1);
                }
                let mut first = Zeroizing::new(Vec::with_capacity(5));
                for l in 0..5 {
                    first.push(glaze::fips::reduce(&nonce.y[l]));
                }
                latents.push(latent);
                nonces.push(first);
            }
            let mut out = Vec::with_capacity(64 + own::cells_len(g, layout));
            out.extend_from_slice(&cm);
            wire::pack(&cells, bits, &mut out);
            let drawn = Drawn { fixed, salts, void, latents, nonces, sd, cm };
            pool.blocks[b] = Block::Committed(early, Box::new(drawn));
            Ok(out)
        })
    }

    /// Reveal at an approver, on an approval for the description, key, set and party of this pool. Any other is refused,
    /// and nothing changes. The request names a block and the approvers, and lists all cm and the padded sum. The reply
    /// is sd.
    pub fn approve(&mut self, request: &[u8], approval: &Approval) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, layout) = (&*self.key, self.layout);
            if approval.did[..] != key.group.did[..]
                || approval.kid[..] != key.group.kid[..]
                || approval.set[..] != key.groups.set[..]
                || approval.party != key.party()
            {
                return Err(Abort::Refused);
            }
            let Stage::Ready(pool, ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let block = take(pool, &mut r)?;
            let approvers = approvers(key, true, &mut r)?;
            #[cfg(feature = "lab")]
            let approvers = self.cheat.named.unwrap_or(approvers);
            let mu = mldsa::hash::mu(&key.group.public.tr, &approval.ctx, &approval.message);
            let (mu, cms) = (mu.ok_or(Abort::Refused)?, r.take(64 * key.group.d.row.t)?);
            let padded = r.take(own::cells_len(&key.group, layout))?;
            r.done()?;
            bind(key, (pool, ready), block, (approvers, mu), (cms, padded))
        })
    }

    /// Reveal at a helper, with no approval. The request is that of an approver and then mu, and the approvers must not
    /// hold this signer.
    pub fn help(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, layout) = (&*self.key, self.layout);
            let Stage::Ready(pool, ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let block = take(pool, &mut r)?;
            let approvers = approvers(key, false, &mut r)?;
            #[cfg(feature = "lab")]
            let approvers = self.cheat.named.unwrap_or(approvers);
            let cms = r.take(64 * key.group.d.row.t)?;
            let padded = r.take(own::cells_len(&key.group, layout))?;
            let mu = r.array::<64>()?;
            r.done()?;
            bind(key, (pool, ready), block, (approvers, mu), (cms, padded))
        })
    }

    /// Score, with (C7). The request names a block and lists all sd. The reply holds the masked score of each attempt in two
    /// bytes, and zero for a void one.
    pub fn score(&mut self, request: &[u8], fresh: &Seed) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, layout) = (&*self.key, self.layout);
            let Stage::Ready(pool, _ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(pool, &mut r)?;
            let Block::Bound(early, drawn, bound) = block else { return Err(Abort::Refused) };
            #[cfg(feature = "lab")]
            let mut drawn = drawn;
            let (g, t) = (&*key.group, key.group.d.row.t);
            let sds = arrays::<SD>(&mut r, t)?;
            r.done()?;
            let cells = own::open(g, layout, &pool.pid, b, &bound.cms, &bound.padded, &sds)?;
            let picks = steer_all(key, &bound.mu, &cells, &drawn.void);
            let mut draw = draws(key, &pool.pid, b, 7, fresh);
            let mut scores = Zeroizing::new(Vec::with_capacity(layout.attempts));
            let (mut out, mut sent) = (Vec::with_capacity(2 * layout.attempts), Vec::new());
            for k in 0..layout.attempts {
                let (mut n, mut o) = (0, 0);
                if let Some(p) = &picks[k] {
                    n = score::rounded(&mut draw, &g.d, &key.turn.shape.kappa, &p.c, &drawn.latents[k])
                        .ok_or(Abort::Own)?;
                    let mask = thirteen(&pool.passed.own, SCORE_BITS * (b * layout.attempts + k));
                    #[cfg(feature = "lab")]
                    {
                        let matrix = || attempt::twist(&_ready.tr, b, k, key.party()).matrix();
                        let (both, d) = ((&key.turn.shape.kappa, &p.c), &mut *drawn);
                        let drawn = (&mut d.fixed[k], &d.latents[k]);
                        n = self.cheat.score(&Numbers::new(&g.d), both, &matrix, drawn, (n, mask));
                    }
                    let lifted = (n as u16).wrapping_add(relation::LIFT as u16);
                    o = ct::open(lifted.wrapping_sub(mask) & ((1 << SCORE_BITS) - 1));
                }
                out.extend_from_slice(&o.to_le_bytes());
                scores.push(n);
                sent.push(o);
            }
            let s = Scored { picks, scores, sent };
            pool.blocks[b] = Block::Scored(early, drawn, Box::new(bound.ct), Box::new(s));
            Ok(out)
        })
    }

    /// Prove, with (C8), (C9) and (D3). The request names a block and an attempt, and lists all scores. The reply holds salt, path, the root of
    /// the block's deals, chi, the body of the proof and the listing.
    pub fn prove(&mut self, request: &[u8], fresh: &Seed) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, layout, me) = (&*self.key, self.layout, self.key.party());
            let Stage::Ready(pool, ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(pool, &mut r)?;
            let Block::Scored(early, mut drawn, ct, mut scored) = block else { return Err(Abort::Refused) };
            let (g, k) = (&*key.group, attempt_of(&mut r, layout)?);
            let listed = scores(&mut r, g.d.row.t)?;
            r.done()?;
            let pick = scored.picks.swap_remove(k).ok_or(Abort::Refused)?;
            let (sent, number) = (scored.sent[k], b * layout.attempts + k);
            if listed[me] != sent || !own::passes(g, pool.passed.coins.masked[number], &listed) {
                return Err(Abort::Refused);
            }
            let twist = attempt::twist(&ready.tr, b, k, me);
            let (matrix, shifts) = (twist.matrix(), twist.shifts);
            let mask = thirteen(&pool.passed.own, SCORE_BITS * number);
            let twins = thirteen(&pool.passed.own, first_twin(layout) + SCORE_BITS * b);
            let chi = ct::open(mask ^ twins);
            #[cfg(feature = "lab")]
            let (mask, twins, chi) = self.cheat.bits(mask, twins, chi);
            let name = names::statement(&names::input(&pool.pid, &[b, me]), &ct, k, &pick.c_tilde[..HASH]);
            let st = Statement { name: &name, c: &pick.c, rotation: &matrix, shifts, sent, chi };
            let kappa = Zeroizing::new(key.turn.kappa_half());
            let (fixed, latent) = (&drawn.fixed[k], &drawn.latents[k]);
            let witness = Witness {
                a: &fixed.base.a,
                u: fixed.u,
                shell: latent.shell,
                radius: latent::radius(latent),
                kappa: &kappa,
                score: scored.scores[k],
                mask,
                twins,
            };
            let (mut draw, zero) = (draws(key, &pool.pid, b, 8, fresh), &early.made.zero[..MASKS]);
            #[cfg(not(feature = "lab"))]
            let body = relation::prove(&Numbers::new(&g.d), st, witness, zero, &mut draw)?;
            #[cfg(feature = "lab")]
            let body = self.cheat.prove(&Numbers::new(&g.d), st, witness, zero, &mut draw)?;
            let mut proof = drawn.salts[k].to_vec();
            let path = tree::path(&early.nodes, k);
            for i in 0..path.len() {
                proof.extend_from_slice(&path[i]);
            }
            proof.extend_from_slice(&early.made.root);
            proof.extend_from_slice(&chi.to_le_bytes());
            proof.extend_from_slice(&body);
            ct::open_slice(&proof);
            let mut out = proof.clone();
            out.extend_from_slice(&early.made.listing);
            let (nonce, made) = (drawn.nonces.swap_remove(k), early.made);
            let kept = Proved { ct: *ct, k, pick, sent, proof, shifts, matrix, made, nonce };
            pool.blocks[b] = Block::Proved(Held::new(kept));
            Ok(out)
        })
    }
}

/// The values of a called attempt, and what a signer adds up while it checks the proofs.
struct Call {
    b: usize,
    scores: Vec<u16>,
    proofs: Vec<Vec<u8>>,
    parts: Vec<Vec<u8>>,
    /// The drafts that Pool::ahead formed, last place first, or none.
    ahead: Vec<Drafts>,
    delta: Zeroizing<(Ext, Big)>,
    /// Its points of the two blinds of each keeper.
    blinds: Zeroizing<Vec<(Ext, Big)>>,
    #[cfg(feature = "lab")]
    cheat: crate::dealt::lab::Cheat,
}

/// Only a list that is emptied first wipes the padding of its pairs too.
#[cfg(not(lean))]
impl Drop for Call {
    fn drop(&mut self) {
        self.blinds.clear();
    }
}

/// Reads what all read of each proof, and the parts. The own proof comes from memory.
fn read_proofs(
    key: &Key,
    layout: Layout,
    pid: &Digest,
    own: &Proved,
    call: &mut Call,
    r: &mut Reader,
) -> Result<(), Abort> {
    for p in 0..key.group.d.row.t {
        let (proof, part) = read_proof(key, layout, pid, own, call.b, p, r)?;
        call.proofs.push(proof);
        call.parts.push(part);
    }
    Ok(())
}

fn read_proof(
    key: &Key,
    layout: Layout,
    pid: &Digest,
    mine: &Proved,
    b: usize,
    p: usize,
    r: &mut Reader,
) -> Result<(Vec<u8>, Vec<u8>), Abort> {
    if p == key.party() {
        return Ok((mine.proof.clone(), Vec::new()));
    }
    read_dealt(&own::block_deal(&key.group, pid, b, p), own::proof_len(layout), key.party(), r)
}

/// A proof as all read it.
struct Proof {
    salt: [u8; 32],
    path: Vec<Digest>,
    root: Digest,
    chi: u16,
    body: relation::Body,
}

fn decode(layout: Layout, bytes: &[u8]) -> Result<Proof, Abort> {
    let mut r = Reader::new(bytes);
    let (salt, path) = (r.array::<32>()?, arrays::<64>(&mut r, tree::depth(layout.attempts))?);
    let (root, chi) = (r.array::<64>()?, r.score()?);
    let body = relation::read(r.take(relation::BODY)?)?;
    r.done()?;
    Ok(Proof { salt, path, root, chi, body })
}

/// Keeps the points of the blinds, if the place is that of a keeper.
fn keep_blinds(call: &mut Call, residues: &[Fp], small: &[u8]) {
    if residues.len() > MASKS {
        call.blinds.push((Ext::at(residues, MASKS), Big::of(small)));
    }
}

/// This signer's point of the check value of the proof at place p, after (D7) and (D8), on path, rotation and part.
fn check(
    key: &Key,
    (pool, ready): (&Rooted, &Ready),
    mine: &Proved,
    call: &mut Call,
    p: usize,
    proof: &Proof,
) -> Result<Ext, Abort> {
    let (g, b, k) = (&*key.group, call.b, mine.k);
    let block = names::input(&pool.pid, &[b, p]);
    let leaf = own::leaf(&block, k, &proof.salt, proof.body.leaf());
    let top = own::block_root(&block, &tree::root(&block, &leaf, k, &proof.path), &proof.root);
    let rooted = top == digest_at(&pool.common[p], 64 * b);
    #[cfg(feature = "lab")]
    let rooted = rooted || call.cheat.no_paths;
    if !rooted {
        return Err(Abort::Test);
    }
    let name = names::statement(&block, &mine.ct, k, &mine.pick.c_tilde[..HASH]);
    let (c, sent, chi, numbers) = (&mine.pick.c, call.scores[p], proof.chi, Numbers::new(&g.d));
    let from = KAPPA + SCORE_BITS * b;
    let (kappa, twins) = (&pool.pooled[p][..KAPPA], &pool.pooled[p][from..from + SCORE_BITS]);
    if p == key.party() {
        keep_blinds(call, &mine.made.own, &mine.made.own_small);
        let st = Statement { name: &name, c, rotation: &mine.matrix, shifts: mine.shifts, sent, chi };
        return Ok(point(call, &numbers, st, &proof.body, &mine.made.own[..MASKS], kappa, twins));
    }
    let twist = attempt::twist(&ready.tr, b, k, p);
    #[cfg(feature = "lab")]
    let twist = call.cheat.twist(twist, (b, k, p));
    if twist.void() {
        return Err(Abort::Test);
    }
    let deal = own::block_deal(g, &pool.pid, b, p);
    let drafts = drafted(key, &deal, call.ahead.pop());
    let masks = deal.points(drafts, &proof.root, &call.parts[p])?;
    keep_blinds(call, &masks.residues, &masks.small);
    let matrix = twist.matrix();
    let st = Statement { name: &name, c, rotation: &matrix, shifts: twist.shifts, sent, chi };
    Ok(point(call, &numbers, st, &proof.body, &masks.residues[..MASKS], kappa, twins))
}

/// The drafts that were formed ahead, or new ones.
fn drafted(key: &Key, deal: &Deal, ahead: Option<Drafts>) -> Drafts {
    match ahead {
        Some(drafts) => drafts,
        None => deal.drafts(&key.groups),
    }
}

/// The point itself.
fn point(
    _call: &Call,
    numbers: &Numbers,
    st: Statement,
    body: &relation::Body,
    masks: &[Fp],
    kappa: &[Fp],
    twins: &[Fp],
) -> Ext {
    #[cfg(feature = "lab")]
    return _call.cheat.point(numbers, st, body, masks, kappa, twins);
    #[cfg(not(feature = "lab"))]
    relation::point(numbers, st, body, masks, kappa, twins)
}

/// Adds one proof to both check values.
fn add_proof(
    key: &Key,
    layout: Layout,
    both: (&Rooted, &Ready),
    mine: &Proved,
    call: &mut Call,
    p: usize,
    weights: &mut Stream,
) -> Result<(), Abort> {
    let proof = decode(layout, &call.proofs[p])?;
    let point = check(key, both, mine, call, p, &proof)?;
    call.delta.0 = call.delta.0 + Ext::draw(weights) * point;
    let at = [SCORE_BITS * (call.b * layout.attempts + mine.k), first_twin(layout) + SCORE_BITS * call.b];
    let points = &both.0.passed.points[p];
    let gaps = relation::small(proof.chi, &points[at[0]..], &points[at[1]..], weights);
    call.delta.1 = call.delta.1.plus(&gaps);
    Ok(())
}

fn add_proofs(
    key: &Key,
    layout: Layout,
    both: (&Rooted, &Ready),
    mine: &Proved,
    call: &mut Call,
    weights: &mut Stream,
) -> Result<(), Abort> {
    for p in 0..call.proofs.len() {
        add_proof(key, layout, both, mine, call, p, weights)?;
    }
    Ok(())
}

/// The parts of the two keys of a keeper that it shares with another signer. other is the other end of the pair.
fn shared(key: &Key, vw: &Digest, keeper: usize, signer: usize, other: usize) -> (Ext, Big) {
    let ((seed, pair), input) = (key.groups.pair(other), names::input(vw, &[keeper, signer]));
    let prime = Ext::draw(&mut stream::one("pingo/dealt-key-prime", seed, pair, &input));
    (prime, Big::draw(&mut stream::one("pingo/dealt-key-binary", seed, pair, &input)))
}

/// The two values toward each keeper.
fn toward(key: &Key, vw: &Digest, call: &Call) -> Zeroizing<Vec<(Ext, Big)>> {
    let (t, me) = (key.group.d.row.t, key.party());
    let prime = call.delta.0.scale(fp::lagrange(t, me));
    let binary = call.delta.1.scale(gf::lagrange(t, me));
    let mut out = Zeroizing::new(Vec::with_capacity(call.blinds.len()));
    for m in 0..call.blinds.len() {
        out.push((call.blinds[m].0 * prime, call.blinds[m].1.times(&binary)));
        if m != me {
            let part = shared(key, vw, m, me, m);
            out[m] = (out[m].0 + part.0, out[m].1.plus(&part.1));
        }
    }
    for other in 0..t {
        if other != me {
            let (seed, pair) = key.groups.pair(other);
            let mut one = stream::one("pingo/dealt-pad-prime", seed, pair, vw);
            let mut two = stream::one("pingo/dealt-pad-binary", seed, pair, vw);
            for m in 0..out.len() {
                let pad = Ext::draw(&mut one);
                let moved = if other > me { out[m].0 + pad } else { out[m].0 - pad };
                out[m] = (moved, out[m].1.plus(&Big::draw(&mut two)));
            }
        }
    }
    out
}

/// Appends the response: nonce plus c times share, under the masks of its pairs, and under its lock at a keeper.
fn respond(key: &Key, p: &Proved, vw: &Digest, out: &mut Vec<u8>) {
    let (row, me, c) = (&key.group.d.row, key.party(), names::challenge(&p.pick.c_tilde[..HASH]).0);
    let mut z = Zeroizing::new(Vec::with_capacity(5));
    for l in 0..5 {
        z.push(ring::multiply(&c, &key.turn.share[l]));
        ring::add_assign(&mut z[l], &p.nonce[l]);
    }
    let mut keys = Zeroizing::new((Ext::ZERO, Big::ZERO));
    for other in 0..row.t {
        if other != me {
            let (seed, pair) = key.groups.pair(other);
            names::shift(&mut stream::one("pingo/mask", seed, pair, vw), other > me, &mut z);
            if me <= row.f {
                let part = shared(key, vw, me, other, other);
                *keys = (keys.0 + part.0, keys.1.plus(&part.1));
            }
        }
    }
    if me <= row.f {
        names::shift(&mut own::lock(vw, me, &keys.0, &keys.1), true, &mut z);
    }
    for l in 0..5 {
        wire::pack(&z[l], 23, out);
    }
}

impl Pool {
    /// Answer, with (C12) and (D5) to (D8). The request names a block and an attempt, and holds the commitment hash, all scores, and for each other
    /// signer what all read of its proof and the part of its deals for this signer. The reply holds two values toward
    /// the keys of each keeper, and the response.
    pub fn answer(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, layout) = (&*self.key, self.layout);
            let Stage::Ready(pool, ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(pool, &mut r)?;
            let Block::Proved(mine) = block else { return Err(Abort::Refused) };
            let (g, t) = (&*key.group, key.group.d.row.t);
            let (k, hash) = (attempt_of(&mut r, layout)?, r.array::<HASH>()?);
            let mut call = Call {
                b,
                scores: scores(&mut r, t)?,
                proofs: Vec::with_capacity(t),
                parts: Vec::with_capacity(t),
                ahead: core::mem::take(&mut pool.ahead[b]),
                delta: Zeroizing::new((Ext::ZERO, Big::ZERO)),
                blinds: Zeroizing::new(Vec::with_capacity(g.d.row.f + 1)),
                #[cfg(feature = "lab")]
                cheat: self.cheat.clone(),
            };
            call.ahead.reverse();
            if k != mine.k || hash[..] != mine.pick.c_tilde[..HASH] || call.scores[key.party()] != mine.sent {
                return Err(Abort::Refused);
            }
            read_proofs(key, layout, &pool.pid, &mine, &mut call, &mut r)?;
            r.done()?;
            if !own::passes(g, pool.passed.coins.masked[b * layout.attempts + k], &call.scores) {
                return Err(Abort::Refused);
            }
            let (vw, mut weights) = own::view(&mine.ct, &request[2..4 + HASH + 2 * t], &call.proofs);
            let first = Ext::draw(&mut weights) * ready.values.0;
            *call.delta = (first, Big::draw(&mut weights).times(&ready.values.1));
            #[cfg(feature = "lab")]
            if self.cheat.no_link {
                *call.delta = (Ext::ZERO, Big::ZERO);
            }
            add_proofs(key, layout, (pool, ready), &mine, &mut call, &mut weights)?;
            #[cfg(feature = "lab")]
            if self.cheat.no_second_lock {
                call.delta.1 = Big::ZERO;
            }
            let mut parts = toward(key, &vw, &call);
            let mut out = Vec::with_capacity(TOWARD * parts.len() + names::RESPONSE);
            for m in 0..parts.len() {
                parts[m].0.encode(&mut out);
                parts[m].1.encode(&mut out);
            }
            // As for the blinds.
            #[cfg(not(lean))]
            parts.clear();
            respond(key, &mine, &vw, &mut out);
            super::forget(pool, layout, b);
            Ok(out)
        })
    }
}
