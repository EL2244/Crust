//! A signer's steps on a block. Each takes the state of its block at once, and Prove takes the series.
use super::Call;
use super::Proof;
use super::Sizes;
use super::View;
use super::binary;
use super::binary::Big;
use super::fold;
use super::pool::Pool;
use super::pool::Ready;
use super::pool::Stage;
use super::pool::write_big;
use super::values;
use super::values::Held;
use super::values::Screens;
use super::values::Values;
use crate::STACK;
use crate::key::Key;
use crate::nonce;
use crate::session::DRAW_COMMIT;
use crate::session::DRAW_SCORE;
use crate::session::arrays;
use crate::session::attempt;
use crate::session::draws;
use crate::session::fix;
use crate::session::masked_all;
use crate::session::parts;
use crate::session::scores;
use crate::session::turn_of;
use core::mem::replace;
use glaze::latent::Latent;
use mldsa::ring;
use mldsa::ring::Poly;
use pingo::Abort;
use pingo::engine::Parts;
use pingo::field::Fe;
use pingo::hash;
use pingo::hash::Digest;
use pingo::hash::Seed;
use pingo::latent;
use pingo::latent::Fixed;
use pingo::memory::Wiped;
use pingo::names;
use pingo::names::CELL_BYTES;
use pingo::names::HASH;
use pingo::names::SD;
use pingo::params::KAPPA;
use pingo::params::LEAF;
use pingo::params::SCORE_BITS;
use pingo::params::SIZES;
use pingo::params::at;
use pingo::relation;
use pingo::relation::Claim;
use pingo::relation::Statement;
use pingo::relation::Witness;
use pingo::score;
use pingo::seeds;
use pingo::seeds::Known;
use pingo::steer;
use pingo::steer::Pick;
use pingo::stream;
use pingo::tree;
use pingo::wire;
use pingo::wire::Reader;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// What an application approved: one message, for one description, key, set of holders, set of signers and party. It
/// comes from the application's own record, and never from the pool that is to serve it.
pub struct Approval {
    /// keygen::digest of the trusted description for whose parties the message was approved, never a copy of Group::did.
    pub did: Digest,
    /// The key's identifier.
    pub kid: Digest,
    /// The holders, rising.
    pub set: Vec<usize>,
    /// The signers, rising.
    pub signers: Vec<usize>,
    /// The party for which it was given.
    pub party: usize,
    /// The context string.
    pub ctx: Vec<u8>,
    /// The message.
    pub message: Vec<u8>,
}

/// A signer's values at the places of a series, modulo P (prime) and in L (binary), with screens and factors.
pub(super) struct Own {
    prime: Values,
    binary: Zeroizing<Vec<Big>>,
    screens: Screens,
}

/// A series: the masks of its leaves, its tree and values that were computed ahead, until it is spent.
pub(super) enum Series {
    Open(Box<(Known, Vec<Digest>)>, Option<Box<Own>>),
    Spent,
}

/// It drops its parts, which wipe their secrets. Only a list that is emptied first wipes its unused bytes too.
impl Zeroize for Series {
    fn zeroize(&mut self) {
        *self = Series::Spent;
    }
}

type Nonce = Zeroizing<Vec<Poly>>;
type Rest = (Claim, Values);

pub(super) struct Drawn {
    fixed: Vec<Fixed>,
    salts: Zeroizing<Vec<[u8; 32]>>,
    void: Vec<bool>,
    latents: Vec<Latent>,
    nonces: Vec<Nonce>,
    sums: Zeroizing<Vec<[u16; SCORE_BITS]>>,
    sd: Box<Zeroizing<[u8; SD]>>,
    cm: Digest,
}

pub(super) struct Bound {
    ct: Digest,
    mu: Digest,
    cms: Vec<u8>,
    padded: Vec<u8>,
}

pub(super) struct Scored {
    ct: Digest,
    picks: Vec<Option<Kept>>,
    scores: Zeroizing<Vec<i64>>,
    sent: Vec<u16>,
}

/// What a signer keeps from Prove on.
pub(super) struct Proved {
    ct: Digest,
    k: usize,
    hash: [u8; HASH],
    sent: u16,
    proof: Vec<u8>,
    twist: (u64, Vec<i32>),
    nonce: Nonce,
    own: Option<Box<Own>>,
    /// Under the secret coin, the claim and the masks of the second part.
    rest: Option<Box<Rest>>,
    #[cfg(feature = "lab")]
    void: Option<(usize, usize, usize)>,
}

/// The same as a block holds it. Its padding keeps old bytes of the stack, so the whole box is wiped.
type Proven = Wiped<Proved>;

/// A call whose proofs or first parts have passed the tests.
pub(super) struct Seen {
    call: Call,
    proofs: Vec<Proof>,
    /// vw_1, then z' and the own second part once they stand.
    first: Digest,
    coin: Fe,
    second: Vec<u8>,
    #[cfg(feature = "lab")]
    void: Option<(usize, usize, usize)>,
}

/// What it keeps from Open to Answer.
pub(super) struct Opened {
    vw: Digest,
    hash: [u8; HASH],
    nonce: Nonce,
    own: Box<Own>,
}

pub(super) enum Block {
    Rooted(Box<Zeroizing<Seed>>),
    Committed(Box<Drawn>),
    Bound(Box<Drawn>, Box<Bound>),
    Scored(Box<Drawn>, Box<Scored>),
    Proved(Proven),
    Coined(Proven, Box<Seen>),
    Folded(Proven, Box<Seen>),
    Opened(Box<Opened>),
    Used,
}

/// It drops its parts, which wipe their secrets. Only a list that is emptied first wipes its unused bytes too.
impl Zeroize for Block {
    fn zeroize(&mut self) {
        *self = Block::Used;
    }
}

/// Reads the number of a block, and takes its state.
fn take(ready: &mut Ready, r: &mut Reader) -> Result<(usize, Block), Abort> {
    let b = r.number()?;
    if b >= ready.pool.blocks.len() {
        return Err(Abort::Refused);
    }
    Ok((b, replace(&mut ready.pool.blocks[b], Block::Used)))
}

/// A pick as a block keeps it. With the box, an empty place of a list has no unset byte.
type Kept = Box<Pick>;

/// The pick of each attempt, and none for a void one.
fn steer_all(key: &Key, mu: &Digest, cells: &[[u16; 256]], void: &[bool], t: usize) -> Vec<Option<Kept>> {
    let mut out = Vec::with_capacity(void.len());
    for k in 0..void.len() {
        let mut pick = steer::steer(&key.group.steering, mu, &cells[6 * k..6 * k + 6], t);
        if void[k] {
            pick = None;
        }
        out.push(pick);
    }
    out
}

/// Marks a series spent and drops its blocks.
fn spend(ready: &mut Ready, z: &Sizes, s: usize) -> Series {
    for b in s * z.blocks..(s + 1) * z.blocks {
        ready.pool.blocks[b] = Block::Used;
    }
    replace(&mut ready.pool.series[s], Series::Spent)
}

fn own_values(key: &Key, ready: &Ready, s: usize) -> Box<Own> {
    let p = parts(key);
    let screens = ready.pool.held.screens(p, s);
    let (prime, binary) = ready.pool.held.of_series(p, s, &screens);
    Box::new(Own { prime, binary, screens })
}

/// The weights of a signer's place among the signers, in both fields.
fn among(z: &Sizes, place: usize) -> (Fe, u8) {
    (seeds::lagrange(z.signers)[place], binary::lagrange(z.signers, place))
}

/// A view and the step whose pads it names.
fn staged(vw: &Digest, step: u8) -> Vec<u8> {
    let mut out = vw.to_vec();
    out.push(step);
    out
}

/// Puts the halves of the sums of series bits among the entries.
fn halves(sums: &[u16; SCORE_BITS], entries: &mut [i128]) {
    for l in 0..SCORE_BITS {
        entries[at::HALVES + l] = (sums[l] >> 1) as i128;
    }
}

/// kappa and these sums in the field.
fn lifted(kappa: &[i64; KAPPA], sums: &[u16; SCORE_BITS]) -> Values {
    let mut out = Zeroizing::new(Vec::with_capacity(KAPPA + SCORE_BITS));
    for t in 0..KAPPA {
        out.push(Fe::signed(kappa[t] as i128));
    }
    for l in 0..SCORE_BITS {
        out.push(Fe::small(sums[l] as u64));
    }
    out
}

/// The folding, or under the secret coin the values of G with what the second part needs.
fn folded(
    z: &Sizes,
    basis: &fold::Basis,
    claim: Claim,
    h: Digest,
    masks: &[Fe],
) -> (Vec<Fe>, Option<Box<Rest>>) {
    let last = z.folds() - 1;
    if z.coin {
        let shown = basis.values(&claim, masks);
        (shown, Some(Box::new((claim, Zeroizing::new(masks[fold::POINTS..last].to_vec())))))
    } else {
        (fold::halve(claim, h, &masks[..last]), None)
    }
}

fn add_path(path: &[Digest], out: &mut Vec<u8>) {
    for i in 0..path.len() {
        out.extend_from_slice(&path[i]);
    }
}

/// Under the secret coin, adds the test of z' under the last weight.
fn add_gap(z: &Sizes, held: &Held, s: usize, coin: Fe, weights: &[Fe], weight: Fe, prime: &mut [Fe]) {
    if z.coin {
        prime[0] = prime[0] + weights[z.signers] * weight * held.gap(s, coin);
    }
}

/// The parts toward the key of each signer in both fields, on e and e'.
fn toward(z: &Sizes, place: usize, own: &Own, e: Fe, other: &Big) -> (Values, Zeroizing<Vec<Big>>) {
    let ((weight, small), tail) = (among(z, place), z.signers * z.places());
    let mut prime = Zeroizing::new(Vec::with_capacity(z.signers));
    let mut twin = Zeroizing::new(Vec::with_capacity(z.signers));
    for a in 0..z.signers {
        prime.push(e * weight * own.screens.prime[1 + a] + own.prime[tail + a]);
        twin.push(other.times(&own.screens.binary[1 + a]).scale(small).plus(&own.binary[1 + a]));
    }
    (prime, twin)
}

/// Nonce plus c times share.
fn plain_response(hash: &[u8; HASH], share: &[Poly], nonce: &[Poly]) -> Nonce {
    let (c, mut out) = (names::challenge(hash).0, Zeroizing::new(Vec::with_capacity(5)));
    for l in 0..5 {
        out.push(ring::multiply(&c, &share[l]));
        ring::add_assign(&mut out[l], &nonce[l]);
    }
    out
}

/// Adds the masks of the pairs among the signers.
fn add_masks(p: Parts, signers: usize, vw: &Digest, response: &mut [Poly]) {
    for a in 0..signers {
        if a != p.place {
            names::shift(&mut values::with(p, a, "pingo/mask", vw), a > p.place, response);
        }
    }
}

fn add_response(response: &[Poly], out: &mut Vec<u8>) {
    for l in 0..5 {
        wire::pack(&response[l], 23, out);
    }
}

const PAD: &str = "pingo/helped-pad-p";
const TWIN: &str = "pingo/helped-pad-l";

impl Pool {
    /// Work that a signer may do alone on a series before the message. It changes no message.
    pub fn ahead(&mut self, s: usize) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            let Stage::Ready(ready) = &mut *self.stage else { return Err(Abort::Refused) };
            if s >= self.z.series || !matches!(ready.pool.series[s], Series::Open(_, None)) {
                return Err(Abort::Refused);
            }
            let own = own_values(&self.key, ready, s);
            if let Series::Open(_, slot) = &mut ready.pool.series[s] {
                *slot = Some(own);
            }
            Ok(())
        })
    }

    /// Uses a block up and wipes what it holds, and with the last block of a series the series too. The caller does so
    /// for each block that does not reach the end of Answer.
    pub fn close(&mut self, b: usize) {
        if let Stage::Ready(ready) = &mut *self.stage
            && b < ready.pool.blocks.len()
        {
            ready.pool.blocks[b] = Block::Used;
            let (s, mut live) = (b / self.z.blocks, false);
            for other in s * self.z.blocks..(s + 1) * self.z.blocks {
                live |= !matches!(ready.pool.blocks[other], Block::Used);
            }
            if !live {
                ready.pool.series[s] = Series::Spent;
            }
        }
    }

    /// The bytes that a ready pool keeps before ahead and Commit, without the key.
    pub fn stored(&self) -> usize {
        let Stage::Ready(ready) = &*self.stage else { return 0 };
        let (z, slot) = (&self.z, size_of::<Series>() + size_of::<(Known, Vec<Digest>)>());
        let series = slot + LEAF * (16 + 32) + (128 << z.depth()) + 64 * z.signers;
        let blocks = z.blocks * (size_of::<Block>() + 32 + 2 * z.attempts);
        ready.stored() + ready.pool.held.stored() + z.series * (series + blocks)
    }

    /// Commit, ahead of the message. The request names a block. The reply is cm and the padded cells of each attempt.
    pub fn commit(&mut self, request: &[u8], fresh: &Seed) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, count) = (&*self.key, self.z.attempts);
            let Stage::Ready(ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(ready, &mut r)?;
            let Block::Rooted(seed) = block else { return Err(Abort::Refused) };
            r.done()?;
            let (g, party, turn, pid) = (&*key.group, key.party(), turn_of(key, 0)?, &ready.pool.pid);
            let (fixed, salts) = fix(key, pid, b, &seed, count);
            let mut draw = draws(key, pid, b, DRAW_COMMIT, fresh);
            let mut sd = Box::new(Zeroizing::new([0u8; SD]));
            draw.fill(&mut sd[..]);
            let (cm, cells) = names::commit(&names::input(pid, &[b, party]), &sd, count);
            let (cm, mut cells) = (ct::open(cm), Zeroizing::new(cells));
            let (mut void, mut nonces, mut latents) = (Vec::new(), Vec::new(), Vec::with_capacity(count));
            for k in 0..count {
                let twist = latent::twist(&ready.tr, b, k, party);
                let latent = latent::draw(&mut draw, &fixed[k], &twist);
                let nonce = nonce::build(&mut draw, &g.samplers, &g.public, &turn.shape, &latent.g[..256]);
                for x in 0..names::CELLS {
                    let at = k * names::CELLS + x;
                    cells[at] = (cells[at] + nonce.cells[x / 256][x % 256] as u32) & 1023;
                }
                let mut first = Zeroizing::new(Vec::with_capacity(5));
                for l in 0..5 {
                    first.push(glaze::fips::reduce(&nonce.y[l]));
                }
                let bad = twist.void();
                #[cfg(feature = "lab")]
                let bad = bad || self.cheat.void == Some((b, k, party));
                void.push(bad);
                latents.push(latent);
                nonces.push(first);
            }
            let input = names::input(pid, &[b]);
            let sums = Zeroizing::new(key.seeds.bit_sums(&input, self.z.signers, key.place, count));
            let mut out = Vec::with_capacity(64 + count * CELL_BYTES);
            out.extend_from_slice(&cm);
            wire::pack(&cells, 10, &mut out);
            let drawn = Drawn { fixed, salts, void, latents, nonces, sums, sd, cm };
            ready.pool.blocks[b] = Block::Committed(Box::new(drawn));
            Ok(out)
        })
    }

    /// Reveal, on an approval for the description, key, holders, signers and party of this pool. Any other is refused,
    /// and nothing changes. The request names a block and holds all cm and the padded sum. The reply is sd.
    pub fn approve(&mut self, request: &[u8], approval: &Approval) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, z) = (&*self.key, &self.z);
            if approval.did[..] != key.group.did[..]
                || approval.kid[..] != key.group.kid[..]
                || approval.set[..] != key.set[..]
                || approval.signers[..] != key.active[..]
                || approval.party != key.party()
            {
                return Err(Abort::Refused);
            }
            let Stage::Ready(ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(ready, &mut r)?;
            let Block::Committed(drawn) = block else { return Err(Abort::Refused) };
            let mu = mldsa::hash::mu(&key.group.public.tr, &approval.ctx, &approval.message);
            let mu = mu.ok_or(Abort::Refused)?;
            let (cms, padded) = (r.take(64 * z.signers)?, r.take(z.attempts * CELL_BYTES)?);
            r.done()?;
            if cms[64 * key.place..64 * key.place + 64] != drawn.cm[..] {
                return Err(Abort::Refused);
            }
            let ct = names::content(&ready.tr, b, &mu, cms, &names::sum(&ready.pool.pid, b, padded));
            let out = drawn.sd.to_vec();
            let bound = Bound { ct, mu, cms: cms.to_vec(), padded: padded.to_vec() };
            ready.pool.blocks[b] = Block::Bound(drawn, Box::new(bound));
            Ok(out)
        })
    }

    /// Score. The request names a block and lists all sd. The reply holds the masked score of each attempt.
    pub fn score(&mut self, request: &[u8], fresh: &Seed) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, z) = (&*self.key, &self.z);
            let Stage::Ready(ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(ready, &mut r)?;
            let Block::Bound(drawn, bound) = block else { return Err(Abort::Refused) };
            let (d, turn, pid) = (&key.group.d, turn_of(key, 0)?, &ready.pool.pid);
            let sds = arrays::<SD>(&mut r, z.signers)?;
            r.done()?;
            let cells = names::open(pid, b, &key.active, &bound.cms, &bound.padded, &sds)?;
            let picks = steer_all(key, &bound.mu, &cells, &drawn.void, z.signers);
            let mut draw = draws(key, pid, b, DRAW_SCORE, fresh);
            let scores = Zeroizing::new(Vec::with_capacity(z.attempts));
            let mut s = Scored { ct: bound.ct, picks, scores, sent: Vec::new() };
            let mut out = Vec::with_capacity(2 * z.attempts);
            for k in 0..z.attempts {
                let (mut n, mut o) = (0, 0);
                if let Some(p) = &s.picks[k] {
                    n = score::rounded(&mut draw, d, &turn.shape.kappa, &p.c, &drawn.latents[k])
                        .ok_or(Abort::Own)?;
                    let mask = seeds::mask_of(&drawn.sums[k]);
                    #[cfg(feature = "lab")]
                    let mask = self.cheat.score(&mut n, mask);
                    o = ct::open((n as u16).wrapping_sub(mask) & ((1 << SCORE_BITS) - 1));
                }
                out.extend_from_slice(&o.to_le_bytes());
                s.scores.push(n);
                s.sent.push(o);
            }
            ready.pool.blocks[b] = Block::Scored(drawn, Box::new(s));
            Ok(out)
        })
    }

    /// Prove. The request names a block and an attempt, and lists the scores. The step first takes the series. The
    /// reply holds salt, path, masked entries and chi, then the folding or, under the secret coin, the values of G.
    pub fn prove(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, z) = (&*self.key, &self.z);
            let Stage::Ready(ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(ready, &mut r)?;
            let Block::Scored(mut drawn, mut scored) = block else { return Err(Abort::Refused) };
            let s = b / z.blocks;
            #[cfg(feature = "lab")]
            let spared = self.cheat.spare(&mut ready.pool.blocks[s * z.blocks..(s + 1) * z.blocks]);
            let Series::Open(early, own) = spend(ready, z, s) else { return Err(Abort::Refused) };
            let (d, party, p, pid) = (&key.group.d, key.party(), parts(key), ready.pool.pid);
            let (k, listed) = (attempt(&mut r, z.layout())?, scores(&mut r, z.signers)?);
            r.done()?;
            let pick = scored.picks.swap_remove(k).ok_or(Abort::Refused)?;
            let (sent, coin) = (scored.sent[k], ready.pool.coins.masked[b * z.attempts + k]);
            if listed[key.place] != sent || !names::passes(d, coin, &listed) {
                return Err(Abort::Refused);
            }
            let (twist, bits) = (latent::twist(&ready.tr, b, k, party), ready.pool.held.bits(p, s, false));
            let (fixed, latent, sums) = (&drawn.fixed[k], &drawn.latents[k], &drawn.sums[k]);
            #[cfg(feature = "lab")]
            let sums = &self.cheat.sums(sums);
            let chi = seeds::mask_of(sums) ^ seeds::mask_of(&bits.own);
            let mut hash = [0; HASH];
            hash.copy_from_slice(&pick.c_tilde[..HASH]);
            let call = Call { b, k, ct: scored.ct, hash, c: pick.c, scores: listed };
            let (name, matrix) = (super::statement(&pid, &call, party, s, chi), twist.matrix());
            let st = Statement { name: &name, c: &call.c, rotation: &matrix, shift: twist.shift, sent };
            let kappa = Zeroizing::new(turn_of(key, 0)?.kappa_half());
            let witness = Witness {
                a: &fixed.a,
                u: fixed.u,
                shell: latent.shell,
                radius: latent::radius(latent),
                kappa: &kappa,
                score: scored.scores[k],
                sums,
            };
            let (entries, holds) = relation::entries(d, st, witness);
            let mut entries = Zeroizing::new(entries);
            #[cfg(feature = "lab")]
            let holds = holds || self.cheat.shift != 0;
            if !holds {
                return Err(Abort::Own);
            }
            halves(&bits.own, &mut entries);
            let late = values::late_known(p, &pid, s, z.folds());
            let masked = masked_all(fixed, &early.0, &entries, &late);
            #[cfg(feature = "lab")]
            let mut masked = masked;
            #[cfg(feature = "lab")]
            self.cheat.lengthen(2, &mut masked);
            if !ct::open(wire::masked_fit(&masked, &SIZES, d.extra)) {
                return Err(Abort::Own);
            }
            ct::open_slice(&masked);
            ct::open_slice(&name);
            let (chi, first) = (ct::open(chi), fold::first(st, &masked));
            #[cfg(feature = "lab")]
            let first = super::lab::without(first, self.cheat.equations);
            let lifted = lifted(&kappa, &bits.own);
            let (x, last) = (Zeroizing::new(relation::lift(&entries)), z.folds() - 1);
            let (left, right) = (&lifted[..KAPPA], &lifted[KAPPA..]);
            let claim = fold::claim(d, st, &first.1, chi, &x, left, right, late.fields[last]);
            let (folding, rest) = folded(z, ready.pool.held.basis(), claim, first.0, &late.fields);
            #[cfg(feature = "lab")]
            let folding = match &rest {
                Some(kept) => self.cheat.fit(ready.pool.held.basis(), &kept.0, folding),
                None => folding,
            };
            let mut proof = Vec::with_capacity(z.proof(d));
            proof.extend_from_slice(&drawn.salts[k]);
            add_path(&tree::path(&early.1, b % z.blocks * z.attempts + k), &mut proof);
            wire::pack_masked(&masked, &SIZES, d.extra, &mut proof);
            proof.extend_from_slice(&chi.to_le_bytes());
            proof.extend_from_slice(&values::write(&folding));
            ct::open_slice(&proof);
            let (nonce, twist) = (drawn.nonces.swap_remove(k), (twist.shift, matrix));
            let kept = Proved {
                ct: call.ct,
                k,
                hash,
                sent,
                proof: proof.clone(),
                twist,
                nonce,
                own,
                rest,
                #[cfg(feature = "lab")]
                void: self.cheat.void,
            };
            #[cfg(feature = "lab")]
            self.cheat.restore(ready, s, spared, early);
            ready.pool.blocks[b] = Block::Proved(Proven::new(kept));
            Ok(proof)
        })
    }
}

/// The strings of all signers by slot, with the own one among them.
pub(super) fn listed(z: &Sizes, place: usize, own: &[u8], r: &mut Reader) -> Result<Vec<Vec<u8>>, Abort> {
    let (len, mut out) = (own.len(), Vec::with_capacity(z.signers));
    let others = r.take(len * (z.signers - 1))?;
    for a in 0..z.signers {
        let at = if a < place { a } else { a.saturating_sub(1) };
        out.push(if a == place { own.to_vec() } else { others[len * at..len * (at + 1)].to_vec() });
    }
    Ok(out)
}

/// Reads the proof of a slot, and tests its path and rotation.
fn tested(key: &Key, z: &Sizes, ready: &Ready, seen: &mut Seen, a: usize, bytes: &[u8]) -> Result<(), Abort> {
    let (b, k, party, pid) = (seen.call.b, seen.call.k, key.active[a], &ready.pool.pid);
    let proof = super::read_proof(&key.group.d, z, bytes)?;
    let leaf = names::leaf(&names::input(pid, &[b, party]), k, &proof.salt, &proof.masked[..LEAF]);
    let (s, at) = (b / z.blocks, b % z.blocks * z.attempts + k);
    if tree::root(&names::input(pid, &[s, party]), &leaf, at, &proof.path) != ready.roots[a][s] {
        return Err(Abort::Test);
    }
    seen.proofs.push(proof);
    if a == key.place {
        return Ok(());
    }
    let bad = latent::twist(&ready.tr, b, k, party).void();
    #[cfg(feature = "lab")]
    let bad = bad || seen.void == Some((b, k, party));
    if bad { Err(Abort::Test) } else { Ok(()) }
}

/// The shift and matrix of each signer. They are formed at Open, so that a block that waits keeps one matrix only.
fn twists(key: &Key, tr: &Digest, call: &Call, own: &mut Proved) -> Vec<(u64, Vec<i32>)> {
    let mut out = Vec::with_capacity(key.active.len());
    for a in 0..key.active.len() {
        if a == key.place {
            out.push(core::mem::take(&mut own.twist));
        } else {
            let twist = latent::twist(tr, call.b, call.k, key.active[a]);
            out.push((twist.shift, twist.matrix()));
        }
    }
    out
}

fn test_all(key: &Key, z: &Sizes, ready: &Ready, seen: &mut Seen, all: &[Vec<u8>]) -> Result<(), Abort> {
    let mut out = Ok(());
    for a in 0..all.len() {
        if out.is_ok() {
            out = tested(key, z, ready, seen, a, &all[a]);
        }
    }
    out
}

/// The tests on a call, which must be the one that this signer proved. It gives the proofs as they travel too.
fn called(
    key: &Key,
    z: &Sizes,
    ready: &Ready,
    b: usize,
    own: &Proved,
    r: &mut Reader,
) -> Result<(Seen, Vec<Vec<u8>>), Abort> {
    let (k, hash) = (attempt(r, z.layout())?, r.array::<HASH>()?);
    let listed_scores = scores(r, z.signers)?;
    let all = listed(z, key.place, &own.proof, r)?;
    r.done()?;
    let coin = ready.pool.coins.masked[b * z.attempts + k];
    if k != own.k
        || hash[..] != own.hash[..]
        || listed_scores[key.place] != own.sent
        || !names::passes(&key.group.d, coin, &listed_scores)
    {
        return Err(Abort::Refused);
    }
    let call = Call { b, k, ct: own.ct, hash, c: names::challenge(&hash).1, scores: listed_scores };
    let mut seen = Seen {
        call,
        proofs: Vec::new(),
        first: [0; 64],
        coin: Fe::ZERO,
        second: Vec::new(),
        #[cfg(feature = "lab")]
        void: own.void,
    };
    test_all(key, z, ready, &mut seen, &all)?;
    Ok((seen, all))
}

/// The second parts as values.
pub(super) fn seconds(all: &[Vec<u8>]) -> Result<Vec<Vec<Fe>>, Abort> {
    let (mut out, mut fine) = (Vec::with_capacity(all.len()), true);
    for a in 0..all.len() {
        match values::read(&all[a], fold::SECOND) {
            Ok(v) => out.push(v),
            Err(_) => fine = false,
        }
    }
    if fine { Ok(out) } else { Err(Abort::Malformed) }
}

impl Pool {
    /// Coin, under the secret coin. The request names a block and holds the call and the first parts of the other
    /// signers. The reply is this signer's part of the coin.
    pub fn coin(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, z) = (&*self.key, &self.z);
            let Stage::Ready(ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(ready, &mut r)?;
            let Block::Proved(own) = block else { return Err(Abort::Refused) };
            if !z.coin {
                return Err(Abort::Refused);
            }
            let (mut seen, all) = called(key, z, ready, b, &own, &mut r)?;
            seen.first = super::first_view(&own.ct, &request[2..4 + HASH + 2 * z.signers], &all);
            let p = parts(key);
            let point = values::coin(p, &ready.pool.pid, b / z.blocks);
            let mut part = Zeroizing::new(vec![among(z, key.place).0 * point]);
            values::pad(p, z.signers, PAD, &staged(&seen.first, 2), &mut part);
            ready.pool.blocks[b] = Block::Coined(own, Box::new(seen));
            Ok(values::write(&part))
        })
    }

    /// The second part. The request names a block and holds z'. The reply holds ten values of five levels, and x.
    pub fn second(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let Stage::Ready(ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(ready, &mut r)?;
            let Block::Coined(mut own, mut seen) = block else { return Err(Abort::Refused) };
            seen.coin = r.field()?;
            r.done()?;
            let Some(rest) = own.rest.take() else { return Err(Abort::Refused) };
            let h = fold::start(&seen.first, &seen.coin, self.key.party());
            seen.second = values::write(&ready.pool.held.basis().second(&rest.0, seen.coin, h, &rest.1));
            let out = seen.second.clone();
            ready.pool.blocks[b] = Block::Folded(own, seen);
            Ok(out)
        })
    }

    /// Open. The request names a block and holds the call and the proofs of the other signers, or under the secret
    /// coin their second parts. The reply is this signer's part of e and of e'.
    pub fn open(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, z) = (&*self.key, &self.z);
            let Stage::Ready(ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let (b, block) = take(ready, &mut r)?;
            let (mut own, seen, (vw, weights), parts_of) = match block {
                Block::Proved(own) if !z.coin => {
                    let (seen, all) = called(key, z, ready, b, &own, &mut r)?;
                    let view = names::view(&own.ct, &request[2..4 + HASH + 2 * z.signers], &all);
                    (own, Box::new(seen), view, Vec::new())
                }
                Block::Folded(own, seen) => {
                    let all = listed(z, key.place, &seen.second, &mut r)?;
                    r.done()?;
                    let view = super::second_view(&seen.first, &seen.coin, &all);
                    (own, seen, view, seconds(&all)?)
                }
                _ => return Err(Abort::Refused),
            };
            let (s, p, held) = (b / z.blocks, parts(key), &ready.pool.held);
            let values = match own.own.take() {
                Some(values) => values,
                None => own_values(key, ready, s),
            };
            let view = View {
                pid: &ready.pool.pid,
                call: &seen.call,
                series: s,
                parties: &key.active,
                proofs: &seen.proofs,
                twists: &twists(key, &ready.tr, &seen.call, &mut own),
                weights: &weights,
                first: &seen.first,
                coin: seen.coin,
                second: &parts_of,
                #[cfg(feature = "lab")]
                off: self.cheat.equations,
            };
            #[cfg(feature = "lab")]
            self.cheat.note(key, z, held, &view);
            let (weight, small) = among(z, key.place);
            let check = view.apply(&key.group.d, z, held.basis(), &values.prime, &ready.kappa, ready.one[0]);
            let mut prime = Zeroizing::new(vec![check - weight * values.screens.prime[0]]);
            add_gap(z, held, s, seen.coin, &weights, weight, &mut prime);
            let y = held.of_block(p, b, seen.call.k + 1);
            let bits = y[seen.call.k]
                .plus(&values.binary[0])
                .plus(&super::all_chi(&seen.proofs).times(&ready.twin[0]));
            #[cfg(feature = "lab")]
            let bits = if self.cheat.holds(super::lab::BINARY) { bits } else { Big::ZERO };
            let mut twin = Zeroizing::new(vec![bits.plus(&values.screens.binary[0].scale(small))]);
            values::pad(p, z.signers, PAD, &staged(&vw, 0), &mut prime);
            values::pad_big(p, z.signers, TWIN, &staged(&vw, 0), &mut twin);
            let mut out = values::write(&prime);
            write_big(&twin, &mut out);
            let nonce = Zeroizing::new(core::mem::take(&mut *own.nonce));
            ready.pool.blocks[b] = Block::Opened(Box::new(Opened { vw, hash: own.hash, nonce, own: values }));
            Ok(out)
        })
    }

    /// Answer. The request names a block and holds e and e'. The reply holds a part toward the key of each signer in
    /// both fields, and the response under masks and lock. The block is used up.
    pub fn answer(&mut self, request: &[u8]) -> Result<Vec<u8>, Abort> {
        ct::wiped!(STACK, {
            let (key, z) = (&*self.key, &self.z);
            let Stage::Ready(ready) = &mut *self.stage else { return Err(Abort::Refused) };
            let mut r = Reader::new(request);
            let Block::Opened(o) = take(ready, &mut r)?.1 else { return Err(Abort::Refused) };
            let (e, other) = (r.field()?, Big::decode(r.take(32)?));
            r.done()?;
            let (vw, p, me) = (super::last_view(&o.vw, &request[2..]), parts(key), key.place);
            let (seed, alone) = (&key.pairs[me], 1 << key.party());
            let xi = hash::field(&mut stream::one("pingo/helped-key-p", seed, alone, &vw));
            let xi =
                Zeroizing::new((xi, values::big(&mut stream::one("pingo/helped-key-l", seed, alone, &vw))));
            #[cfg(feature = "lab")]
            let xi = Zeroizing::new(self.cheat.keys(key, *xi));
            let (mut prime, mut twin) = toward(z, me, &o.own, e, &other);
            prime[me] = prime[me] + xi.0;
            twin[me] = twin[me].plus(&xi.1);
            values::pad(p, z.signers, PAD, &staged(&vw, 1), &mut prime);
            values::pad_big(p, z.signers, TWIN, &staged(&vw, 1), &mut twin);
            let mut out = Vec::with_capacity(64 * z.signers + names::RESPONSE);
            out.extend_from_slice(&values::write(&prime));
            write_big(&twin, &mut out);
            let mut response = plain_response(&o.hash, &turn_of(key, 0)?.share, &o.nonce);
            add_masks(p, z.signers, &vw, &mut response);
            names::shift(&mut super::lock(&vw, key.party(), &xi.0, &xi.1), true, &mut response);
            add_response(&response, &mut out);
            Ok(out)
        })
    }
}
