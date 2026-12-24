//! What late binding adds to the bound steps: the echo of the toss, and leaves and proofs that hold the radii.
use super::super::Block;
use super::super::Call;
use super::super::EARLY;
use super::super::Held;
use super::super::LATE;
use super::super::Ready;
use super::super::Rooted;
use super::super::Stage;
use super::super::Wiped;
use super::Pool;
use crate::Abort;
use crate::STACK;
use crate::engine::Layout;
use crate::field::Fe;
use crate::hash::Digest;
use crate::key::Key;
use crate::latent;
use crate::latent::Fixed;
use crate::names;
use crate::names::HASH;
use crate::params::FOLD;
use crate::params::SCORE_BITS;
use crate::params::SHELLS;
use crate::relation;
use crate::relation::Statement;
use crate::relation::late::ENTRIES;
use crate::relation::late::LEAF;
use crate::relation::late::RADII;
use crate::relation::late::SIZES;
use crate::relation::late::centre;
use crate::seeds;
use crate::seeds::Known;
use crate::session;
use crate::stream;
use crate::tree;
use crate::wire;
use crate::wire::Reader;
use core::mem::replace;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// The tag of one party for another on tr, under their pair key. other is the place of the other end.
fn tag(key: &Key, other: usize, tr: &Digest, from: usize, to: usize) -> Zeroizing<[u8; 32]> {
    let mut out = Zeroizing::new([0u8; 32]);
    let input = names::input(tr, &[from, to]);
    stream::one("pingo/echo", &key.pairs[other], key.pair(other), &input).squeeze(&mut out[..]);
    out
}

impl Pool {
    /// The tags for all other signers, by place. The pool is not ready until the echo has passed.
    pub(super) fn tags(&mut self) -> Vec<u8> {
        ct::wiped!(STACK, {
            let key = &*self.plain.key;
            let mut out = Vec::with_capacity(32 * key.set.len());
            if let Stage::Ready(_, ready) = &*self.plain.stage {
                for p in 0..key.set.len() {
                    if p != key.place {
                        out.extend_from_slice(&tag(key, p, &ready.tr, key.set[key.place], key.set[p])[..]);
                    }
                }
            }
            self.waiting = Some(replace(&mut self.plain.stage, Wiped::new(Stage::Ended)));
            out
        })
    }

    /// Echo, under late binding. The message is the exclusive or of the tags of all other signers toward this one, on
    /// the tr that it holds. The pool is then ready.
    pub fn echo(&mut self, sum: &[u8]) -> Result<(), Abort> {
        ct::wiped!(STACK, {
            *self.plain.stage = Stage::Ended;
            let out = self.echoed(sum);
            self.after(out)
        })
    }

    /// The tests of Echo. The list of blocks stays in the pool, which wipes it.
    fn echoed(&mut self, sum: &[u8]) -> Result<(), Abort> {
        let waiting = self.waiting.take().ok_or(Abort::Refused)?;
        let (key, Stage::Ready(_, ready)) = (&*self.plain.key, &*waiting) else {
            return Err(Abort::Refused);
        };
        if sum.len() != 32 {
            return Err(Abort::Malformed);
        }
        let mut want = Zeroizing::new([0u8; 32]);
        for p in 0..key.set.len() {
            if p != key.place {
                let x = tag(key, p, &ready.tr, key.set[p], key.set[key.place]);
                for i in 0..32 {
                    want[i] ^= x[i];
                }
            }
        }
        if ct::open(super::equal(&want[..], sum)) == 0 {
            return Err(Abort::Test);
        }
        self.plain.stage = waiting;
        Ok(())
    }
}

/// The masked direction, u and radii of an attempt.
pub(super) fn masked_leaf(f: &Fixed, radii: &[i64; SHELLS], mask: &Known) -> Zeroizing<Vec<i128>> {
    let mut out = session::masked_leaf(f, mask);
    for l in 0..SHELLS {
        out.push(radii[l] as i128 - centre(RADII + l) + mask.ints[RADII + l]);
    }
    out
}

/// All masked entries of a proof.
pub(super) fn masked_all(entries: &[i128], early: &Known, late: &Known) -> Zeroizing<Vec<i128>> {
    let mut out = Zeroizing::new(Vec::with_capacity(ENTRIES));
    for i in 0..ENTRIES {
        out.push(entries[i] - centre(i) + if i < LEAF { early.ints[i] } else { late.ints[i - LEAF] });
    }
    out
}

/// This signer's points of the leaf masks of the signer at place p.
fn early_points(key: &Key, pid: &Digest, b: usize, p: usize) -> seeds::Points {
    key.seeds.points(p, EARLY, &names::input(pid, &[b, key.set[p]]), &SIZES[..LEAF], 0)
}

/// The points of the leaf masks of the other active signers, ahead of the message.
pub(super) fn ahead(plain: &mut session::Pool, b: usize) -> Result<(), Abort> {
    ct::wiped!(STACK, {
        let key = &*plain.key;
        let Stage::Ready(pool, _) = &mut *plain.stage else { return Err(Abort::Refused) };
        if b >= pool.blocks.len() || matches!(pool.blocks[b], Block::Used) || !pool.ahead[b].is_empty() {
            return Err(Abort::Refused);
        }
        let actives = key.group.d.row.actives(b % key.group.d.row.turns());
        for a in 0..actives.len() {
            let mut points = Vec::new();
            if actives[a] != key.place {
                points = core::mem::take(&mut early_points(key, &pool.pid, b, actives[a]).ints);
            }
            pool.ahead[b].push(points);
        }
        Ok(())
    })
}

/// The proofs of the active signers. The own one must be that of the called attempt.
fn read_proofs(
    key: &Key,
    layout: Layout,
    call: &Call,
    actives: &[usize],
    own: &Option<Held>,
    r: &mut Reader,
) -> Result<Vec<Vec<u8>>, Abort> {
    let mut proofs = Vec::with_capacity(actives.len());
    for a in 0..actives.len() {
        proofs.push(if actives[a] == key.place {
            session::listed_proof(key, layout, call, a, actives[a], own, r)?
        } else {
            r.take(names::bound::proof_len(&key.group.d, layout, true))?.to_vec()
        });
    }
    Ok(proofs)
}

/// Appends the points of the leaf masks of the active signer number a, from work ahead if there is any.
fn early_masks(key: &Key, call: &Call, a: usize, place: usize, pid: &Digest, masks: &mut Vec<Fe>) {
    if call.ahead.is_empty() {
        masks.extend_from_slice(&early_points(key, pid, call.b, place).ints);
    } else {
        masks.extend_from_slice(&call.ahead[a]);
    }
}

/// This signer's point of the check value of the proof of the active signer number a, after the tests on its path and
/// rotation.
fn check(
    key: &Key,
    layout: Layout,
    pool: &Rooted,
    ready: &Ready,
    call: &Call,
    a: usize,
    bytes: &[u8],
    sums: &[Fe; SCORE_BITS],
    own: &Option<Held>,
) -> Result<Fe, Abort> {
    let (d, b, k) = (&key.group.d, call.b, call.k);
    let turn = b % d.row.turns();
    let place = d.row.actives(turn)[a];
    let mut r = Reader::new(bytes);
    let (salt, path) = (r.array::<32>()?, session::arrays::<64>(&mut r, tree::depth(layout.attempts))?);
    let masked = wire::unpack_masked(r.take(wire::masked_len(&SIZES, d.extra))?, &SIZES, d.extra)?;
    let folding = session::read_folding(&mut r)?;
    r.done()?;
    let block = names::input(&pool.pid, &[b, key.set[place]]);
    let leaf = names::leaf(&block, k, &salt, &masked[..LEAF]);
    let rooted = tree::root(&block, &leaf, k, &path) == ready.roots[place][b];
    #[cfg(feature = "lab")]
    let rooted = rooted || call.cheat.no_paths;
    if !rooted {
        return Err(Abort::Test);
    }
    let (name, kappa) = (names::statement(&block, &call.ct, k, &call.hash), &pool.kappa[turn][a]);
    let mut masks = Zeroizing::new(Vec::with_capacity(ENTRIES));
    let (c, sent) = (&call.c, call.scores[a]);
    if let Some(p) = own
        && place == key.place
    {
        masks.extend_from_slice(&p.early.points.ints);
        masks.extend_from_slice(&p.late.points.ints);
        let st = Statement { name: &name, c, rotation: &p.matrix, shift: p.shift, sent };
        return Ok(relation::late::point(
            d,
            st,
            &masked,
            &folding,
            &masks,
            &p.late.points.fields,
            kappa,
            sums,
        ));
    }
    let twist = latent::twist(&ready.tr, b, k, key.set[place]);
    #[cfg(feature = "lab")]
    let twist = call.cheat.twist(twist, b, k, key.set[place]);
    if twist.void() {
        return Err(Abort::Test);
    }
    early_masks(key, call, a, place, &pool.pid, &mut masks);
    let late =
        key.seeds.points(place, LATE, &names::input(&call.ct, &[k, key.set[place]]), &SIZES[LEAF..], FOLD);
    masks.extend_from_slice(&late.ints);
    let st = Statement { name: &name, c, rotation: &twist.matrix(), shift: twist.shift, sent };
    Ok(relation::late::point(d, st, &masked, &folding, &masks, &late.fields, kappa, sums))
}

/// Adds this signer's point of the check value of the view to delta.
fn check_all(
    key: &Key,
    layout: Layout,
    pool: &Rooted,
    ready: &Ready,
    call: &Call,
    proofs: &[Vec<u8>],
    weights: &[Fe],
    sums: &[[Fe; SCORE_BITS]],
    own: &Option<Held>,
    delta: &mut Fe,
) -> Result<(), Abort> {
    for a in 0..proofs.len() {
        *delta = *delta + weights[a] * check(key, layout, pool, ready, call, a, &proofs[a], &sums[a], own)?;
    }
    Ok(())
}

/// Answer after the tests of the bound form, as in the plain form but for the proofs. Its caller wipes the stack.
pub(super) fn answer(plain: &mut session::Pool, request: &[u8]) -> Result<Vec<u8>, Abort> {
    let (key, layout) = (&*plain.key, plain.layout);
    let Stage::Ready(pool, ready) = &mut *plain.stage else { return Err(Abort::Refused) };
    let mut r = Reader::new(request);
    let (b, block) = session::take(pool, &mut r)?;
    let (ct, own) = match block {
        Block::Approved(ct) => (*ct, None),
        Block::Proved(p) => (p.ct, Some(p)),
        _ => return Err(Abort::Refused),
    };
    let d = &key.group.d;
    let (k, hash) = (session::attempt(&mut r, layout)?, r.array::<HASH>()?);
    let call = Call {
        b,
        k,
        ct,
        hash,
        c: names::challenge(&hash).1,
        scores: session::scores(&mut r, d.row.active)?,
        ahead: Zeroizing::new(core::mem::take(&mut pool.ahead[b])),
        #[cfg(feature = "lab")]
        cheat: plain.cheat.clone(),
    };
    let actives = d.row.actives(b % d.row.turns());
    let proofs = read_proofs(key, layout, &call, &actives, &own, &mut r)?;
    r.done()?;
    if !names::passes(d, pool.coins.masked[b * layout.attempts + k], &call.scores) {
        return Err(Abort::Refused);
    }
    let (vw, weights) = names::view(&ct, &request[2..4 + HASH + 2 * actives.len()], &proofs);
    let sums = Zeroizing::new(key.seeds.bit_points(&names::input(&pool.pid, &[b]), &actives, k));
    let mut delta = Fe::ZERO;
    check_all(key, layout, pool, ready, &call, &proofs, &weights, &sums, &own, &mut delta)?;
    let keepers = &actives[..d.row.f + 1];
    let locks = key.seeds.locks(&vw, keepers);
    let weight = seeds::lagrange(d.row.t)[key.place];
    let mut parts = Zeroizing::new(Vec::with_capacity(keepers.len()));
    for m in 0..keepers.len() {
        parts.push(weight * (locks.keys[m] + locks.blinds[m] * delta));
    }
    delta.zeroize();
    for other in 0..d.row.t {
        if other != key.place {
            let mut s = stream::one("pingo/pad", &key.pairs[other], key.pair(other), &vw);
            for m in 0..keepers.len() {
                let pad = crate::hash::field(&mut s);
                parts[m] = if other > key.place { parts[m] + pad } else { parts[m] - pad };
            }
        }
    }
    let mut out = Vec::with_capacity(32 * keepers.len() + names::RESPONSE);
    for m in 0..keepers.len() {
        out.extend_from_slice(&parts[m].encode());
    }
    if let Some(p) = &own {
        session::respond(key, &call, p, &vw, locks.own, &mut out)?;
    }
    Ok(out)
}
