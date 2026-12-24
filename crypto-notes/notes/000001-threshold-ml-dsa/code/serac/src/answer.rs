//! The release of the first kind: Open and Answer.
use crate::Abort;
use crate::deposits;
use crate::deposits::Both;
use crate::deposits::GAMMA;
use crate::deposits::Places;
use crate::items::Blinds;
use crate::items::Kit;
use crate::key;
use crate::key::Share;
use crate::kits;
use crate::profile::NONCE;
use crate::rule;
use crate::view::Limits;
use mldsa::Poly;
use mldsa::Stream;
use mldsa::ring;
use seed_engine::Set;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::k::K;
use seed_engine::prime;
use seed_engine::prime::Six;
use seed_engine::program::members;
use seed_engine::wire;
use zeroize::Zeroize;
use zeroize::Zeroizing;

/// Bytes of a message of Open, and of its reply.
pub const OPEN: usize = Six::BYTES + 32;
/// Bytes of stack that a call overwrites when it ends, as a best effort.
const STACK: usize = 1 << 14;

/// Bytes of a message of Answer among t signers.
pub fn answer_bytes(t: usize) -> usize {
    wire::bytes(6 * t, 49) + 32 * t + wire::bytes(NONCE, 23)
}

/// The public weights of T(c) on u and on Gamma, modulo P.
pub struct Statistic {
    c: Vec<u64>,
    gamma: Vec<u64>,
}

/// A public number modulo P.
fn residue(x: i64) -> u64 {
    x.rem_euclid(prime::P as i64) as u64
}

impl Statistic {
    /// For a challenge.
    pub fn new(limits: &Limits, c: &Poly) -> Statistic {
        let g = 330 * 65536 / limits.profile.scale as u64 * limits.holds(rule::GAMMA) as u64;
        let signed = ring::centred(c);
        let (square, mut out) = (key::correlation(&[signed]), Statistic { c: Vec::new(), gamma: Vec::new() });
        for i in 0..256 {
            out.c.push(residue(signed[i] as i64));
        }
        for i in 0..GAMMA {
            out.gamma.push(prime::mul(residue(square[i]), if i == 0 { g } else { 2 * g }));
        }
        out
    }

    /// The point of T(c).
    pub fn on(&self, u: &[u64], gamma: &[u64]) -> u64 {
        let mut sum = 0u128;
        for i in 0..256 {
            sum = sum.wrapping_add((self.c[i] as u128).wrapping_mul(u[i] as u128));
        }
        for i in 0..GAMMA {
            sum = sum.wrapping_add((self.gamma[i] as u128).wrapping_mul(gamma[i] as u128));
        }
        prime::reduce(sum)
    }

    /// The weights of both check values on the values at the places of the pool, the kit and the nonce.
    fn weigh(&self, d: u64, pool: &Both, kit: &Both, nonce: &Both) -> (Six, K) {
        let (mut x, mut y, cells) = (kit.p[0].minus(&pool.p[GAMMA].scale(d)), K::ZERO, kits::verdict(d) ^ 1);
        for i in 0..256 {
            x = x.plus(&nonce.p[i].scale(self.c[i]));
        }
        for i in 0..GAMMA {
            x = x.plus(&pool.p[i].scale(self.gamma[i]));
        }
        for a in 0..64 {
            if (cells >> a) & 1 == 1 {
                y = y.plus(if a == 0 { &pool.k[0] } else { &kit.k[a - 1] });
            }
        }
        (x, y)
    }
}

/// The kit and the nonce of an attempt: the last digests of their batches, and their indexes.
pub struct Names {
    /// The pool, and the kit in it.
    pub kit: (Digest, usize),
    /// The batch of nonces, and the nonce in it.
    pub nonce: (Digest, usize),
}

/// The view after Open.
fn second(view: &Digest, reply: &[u8]) -> Digest {
    hash::digest("serac/opened", &[view, reply])
}

/// Adds the wrap of signer l to bytes.
fn wrap(limits: &Limits, view: &Digest, l: usize, key: &Six, bytes: &mut [u8]) {
    let (mut input, mut pad) =
        (Zeroizing::new(Vec::with_capacity(OPEN)), Zeroizing::new(vec![0; bytes.len()]));
    key.encode(&mut input);
    hash::oracle("serac/answer-wrap", &[view, &[l as u8], &input]).squeeze(&mut pad);
    for i in 0..if limits.holds(rule::WRAP) { bytes.len() } else { 0 } {
        bytes[i] ^= pad[i];
    }
}

/// The lock of signer l.
fn lock(view: &Digest, l: usize, keys: &(Six, K)) -> Zeroizing<Vec<u32>> {
    let (mut input, mut out) = (Zeroizing::new(Vec::with_capacity(OPEN)), Zeroizing::new(vec![0; NONCE]));
    keys.0.encode(&mut input);
    keys.1.encode(&mut input);
    hash::residues(&mut hash::oracle("serac/answer-lock", &[view, &[l as u8], &input]), &mut out);
    out
}

/// The two keys of signer j in Answer.
fn answer_keys(own: &Key, view: &Digest, j: usize) -> (Six, K) {
    let parts: [&[u8]; 2] = [view, &[j as u8]];
    (
        Six::draw(&mut hash::prf(own, "serac/key-p", &parts)),
        K::draw(&mut hash::prf(own, "serac/key-k", &parts)),
    )
}

fn stream(share: &Share, layer: &[Key], l: usize, label: &str, view: &Digest) -> Stream {
    let me = share.me as u8;
    let tail = if me < l as u8 { [me, l as u8] } else { [l as u8, me] };
    hash::prf(&layer[l], label, &[&share.group.kid, view, &tail])
}

/// Adds pads that sum to zero over the signers.
fn pad(
    share: &Share,
    layer: &[Key],
    limits: &Limits,
    signers: Set,
    x: &mut Both,
    (over_p, over_k): (&str, &str),
    view: &Digest,
) {
    let others = members(signers & !(1 << share.me));
    for o in 0..if limits.holds(rule::PADS) { others.len() } else { 0 } {
        let mut s = stream(share, layer, others[o], over_p, view);
        let mut t = stream(share, layer, others[o], over_k, view);
        x.shift(&mut s, &mut t, share.me < others[o]);
    }
}

/// Appends the message of Open, for the spent kit, the reported D and the points of u of the spent nonce.
pub fn send_open(
    (share, layer, limits): (&Share, &[Key], &Limits),
    names: &Names,
    kit: &Kit,
    view: &Digest,
    t: &Statistic,
    d: u64,
    blinds: &Blinds,
    u: &[u64],
    out: &mut Vec<u8>,
) {
    ct::wiped!(STACK, {
        let (e, me, sets) = (share.group.profile.cores.small(), share.me, (kit.signers, kit.preparers));
        let (all, among) = (deposits::weights(e, kit.preparers, me), deposits::weights(e, kit.signers, me));
        let gap = prime::sub(prime::add(t.on(u, &share.gamma), kit.mask), d);
        let pool = deposits::hands(limits, me, layer, &names.kit.0, Places::Pool, sets);
        let own = deposits::hands(limits, me, layer, &names.kit.0, Places::Kit(names.kit.1), sets);
        let places = Places::Nonce(names.nonce.0, names.nonce.1);
        let nonce = deposits::hands(limits, me, layer, &names.kit.0, places, sets);
        let (mut hand, mut x) = (t.weigh(d, &pool, &own, &nonce), Both::zeros((1, 1)));
        x.p[0] = blinds.0.scale(prime::mul(gap, all.0)).minus(&kit.screens.0.scale(among.0)).minus(&hand.0);
        let product =
            blinds.1.times(&deposits::embed(&K::powers(e), deposits::failing(kit, d))).times(&all.1);
        x.k[0] = product.plus(&kit.screens.1.times(&among.1)).plus(&hand.1);
        hand.zeroize();
        pad(share, layer, limits, kit.signers, &mut x, ("serac/open-p", "serac/open-k"), view);
        x.encode(out);
    })
}

/// The values toward each signer before their pads, from the common factor, the hand pads and the own keys.
fn toward(kit: &Kit, signers: &[usize], me: usize, both: &(Six, K), hand: &Both, keys: &(Six, K)) -> Both {
    let mut x = Both::zeros((signers.len(), signers.len()));
    for i in 0..signers.len() {
        x.p[i] = kit.factors[i].0.times(&both.0).minus(&hand.p[1 + i]);
        x.k[i] = kit.factors[i].1.times(&both.1).plus(&hand.k[63 + i]);
        if signers[i] == me {
            (x.p[i], x.k[i]) = (x.p[i].plus(&keys.0), x.k[i].plus(&keys.1));
        }
    }
    x
}

/// Takes the values in K out, as bytes.
fn twins(x: &mut Both) -> Zeroizing<Vec<u8>> {
    let mut out = Vec::with_capacity(32 * x.k.len());
    for i in 0..x.k.len() {
        x.k[i].encode(&mut out);
    }
    x.k.zeroize();
    Zeroizing::new(out)
}

/// Adds a mask, or subtracts it.
fn add_mask(values: &mut [u32], mask: &[u32], add: bool) {
    for i in 0..NONCE {
        let pad = if add { mask[i] } else { ring::sub(0, mask[i]) };
        values[i] = ring::add(values[i], pad);
    }
}

/// Adds the response and the pads with the other signers to the lock.
fn masked(
    share: &Share,
    layer: &[Key],
    limits: &Limits,
    signers: &[usize],
    view: &Digest,
    z: &[u32],
    values: &mut [u32],
) {
    let mut mask = vec![0; NONCE];
    add_mask(values, z, true);
    for o in 0..signers.len() {
        if signers[o] != share.me && limits.holds(rule::PADS) {
            hash::residues(&mut stream(share, layer, signers[o], "serac/answer-mask", view), &mut mask);
            add_mask(values, &mask, share.me < signers[o]);
        }
    }
    mask.zeroize();
}

/// Appends the message of Answer, after the own Open on this view, for the reply to it and the response z_j.
pub fn send_answer(
    (share, layer, limits): (&Share, &[Key], &Limits),
    names: &Names,
    kit: &Kit,
    view: &Digest,
    reply: &[u8],
    z: &[u32],
    out: &mut Vec<u8>,
) -> Result<(), Abort> {
    ct::wiped!(STACK, {
        let mut shown = Both::zeros((1, 1));
        shown.add(reply)?;
        let (e, me, sets) = (share.group.profile.cores.small(), share.me, (kit.signers, kit.preparers));
        let (view, signers) = (second(view, reply), members(kit.signers));
        let (all, among) = (deposits::weights(e, kit.preparers, me), deposits::weights(e, kit.signers, me));
        #[cfg(not(feature = "sealed"))]
        let mut keys = answer_keys(&share.own, &view, me);
        #[cfg(feature = "sealed")]
        let mut keys = match share.answer_keys(&view) {
            Some(keys) => keys,
            None => answer_keys(&share.own, &view, me),
        };
        let mut both = (
            shown.p[0].scale(among.0).plus(&kit.screens.0.scale(all.0)),
            shown.k[0].times(&among.1).plus(&kit.screens.1.times(&all.1)),
        );
        let hand = deposits::hands(limits, me, layer, &names.kit.0, Places::Kit(names.kit.1), sets);
        let mut x = toward(kit, &signers, me, &both, &hand, &keys);
        pad(share, layer, limits, kit.signers, &mut x, ("serac/answer-p", "serac/answer-k"), &view);
        let mut last = twins(&mut x);
        wrap(limits, &view, me, &keys.0, &mut last);
        x.encode(out);
        ct::open_slice(&last);
        out.extend_from_slice(&last);
        let mut values = lock(&view, me, &keys);
        masked(share, layer, limits, &signers, &view, z, &mut values);
        keys.zeroize();
        both.zeroize();
        ct::open_slice(&values);
        wire::put_values(out, &values, 23);
        Ok(())
    })
}

/// The coordinator's reply to Open, from the messages and its sums for pool, kit and nonce.
pub fn opened(
    t: &Statistic,
    d: u64,
    pool: &Both,
    kit: &Both,
    nonce: &Both,
    messages: &[Vec<u8>],
) -> Result<Vec<u8>, Abort> {
    let (mut x, mut out, mut good) = (Both::zeros((1, 1)), Vec::with_capacity(OPEN), true);
    (x.p[0], x.k[0]) = t.weigh(d, pool, kit, nonce);
    for j in 0..messages.len() {
        good &= x.add(&messages[j]).is_ok();
    }
    if !good {
        return Err(Abort::Malformed);
    }
    x.encode(&mut out);
    Ok(out)
}

/// Adds the values modulo P of a message of Answer among t signers.
fn add_keys(keys: &mut Both, t: usize, message: &[u8]) -> Result<(), Abort> {
    if message.len() != answer_bytes(t) {
        return Err(Abort::Malformed);
    }
    keys.add(&message[..wire::bytes(6 * t, 49)])
}

/// The first keys of all t signers, from the sums for the kit and the messages.
fn first_keys(t: usize, kit: &Both, messages: &[Vec<u8>]) -> Result<Both, Abort> {
    let (mut keys, mut good) = (Both::zeros((t, 0)), true);
    keys.p.copy_from_slice(&kit.p[1..]);
    for j in 0..t {
        good &= add_keys(&mut keys, t, &messages[j]).is_ok();
    }
    if good { Ok(keys) } else { Err(Abort::Malformed) }
}

/// Their second keys, with the wraps taken off.
fn second_keys(
    limits: &Limits,
    view: &Digest,
    signers: &[usize],
    kit: &Both,
    keys: &Both,
    messages: &[Vec<u8>],
) -> Result<Both, Abort> {
    let t = signers.len();
    let (first, mut out, mut good) = (wire::bytes(6 * t, 49), Both::zeros((0, t)), true);
    out.k.copy_from_slice(&kit.k[63..]);
    for j in 0..t {
        let mut last = messages[j][first..first + 32 * t].to_vec();
        wrap(limits, view, signers[j], &keys.p[j], &mut last);
        good &= out.add(&last).is_ok();
    }
    if good { Ok(out) } else { Err(Abort::Malformed) }
}

/// Adds a response from its bytes, less the lock of signer l.
fn unlock(z: &mut [u32], view: &Digest, l: usize, keys: &(Six, K), b: &[u8]) -> Result<(), Abort> {
    let (sent, lock) = (wire::take_residues(b, NONCE)?, lock(view, l, keys));
    for i in 0..NONCE {
        z[i] = ring::add(z[i], ring::sub(sent[i], lock[i]));
    }
    Ok(())
}

/// The sum of the responses with the locks taken off. It is uniform unless both check values are zero.
pub fn answered(
    limits: &Limits,
    view: &Digest,
    reply: &[u8],
    signers: Set,
    kit: &Both,
    messages: &[Vec<u8>],
) -> Result<Vec<u32>, Abort> {
    let (view, signers) = (second(view, reply), members(signers));
    let (t, mut z, mut good) = (signers.len(), vec![0; NONCE], true);
    let keys = first_keys(t, kit, messages)?;
    let (twins, at) =
        (second_keys(limits, &view, &signers, kit, &keys, messages)?, wire::bytes(6 * t, 49) + 32 * t);
    for j in 0..t {
        good &= unlock(&mut z, &view, signers[j], &(keys.p[j], twins.k[j]), &messages[j][at..]).is_ok();
    }
    if good { Ok(z) } else { Err(Abort::Malformed) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn keys_name_their_owner_and_view() {
        let [a, b, c] = [(1, 0), (1, 1), (2, 0)].map(|(view, j)| answer_keys(&[0; 32], &[view; 64], j));
        assert!(a.0 != b.0 && a.1 != b.1 && a.0 != c.0 && a.1 != c.1);
    }

    /// A value out of range or a false length in any message of Open or Answer.
    #[test]
    fn a_false_message_at_any_place_is_refused() {
        let limits = Limits::new(&crate::profile::Profile::row(3, 5, 2, 1).unwrap());
        let [pool, kit, nonce] =
            [Places::Pool, Places::Kit(0), Places::Nonce([0; 64], 0)].map(|x| Both::zeros(x.sizes(3)));
        let (t, last) = (Statistic::new(&limits, &[0; 256]), answer_bytes(3) - wire::bytes(NONCE, 23));
        let open = |all: &[Vec<u8>]| opened(&t, 0, &pool, &kit, &nonce, all).err();
        let answer = |all: &[Vec<u8>]| answered(&limits, &[0; 64], &[0; OPEN], 7, &kit, all).err();
        let (first, second) = (vec![vec![0u8; OPEN]; 3], vec![vec![0u8; answer_bytes(3)]; 3]);
        assert_eq!((open(&first), answer(&second)), (None, None));
        for (j, lie) in (0..12).map(|i| (i / 4, i % 4)) {
            let (mut a, mut b) = (first.clone(), second.clone());
            match lie {
                0 => [&mut a[j][..7], &mut b[j][..7]].into_iter().for_each(|x| x.fill(255)),
                1 => [&mut a[j][30..37], &mut b[j][last..last + 3]].into_iter().for_each(|x| x.fill(255)),
                2 => [&mut a[j], &mut b[j]].into_iter().for_each(|x| x.push(0)),
                _ => [&mut a[j], &mut b[j]].into_iter().for_each(|x| x.truncate(40)),
            }
            assert_eq!((open(&a), answer(&b)), (Some(Abort::Malformed), Some(Abort::Malformed)));
        }
    }
}
