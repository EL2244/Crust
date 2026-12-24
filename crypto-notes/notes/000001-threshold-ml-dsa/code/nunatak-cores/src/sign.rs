//! A signer's messages after the message is known.
use crate::items::Attempt;
use crate::items::Item;
use crate::key::SLOTS;
use crate::key::Share;
use crate::key::slot;
use crate::profile::CORE;
use crate::profile::NONCE;
use crate::profile::Runs;
use crate::rule;
use crate::values;
use crate::view::Limits;
use crate::view::TOP_BYTES;
use crate::view::View;
use mldsa::Poly;
use mldsa::ring;
use seed_engine::Set;
use seed_engine::fq;
use seed_engine::fq::F;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::program::members;
use seed_engine::small::Small;
use seed_engine::wire;
use zeroize::Zeroize;

/// What names one step of an attempt. Its calls also take the signer's share, its layer keys and the constants.
pub struct Step {
    /// The signers.
    pub signers: Set,
    /// The digest of the view.
    pub d: Digest,
    /// The number of the step.
    pub number: usize,
}

/// The keys of all pads after the message, one for each other holder. They read the whole group, so that pads cancel
/// only among signers that hold one public key.
pub fn layer(keys: &Keys, group: &[u8]) -> Vec<Key> {
    let mut out = vec![[0; 32]; keys.terms.n];
    for l in 0..out.len() {
        if l != keys.me {
            keys.pair(l, "nunatak-cores/layer", &[group], &mut out[l]);
        }
    }
    out
}

/// The MAC of an approver toward a signer, on kid, the name of the set-up, the last digest of a batch and the digest
/// of the formatted message.
pub fn approval(key: &Key, names: &[Digest; 4], from: usize, to: usize) -> Key {
    let ends = [from as u8, to as u8];
    hash::short(key, "nunatak-cores/approve", &[&names[0], &names[1], &names[2], &names[3], &ends])
}

/// The first digest of an attempt, from the last digest of its batch and the digest of the formatted message.
pub fn first(limits: &Limits, batch: &Digest, k: usize, message: &Digest) -> Digest {
    let k = if limits.holds(rule::PAD_ATTEMPT) { k as u8 } else { 0 };
    let message = if limits.holds(rule::PAD_MESSAGE) { *message } else { [0; 64] };
    hash::digest("nunatak-cores/view", &[batch, &[k], &message])
}

/// The digest after the common part of a reply.
pub fn next(limits: &Limits, d: &Digest, reply: &[u8]) -> Digest {
    if limits.holds(rule::PAD_VIEW) { hash::digest("nunatak-cores/reply", &[d, reply]) } else { *d }
}

/// 8 or -16 times the challenge times a part of the key, plus the item's points, times the weight.
fn shifted(points: &[u32], c_hat: &Poly, key: &[Poly], factor: u32, weight: u32) -> Vec<u32> {
    let mut out = vec![0; points.len()];
    for i in 0..key.len() {
        let mut product = ring::multiply_out(c_hat, &key[i]);
        for j in 0..256 {
            let x = ring::add(points[256 * i + j], ring::mul(factor, product[j]));
            out[256 * i + j] = ring::mul(weight, x);
        }
        product.zeroize();
    }
    out
}

fn transform(c: &Poly) -> Poly {
    let mut out = *c;
    ring::ntt(&mut out);
    out
}

/// Adds a pad to the values modulo q, or subtracts it.
fn shift_residues(values: &mut [u32], pad: &[u32], add: bool) {
    if add {
        for l in 0..pad.len() {
            values[l] = ring::add(values[l], pad[l]);
        }
    } else {
        for l in 0..pad.len() {
            values[l] = ring::sub(values[l], pad[l]);
        }
    }
}

/// Adds the planes of W under a mask of places, where coordinate 0 of the column of plane c is 1.
fn add_planes(words: &mut [u64], attempt: &Attempt, mask: &[u64], e: Small, mut column: u8) {
    let w = CORE / 64;
    for c in 0..e.m {
        for digit in 0..if column & 1 == 1 { 4 } else { 0 } {
            for i in 0..w {
                words[digit * w + i] ^= attempt.w[digit][c * w + i] & mask[i];
            }
        }
        column = e.double(column);
    }
}

/// Adds five polynomials of pads of this many bits, or subtracts them.
fn shift_words(values: &mut [u32], s: &mut mldsa::Stream, pad: &mut [u8], bits: usize, add: bool) {
    for p in 0..5 {
        s.squeeze(pad);
        let mut part = mldsa::encode::unpack(pad, 0, bits as u32);
        for j in 0..256 {
            let x = if add { part[j] } else { part[j].wrapping_neg() };
            values[256 * p + j] = values[256 * p + j].wrapping_add(x);
        }
        part.zeroize();
    }
}

impl Step {
    fn others(&self, me: usize, limits: &Limits) -> Vec<usize> {
        let all = if limits.holds(rule::PADS) { self.signers } else { 0 };
        members(all & !(1 << me))
    }

    /// The stream of pads with signer l. The number is that of the step, or of the receiver of a tag.
    fn pads(&self, share: &Share, layer: &[Key], l: usize, label: &str, number: usize) -> mldsa::Stream {
        let me = share.me;
        let tail = if me < l { [number as u8, me as u8, l as u8] } else { [number as u8, l as u8, me as u8] };
        hash::prf(&layer[l], label, &[&share.group.kid, &self.d, &tail])
    }

    fn stream(&self, share: &Share, layer: &[Key], limits: &Limits, l: usize) -> mldsa::Stream {
        let (stages, number) = (share.group.profile.stages, self.number);
        if !limits.holds(rule::PAD_STEP) {
            self.pads(share, layer, l, "any", 0)
        } else if number == 0 {
            self.pads(share, layer, l, "nunatak-cores/top", number)
        } else if number <= stages {
            self.pads(share, layer, l, "nunatak-cores/block", number)
        } else if number == stages + 1 {
            self.pads(share, layer, l, "nunatak-cores/nonce", number)
        } else {
            self.pads(share, layer, l, "nunatak-cores/release", number)
        }
    }

    /// Adds the pads modulo q, and appends the values.
    fn send_residues(
        &self,
        share: &Share,
        layer: &[Key],
        limits: &Limits,
        mut values: Vec<u32>,
        out: &mut Vec<u8>,
    ) {
        let (others, mut pad) = (self.others(share.me, limits), vec![0; values.len()]);
        for i in 0..others.len() {
            hash::residues(&mut self.stream(share, layer, limits, others[i]), &mut pad);
            shift_residues(&mut values, &pad, share.me < others[i]);
        }
        pad.zeroize();
        ct::open_slice(&values);
        wire::put_values(out, &values, 23);
    }

    /// The top: coordinate 0 of the weighted points of W.
    pub fn top(&self, share: &Share, layer: &[Key], limits: &Limits, attempt: &Attempt, out: &mut Vec<u8>) {
        let p = &share.group.profile;
        let (e, mut words) = (p.small(), vec![0u64; 4 * CORE / 64]);
        for s in 0..p.slots {
            let column = e.lagrange_at(self.signers, share.me, p.slot(s));
            add_planes(&mut words, attempt, &limits.slots[s].1, e, column);
        }
        let (others, mut pad) = (self.others(share.me, limits), [0u8; TOP_BYTES]);
        for i in 0..others.len() {
            self.stream(share, layer, limits, others[i]).squeeze(&mut pad);
            for b in 0..TOP_BYTES {
                words[b / 8] ^= (pad[b] as u64) << (8 * (b % 8));
            }
        }
        pad.zeroize();
        ct::open_slice(&words);
        wire::put_bits(out, &words, 4 * CORE);
    }

    /// A block.
    pub fn block(
        &self,
        share: &Share,
        layer: &[Key],
        limits: &Limits,
        view: &View,
        block: &Item,
        out: &mut Vec<u8>,
    ) {
        let n = block.points.len() / 256;
        let (key, weight) = (&share.s2[(self.number - 1) * n..][..n], fq::lagrange(self.signers, share.me));
        let values = shifted(&block.points, &transform(&view.c), key, mldsa::Q - 16, weight);
        self.send_residues(share, layer, limits, values, out);
    }

    /// The terms of the tags of signer v, which has number i among the signers, with their pads.
    fn terms(
        &self,
        share: &Share,
        layer: &[Key],
        limits: &Limits,
        c_hat: &Poly,
        attempt: &Attempt,
        i: usize,
        v: usize,
        weights: &(u32, K),
    ) -> (F, K) {
        let (others, mut sum) = (self.others(share.me, limits), fq::Sum::default());
        sum.add_scaled(&share.sigmas[SLOTS * v..][..SLOTS], c_hat);
        let mut x = attempt.zeta[i].plus(&sum.reduce()).scale(weights.0);
        let mut y = attempt.bit_zeta[i].times(&weights.1);
        let name = if limits.holds(rule::TAG_TARGET) { v } else { 0 };
        for o in 0..others.len() {
            let mut s = self.pads(share, layer, others[o], "nunatak-cores/tag", name);
            let mut pad = F::draw(&mut s);
            x = if share.me < others[o] { x.plus(&pad) } else { x.minus(&pad) };
            y = y.plus(&K::draw(&mut s));
            pad.zeroize();
        }
        sum.zeroize();
        (x, y)
    }

    /// The nonce, with the terms of the tags of all other signers. It gives its own terms, with its private replies.
    pub fn nonce(
        &self,
        share: &Share,
        layer: &[Key],
        limits: &Limits,
        view: &View,
        attempt: &Attempt,
        nonce: &Item,
        out: &mut Vec<u8>,
    ) -> (F, K) {
        let (me, c_hat, e) = (share.me, transform(&view.c), share.group.profile.small());
        let weights = (fq::lagrange(self.signers, me), K::embed(e, e.lagrange(self.signers, me)));
        self.send_residues(
            share,
            layer,
            limits,
            shifted(&nonce.points, &c_hat, &share.s1, 8, weights.0),
            out,
        );
        let (signers, mut own) = (members(self.signers), (F::ZERO, K::ZERO));
        for i in 0..signers.len() {
            let (mut x, mut y) = self.terms(share, layer, limits, &c_hat, attempt, i, signers[i], &weights);
            if signers[i] == me {
                own = (x.plus(&attempt.shown.0), y.plus(&attempt.shown.1));
            } else {
                wire::put_f(out, &ct::open(x));
                ct::open(y).encode(out);
            }
            x.zeroize();
            y.zeroize();
        }
        own
    }

    /// The release, from the own dither of the nonce.
    pub fn release(
        &self,
        share: &Share,
        layer: &[Key],
        limits: &Limits,
        attempt: &Attempt,
        u: &[u8],
        out: &mut Vec<u8>,
    ) {
        let mut values = vec![0u32; NONCE];
        for l in 0..NONCE {
            values[l] = (attempt.mask[l] as u32).wrapping_mul(8).wrapping_add(u[l] as u32);
        }
        let Some(bits) = share.group.profile.release_bits() else {
            let weight = ring::mul(8, fq::lagrange(self.signers, share.me));
            for l in 0..NONCE {
                values[l] = ring::add(values[l], ring::mul(weight, attempt.joint[l]));
            }
            return self.send_residues(share, layer, limits, values, out);
        };
        let (others, mut pad) = (self.others(share.me, limits), vec![0u8; 32 * bits]);
        for i in 0..others.len() {
            let mut s = self.stream(share, layer, limits, others[i]);
            shift_words(&mut values, &mut s, &mut pad, bits, share.me < others[i]);
        }
        pad.zeroize();
        for l in 0..NONCE {
            values[l] &= (1 << bits) - 1;
        }
        ct::open_slice(&values);
        wire::put_values(out, &values, bits);
    }
}

/// The 256 elements of the transforms of psi and of psi' - x_0.
fn opened(view: &View) -> Vec<F> {
    let (mut psi, mut low, mut out) = (view.psi, view.low, Vec::with_capacity(SLOTS));
    ring::vector_ntt(&mut psi, 5);
    ring::vector_ntt(&mut low, 6);
    for s in 0..SLOTS {
        out.push(slot(&psi, &low, s));
    }
    out
}

/// Appends the elements of K that the bits of one slot fill, from this many blocks of the top.
fn pack_slot(top: &[u64], runs: &Runs, blocks: usize, block: usize, out: &mut Vec<K>) {
    let count = values::count(runs);
    let mut part = vec![0u64; 4 * (blocks * count).div_ceil(256)];
    for b in 0..blocks {
        values::gather_bits(&mut part, b * count, top, b * block, 1, runs);
    }
    for i in 0..part.len() / 4 {
        out.push(element(&part, i));
    }
}

/// Element i of a list of words.
fn element(words: &[u64], i: usize) -> K {
    K([words[4 * i], words[4 * i + 1], words[4 * i + 2], words[4 * i + 3]])
}

/// The reply to the top as elements of K, slot by slot.
fn packed(share: &Share, limits: &Limits, view: &View) -> Vec<K> {
    let (p, mut top) = (&share.group.profile, vec![0u64; 4 * CORE / 64]);
    for i in 0..view.top.len() {
        top[i / 8] |= (view.top[i] as u64) << (8 * (i % 8));
    }
    let mut out = Vec::with_capacity(share.bit_tag.len());
    for s in 0..p.slots {
        pack_slot(&top, &limits.slots[s].0, 4 * p.stages, p.block(), &mut out);
    }
    out
}

/// Check: whether the two private sums and the own terms give the tags of the opened values.
pub fn check(share: &Share, limits: &Limits, view: &View, own: &(F, K), sums: &(F, K)) -> bool {
    let (sent, bits) = (opened(view), packed(share, limits, view));
    let mut x = own.0.plus(&sums.0).minus(&F::dot(&share.tag, &sent));
    let mut y = own.1.plus(&sums.1).plus(&K::dot(&share.bit_tag, &bits));
    let mut differs = y.0[0] | y.0[1] | y.0[2] | y.0[3];
    for i in 0..fq::DEGREE {
        differs |= x.0[i] as u64;
    }
    x.zeroize();
    y.zeroize();
    ct::open(differs == 0)
}
