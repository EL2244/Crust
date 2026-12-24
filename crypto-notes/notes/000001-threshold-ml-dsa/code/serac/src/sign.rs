//! A signer's messages for the top, the stages, the mask and the tags.
use crate::attempts::Attempt;
use crate::attempts::Block;
use crate::key::Share;
use crate::order::Name;
use crate::profile::CORE;
use crate::profile::NONCE;
use crate::profile::Part;
use crate::rule;
use crate::view::Limits;
use crate::view::View;
use mldsa::Poly;
use mldsa::Q;
use mldsa::Stream;
use mldsa::ring;
use nunatak_cores::key::SLOTS;
use nunatak_cores::key::slot;
use nunatak_cores::profile::Profile as Cores;
use seed_engine::Set;
use seed_engine::fq;
use seed_engine::fq::F;
use seed_engine::hash;
use seed_engine::hash::Digest;
use seed_engine::hash::Key;
use seed_engine::k::K;
use seed_engine::keys::Keys;
use seed_engine::prime;
use seed_engine::program::members;
use seed_engine::small::Small;
use seed_engine::wire;
use zeroize::Zeroize;

/// The keys of all pads outside batches, one for each other holder.
pub fn layer(keys: &Keys, kid: &Digest) -> Vec<Key> {
    let mut out = vec![[0; 32]; keys.terms.n];
    for l in 0..out.len() {
        if l != keys.me {
            keys.pair(l, "serac/layer", &[kid], &mut out[l]);
        }
    }
    out
}

/// The first digest of an attempt, from the last digest of its batch and the digest of the formatted message.
pub fn first(limits: &Limits, batch: &Digest, k: usize, message: &Digest) -> Digest {
    hash::digest(
        "serac/view",
        &[batch, &[k as u8], if limits.holds(rule::MESSAGE) { message } else { &[0; 64] }],
    )
}

/// The digest after the common part of a reply.
pub fn next(limits: &Limits, d: &Digest, reply: &[u8]) -> Digest {
    hash::digest("serac/reply", &[d, &reply[..reply.len() - if limits.holds(rule::VIEW) { 0 } else { 7 }]])
}

/// The digest once a kit is named.
pub fn named(limits: &Limits, d: &Digest, kit: &Name) -> Digest {
    let index = (kit.index as u16).to_le_bytes();
    if limits.holds(rule::KIT_NAME) { hash::digest("serac/kit", &[d, &kit.batch, &index]) } else { *d }
}

/// What names the messages of one step. Its calls also take the signer's share, its layer keys and the constants.
pub struct Step {
    /// The signers.
    pub signers: Set,
    /// The digest of the view.
    pub d: Digest,
}

/// Adds the next residues of a stream, or subtracts them.
pub fn pad(values: &mut [u32], s: &mut Stream, add: bool) {
    let mut pad = vec![0; values.len()];
    hash::residues(s, &mut pad);
    if add {
        for l in 0..pad.len() {
            values[l] = ring::add(values[l], pad[l]);
        }
    } else {
        for l in 0..pad.len() {
            values[l] = ring::sub(values[l], pad[l]);
        }
    }
    pad.zeroize();
}

fn transform(c: &Poly) -> Poly {
    let mut out = *c;
    ring::ntt(&mut out);
    out
}

/// The blocks of a stage that a signer opens.
fn opens(parts: &[Part], me: usize) -> Vec<Part> {
    let mut out = Vec::new();
    for b in 0..parts.len() {
        if (parts[b].2 >> me) & 1 == 1 {
            out.push(parts[b]);
        }
    }
    out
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

/// The bits of a block in all stages, digit by digit and within a digit stage by stage.
fn cut(c: &Cores, words: &[u64], from: usize, len: usize) -> Vec<u64> {
    let mut out = vec![0u64; (4 * c.stages * len).div_ceil(64)];
    for i in 0..4 * c.stages {
        let at = i / c.stages * CORE + i % c.stages * c.block() + from;
        wire::copy_bits(&mut out, i * len, words, at, len);
    }
    out
}

/// Coordinate 0 of the points of W on a block, with the weights over its openers.
fn digits(share: &Share, limits: &Limits, attempt: &Attempt, part: &Part) -> Vec<u64> {
    let (c, mut words) = (&share.group.profile.cores, vec![0u64; 4 * CORE / 64]);
    let e = c.small();
    for s in 0..c.slots {
        add_planes(&mut words, attempt, &limits.slots[s].1, e, e.lagrange_at(part.2, share.me, c.slot(s)));
    }
    let out = cut(c, &words, part.0, part.1);
    words.zeroize();
    out
}

/// Adds the next len bytes of a stream.
fn pad_bits(words: &mut [u64], s: &mut Stream, len: usize) {
    let mut pad = vec![0u8; len];
    s.squeeze(&mut pad);
    for b in 0..len {
        words[b / 8] ^= (pad[b] as u64) << (8 * (b % 8));
    }
    pad.zeroize();
}

/// Marks what a step has appended from this place on as public, unless a seal is still to cover it.
#[cfg(not(lean))]
fn show(_limits: &Limits, out: &[u8], from: usize) {
    #[cfg(feature = "sealed")]
    if _limits.profile.seals(0) {
        return;
    }
    ct::open_slice(&out[from..]);
}

/// Appends count bits, with zeros as fill.
fn put_digits(out: &mut Vec<u8>, words: &mut [u64], count: usize) {
    if !count.is_multiple_of(64) {
        words[count / 64] &= (1 << (count % 64)) - 1;
    }
    wire::put_bits(out, words, count);
}

/// Writes the points of xi' - 16 c s_2 on the stage of a block.
fn shift(share: &Share, c: &Poly, block: &Block, rest: &mut [u32]) {
    let (n, c_hat) = (block.points.len() / 256, transform(c));
    for i in 0..n {
        let mut product = ring::multiply_out(&c_hat, &share.s2[block.stage * n + i]);
        for j in 0..256 {
            rest[256 * i + j] = ring::add(block.points[256 * i + j], ring::mul(Q - 16, product[j]));
        }
        product.zeroize();
    }
}

/// The points on these blocks, with the weights over their openers.
fn weigh(own: &[Part], me: usize, rest: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(rest.len());
    for b in 0..own.len() {
        let weight = fq::lagrange(own[b].2, me);
        for l in own[b].0..own[b].0 + own[b].1 {
            out.push(ring::mul(weight, rest[l]));
        }
    }
    out
}

impl Step {
    /// The other signers.
    pub fn others(&self, me: usize, limits: &Limits) -> Vec<usize> {
        let all = if limits.holds(rule::PADS) { self.signers } else { 0 };
        members(all & !(1 << me))
    }

    /// The stream of pads with signer l.
    pub fn pads(&self, share: &Share, layer: &[Key], l: usize, label: &str, number: usize) -> Stream {
        let me = share.me;
        let tail = if me < l { [number as u8, me as u8, l as u8] } else { [number as u8, l as u8, me as u8] };
        hash::prf(&layer[l], label, &[&share.group.kid, &self.d, &tail])
    }

    /// Adds the pads with signer l to the tops of the blocks that both open.
    fn pad_top(
        &self,
        share: &Share,
        layer: &[Key],
        limits: &Limits,
        own: &[Part],
        l: usize,
        tops: &mut [Vec<u64>],
    ) {
        let mut s = self.pads(share, layer, l, "serac/top", 0);
        for i in 0..own.len() {
            if (own[i].2 >> l) & 1 == 1 {
                pad_bits(&mut tops[i], &mut s, limits.top_bytes(&own[i]));
            }
        }
    }

    /// The top: for each block that it opens, coordinate 0 of the weighted points of W.
    pub fn top(
        &self,
        share: &Share,
        layer: &[Key],
        limits: &Limits,
        view: &View,
        attempt: &Attempt,
        out: &mut Vec<u8>,
    ) {
        let (own, others) = (opens(&view.parts, share.me), self.others(share.me, limits));
        let mut tops = Vec::new();
        for i in 0..own.len() {
            tops.push(digits(share, limits, attempt, &own[i]));
        }
        for o in 0..others.len() {
            self.pad_top(share, layer, limits, &own, others[o], &mut tops);
        }
        #[cfg(not(lean))]
        let from = out.len();
        for i in 0..own.len() {
            put_digits(out, &mut tops[i], 4 * share.group.profile.cores.stages * own[i].1);
        }
        #[cfg(not(lean))]
        show(limits, out, from);
        #[cfg(feature = "sealed")]
        tops.zeroize();
    }

    /// Adds the pads with signer l to the values of the blocks that both open.
    fn pad_stage(
        &self,
        share: &Share,
        layer: &[Key],
        limits: &Limits,
        own: &[Part],
        stage: usize,
        l: usize,
        values: &mut [u32],
    ) {
        let (mut s, mut at) = (self.pads(share, layer, l, "serac/stage", stage), 0);
        for i in 0..own.len() {
            if !limits.holds(rule::PADS_GO_ON) {
                s = self.pads(share, layer, l, "serac/stage", stage);
            }
            if (own[i].2 >> l) & 1 == 1 {
                pad(&mut values[at..at + own[i].1], &mut s, share.me < l);
            }
            at += own[i].1;
        }
    }

    /// The blocks of a stage that it opens. It writes its points of xi' - 16 c s_2 on the stage to rest.
    pub fn stage(
        &self,
        share: &Share,
        layer: &[Key],
        limits: &Limits,
        view: &View,
        block: &Block,
        rest: &mut [u32],
        out: &mut Vec<u8>,
    ) {
        shift(share, &view.c, block, rest);
        let (own, others) = (opens(&view.parts, share.me), self.others(share.me, limits));
        let mut values = weigh(&own, share.me, rest);
        for o in 0..others.len() {
            self.pad_stage(share, layer, limits, &own, block.stage, others[o], &mut values);
        }
        #[cfg(not(lean))]
        let from = out.len();
        wire::put_values(out, &values, 23);
        #[cfg(not(lean))]
        show(limits, out, from);
        #[cfg(feature = "sealed")]
        values.zeroize();
    }

    /// Mask, from the point of T(c) plus the mask of the kit.
    pub fn mask(&self, share: &Share, layer: &[Key], limits: &Limits, point: u64, out: &mut Vec<u8>) {
        let (me, others) = (share.me, self.others(share.me, limits));
        let mut x = prime::mul(point, prime::lagrange(self.signers, me));
        for o in 0..others.len() {
            let pad = prime::draw(&mut self.pads(share, layer, others[o], "serac/mask", 0));
            x = if me < others[o] { prime::add(x, pad) } else { prime::sub(x, pad) };
        }
        #[cfg(not(lean))]
        let from = out.len();
        wire::put_wide(out, &[x], 49);
        #[cfg(not(lean))]
        show(limits, out, from);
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
        weight: &(u32, K),
    ) -> (F, K) {
        let (others, mut sum) = (self.others(share.me, limits), fq::Sum::default());
        sum.add_scaled(&share.sigmas[SLOTS * v..][..SLOTS], c_hat);
        let mut x = attempt.zeta[i].0.plus(&sum.reduce()).scale(weight.0);
        let mut y = attempt.zeta[i].1.times(&weight.1);
        for o in 0..others.len() {
            let mut s = self.pads(share, layer, others[o], "serac/tag", v);
            let mut pad = F::draw(&mut s);
            x = if share.me < others[o] { x.plus(&pad) } else { x.minus(&pad) };
            y = y.plus(&K::draw(&mut s));
            pad.zeroize();
        }
        sum.zeroize();
        (x, y)
    }

    /// The terms of the tags of all other signers. It gives its own terms, with its private replies.
    pub fn tags(
        &self,
        share: &Share,
        layer: &[Key],
        limits: &Limits,
        view: &View,
        attempt: &Attempt,
        out: &mut Vec<u8>,
    ) -> (F, K) {
        let (me, c_hat, e) = (share.me, transform(&view.c), share.group.profile.cores.small());
        let weight = (fq::lagrange(self.signers, me), K::embed(e, e.lagrange(self.signers, me)));
        let (signers, mut own) = (members(self.signers), (F::ZERO, K::ZERO));
        for i in 0..signers.len() {
            let (mut x, mut y) = self.terms(share, layer, limits, &c_hat, attempt, i, signers[i], &weight);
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

    /// z_j = y_j + c L_j s_1(j).
    pub fn response(&self, share: &Share, view: &View, attempt: &Attempt) -> Vec<u32> {
        let (weight, c_hat, mut z) =
            (fq::lagrange(self.signers, share.me), transform(&view.c), vec![0; NONCE]);
        for i in 0..5 {
            let mut product = ring::multiply_out(&c_hat, &share.s1[i]);
            for j in 0..256 {
                z[256 * i + j] = ring::add(attempt.y[256 * i + j], ring::mul(weight, product[j]));
            }
            product.zeroize();
        }
        z
    }
}

/// The 256 elements of the transform of the low part.
fn opened(view: &View) -> Vec<F> {
    let (mut low, mut out) = ([[0; 256]; 6], Vec::with_capacity(SLOTS));
    low.as_flattened_mut().copy_from_slice(&view.low);
    ring::vector_ntt(&mut low, 6);
    for s in 0..SLOTS {
        out.push(slot(&[[0; 256]; 5], &low, s));
    }
    out
}

/// Element i of a list of words.
fn element(words: &[u64], i: usize) -> K {
    K([words[4 * i], words[4 * i + 1], words[4 * i + 2], words[4 * i + 3]])
}

/// The reply to the top as elements of K.
fn packed(view: &View) -> Vec<K> {
    let mut out = Vec::with_capacity(24);
    for i in 0..24 {
        out.push(element(&view.top, i));
    }
    out
}

/// Check: whether the two private sums and the own terms give the tags of the opened values.
pub fn check(share: &Share, view: &View, own: &(F, K), sums: &(F, K)) -> bool {
    let (opened, bits) = (opened(view), packed(view));
    let mut x = own.0.plus(&sums.0).minus(&F::dot(&share.tag.0, &opened));
    let mut y = own.1.plus(&sums.1).plus(&K::dot(&share.tag.1, &bits));
    let mut differs = y.0[0] | y.0[1] | y.0[2] | y.0[3];
    for i in 0..fq::DEGREE {
        differs |= x.0[i] as u64;
    }
    x.zeroize();
    y.zeroize();
    ct::open(differs == 0)
}
