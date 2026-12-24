//! The coordinator's steps for one block. It holds no secret, and no signer trusts it.
use crate::blocks;
use crate::keys::Group;
use crate::pool;
use crate::steer;
use crate::steer::Pick;
use crate::tossed::{OPENING, SHORT};
use crate::wire;
use crate::wire::prime;
use crate::wire::{Digest, LINK};
use glaze::ring::{Int, N};
use glaze_proof::Fp;

/// The request for Commit.
pub fn commit_request(pool: &pool::Public, block: usize) -> Vec<u8> {
    wire::head(&pool.sid, block)
}

/// One block at the coordinator, from the replies to Commit on.
pub struct Block<'a> {
    group: &'a Group,
    pool: &'a pool::Public,
    block: usize,
    cms: Vec<Digest>,
    sums: Vec<Vec<u8>>,
    tree: Vec<Vec<Digest>>,
    /// The seeds of the pads, in a row.
    seeds: Vec<u8>,
    mu: Digest,
    picks: Vec<Option<Pick>>,
    /// By attempt, the score of each member.
    scores: Vec<Vec<Fp>>,
}

/// Whether each reply has this length.
fn all_of(replies: &[Vec<u8>], len: usize) -> bool {
    let mut ok = true;
    for l in 0..replies.len() {
        ok &= replies[l].len() == len;
    }
    ok
}

/// Adds the values that these bytes pack, modulo 2^bits. False if the bytes have another length.
fn add_cells(acc: &mut [u32], b: &[u8], bits: u32) -> bool {
    let Some(vals) = wire::unpack_bits(b, bits, acc.len()) else { return false };
    for x in 0..acc.len() {
        acc[x] = (acc[x] + vals[x]) & ((1 << bits) - 1);
    }
    true
}

/// The commitments, and the sums of the padded cells, from replies of 64 bytes or more.
fn added(replies: &[Vec<u8>], bits: u32, count: usize) -> Option<(Vec<Digest>, Vec<u32>)> {
    let (mut acc, mut cms, mut ok) = (vec![0u32; count], Vec::with_capacity(replies.len()), true);
    for l in 0..replies.len() {
        cms.push(wire::arrays::<64>(&replies[l][..64])[0]);
        ok &= add_cells(&mut acc, &replies[l][64..], bits);
    }
    if ok { Some((cms, acc)) } else { None }
}

/// The packed sum of each attempt, and its leaf.
fn cut(sid: &Digest, block: usize, acc: &[u32], per: usize, bits: u32) -> (Vec<Vec<u8>>, Vec<Digest>) {
    let (mut sums, mut leaves, count) = (Vec::with_capacity(per), Vec::with_capacity(per), acc.len());
    for k in 0..per {
        let mut sum = Vec::new();
        wire::pack_bits(&acc[k * count / per..(k + 1) * count / per], bits, &mut sum);
        leaves.push(wire::sum_leaf(sid, block, k, &sum));
        sums.push(sum);
    }
    (sums, leaves)
}

/// The attempts with a pick whose scores sum into the window.
fn in_window(g: &Group, picks: &[Option<Pick>], scores: &[Vec<Fp>]) -> Vec<usize> {
    let mut out = Vec::new();
    for k in 0..scores.len() {
        if picks[k].is_some() && wire::in_window(g, &scores[k]) {
            out.push(k);
        }
    }
    out
}

/// The first of these attempts whose pick has the least score.
fn first_least(picks: &[Option<Pick>], passing: &[usize]) -> Option<usize> {
    let (mut best, mut least) = (None, u64::MAX);
    for i in 0..passing.len() {
        if let Some(pick) = &picks[passing[i]]
            && (best.is_none() || pick.score < least)
        {
            (best, least) = (Some(passing[i]), pick.score);
        }
    }
    best
}

/// Appends the siblings on the way from leaf k to the root.
fn add_path(out: &mut Vec<u8>, tree: &[Vec<Digest>], k: usize) {
    for level in 0..tree.len() - 1 {
        out.extend_from_slice(&tree[level][(k >> level) ^ 1]);
    }
}

/// Whether each reply to Prove holds a share of the link, and the rest has a length of two bytes.
fn framed(replies: &[Vec<u8>]) -> bool {
    let mut ok = true;
    for l in 0..replies.len() {
        ok &= replies[l].len() >= LINK && replies[l].len() - LINK <= u16::MAX as usize;
    }
    ok
}

/// The request for Answer to each member, after this head.
fn requests(mut front: Vec<u8>, replies: &[Vec<u8>], threshold: usize) -> Vec<Vec<u8>> {
    let t = replies.len();
    for l in 0..t {
        front.extend_from_slice(&replies[l][..LINK]);
    }
    let mut out = Vec::with_capacity(t);
    for place in 0..t {
        let (mut request, places) = (front.clone(), blocks::verified(place, t, threshold));
        for i in 0..places.len() {
            let rest = &replies[places[i]][LINK..];
            request.extend_from_slice(&(rest.len() as u16).to_le_bytes());
            request.extend_from_slice(rest);
        }
        out.push(request);
    }
    out
}

/// These bytes, and then the same part of each reply.
fn parts(mut out: Vec<u8>, replies: &[Vec<u8>], from: usize, to: usize) -> Vec<u8> {
    for l in 0..replies.len() {
        out.extend_from_slice(&replies[l][from..to]);
    }
    out
}

/// For each member the head and the framed replies that it verifies. None if one is too long for its frame, which is
/// then not copied.
fn opened(head: Vec<u8>, replies: &[Vec<u8>], threshold: usize) -> Option<Vec<Vec<u8>>> {
    let (t, mut out, mut fit) = (replies.len(), Vec::with_capacity(replies.len()), true);
    for place in 0..t {
        let (mut request, places) = (head.clone(), blocks::verified(place, t, threshold));
        for i in 0..places.len() {
            let reply = &replies[places[i]];
            fit &= reply.len() <= u16::MAX as usize;
            if fit {
                request.extend_from_slice(&(reply.len() as u16).to_le_bytes());
                request.extend_from_slice(reply);
            }
        }
        out.push(request);
    }
    if fit { Some(out) } else { None }
}

/// Adds a response. False if it has another length or a value is not below the prime.
fn add_response(sum: &mut [i64], reply: &[u8]) -> bool {
    let Some(vals) = wire::unpack_bits(reply, wire::RESPONSE_BITS, sum.len()) else { return false };
    let mut ok = true;
    for x in 0..sum.len() {
        ok &= (vals[x] as i64) < crate::rows::RESPONSE_PRIME;
        sum[x] += vals[x] as i64;
    }
    ok
}

/// c u_0 on polynomial j, or zero for a key with no centre.
fn moved(g: &Group, c: &Int, j: usize) -> Int {
    match &g.centre {
        Some(u0) => glaze::ring::mul_sparse(c, &u0[j]),
        None => [0i64; N],
    }
}

/// The signature from the responses to this pick.
fn combined(g: &Group, pick: &Pick, replies: &[Vec<u8>]) -> Option<Vec<u8>> {
    let l = g.row.core.format.l();
    let (mut sum, mut ok) = (vec![0i64; l * N], true);
    for i in 0..replies.len() {
        ok &= add_response(&mut sum, &replies[i]);
    }
    if !ok {
        return None;
    }
    let (mut z, step) = (vec![[0i64; N]; l], prime::inverse(1 << crate::grid::bits(&g.row)));
    for j in 0..l {
        // A recentred key is s - u_0, and the responses sum to y + c s. On a grid u_0 counts in its steps.
        let off = moved(g, &pick.c, j);
        for i in 0..N {
            let off = prime::mul(prime::reduce_signed(off[i]), step) as i64;
            let value = prime::centre(prime::reduce_signed(sum[j * N + i] - off + pick.offset[j][i]));
            z[j][i] = value;
        }
    }
    g.public.finish(&pick.c_tilde[..wire::hash_bytes(g)], &z, &pick.w1)
}

impl<'a> Block<'a> {
    /// Sums the padded cells of the replies to Commit, in the order of the set. None unless the set has the size of the
    /// row and each member has a reply of its length.
    pub fn new(
        group: &'a Group,
        pool: &'a pool::Public,
        block: usize,
        replies: &[Vec<u8>],
    ) -> Option<Block<'a>> {
        let (per, bits, size) =
            (group.row.core.per_block, group.row.core.cell_bits, wire::cells_bytes(group));
        let count = per * group.row.core.format.k() * N;
        let members = group.row.core.signers;
        if pool.set.len() != members || replies.len() != members || !all_of(replies, 64 + per * size) {
            return None;
        }
        let (cms, acc) = added(replies, bits, count)?;
        let (sums, leaves) = cut(&pool.sid, block, &acc, per, bits);
        let tree = wire::sum_tree(&leaves);
        let (seeds, picks, scores) = (Vec::new(), Vec::new(), Vec::new());
        Some(Block { group, pool, block, cms, sums, tree, seeds, mu: [0; 64], picks, scores })
    }

    /// The request for Reveal.
    pub fn reveal_request(&self) -> Vec<u8> {
        let mut out = wire::head(&self.pool.sid, self.block);
        out.extend_from_slice(&wire::bound(&self.cms, &self.tree[self.tree.len() - 1][0]));
        out
    }

    /// The request for Reveal in the forms with gates: all commitments, and then the sums or their root.
    pub(crate) fn listed_request(&self, sums: bool) -> Vec<u8> {
        let mut out = wire::head(&self.pool.sid, self.block);
        for l in 0..self.cms.len() {
            out.extend_from_slice(&self.cms[l]);
        }
        if !sums {
            out.extend_from_slice(&self.tree[self.tree.len() - 1][0]);
            return out;
        }
        for k in 0..self.sums.len() {
            out.extend_from_slice(&self.sums[k]);
        }
        out
    }

    /// Takes the seeds of the pads. False unless each opens its commitment.
    pub fn take_seeds(&mut self, message: &[u8], replies: &[Vec<u8>]) -> bool {
        let size = wire::seed_bytes(self.group);
        let mut seeds = Vec::with_capacity(size * replies.len());
        for l in 0..replies.len().min(self.cms.len()) {
            let context = crate::toss::context(&self.pool.sid, self.pool.set[l], self.block as u32);
            if replies[l].len() == size && wire::pad_commit(&context, &replies[l]) == self.cms[l] {
                seeds.extend_from_slice(&replies[l]);
            }
        }
        if seeds.len() != size * self.cms.len() || replies.len() != self.cms.len() {
            return false;
        }
        self.seeds = seeds;
        self.mu = glaze::fips::mu(&self.group.public, message);
        true
    }

    /// The pick of attempt k, if it has one. Calls for different attempts may run side by side.
    pub fn steer(&self, k: usize) -> Option<Pick> {
        let (g, p) = (self.group, self.pool);
        let cells = wire::open_sum(g, &p.sid, &p.set, self.block, k, self.sums.get(k)?, &self.seeds)?;
        steer::steer(&g.steering, &self.mu, &cells)
    }

    /// The request for Score, from the pick of each attempt. A void attempt takes zero bytes and is never called.
    pub fn score_request(&mut self, picks: Vec<Option<Pick>>) -> Vec<u8> {
        let (mut out, bytes) = (wire::head(&self.pool.sid, self.block), wire::hash_bytes(self.group));
        for k in 0..picks.len() {
            match &picks[k] {
                Some(pick) => out.extend_from_slice(&pick.c_tilde[..bytes]),
                None => out.extend_from_slice(&[0u8; 64][..bytes]),
            }
        }
        (self.picks, self.scores) = (picks, Vec::new());
        out
    }

    /// Takes the scores. False, with nothing stored, unless each reply holds one value for each attempt.
    pub fn take_scores(&mut self, replies: &[Vec<u8>]) -> bool {
        let per = self.group.row.core.per_block;
        if replies.len() != self.cms.len() || self.picks.len() != per {
            return false;
        }
        let mut scores = vec![Vec::with_capacity(replies.len()); per];
        for l in 0..replies.len() {
            let Some(values) = wire::get_fps(&replies[l], per) else { return false };
            for k in 0..per {
                scores[k].push(values[k]);
            }
        }
        self.scores = scores;
        true
    }

    /// The attempts whose scores sum into the window.
    pub fn passing(&self) -> Vec<usize> {
        in_window(self.group, &self.picks, &self.scores)
    }

    /// The attempt to call: among those that pass, the first whose pick expects the fewest hints.
    pub fn call(&self) -> Option<usize> {
        first_least(&self.picks, &self.passing())
    }

    /// The request for Prove on attempt k. It is empty if the attempt has no scores.
    pub fn prove_request(&self, k: usize) -> Vec<u8> {
        if k >= self.scores.len() {
            return Vec::new();
        }
        let mut out = wire::head(&self.pool.sid, self.block);
        out.extend_from_slice(&(k as u16).to_le_bytes());
        out.extend_from_slice(&self.sums[k]);
        add_path(&mut out, &self.tree, k);
        out.extend_from_slice(&self.seeds);
        out.extend_from_slice(&wire::put_fps(&self.scores[k]));
        out
    }

    /// The request for Answer to each member, from the replies to Prove. None unless each length fits.
    pub fn answer_requests(&self, replies: &[Vec<u8>]) -> Option<Vec<Vec<u8>>> {
        if replies.len() != self.cms.len() {
            return None;
        }
        if !framed(replies) {
            return None;
        }
        Some(requests(wire::head(&self.pool.sid, self.block), replies, self.group.row.core.t))
    }

    /// In the tossed form, the request for Call from the replies to Fix. None unless each length fits.
    pub fn call_request(&self, replies: &[Vec<u8>]) -> Option<Vec<u8>> {
        if replies.len() != self.cms.len() || !all_of(replies, LINK + SHORT) {
            return None;
        }
        let links = parts(wire::head(&self.pool.sid, self.block), replies, 0, LINK);
        Some(parts(links, replies, LINK, LINK + SHORT))
    }

    /// The request for Open, from the replies to Call.
    pub fn open_request(&self, replies: &[Vec<u8>]) -> Option<Vec<u8>> {
        if replies.len() != self.cms.len() || !all_of(replies, OPENING) {
            return None;
        }
        Some(parts(wire::head(&self.pool.sid, self.block), replies, 0, OPENING))
    }

    /// The request for Answer to each member, from the replies to Open.
    pub fn opened_requests(&self, replies: &[Vec<u8>]) -> Option<Vec<Vec<u8>>> {
        if replies.len() != self.cms.len() {
            return None;
        }
        opened(wire::head(&self.pool.sid, self.block), replies, self.group.row.core.t)
    }

    /// The signature on attempt k from the responses, or None if a response is malformed or the format fails. A sum
    /// that wrapped fails too, since finish forms the hints by the verifier's own equation.
    pub fn combine(&self, k: usize, replies: &[Vec<u8>]) -> Option<Vec<u8>> {
        let pick = self.picks.get(k)?.as_ref()?;
        if replies.len() != self.cms.len() {
            return None;
        }
        combined(self.group, pick, replies)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A fault at a place before the last is found.
    #[test]
    fn each_place_counts() {
        for at in 0..3 {
            let with = |len: usize, other: usize| -> Vec<Vec<u8>> {
                (0..3).map(|l| vec![0u8; if l == at { other } else { len }]).collect()
            };
            assert!(all_of(&with(9, 9), 9) && !all_of(&with(9, 8), 9));
            assert!(added(&with(75, 75), 11, 8).is_some() && added(&with(75, 76), 11, 8).is_none());
            assert!(framed(&with(LINK, LINK + 65_535)) && !framed(&with(LINK, LINK - 1)));
            assert!(!framed(&with(LINK, LINK + 65_536)));
            let (mut values, mut bytes) = ([0u32; 4], Vec::new());
            values[at] = crate::rows::RESPONSE_PRIME as u32;
            wire::pack_bits(&values, wire::RESPONSE_BITS, &mut bytes);
            assert!(!add_response(&mut [0; 4], &bytes) && add_response(&mut [0; 4], &[0; 10]));
        }
    }
}
