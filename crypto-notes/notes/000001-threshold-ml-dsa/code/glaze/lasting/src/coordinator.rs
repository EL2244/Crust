//! The coordinator of pools and blocks. It holds no secret, and no signer trusts it.
use crate::check;
use crate::claims::Lanes;
use crate::error::{Abort, check};
use crate::pool::{MULTIPLY, Request, moved};
use crate::session;
use crate::strings::{self, SHORT};
use glaze_joined::coordinator as joined;
use glaze_joined::keys::Group;
pub use glaze_joined::pool::Public;
use glaze_joined::steer::Pick;
use glaze_joined::tossed::OPENING;
use glaze_joined::wire::{self, LINK};
use glaze_proof::Fp;
use glaze_proof::pack::fp_bytes;
use moulin_mpc::channel::Channel;
use moulin_mpc::gather::Gather;

/// The session of a pool.
pub struct Pool {
    request: Request,
    channel: Channel,
    gather: Option<Gather>,
    round: usize,
    last: Vec<Fp>,
}

/// Whether a round is open and all its messages are in.
fn complete(gather: &Option<Gather>) -> bool {
    match gather {
        Some(g) => g.owing().is_empty(),
        None => false,
    }
}

/// The common part and then the private one, for each place.
fn replies(common: &[u8], private: &[Vec<u8>], size: usize) -> Vec<Vec<u8>> {
    let mut out = Vec::with_capacity(size);
    for place in 0..size {
        let mut reply = common.to_vec();
        reply.extend_from_slice(&private[place]);
        out.push(reply);
    }
    out
}

impl Pool {
    /// The coordinator, and the task to send.
    pub fn new(request: &Request) -> (Pool, Vec<u8>) {
        let task = request.task();
        let (bytes, channel) = (task.write(), Channel::coordinator(task, 0, None));
        let gather = Some(Gather::new(request.fields(0), channel.parties.clone()));
        (Pool { request: request.clone(), channel, gather, round: 0, last: Vec::new() }, bytes)
    }

    /// Takes the message of the member at this place. A refused message changes nothing.
    pub fn take(&mut self, place: usize, message: &[u8]) -> Result<(), Abort> {
        match &mut self.gather {
            Some(gather) => Ok(gather.take(place, message)?),
            None => Err(Abort::State),
        }
    }

    /// Closes the round once all messages are in, and gives the reply to each place.
    pub fn close(&mut self) -> Result<Vec<Vec<u8>>, Abort> {
        check(Abort::State, complete(&self.gather))?;
        let (gather, size) = (self.gather.take().ok_or(Abort::State)?, self.request.set.len());
        let mut handed = Vec::new();
        if self.round == MULTIPLY {
            handed = session::hand_out(&self.request.plan, size, gather.products());
        }
        let (landed, private) = gather.close(handed);
        self.channel.absorb(&landed);
        self.round += 1;
        if self.round < self.request.rounds() {
            self.gather = Some(Gather::new(self.request.fields(self.round), self.channel.parties.clone()));
        } else {
            let values: Vec<moulin_core::field::Fp> = landed.values(0);
            for k in 0..values.len() {
                self.last.push(moved(values[k]));
            }
        }
        Ok(replies(landed.all_common(), &private, size))
    }

    /// What blocks read of the pool, once the nonces are in.
    pub fn public(&self) -> Public {
        let (set, blocks) = (self.request.set.clone(), self.request.layout.blocks);
        Public { sid: self.channel.sid, last: [0; 64], set, blocks }
    }

    /// Whether the last round is closed.
    pub fn ready(&self) -> bool {
        self.gather.is_none()
    }
}

/// The request for Commit.
pub fn commit_request(pool: &Public, block: usize) -> Vec<u8> {
    joined::commit_request(pool, block)
}

/// One block, from the replies to Commit on.
pub struct Block<'a> {
    inner: joined::Block<'a>,
    group: &'a Group,
    head: Vec<u8>,
    block: usize,
    size: usize,
    /// By attempt: the score of its pick, and the sum of the sent scores.
    picks: Vec<Option<u64>>,
    sums: Vec<Fp>,
    /// The path and proof of each member, in the plain form.
    proofs: Vec<Vec<u8>>,
}

/// The score of a pick.
fn score_of(pick: &Option<Pick>) -> Option<u64> {
    match pick {
        Some(p) => Some(p.score),
        None => None,
    }
}

/// Adds the values that these bytes hold. False, with nothing added, if they have another form.
fn add_values(sums: &mut [Fp], bytes: &[u8]) -> bool {
    let Some(values) = wire::get_fps(bytes, sums.len()) else { return false };
    for i in 0..sums.len() {
        sums[i] += values[i];
    }
    true
}

/// The sums of count values over replies of this form.
fn totals(replies: &[Vec<u8>], count: usize) -> Vec<Fp> {
    let mut sums = vec![Fp::ZERO; count];
    for l in 0..replies.len() {
        add_values(&mut sums, &replies[l]);
    }
    sums
}

/// The attempts with a pick whose scores and last opening sum into the window.
fn in_window(g: &Group, picks: &[Option<u64>], sums: &[Fp], last: &[Fp], first: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for k in 0..sums.len() {
        if picks[k].is_some() && first + k < last.len() && wire::in_window(g, &[sums[k], last[first + k]]) {
            out.push(k);
        }
    }
    out
}

/// The first of these attempts whose pick has the least score.
fn first_least(picks: &[Option<u64>], passing: &[usize]) -> Option<usize> {
    let (mut best, mut least) = (None, u64::MAX);
    for i in 0..passing.len() {
        if let Some(score) = &picks[passing[i]]
            && (best.is_none() || *score < least)
        {
            (best, least) = (Some(passing[i]), *score);
        }
    }
    best
}

/// Whether each reply has least bytes or more, and no more if exact holds.
fn sized(replies: &[Vec<u8>], least: usize, exact: bool) -> bool {
    let mut ok = true;
    for l in 0..replies.len() {
        let len = replies[l].len();
        ok &= (len >= least) & (!exact | (len == least));
    }
    ok
}

/// Appends the bytes from from up to to of each reply.
fn add_parts(out: &mut Vec<u8>, replies: &[Vec<u8>], from: usize, to: usize) {
    for l in 0..replies.len() {
        out.extend_from_slice(&replies[l][from..to]);
    }
}

/// Bytes of a reply to Prove or Fix before the differences.
fn front(tossed: bool) -> usize {
    if tossed { LINK + SHORT } else { LINK }
}

/// The bytes of each reply from this place on.
fn tails(replies: &[Vec<u8>], from: usize) -> Vec<Vec<u8>> {
    let mut out = Vec::with_capacity(replies.len());
    for l in 0..replies.len() {
        out.push(replies[l][from..].to_vec());
    }
    out
}

/// The sums of the differences, if each reply holds a share of the link and count values from at on.
fn summed(replies: &[Vec<u8>], at: usize, count: usize) -> Option<Vec<Fp>> {
    let (mut sums, mut ok) = (vec![Fp::ZERO; count], true);
    for l in 0..replies.len() {
        ok &= wire::get_fps(&replies[l][..LINK], 4).is_some();
        ok &= add_values(&mut sums, &replies[l][at..at + fp_bytes(count)]);
    }
    if ok { Some(sums) } else { None }
}

/// Appends the message of Check from each other member to this place.
fn add_checks(out: &mut Vec<u8>, replies: &[Vec<u8>], place: usize, each: usize) {
    for l in 0..replies.len() {
        if l != place {
            let at = each * (place - (place > l) as usize);
            out.extend_from_slice(&replies[l][at..at + each]);
        }
    }
}

/// Appends a string after its length. False, with nothing added, if it is too long for it.
fn add_proof(out: &mut Vec<u8>, proof: &[u8]) -> bool {
    if proof.len() > u16::MAX as usize {
        return false;
    }
    out.extend_from_slice(&(proof.len() as u16).to_le_bytes());
    out.extend_from_slice(proof);
    true
}

/// Appends the strings at these places from byte from on, each after its length. False if one is too long for it.
fn add_proofs(out: &mut Vec<u8>, proofs: &[Vec<u8>], from: usize, places: &[usize]) -> bool {
    let mut ok = true;
    for i in 0..places.len() {
        ok &= add_proof(out, &proofs[places[i]][from..]);
    }
    ok
}

/// For each place the head, the messages of Check and the proofs. None if a proof is too long for its length.
fn requests(
    head: &[u8],
    replies: &[Vec<u8>],
    each: usize,
    proofs: &[Vec<u8>],
    from: usize,
    threshold: usize,
) -> Option<Vec<Vec<u8>>> {
    let (t, mut out, mut ok) = (replies.len(), Vec::with_capacity(replies.len()), true);
    for place in 0..t {
        let mut request = head.to_vec();
        add_checks(&mut request, replies, place, each);
        ok &= add_proofs(&mut request, proofs, from, &strings::verified(place, t, threshold));
        out.push(request);
    }
    if ok { Some(out) } else { None }
}

impl<'a> Block<'a> {
    /// Sums the padded cells of the replies to Commit.
    pub fn new(group: &'a Group, pool: &'a Public, block: usize, replies: &[Vec<u8>]) -> Option<Block<'a>> {
        let (inner, head) = (joined::Block::new(group, pool, block, replies)?, wire::head(&pool.sid, block));
        let (picks, sums, proofs) = (Vec::new(), Vec::new(), Vec::new());
        Some(Block { inner, group, head, block, size: pool.set.len(), picks, sums, proofs })
    }

    /// The request for Reveal.
    pub fn reveal_request(&self) -> Vec<u8> {
        self.inner.reveal_request()
    }

    /// Takes the seeds of the pads. False unless each opens its commitment.
    pub fn take_seeds(&mut self, message: &[u8], replies: &[Vec<u8>]) -> bool {
        self.inner.take_seeds(message, replies)
    }

    /// The pick of attempt k. Calls for different attempts may run side by side.
    pub fn steer(&self, k: usize) -> Option<Pick> {
        self.inner.steer(k)
    }

    /// The request for Score.
    pub fn score_request(&mut self, picks: Vec<Option<Pick>>) -> Vec<u8> {
        (self.picks, self.sums) = (Vec::with_capacity(picks.len()), Vec::new());
        for k in 0..picks.len() {
            self.picks.push(score_of(&picks[k]));
        }
        self.inner.score_request(picks)
    }

    /// Takes the scores.
    pub fn take_scores(&mut self, replies: &[Vec<u8>]) -> bool {
        let per = self.group.row.core.per_block;
        if !self.inner.take_scores(replies) {
            return false;
        }
        self.sums = totals(replies, per);
        true
    }

    /// The attempts whose scores and last opening sum into the window, in a ready pool.
    pub fn passing(&self, pool: &Pool) -> Vec<usize> {
        if self.block >= pool.request.layout.blocks {
            return Vec::new();
        }
        in_window(self.group, &self.picks, &self.sums, &pool.last, self.block * self.group.row.core.per_block)
    }

    /// The attempt to call: among those that pass, the first whose pick expects the fewest hints.
    pub fn call(&self, pool: &Pool) -> Option<usize> {
        first_least(&self.picks, &self.passing(pool))
    }

    /// The request for Prove or Fix, on attempt k and a group that was not called.
    pub fn prove_request(&self, k: usize, group: usize) -> Vec<u8> {
        let mut out = self.inner.prove_request(k);
        out.extend_from_slice(&(group as u16).to_le_bytes());
        out
    }

    /// The request for Weigh or Call toss, from the replies to Prove or Fix.
    pub fn weigh_request(&mut self, pool: &Pool, replies: &[Vec<u8>]) -> Option<Vec<u8>> {
        let (count, tossed) = (Lanes::count(&pool.request.layout), pool.request.tossed);
        let at = front(tossed);
        let end = at + fp_bytes(count);
        if replies.len() != self.size || !sized(replies, end, tossed) {
            return None;
        }
        let (sums, mut out) = (summed(replies, at, count)?, self.head.clone());
        add_parts(&mut out, replies, 0, LINK);
        add_parts(&mut out, replies, LINK, at);
        out.extend_from_slice(&wire::put_fps(&sums));
        self.proofs = tails(replies, end);
        Some(out)
    }

    /// The request for Open, from the replies to Call toss.
    pub fn open_request(&self, replies: &[Vec<u8>]) -> Option<Vec<u8>> {
        if replies.len() != self.size || !sized(replies, OPENING, true) {
            return None;
        }
        let mut out = self.head.clone();
        add_parts(&mut out, replies, 0, OPENING);
        Some(out)
    }

    /// The request for Answer to each member, from the replies to Weigh or Open.
    pub fn answer_requests(&self, pool: &Pool, replies: &[Vec<u8>]) -> Option<Vec<Vec<u8>>> {
        let (t, each, tossed) = (self.size, check::bytes(pool.request.plan.lanes), pool.request.tossed);
        let (end, threshold) = ((t - 1) * each, self.group.row.core.t);
        if replies.len() != t || self.proofs.len() != t || !sized(replies, end, !tossed) {
            return None;
        }
        if tossed {
            requests(&self.head, replies, each, replies, end, threshold)
        } else {
            requests(&self.head, replies, each, &self.proofs, 0, threshold)
        }
    }

    /// The signature on attempt k from the responses, or None if one is malformed or the format fails.
    pub fn combine(&self, k: usize, replies: &[Vec<u8>]) -> Option<Vec<u8>> {
        self.inner.combine(k, replies)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_long_proof_counts_at_each_place() {
        for at in 0..3 {
            let with = |len: usize| -> Vec<Vec<u8>> {
                (0..3).map(|l| vec![7; if l == at { len } else { 9 }]).collect()
            };
            assert!(add_proofs(&mut Vec::new(), &with(65_537), 2, &[2, 0, 1]));
            let mut out = Vec::new();
            assert!(!add_proofs(&mut out, &with(65_538), 2, &[2, 0, 1]));
            assert_eq!(out.len(), 18);
        }
    }

    #[test]
    fn the_first_of_the_least_scores_is_called() {
        let picks = [Some(5), Some(3), None, Some(3), Some(u64::MAX)];
        let all = [first_least(&picks, &[0, 1, 3]), first_least(&picks, &[4]), first_least(&picks, &[])];
        assert_eq!(all, [Some(1), Some(4), None]);
    }
}
