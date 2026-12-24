//! The coordinator of pools and blocks. It holds no secret, and no signer trusts it.
use crate::beside;
use crate::chain::{Chain, fold};
use crate::check;
use crate::claims::Lanes;
use crate::error::{Abort, check};
use crate::layout::Layout;
use crate::pool::{Request, Stage, moved};
use crate::program;
use crate::session::{self, Carries, Sums};
use crate::strings;
use glaze_joined::coordinator as joined;
use glaze_joined::keys::Group;
pub use glaze_joined::pool::Public;
use glaze_joined::steer::Pick;
use glaze_joined::wire::{self, LINK};
use glaze_proof::Fp;
use glaze_proof::pack::fp_bytes;
use moulin_core::field::Fp as Slot;
use moulin_mpc::channel::Channel;
use moulin_mpc::gather::Gather;
use moulin_mpc::wire::{Vector, fits, len, read_into, sent_by, write_values};

/// Bytes for each place.
type Each = Vec<Vec<u8>>;

/// The session of a pool.
pub struct Pool {
    request: Request,
    channel: Channel,
    round: usize,
    chain: Chain,
    /// The open round: its fields, and the sums of what rides beside them.
    gather: Option<Gather>,
    sums: Option<Sums>,
    carries: Option<Carries>,
    values: Vec<Slot>,
    /// By receiver and sender: the handed messages of Upload.
    frames: Vec<Vec<Vec<u8>>>,
    /// The closed round: the replies up to the word, and what follows it for each place.
    closed: Option<(Each, Each)>,
    /// By coin: the last opening, once its sum stands.
    last: Vec<Option<Fp>>,
}

/// Whether a round is open and waits for the message of this place.
fn owes(gather: &Option<Gather>, place: usize) -> bool {
    match gather {
        Some(g) => g.owing().contains(&place),
        None => false,
    }
}

/// Whether a round is open and all its messages are in.
fn complete(gather: &Option<Gather>) -> bool {
    match gather {
        Some(g) => g.owing().is_empty(),
        None => false,
    }
}

/// The fields of a message.
fn gathered(gather: &mut Option<Gather>, place: usize, fields: &[u8]) -> Result<(), Abort> {
    match gather {
        Some(g) => Ok(g.take(place, fields)?),
        None => Err(Abort::State),
    }
}

/// Keeps the handed messages of the member at this place, by receiver.
fn keep_frames(frames: &mut [Vec<Vec<u8>>], place: usize, bytes: &[u8], spans: &[(usize, usize)]) {
    for k in 0..spans.len() {
        frames[k + (k >= place) as usize][place] = bytes[spans[k].0..spans[k].1].to_vec();
    }
}

/// Appends the handed messages for this place, by rising sender, and keeps none.
fn add_beside(out: &mut Vec<u8>, row: &mut [Vec<u8>], place: usize) {
    for l in 0..row.len() {
        if l != place {
            beside::put(&core::mem::take(&mut row[l]), out);
        }
    }
}

/// The same for all places.
fn add_frames(frames: &mut [Vec<Vec<u8>>], after: &mut [Vec<u8>]) {
    for place in 0..frames.len() {
        add_beside(&mut after[place], &mut frames[place], place);
    }
}

/// Keeps the per last openings of block b, which stand from at on.
fn keep(last: &mut [Option<Fp>], values: &[Slot], per: usize, b: usize, at: usize) {
    for k in 0..per {
        last[b * per + k] = Some(moved(values[at + k]));
    }
}

/// The same for each block in its last round. The values of the blocks that run stand from first on.
fn keep_last(
    last: &mut [Option<Fp>],
    values: &[Slot],
    layout: &Layout,
    running: &[[usize; 2]],
    first: usize,
) {
    let mut at = first;
    for i in 0..running.len() {
        if running[i][1] == layout.rounds() {
            keep(last, values, layout.per_block, running[i][0], at);
        }
        at += layout.openings(running[i][1]);
    }
}

/// For each place: the common part of the fields with their sums, its private part, and what rides beside for all.
fn fronts(listed: &[u8], private: &[Vec<u8>], common: &[u8], size: usize) -> Vec<Vec<u8>> {
    let mut out = Vec::with_capacity(size);
    for place in 0..size {
        let mut reply = listed.to_vec();
        reply.extend_from_slice(&private[place]);
        reply.extend_from_slice(common);
        out.push(reply);
    }
    out
}

/// Appends the word to each reply.
fn add_word(replies: &mut [Vec<u8>], word: bool) {
    for place in 0..replies.len() {
        replies[place].push(word as u8);
    }
}

/// Appends to each reply what follows the word.
fn add_after(replies: &mut [Vec<u8>], after: &[Vec<u8>]) {
    for place in 0..replies.len() {
        replies[place].extend_from_slice(&after[place]);
    }
}

/// Takes the carries off the values from first on, at these places among the products.
fn take_off(values: &mut [Slot], first: usize, off: &[Slot], places: &[usize]) {
    for x in 0..places.len() {
        values[first + x] = values[first + x] - off[places[x]];
    }
}

impl Pool {
    /// The coordinator, and the task to send.
    pub fn new(request: &Request) -> (Pool, Vec<u8>) {
        let (task, size) = (request.task(), request.set.len());
        let mut out = Pool {
            request: request.clone(),
            channel: Channel::coordinator(request.task(), 0, None),
            round: 0,
            chain: Chain::new(&request.layout, request.ahead),
            gather: None,
            sums: None,
            carries: None,
            values: Vec::new(),
            frames: vec![vec![Vec::new(); size]; size],
            closed: None,
            last: vec![None; request.layout.coins()],
        };
        out.open();
        (out, task.write())
    }

    fn open(&mut self) {
        let (r, stage) = (&self.request, self.request.stage(self.round));
        self.gather = Some(Gather::new(r.fields(self.round), self.channel.parties.clone()));
        if stage == Stage::Upload {
            self.sums = Some(Sums::new(&r.plan, r.set.len()));
        }
        if stage == Stage::Chain {
            self.values = vec![Slot::ZERO; self.chain.values(&r.layout)];
            self.carries = if self.chain.first() { Some(Carries::new(&r.plan, r.set.len())) } else { None };
        }
    }

    /// Takes the message of the member at this place. A refused message changes nothing.
    pub fn take(&mut self, place: usize, message: &[u8]) -> Result<(), Abort> {
        check(Abort::State, place < self.request.set.len() && owes(&self.gather, place))?;
        if self.sums.is_some() {
            self.take_upload(place, message)
        } else if self.request.stage(self.round) != Stage::Chain {
            gathered(&mut self.gather, place, message)
        } else {
            self.take_values(place, message)
        }
    }

    /// A message of Upload: fields, samples and handed messages.
    fn take_upload(&mut self, place: usize, message: &[u8]) -> Result<(), Abort> {
        let (r, size) = (&self.request, self.request.set.len());
        let sent = sent_by(&r.fields(self.round), &self.channel.parties, place);
        let cut = len(&sent);
        let end = cut + session::sent_samples(&r.plan);
        check(Abort::Form, end <= message.len() && fits(&sent, &message[..cut]))?;
        let spans = beside::spans(&message[end..], size - 1).ok_or(Abort::Form)?;
        let Some(sums) = &mut self.sums else { return Err(Abort::State) };
        check(Abort::Form, sums.take(&message[cut..end]))?;
        gathered(&mut self.gather, place, &message[..cut])?;
        keep_frames(&mut self.frames, place, &message[end..], &spans);
        Ok(())
    }

    /// The top bits of products, in the round of Multiply.
    fn take_bits(&mut self, bits: &[u8]) -> bool {
        match &mut self.carries {
            Some(carries) => carries.take(bits),
            None => true,
        }
    }

    /// A message of the chain.
    fn take_values(&mut self, place: usize, message: &[u8]) -> Result<(), Abort> {
        let (form, mut values) = (Vector::values(self.values.len()), Vec::<Slot>::new());
        let (plan, size) = (&self.request.plan, self.request.set.len());
        let bits = if self.carries.is_some() { session::sent_bits(plan, size) } else { 0 };
        check(Abort::Form, message.len() == bits + len(&[form]) && fits(&[form], &message[bits..]))?;
        check(Abort::Form, self.take_bits(&message[..bits]))?;
        gathered(&mut self.gather, place, &[])?;
        read_into(&message[bits..], &mut values);
        for i in 0..values.len() {
            self.values[i] = self.values[i] + values[i];
        }
        Ok(())
    }

    /// Closes the round once all messages are in. The sums of last openings stand from here on.
    pub fn close(&mut self) -> Result<(), Abort> {
        check(Abort::State, complete(&self.gather))?;
        let (gather, size) = (self.gather.take().ok_or(Abort::State)?, self.request.set.len());
        let (landed, private) = gather.close(Vec::new());
        self.channel.absorb(&landed);
        let (common, after) = self.beside();
        self.closed = Some((fronts(landed.all_common(), &private, &common, size), after));
        Ok(())
    }

    /// What rides beside the fields: the part for all, and the part after the word for each place.
    fn beside(&mut self) -> (Vec<u8>, Vec<Vec<u8>>) {
        let size = self.request.set.len();
        if let Some(sums) = self.sums.take() {
            let (common, mut after) = sums.close();
            self.channel.digest = fold(&self.channel.digest, &common);
            add_frames(&mut self.frames, &mut after);
            (common, after)
        } else if self.request.stage(self.round) == Stage::Chain {
            let layout = &self.request.layout;
            let first = self.chain.squared().len() * layout.per_block * layout.sources();
            keep_last(&mut self.last, &self.values, layout, &self.chain.running(), first);
            let after = self.carried();
            (write_values(&self.values), after)
        } else {
            (Vec::new(), vec![Vec::new(); size])
        }
    }

    /// After Multiply it takes the carries off the squares, and gives them by place.
    fn carried(&mut self) -> Vec<Vec<u8>> {
        let Some(carries) = self.carries.take() else { return vec![Vec::new(); self.request.set.len()] };
        let ((off, private), squared) = (carries.close(), self.chain.squared());
        for i in 0..squared.len() {
            let places = program::square_places(&self.request.layout, squared[i]);
            take_off(&mut self.values, i * places.len(), &off, &places);
        }
        private
    }

    /// The replies of the closed round, by place. The word opens the next block. It is refused unless a block is
    /// unopened in a round of the chain, and an empty round has no reply without it. An honest
    /// caller gives one word for each spent block.
    pub fn replies(&mut self, word: bool) -> Result<Vec<Vec<u8>>, Abort> {
        let chained = self.request.stage(self.round) == Stage::Chain;
        check(Abort::State, self.may(word))?;
        let (mut replies, after) = self.closed.take().ok_or(Abort::State)?;
        if chained && self.chain.waits() {
            add_word(&mut replies, word);
        }
        if chained {
            self.channel.digest = fold(&self.channel.digest, &replies[0]);
            self.chain.advance(word);
        }
        add_after(&mut replies, &after);
        self.round += 1;
        if !self.chain.over() {
            self.open();
        }
        Ok(replies)
    }

    /// Whether replies may leave with this word.
    fn may(&self, word: bool) -> bool {
        if word { self.takes_word() } else { !self.idle() }
    }

    /// Whether a round is closed and its replies wait.
    pub fn waiting(&self) -> bool {
        self.closed.is_some()
    }

    /// Whether the replies that wait can hold a word.
    pub fn takes_word(&self) -> bool {
        self.waiting() && self.request.stage(self.round) == Stage::Chain && self.chain.waits()
    }

    /// Whether the round is empty, so that only a word moves the chain on.
    pub fn idle(&self) -> bool {
        self.chain.empty() && self.chain.waits()
    }

    /// Whether the chain has ended.
    pub fn over(&self) -> bool {
        self.chain.over()
    }

    /// Whether the sums of the last openings of a block stand. Prove rides with the replies that wait, or after them.
    pub fn ready(&self, block: usize) -> bool {
        let layout = &self.request.layout;
        block < layout.blocks && self.last[block * layout.per_block].is_some()
    }

    /// What blocks read of the pool, once the nonces are in. They do not read the last digest.
    pub fn public(&self) -> Public {
        let (set, blocks) = (self.request.set.clone(), self.request.layout.blocks);
        Public { sid: self.channel.sid, last: [0; 64], set, blocks }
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
    /// The proof of each member.
    proofs: Vec<Parts>,
}

/// The listed part and the handed parts of a proof.
struct Parts {
    listed: Vec<u8>,
    handed: Vec<Vec<u8>>,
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

/// Whether the last opening stands, and lies in the window with the sum of the scores.
fn passes(g: &Group, sum: Fp, last: &Option<Fp>) -> bool {
    match last {
        Some(last) => wire::in_window(g, &[sum, *last]),
        None => false,
    }
}

/// The attempts with a pick that pass.
fn in_window(g: &Group, picks: &[Option<u64>], sums: &[Fp], last: &[Option<Fp>], first: usize) -> Vec<usize> {
    let mut out = Vec::new();
    for k in 0..sums.len() {
        if picks[k].is_some() && passes(g, sums[k], &last[first + k]) {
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

/// The parts of the proof in a reply, whose listed part lies from end up to cut.
fn parts(reply: &[u8], end: usize, cut: usize, count: usize) -> Option<Parts> {
    let (spans, mut handed) = (beside::spans(&reply[cut..], count)?, Vec::new());
    for i in 0..spans.len() {
        handed.push(reply[cut + spans[i].0..cut + spans[i].1].to_vec());
    }
    Some(Parts { listed: reply[end..cut].to_vec(), handed })
}

/// The same for all replies.
fn proofs(replies: &[Vec<u8>], end: usize, cut: usize, count: usize) -> Option<Vec<Parts>> {
    let mut out = Vec::new();
    for l in 0..replies.len() {
        out.push(parts(&replies[l], end, cut, count)?);
    }
    Some(out)
}

/// Appends the listed parts of the members at these places, and then the part that each hands on its slice.
fn add_proofs(out: &mut Vec<u8>, proofs: &[Parts], places: &[usize]) {
    for i in 0..places.len() {
        out.extend_from_slice(&proofs[places[i]].listed);
    }
    for i in 0..places.len() {
        beside::put(&proofs[places[i]].handed[i], out);
    }
}

/// Bytes of a reply to Weigh among t members.
fn checks(t: usize) -> usize {
    if t == 0 { 0 } else { (t - 1) * check::BYTES }
}

/// For each place the head, the messages of Check and the proofs.
fn requests(head: &[u8], replies: &[Vec<u8>], proofs: &[Parts], threshold: usize) -> Vec<Vec<u8>> {
    let (t, mut out) = (replies.len(), Vec::with_capacity(replies.len()));
    for place in 0..t {
        let mut request = head.to_vec();
        add_checks(&mut request, replies, place, check::BYTES);
        add_proofs(&mut request, proofs, &strings::verified(place, t, threshold));
        out.push(request);
    }
    out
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

    /// The attempts whose scores and last opening sum into the window, in a ready block of a pool on blocks of this size.
    pub fn passing(&self, pool: &Pool) -> Vec<usize> {
        if pool.request.layout.per_block != self.group.row.core.per_block || !pool.ready(self.block) {
            return Vec::new();
        }
        in_window(self.group, &self.picks, &self.sums, &pool.last, self.block * self.group.row.core.per_block)
    }

    /// The attempt to call: among those that pass, the first whose pick expects the fewest hints.
    pub fn call(&self, pool: &Pool) -> Option<usize> {
        first_least(&self.picks, &self.passing(pool))
    }

    /// The request for Prove, on attempt k and a group that was not called.
    pub fn prove_request(&self, k: usize, group: usize) -> Vec<u8> {
        let mut out = self.inner.prove_request(k);
        out.extend_from_slice(&(group as u16).to_le_bytes());
        out
    }

    /// The request for Weigh, from the replies to Prove.
    pub fn weigh_request(&mut self, pool: &Pool, replies: &[Vec<u8>]) -> Option<Vec<u8>> {
        let count = Lanes::count(&pool.request.layout);
        let end = LINK + fp_bytes(count);
        let cut = end + pool.request.listed(self.group);
        if replies.len() != self.size || !sized(replies, cut, false) {
            return None;
        }
        let (sums, mut out) = (summed(replies, LINK, count)?, self.head.clone());
        let proofs = proofs(replies, end, cut, self.group.row.core.t - 1)?;
        add_parts(&mut out, replies, 0, LINK);
        out.extend_from_slice(&wire::put_fps(&sums));
        self.proofs = proofs;
        Some(out)
    }

    /// The request for Answer to each member, from the replies to Weigh.
    pub fn answer_requests(&self, replies: &[Vec<u8>]) -> Option<Vec<Vec<u8>>> {
        let (t, end) = (self.size, checks(self.size));
        if replies.len() != t || self.proofs.len() != t || !sized(replies, end, true) {
            return None;
        }
        Some(requests(&self.head, replies, &self.proofs, self.group.row.core.t))
    }

    /// The signature on attempt k from the responses, or None if one is malformed or the format fails.
    pub fn combine(&self, k: usize, replies: &[Vec<u8>]) -> Option<Vec<u8>> {
        self.inner.combine(k, replies)
    }
}
