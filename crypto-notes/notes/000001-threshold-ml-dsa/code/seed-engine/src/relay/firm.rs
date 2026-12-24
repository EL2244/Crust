//! The coordinator's part of a firm batch or run. It logs Join's reveals and well-formed rounds of places.
use super::*;
use crate::Set;
use crate::bundle::firm as vectors;
use crate::firm::Fault;
use crate::firm::tally;
use crate::program::firm::Carry;
use crate::program::firm::Load;

/// Messages by round and rank.
pub(crate) type Log = Vec<Vec<Vec<u8>>>;

/// What the coordinator keeps of a firm batch or run.
#[derive(Default)]
pub(crate) struct Desk {
    pub views: Vec<Digest>,
    /// The messages by round and rank, where those of round 0 are the reveals of Join.
    pub log: Log,
    /// The commits of the open tally.
    commits: Vec<Digest>,
    passed: Option<bool>,
    /// The public bytes for the reply of the round in work.
    appended: Vec<u8>,
}

/// Names the holders with these numbers, if there are any.
fn named(bad: Set) -> Result<(), Fault> {
    if bad == 0 { Ok(()) } else { Err(Fault::Named(bad)) }
}

impl Relay {
    /// As round, for a firm plan (from new or open). It names the senders of malformed messages, of reveals that do not
    /// open their commits and of false preimages. If count and round fit, a fault or a failed tally ends it.
    pub fn round_firm(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Fault> {
        let (end, run) = (self.plan.rounds() + 1, self.plan.run);
        if !self.plan.is_firm() || messages.len() != self.targets.len() || self.next > end - run as usize {
            return Err(Fault::Order);
        }
        if self.desk.views.is_empty() {
            self.desk.views.push(self.g);
            self.desk.log.push(Vec::new());
        }
        let (joins, first) = (self.next == 0, self.desk.commits.is_empty());
        self.desk.passed = None;
        let out = if joins {
            self.join(messages)
        } else if self.next < end {
            self.places_firm(messages)
        } else {
            self.locks(messages)
        };
        self.next += !(joins && first) as usize;
        if out.is_err() || self.desk.passed == Some(false) {
            self.next = usize::MAX;
        }
        out
    }

    /// As round_firm, for the round whose reply holds these public bytes after its places (Program::append). Order,
    /// with no change, in another round or on another length. Else it keeps the bytes, also after a fault.
    pub fn round_with(&mut self, messages: &[Vec<u8>], bytes: &[u8]) -> Result<Vec<Vec<u8>>, Fault> {
        if bytes.is_empty() || bytes.len() != self.plan.appended(self.next) {
            return Err(Fault::Order);
        }
        self.desk.appended = bytes.to_vec();
        self.round_firm(messages)
    }

    /// The public bytes that round_with last took for a reply, or nothing.
    pub fn appended(&self) -> &[u8] {
        &self.desk.appended
    }

    /// Gives a public vector of bits, as Run::give_public does.
    pub fn give_public(&mut self, p: Public, bits: Vec<u64>) {
        assert!(self.plan.publics[p.0].given && bits.len() == self.plan.publics[p.0].count.div_ceil(64));
        self.publics[p.0] = crate::firm::cleared(bits, self.plan.publics[p.0].count);
    }

    /// Gives a list of lanes, as Run::give_picks does.
    pub fn give_picks(&mut self, p: crate::program::Picks, lanes: Vec<u32>) {
        assert!(self.plan.publics[p.0.0].given && lanes.len() == self.plan.publics[p.0.0].count);
        self.publics[p.0.0] = Data::Residues(lanes);
    }

    /// The plan, the public vectors, the digests and the messages.
    pub(crate) fn into_parts(self) -> (Plan, Vec<Data>, Vec<Digest>, Log) {
        (self.plan, self.publics, self.desk.views, self.desk.log)
    }

    /// Whether the tally whose reveals came in last has passed, if the last round held reveals.
    pub fn passed(&self) -> Option<bool> {
        self.desk.passed
    }

    /// The digests g_0, g_1, ... so far.
    pub fn views(&self) -> &[Digest] {
        &self.desk.views
    }

    /// The message of holder j in a round, or nothing. That of round 0 is the reveal of Join.
    pub fn message(&self, r: usize, j: usize) -> &[u8] {
        let rank = (self.plan.parties.preparers & ((1 << (j % 32)) - 1)).count_ones() as usize;
        let sent = j < 32 && (self.plan.parties.preparers >> j) & 1 == 1 && r < self.desk.log.len();
        if sent && rank < self.desk.log[r].len() { &self.desk.log[r][rank] } else { Default::default() }
    }

    /// Any reply so far, also to an input or a kept place.
    pub fn public(&self, p: Public) -> &Data {
        &self.publics[p.0]
    }

    /// Takes the commits, and gives the root.
    fn rooted(&mut self, name: &Digest, tails: &[Vec<u8>]) -> Digest {
        self.desk.commits = vec![[0; 64]; tails.len()];
        for j in 0..tails.len() {
            self.desk.commits[j].copy_from_slice(&tails[j]);
        }
        tally::root(name, &self.g, &self.desk.commits)
    }

    /// Tests the reveals, and notes the verdict.
    fn listed(
        &mut self,
        (name, view): (&Digest, &Digest),
        rings: &[Ring],
        tails: &[Vec<u8>],
    ) -> Result<(), Fault> {
        let mut bad = 0;
        for j in 0..tails.len() {
            let opens = tally::commit(name, view, self.targets[j], &tails[j]) == self.desk.commits[j];
            bad |= (!(opens && tally::elements(rings, &tails[j]).is_ok()) as Set) << self.targets[j];
        }
        named(bad)?;
        self.desk.passed = Some(matches!(tally::cancels(rings, tails), Ok(true)));
        Ok(())
    }

    /// The senders whose messages have another length.
    fn sized(&self, messages: &[Vec<u8>], len: usize) -> Result<(), Fault> {
        let mut bad = 0;
        for j in 0..messages.len() {
            bad |= ((messages[j].len() != len) as Set) << self.targets[j];
        }
        named(bad)
    }

    fn join(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Fault> {
        let (name, rid) = (tally::name(&self.g, 0, tally::JOIN), self.g);
        self.sized(messages, 64)?;
        if self.desk.commits.is_empty() {
            return Ok(vec![self.rooted(&name, messages).to_vec(); messages.len()]);
        }
        self.desk.log[0] = messages.to_vec();
        self.listed((&name, &rid), &[Ring::K], messages)?;
        Ok(others(messages))
    }

    fn locks(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Fault> {
        let mut bad = 0;
        self.sized(messages, 32)?;
        for j in 0..messages.len() {
            if let Some(note) = self.plan.steps[self.plan.locks()[j].0].public {
                let mut bytes = Vec::with_capacity(64);
                wire::put_bits(&mut bytes, self.publics[note.0].words(), 512);
                let opens = bytes == tally::lock(&self.desk.views[0], self.targets[j], &messages[j]);
                bad |= (!opens as Set) << self.targets[j];
            }
        }
        named(bad)?;
        Ok(others(messages))
    }

    /// The sum of the parts of a place with count values, and the senders of malformed parts.
    fn summed(&self, load: &Load, count: usize, messages: &[Vec<u8>], at: &mut [usize]) -> (Vec<u8>, Set) {
        let (mut sum, mut bad) = (Sum::new(load.ring, count), 0);
        for j in 0..self.targets.len() {
            if (load.senders >> self.targets[j]) & 1 == 1 {
                let part = &messages[j][at[j]..at[j] + load.bytes];
                at[j] += load.bytes;
                bad |= (sum.add(load.ring, count, part).is_err() as Set) << self.targets[j];
            }
        }
        (sum.encode(load.ring), bad)
    }

    /// The elements of the senders of a vector, and the senders of malformed parts.
    fn elements(&self, load: &Load, messages: &[Vec<u8>], at: &mut [usize]) -> (Vec<Data>, Set) {
        let (mut sent, mut bad) = (Vec::new(), 0);
        for j in 0..self.targets.len() {
            if (load.senders >> self.targets[j]) & 1 == 1 {
                let part = &messages[j][at[j]..at[j] + load.bytes];
                at[j] += load.bytes;
                match vectors::take(&self.plan.terms, load, part) {
                    Ok(x) => sent.push(x),
                    Err(_) => bad |= 1 << self.targets[j],
                }
            }
        }
        (sent, bad)
    }

    /// Notes the replies to the places of a vector, and gives the senders of malformed parts so far.
    fn show(
        &self,
        (load, bad): (&Load, Set),
        messages: &[Vec<u8>],
        at: &mut [usize],
        shown: &mut [Vec<u8>],
    ) -> Set {
        if let Some(place) = added(&self.plan, load) {
            let (sum, more) = self.summed(load, self.plan.steps[place].count, messages, at);
            shown[place] = sum;
            return bad | more;
        }
        let (sent, more) = self.elements(load, messages, at);
        if bad | more == 0 {
            let mut opened = vectors::open(&self.plan, load, &sent);
            while let Some((place, bytes)) = opened.pop() {
                shown[place] = bytes;
            }
        }
        bad | more
    }

    /// Chains the reply to a place, passes it on and keeps it.
    fn pass(&mut self, place: usize, shown: &[u8], chain: &mut Xof, replies: &mut [Vec<u8>]) {
        let step = &self.plan.steps[place];
        chain.absorb(shown);
        for v in 0..replies.len() {
            if step.replied(self.targets[v]) > 0 {
                replies[v].extend_from_slice(shown);
            }
        }
        if let Ok(data) = Data::decode(step.ring, step.count, shown) {
            keep(&mut self.publics, step.public, data);
        }
    }

    /// Tests the reveals of a check in round r, and appends the lists.
    fn lists(
        &mut self,
        (r, check): (usize, usize),
        tails: &[Vec<u8>],
        replies: &mut [Vec<u8>],
    ) -> Result<(), Fault> {
        let name = tally::name(&self.desk.views[0], self.plan.tallies()[check].name, check);
        let view = self.desk.views[r - 2];
        self.listed((&name, &view), &self.plan.rings_of(check), tails)?;
        let lists = others(tails);
        for v in 0..if self.plan.is_audit() { 0 } else { replies.len() } {
            replies[v].extend_from_slice(&lists[v]);
        }
        Ok(())
    }

    /// The senders whose messages have another length than their vectors and the tail.
    fn missized(&self, loads: &[Load], tail: usize, messages: &[Vec<u8>]) -> Set {
        let mut bad = 0;
        for j in 0..self.targets.len() {
            let len = self.plan.load_at(loads, loads.len(), self.targets[j]) + tail;
            bad |= ((messages[j].len() != len) as Set) << self.targets[j];
        }
        bad
    }

    /// Notes the replies to all places, and gives the senders of malformed parts.
    fn show_all(&self, loads: &[Load], messages: &[Vec<u8>], at: &mut [usize], shown: &mut [Vec<u8>]) -> Set {
        let mut bad = 0;
        for i in 0..loads.len() {
            bad = self.show((&loads[i], bad), messages, at, shown);
        }
        bad
    }

    /// Whether the public bytes for the reply of round r are missing.
    fn lacks(&self, r: usize) -> bool {
        let more = self.plan.appended(r);
        more > 0 && more != self.desk.appended.len()
    }

    /// The replies to all places of the round, by place, and the first byte after the vectors of each message.
    fn shown(&self, messages: &[Vec<u8>]) -> Result<(Vec<Vec<u8>>, Vec<usize>), Fault> {
        let (loads, tail) = (self.plan.loads(self.next), self.plan.tails(self.next).0);
        if self.lacks(self.next) {
            return Err(Fault::Order);
        }
        named(self.missized(&loads, tail, messages))?;
        let (mut at, mut shown) = (vec![0; self.targets.len()], vec![Vec::new(); self.plan.steps.len()]);
        named(self.show_all(&loads, messages, &mut at, &mut shown))?;
        Ok((shown, at))
    }

    fn places_firm(&mut self, messages: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, Fault> {
        let (r, t, (shown, at)) = (self.next, self.targets.len(), self.shown(messages)?);
        let (mut replies, mut chain, mut tails) =
            (Vec::with_capacity(t), hash::chain(r, &self.g), Vec::new());
        for j in 0..t {
            replies.push(Vec::with_capacity(self.plan.replied(r, self.targets[j])));
            tails.push(messages[j][at[j]..].to_vec());
        }
        for i in 0..self.plan.rounds[r - 1].len() {
            let place = self.plan.rounds[r - 1][i];
            self.pass(place, &shown[place], &mut chain, &mut replies);
        }
        let more = self.plan.appended(r);
        chain.absorb(&self.desk.appended[..more]);
        append(&mut replies, &self.desk.appended[..more]);
        self.desk.log.push(messages.to_vec());
        if let Some(check) = self.plan.commit_in(r) {
            let name = tally::name(&self.desk.views[0], self.plan.tallies()[check].name, check);
            append(&mut replies, &self.rooted(&name, &tails));
        }
        self.g = hash::close(chain).0;
        self.desk.views.push(self.g);
        if let Some(check) = self.plan.reveal_in(r) {
            self.lists((r, check), &tails, &mut replies)?;
        }
        Ok(replies)
    }
}

/// The place of a vector whose parts the coordinator adds up.
fn added(plan: &Plan, load: &Load) -> Option<usize> {
    match load.carry {
        Carry::List(place) => Some(place),
        Carry::Plain(place) if !plan.run || load.ring != Ring::Bit => Some(place),
        _ => None,
    }
}

/// Appends the same bytes to all replies.
fn append(replies: &mut [Vec<u8>], bytes: &[u8]) {
    for v in 0..replies.len() {
        replies[v].extend_from_slice(bytes);
    }
}

/// For each target the parts of all others.
fn others(parts: &[Vec<u8>]) -> Vec<Vec<u8>> {
    let mut out = vec![Vec::new(); parts.len()];
    for v in 0..parts.len() {
        for j in 0..parts.len() {
            if j != v {
                out[v].extend_from_slice(&parts[j]);
            }
        }
    }
    out
}
