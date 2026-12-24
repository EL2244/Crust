//! A pool with its signatures through the meter. Commit, Reveal and Score of the first blocks ride with the session.
use super::host::{Ask, Host, Refused};
use glaze_joined::keys::Group;
use glaze_lasting::coordinator::{self, Block, Public};
use glaze_lasting::pool::Request;
use harness::meter::{Meter, To, all};
use harness::seed::Seeds;

/// Why a run ended with no signature.
#[derive(Debug)]
pub enum Fail {
    /// A party refused or gave no reply: its number, and what it said.
    Party(usize, String),
    /// The coordinator could not read the replies.
    Coordinator(&'static str),
    /// The blocks or the groups ran out.
    Exhausted,
}

/// Pools, blocks, attempts in the window, calls and signatures.
#[derive(Clone, Copy, Debug, Default)]
pub struct Counts {
    pub pools: u64,
    pub blocks: u64,
    pub passes: u64,
    pub calls: u64,
    pub signed: u64,
}

/// A pool at the coordinator, with what is left of it.
pub struct Open {
    pub hub: coordinator::Pool,
    pub public: Public,
    pub request: Request,
    /// The replies of the session that wait for their delivery.
    pub waiting: Option<Vec<Vec<u8>>>,
    pub block: usize,
    pub group: usize,
    number: u64,
}

/// The two parts of a message whose parts were sent with these lengths, which are left to the transport. If the size was
/// altered on the way, a bit of the message says which part takes the change.
pub fn cut(bytes: &[u8], [first, second]: [usize; 2]) -> Option<(&[u8], &[u8])> {
    let moved = bytes.len() != first + second && bytes.iter().fold(0, |x, y| x ^ y) & 1 == 1;
    bytes.split_at_checked(if moved { bytes.len().saturating_sub(second) } else { first })
}

/// What all steps of one run share. hosts holds one host for each member, in the order of the set.
pub struct Desk<'a> {
    pub meter: &'a mut Meter,
    pub group: &'a Group,
    pub hosts: &'a mut [Host],
    pub seeds: Seeds,
}

impl Desk<'_> {
    /// Round 0, and the rounds up to the one whose reply gives the toss seed.
    pub fn open(&mut self, request: &Request, number: u64) -> Result<Open, Fail> {
        let (hub, task) = self.meter.coordinator(|| coordinator::Pool::new(request));
        let (set, seeds) = (request.set(), self.seeds);
        let start = |i, host: &mut Host, task: &[u8]| {
            host.start(request, task, &seeds.get("pool", i, number)).map(|message| ((), message))
        };
        let sent = self.meter.round_by_value(set, self.hosts.iter_mut().collect(), To::All(&task), start);
        let sent = all(sent).map_err(|(p, why)| Fail::Party(set[p], format!("{why:?}")))?;
        let public = hub.public();
        let mut open =
            Open { hub, public, request: request.clone(), waiting: None, block: 0, group: 0, number };
        self.close(&mut open, sent.into_iter().map(|x| x.1).collect())?;
        open.public = open.hub.public();
        for _ in 0..request.seeded() {
            self.step(&mut open, None, &[])?;
        }
        Ok(open)
    }

    fn close(&mut self, open: &mut Open, messages: Vec<Vec<u8>>) -> Result<(), Fail> {
        let hub = &mut open.hub;
        let replies = self.meter.coordinator(|| {
            messages.iter().enumerate().try_for_each(|(p, m)| hub.take(p, m))?;
            hub.close()
        });
        open.waiting = Some(replies.map_err(|_| Fail::Coordinator("session"))?);
        Ok(())
    }

    /// One round: the waiting replies of the session, a step of a block, or both. It gives the replies to the step.
    /// Where two parts share a message, the length of the first one is left to the transport, so the meter does not count it.
    pub fn step(
        &mut self,
        open: &mut Open,
        ask: Option<(Ask, &[Vec<u8>])>,
        message: &[u8],
    ) -> Result<Vec<Vec<u8>>, Fail> {
        let (set, seeds, session) = (open.public.set.clone(), self.seeds, open.waiting.take());
        let (both, at) = (session.is_some() && ask.is_some(), open.number << 24 | open.block as u64);
        let join = |p: usize| match (&session, ask) {
            (Some(s), Some((_, r))) => [&s[p][..], &r[p % r.len()]].concat(),
            (Some(s), None) => s[p].clone(),
            (None, Some((_, r))) => r[p % r.len()].clone(),
            (None, None) => Vec::new(),
        };
        let (each, key) =
            (self.meter.coordinator(|| Vec::from_iter((0..set.len()).map(join))), &self.group.digest);
        let first = |p: usize| session.as_ref().map_or(0, |s| s[p].len());
        let states =
            self.hosts.iter_mut().enumerate().map(|(p, h)| (h, [first(p), each[p].len() - first(p)]));
        let work = |i, (host, parts): (&mut Host, [usize; 2]), bytes: &[u8]| -> Result<_, Refused> {
            let Some((ask, _)) = ask else { return Ok(([0; 2], host.round(bytes)?)) };
            if ask == Ask::Reveal {
                host.approve(key, &set, message);
            }
            let fresh = seeds.get(&format!("{ask:?}"), i, at);
            if !both {
                return Ok(([0; 2], host.block(ask, bytes, &fresh)?));
            }
            let (reply, request) = cut(bytes, parts).ok_or(Refused::Duty("a part"))?;
            let sent = [host.round(reply)?, host.block(ask, request, &fresh)?];
            Ok((sent.each_ref().map(Vec::len), sent.concat()))
        };
        let sent = self.meter.round_by_value(&set, states.collect(), To::Each(&each), work);
        let sent = all(sent).map_err(|(p, why)| Fail::Party(set[p], format!("{why:?}")))?;
        let (mut first, mut second) = (Vec::new(), Vec::new());
        for (parts, bytes) in &sent {
            let whole = if session.is_some() { (&bytes[..], &[][..]) } else { (&[][..], &bytes[..]) };
            let parts = if both { cut(bytes, *parts) } else { Some(whole) };
            let parts = parts.ok_or(Fail::Coordinator("a part"))?;
            first.push(parts.0.to_vec());
            second.push(parts.1.to_vec());
        }
        if session.is_some() && !open.hub.ready() {
            self.close(open, first)?;
        }
        Ok(second)
    }

    /// Commit, Reveal and Score of the next block.
    pub fn scored<'p>(
        &mut self,
        open: &mut Open,
        public: &'p Public,
        message: &[u8],
    ) -> Result<Block<'p>, Fail>
    where
        Self: 'p,
    {
        let (g, b) = (self.group, open.block);
        let request = self.meter.coordinator(|| coordinator::commit_request(public, b));
        let cells = self.step(open, Some((Ask::Commit, &[request])), message)?;
        let block = self.meter.coordinator(|| Block::new(g, public, b, &cells));
        let mut block = block.ok_or(Fail::Coordinator("cells"))?;
        let request = self.meter.coordinator(|| block.reveal_request());
        let seeds = self.step(open, Some((Ask::Reveal, &[request])), message)?;
        let request = self.meter.coordinator(|| {
            let picks = |block: &Block| (0..g.row.core.per_block).map(|k| block.steer(k)).collect();
            block.take_seeds(message, &seeds).then(|| picks(&block)).map(|picks| block.score_request(picks))
        });
        let request = request.ok_or(Fail::Coordinator("seeds"))?;
        let scores = self.step(open, Some((Ask::Score, &[request])), message)?;
        if self.meter.coordinator(|| block.take_scores(&scores)) {
            Ok(block)
        } else {
            Err(Fail::Coordinator("scores"))
        }
    }

    /// The rounds of the session up to the last reply, which waits.
    pub fn finish(&mut self, open: &mut Open) -> Result<(), Fail> {
        // No session takes 999 rounds.
        for _ in 0..999 {
            if open.hub.ready() {
                return Ok(());
            }
            self.step(open, None, &[])?;
        }
        Err(Fail::Coordinator("no end"))
    }

    /// The delivery of the reply that waits. It draws no bytes from a member, so it is no round.
    pub fn settle(&mut self, open: &mut Open) -> Result<(), Fail> {
        let due = open.waiting.take().ok_or(Fail::Coordinator("no reply"))?;
        let (set, take) = (&open.public.set, |_, h: &mut Host, x: &[u8]| h.round(x));
        let sent = self.meter.deliver_by_value(set, self.hosts.iter_mut().collect(), To::Each(&due), take);
        let sent = all(sent).map_err(|(p, why)| Fail::Party(set[p], format!("{why:?}")))?;
        if sent.iter().all(Vec::is_empty) { Ok(()) } else { Err(Fail::Coordinator("an answer")) }
    }

    /// The call on attempt k, up to the requests for Answer.
    pub fn call(&mut self, open: &mut Open, block: &mut Block, k: usize) -> Result<Vec<Vec<u8>>, Fail> {
        let request = self.meter.coordinator(|| block.prove_request(k, open.group));
        open.group += 1;
        let proved = self.step(open, Some((Ask::Prove, &[request])), &[])?;
        let request = self.meter.coordinator(|| block.weigh_request(&open.hub, &proved));
        let mut weighed =
            self.step(open, Some((Ask::Weigh, &[request.ok_or(Fail::Coordinator("proofs"))?])), &[])?;
        if self.group.row.form.tossed() {
            let request = self.meter.coordinator(|| block.open_request(&weighed));
            let request = request.ok_or(Fail::Coordinator("secrets"))?;
            weighed = self.step(open, Some((Ask::Open, &[request])), &[])?;
        }
        let each = self.meter.coordinator(|| block.answer_requests(&open.hub, &weighed));
        each.ok_or(Fail::Coordinator("checks"))
    }

    /// The callers retire these blocks, so that their nonces do not stay.
    fn retire(&mut self, set: &[usize], blocks: &[usize]) {
        let mut seats = Vec::from_iter((0..set.iter().max().map_or(0, |i| i + 1)).map(|_| None));
        set.iter().zip(self.hosts.iter_mut()).for_each(|(&i, host)| seats[i] = Some(host));
        self.meter.local(set, &mut seats, |_, host| {
            let host = host.as_mut().expect("a member");
            blocks.iter().for_each(|&b| host.signer.retire(b).expect("a block"));
        });
    }

    /// Blocks in order until one gives a signature. A block with no pass is retired.
    pub fn sign(&mut self, open: &mut Open, message: &[u8], counts: &mut Counts) -> Result<Vec<u8>, Fail> {
        let (public, [blocks, groups]) = (open.public.clone(), open.request.counts());
        while open.block < blocks && open.group < groups {
            let mut block = self.scored(open, &public, message)?;
            self.finish(open)?;
            // This count serves the rows alone. The call below forms the list again, on the meter.
            let passing = block.passing(&open.hub).len() as u64;
            (counts.blocks, counts.passes) = (counts.blocks + 1, counts.passes + passing);
            self.meter.attempts(self.group.row.core.per_block as u64, passing);
            let mut signed = None;
            if let Some(k) = self.meter.coordinator(|| block.call(&open.hub)) {
                counts.calls += 1;
                let each = self.call(open, &mut block, k)?;
                let responses = self.step(open, Some((Ask::Answer, &each)), &[])?;
                signed = self.meter.coordinator(|| block.combine(k, &responses));
            } else {
                self.retire(&public.set, &[open.block]);
            }
            open.block += 1;
            if let Some(signature) = signed {
                return Ok(signature);
            }
        }
        Err(Fail::Exhausted)
    }

    /// Pools of this request, one after the other, until one signs, and up to more further signatures on that pool.
    /// The stock verifiers test each signature.
    pub fn first(
        &mut self,
        request: &Request,
        message: &[u8],
        from: u64,
        more: usize,
        counts: &mut Counts,
    ) -> Result<Vec<u8>, Fail> {
        for number in from..from + 32 {
            counts.pools += 1;
            let (mut open, mut last) = (self.open(request, number)?, None);
            for _ in 0..more + 1 {
                match self.sign(&mut open, message, counts) {
                    Err(Fail::Exhausted) => break,
                    Err(other) => return Err(other),
                    Ok(signature) => {
                        self.meter.signed_stock(&self.group.public.pk, &[], message, &signature);
                        (counts.signed, last) = (counts.signed + 1, Some(signature));
                    }
                }
            }
            if let Some(signature) = last {
                return Ok(signature);
            }
        }
        Err(Fail::Exhausted)
    }
}
