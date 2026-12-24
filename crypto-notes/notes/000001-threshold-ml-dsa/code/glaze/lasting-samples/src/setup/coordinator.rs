//! The coordinator of a set-up, which holds no secret.
use super::shape::{CLAIMS, DEAL, LAST, LIFT, LISTS, OPENED, Shape, TIED};
use super::share::add_at;
use super::tie::{Opened, partner};
use super::{Request, summed};
use crate::error::{Abort, check};
use crate::samples;
use crate::zq::{self, Zq};
use moulin_core::field::Fp;
use moulin_mpc::channel::Channel;
use moulin_mpc::engine::Engine;
use moulin_mpc::gather::Gather;
use moulin_mpc::prep::Prep;
use moulin_mpc::wire::{Vector, fits, len, read_into, sent_by, write_values};

/// The coordinator of a run.
pub struct Coordinator<E> {
    shape: Shape,
    round: usize,
    channel: Channel,
    prep: Prep<E>,
    gather: Option<Gather>,
    /// By receiver: the sums of step 1 or 3, and by sender the bytes on links.
    small: Vec<Vec<Fp>>,
    large: Vec<Vec<Zq>>,
    links: Vec<Vec<Vec<u8>>>,
}

/// Adds the values in these bytes to the sums.
fn add_values(sums: &mut [Fp], bytes: &[u8]) {
    let mut values = Vec::<Fp>::new();
    read_into(bytes, &mut values);
    for x in 0..sums.len() {
        sums[x] = sums[x] + values[x];
    }
}

impl<E: Engine> Coordinator<E> {
    /// The coordinator and the task.
    pub fn new(request: &Request) -> (Coordinator<E>, Vec<u8>) {
        let (task, shape) = (request.task(), request.shape.clone());
        let (bytes, prep) = (task.write(), Prep::new(&shape.layout()));
        let channel = Channel::coordinator(task, 0, Some(request.seed()));
        let (small, large, links) = (Vec::new(), Vec::new(), Vec::new());
        let mut out = Coordinator { shape, round: 0, channel, prep, gather: None, small, large, links };
        out.open();
        (out, bytes)
    }

    fn open(&mut self) {
        let (s, n) = (&self.shape, self.shape.parties);
        self.gather =
            Some(Gather::new(s.fields::<E>(self.round, self.prep.layout()), self.channel.parties.clone()));
        (self.small, self.large, self.links) = (Vec::new(), Vec::new(), vec![vec![Vec::new(); n]; n]);
        for h in 0..n {
            self.small.push(vec![Fp::ZERO; if self.round == LIFT { s.handed(h) } else { 0 }]);
            self.large.push(vec![Zq::ZERO; if self.round == DEAL { s.sums() } else { 0 }]);
        }
    }

    /// For tests: the digest.
    #[cfg(feature = "lab")]
    pub fn digest(&self) -> [u8; 64] {
        self.channel.digest
    }

    /// Bytes that party i sends to be summed for h.
    fn part(&self, i: usize, h: usize, dealt: usize) -> usize {
        if self.round == DEAL {
            if self.shape.near(i, h) { 0 } else { zq::bytes(dealt) }
        } else {
            summed(&self.shape, self.round, h)
        }
    }

    /// Where each part beside the channel starts, first those to be summed and then those on links, and the end.
    fn starts(&self, party: usize, message: &[u8], cut: usize, dealt: usize) -> Result<Vec<usize>, Abort> {
        let n = self.shape.parties;
        let (mut starts, mut at) = (Vec::with_capacity(2 * n), cut);
        for k in 0..2 * (n - 1) {
            let h = partner(party, k % (n - 1));
            starts.push(at);
            at = if k < n - 1 {
                at + self.part(party, h, dealt)
            } else {
                self.shape.span(self.round, party, h, message, at).ok_or(Abort::Form)?.1
            };
        }
        starts.push(at);
        Ok(starts)
    }

    /// The residues modulo Q of the part for h, none in the round of the lift, and whether the part has its form.
    fn read(&self, h: usize, bytes: &[u8], dealt: usize) -> (Vec<Zq>, bool) {
        if self.round == LIFT {
            return (Vec::new(), fits(&[Vector::values(self.small[h].len())], bytes));
        }
        match zq::unpack(bytes, if bytes.is_empty() { 0 } else { dealt }) {
            Some(values) => (values, true),
            None => (Vec::new(), false),
        }
    }

    /// Adds the part for h to its sums.
    fn add(&mut self, h: usize, bytes: &[u8], dealt: &[u32], values: &[Zq]) {
        if self.round == LIFT {
            add_values(&mut self.small[h], bytes);
        } else {
            add_at(&mut self.large[h], dealt, values);
        }
    }

    /// Takes the message of a party. A refused message changes nothing.
    pub fn take(&mut self, party: usize, message: &[u8]) -> Result<(), Abort> {
        let (n, round) = (self.shape.parties, self.round);
        check(Abort::State, party < n && self.gather.is_some())?;
        let fields = self.shape.fields::<E>(round, self.prep.layout());
        let dealt = if round == DEAL { self.shape.dealt_by(party) } else { Vec::new() };
        let cut = len(&sent_by(&fields, &self.channel.parties, party));
        let starts = self.starts(party, message, cut, dealt.len())?;
        check(Abort::Form, message.len() == starts[2 * (n - 1)])?;
        let (mut large, mut fit) = (Vec::new(), true);
        for k in 0..n - 1 {
            let (values, holds) =
                self.read(partner(party, k), &message[starts[k]..starts[k + 1]], dealt.len());
            fit &= holds;
            large.push(values);
        }
        if round == LISTS {
            fit &= samples::unpack::<Zq>(&message[..cut], self.shape.places()).is_some();
        } else if round == CLAIMS {
            fit &= Opened::read(&message[..OPENED]).is_some();
        } else if round == TIED {
            let at = len(&fields[0].sent_in(&self.channel.parties, party));
            fit &= zq::unpack(&message[at..at + zq::bytes(1)], 1).is_some();
        }
        check(Abort::Form, fit)?;
        match &mut self.gather {
            Some(gather) => gather.take(party, &message[..cut])?,
            None => return Err(Abort::State),
        }
        for k in 0..n - 1 {
            let h = partner(party, k);
            self.add(h, &message[starts[k]..starts[k + 1]], &dealt, &large[k]);
            self.links[h][party] = message[starts[n - 1 + k]..starts[n + k]].to_vec();
        }
        Ok(())
    }

    /// Whether a round is open and all its messages are in.
    fn complete(&self) -> bool {
        match &self.gather {
            Some(gather) => gather.owing().is_empty(),
            None => false,
        }
    }

    /// What h gets beside the channel.
    fn beside(&self, h: usize, reply: &mut Vec<u8>) {
        reply.extend_from_slice(&write_values(&self.small[h]));
        zq::pack(&self.large[h], reply);
        for j in 0..self.shape.parties {
            reply.extend_from_slice(&self.links[h][j]);
        }
    }

    /// The replies by party, and the name of the store after the last round.
    #[allow(clippy::type_complexity)]
    pub fn close(&mut self) -> Result<(Vec<Vec<u8>>, Option<[u8; 64]>), Abort> {
        check(Abort::State, self.complete())?;
        let (gather, n) = (self.gather.take().ok_or(Abort::State)?, self.shape.parties);
        let handed = self.prep.hand_out(n, gather.products());
        let (landed, private) = gather.close(handed);
        let mut replies = Vec::with_capacity(n);
        for h in 0..n {
            let mut reply = landed.all_common().to_vec();
            reply.extend_from_slice(&private[h]);
            self.beside(h, &mut reply);
            replies.push(reply);
        }
        if self.shape.common(self.round) {
            self.channel.absorb(&landed);
        }
        if self.round == LAST {
            return Ok((replies, Some(self.channel.digest)));
        }
        self.round += 1;
        self.open();
        Ok((replies, None))
    }
}
