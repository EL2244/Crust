//! The coordinator, as it acts when it follows the protocol. It lists, sums and hands on. No party trusts it.
use graupel_reshare::Committee;
use moulin_mpc::channel::{Channel, Round};
use moulin_mpc::coins::Coins;
use moulin_mpc::crs::Crs;
use moulin_mpc::engine::Engine;
use moulin_mpc::error::{Abort as Refused, due};
use moulin_mpc::gather::Gather;
use moulin_mpc::parties::Side;
use moulin_mpc::rounds::nonces;
use moulin_mpc::session;
use moulin_mpc::wire::{Vector, fits, len};

use crate::early::{Early, task_of};
use crate::error::{Abort, check};
use crate::rounds::{MASK, POINT_BYTES, STORE, UPLOAD, first, of_all, of_uploaders, travels};
use crate::valid;

/// The replies to one round: a common part, and a private part for each party.
pub struct Replies {
    /// What all parties read.
    pub common: Vec<u8>,
    /// What each party alone reads.
    pub private: Vec<Vec<u8>>,
    /// Whether the session is over once these have left.
    pub last: bool,
}

impl Replies {
    /// The whole reply to the party at this place.
    pub fn to(&self, place: usize) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(self.common.len() + self.private[place].len());
        bytes.extend_from_slice(&self.common);
        bytes.extend_from_slice(&self.private[place]);
        bytes
    }
}

/// One round after the engine.
struct Late {
    round: usize,
    uploads: Option<Gather>,
    all: Gather,
    /// The dealt points of each uploader.
    points: Vec<Vec<u8>>,
    taken: Vec<bool>,
}

impl Late {
    /// The round with no message yet. In round 24 the uploaders alone send.
    fn open(round: usize, threshold: usize, parties: usize) -> Self {
        let uploads = match of_uploaders(round) {
            Some(field) => Some(Gather::new(vec![field], first(threshold))),
            None => None,
        };
        let (mut points, mut taken) = (Vec::with_capacity(threshold), Vec::with_capacity(parties));
        for _ in 0..threshold {
            points.push(Vec::new());
        }
        for place in 0..parties {
            taken.push(round == UPLOAD && place >= threshold);
        }
        Self { round, uploads, all: Gather::new(of_all(round), first(parties)), points, taken }
    }

    fn owing(&self) -> Vec<usize> {
        let mut owing = Vec::new();
        for place in 0..self.taken.len() {
            if !self.taken[place] {
                owing.push(place);
            }
        }
        owing
    }

    /// The forms of the field that this place sends as an uploader, if it sends one.
    fn upload_forms(&self, place: usize) -> Vec<Vector> {
        match of_uploaders(self.round) {
            Some(field) if place < self.points.len() => field.entry,
            _ => Vec::new(),
        }
    }

    /// Takes an uploader's own field and its points.
    fn take_upload(&mut self, place: usize, own: &[u8], points: &[u8]) -> Result<(), Abort> {
        if place >= self.points.len() {
            return Ok(());
        }
        if let Some(gather) = &mut self.uploads {
            gather.take(place, own)?;
            self.points[place] = points.to_vec();
        }
        Ok(())
    }

    fn take(&mut self, place: usize, message: &[u8]) -> Result<(), Abort> {
        let (threshold, parties) = (self.points.len(), self.taken.len());
        check(Refused::Message.into(), place < parties && !self.taken[place])?;
        let forms = self.upload_forms(place);
        let own = len(&forms);
        let points = if self.round == UPLOAD { POINT_BYTES * (parties - threshold) } else { 0 };
        check(Refused::Message.into(), own + points <= message.len() && fits(&forms, &message[..own]))?;
        let end = message.len() - points;
        self.all.take(place, &message[own..end])?;
        self.take_upload(place, &message[..own], &message[end..])?;
        self.taken[place] = true;
        Ok(())
    }
}

/// Hands point number k of an uploader to the party at place to, if that point travels, and gives the next number.
fn hand_one(points: &[u8], k: usize, travels: bool, private: &mut Vec<u8>) -> usize {
    if travels {
        private.extend_from_slice(&points[POINT_BYTES * k..POINT_BYTES * (k + 1)]);
        k + 1
    } else {
        k
    }
}

/// Hands the points of each uploader to the parties to which they travel.
fn hand(points: &[Vec<u8>], private: &mut [Vec<u8>]) {
    for from in 0..points.len() {
        let mut k = 0;
        for to in 0..private.len() {
            let travels = travels(from, to, points.len(), private.len());
            k = hand_one(&points[from], k, travels, &mut private[to]);
        }
    }
}

/// The sums of the uploaders' field, if the round has one.
fn summed(uploads: Option<Gather>) -> Vec<u8> {
    match uploads {
        Some(gather) => gather.close(Vec::new()).0.all_common().to_vec(),
        None => Vec::new(),
    }
}

/// One key generation at the coordinator. Places number the parties from 0.
pub struct Coordinator<E> {
    threshold: usize,
    parties: usize,
    early: Option<session::Coordinator<Early<E>>>,
    late: Option<Late>,
}

impl<E: Engine> Coordinator<E> {
    /// Opens a key generation, and gives the task to send to all parties.
    pub fn start(committee: &Committee) -> Result<(Self, Vec<u8>), Abort> {
        check(Abort::Committee, valid(committee))?;
        let task = task_of(committee);
        let bytes = task.write();
        let early = Early::new(Channel::coordinator(task, 0, None), committee, Coins::none(), &[0; 64]);
        let early = Some(session::Coordinator::begin(early, Round::silent(nonces(Side::Signers))));
        let (threshold, parties) = (committee.threshold as usize, committee.keys.len());
        Ok((Self { threshold, parties, early, late: None }, bytes))
    }

    /// The places whose message the open round still lacks.
    pub fn owing(&self) -> Vec<usize> {
        match (&self.early, &self.late) {
            (Some(early), _) => early.owing(),
            (_, Some(late)) => late.owing(),
            _ => Vec::new(),
        }
    }

    /// Takes the message of the party at this place. A refusal changes nothing.
    pub fn take(&mut self, place: usize, message: &[u8]) -> Result<(), Abort> {
        if let Some(early) = &mut self.early {
            return Ok(early.take(place, message)?);
        }
        match &mut self.late {
            Some(late) => late.take(place, message),
            None => Err(Refused::OutOfTurn.into()),
        }
    }

    /// Closes the round once all messages are in, gives the replies, and opens the next round.
    pub fn close(&mut self, crs: &Crs) -> Result<Replies, Abort> {
        check(Refused::OutOfTurn.into(), self.owing().is_empty())?;
        if let Some(early) = &mut self.early {
            let turn = early.close(crs)?;
            if turn.done.is_some() {
                self.early = None;
                self.late = Some(Late::open(MASK, self.threshold, self.parties));
            }
            let mut private = Vec::with_capacity(self.parties);
            for place in 0..self.parties {
                private.push(turn.replies.private(place).to_vec());
            }
            return Ok(Replies { common: turn.replies.common(0).to_vec(), private, last: false });
        }
        let late = due(self.late.take())?;
        let mut common = summed(late.uploads);
        let (landed, mut private) = late.all.close(Vec::new());
        common.extend_from_slice(landed.all_common());
        if late.round == UPLOAD {
            hand(&late.points, &mut private);
        }
        if late.round < STORE {
            self.late = Some(Late::open(late.round + 1, self.threshold, self.parties));
        }
        Ok(Replies { common, private, last: late.round == STORE })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The first byte of each point that each party gets, where point k of uploader j is filled with 16 j + k.
    fn handed(threshold: usize, parties: usize) -> Vec<Vec<u8>> {
        let points =
            |j| Vec::from_iter((0..parties - threshold).flat_map(|k| vec![(16 * j + k) as u8; POINT_BYTES]));
        let mut private = vec![Vec::new(); parties];
        hand(&Vec::from_iter((0..threshold).map(points)), &mut private);
        let whole = |point: &[u8]| point == [point[0]; POINT_BYTES];
        assert!(private.iter().all(|bytes| bytes.chunks(POINT_BYTES).all(whole)));
        Vec::from_iter(private.iter().map(|bytes| Vec::from_iter(bytes.iter().copied().step_by(POINT_BYTES))))
    }

    #[test]
    fn points_leave_by_rising_receiver_and_arrive_by_rising_sender() {
        assert_eq!(handed(2, 5), [&[0x10][..], &[], &[0], &[1, 0x11], &[2, 0x12]]);
        assert_eq!(handed(3, 6), [&[0x10, 0x20][..], &[0x21], &[], &[0], &[1, 0x11], &[2, 0x12, 0x22]]);
    }
}
