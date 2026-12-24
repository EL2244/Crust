//! Single attempts between a corrupt signer and an honest one, as several plays run them.
use crate::frame::{self, Item, Kind};
use crate::group::{Host, formatted};
use crate::insider::{Attempt, Batch, Challenged, Insider, Released, opened, released, tops, window};
use crate::ring::plus;
use nunatak::Abort;
use nunatak::party::{Approval, Signed};
use nunatak::tags::Tag;

/// An attempt that a corrupt E1 has started, after message 2.
pub struct Answered<'a> {
    /// The attempt.
    pub attempt: Attempt<'a>,
    /// The challenge and the own responses.
    pub at: Challenged,
    /// The top values of psi'_B.
    pub tops: Vec<u32>,
    /// The least value of the sum psi' that the top values leave.
    pub low: Vec<u32>,
}

/// A corrupt E1 starts attempt t in a new session under an approval of the honest E2.
pub fn start<'a>(
    e1: &'a Insider,
    e2: &mut Host,
    approval: &mut Approval,
    batch: &Batch,
    t: usize,
    message: &[u8],
) -> Result<Answered<'a>, Abort> {
    let mut attempt = e1.attempt(batch, t, &formatted(message));
    let first = Item::start(batch.sid, t, attempt.start());
    let reply = e2.party.cosign(approval, &frame::write(true, &[first]))?;
    let message_2 = &frame::read(&reply)[0].message;
    let (at, tops) = (attempt.challenged(message_2), tops(message_2));
    let low = plus(&plus(&at.psi2[0], &at.psi2[1]), &tops.iter().map(|x| x << 7).collect::<Vec<u32>>());
    Ok(Answered { attempt, at, tops, low })
}

impl Answered<'_> {
    /// The early test of E1, on the sum psi' moved by shift.
    pub fn early(&self, shift: &[u32]) -> bool {
        let low = plus(&self.low, shift);
        window(&low, &low.iter().map(|x| x + 127).collect::<Vec<u32>>(), &self.at.w1, &self.at.ct0)
    }

    /// Closes the attempt, which leaves its nonce free.
    pub fn close(&self, e2: &mut Host, approval: &mut Approval) -> Result<(), Abort> {
        let close = Item::at(Kind::Close, 0, self.attempt.close());
        e2.party.cosign(approval, &frame::write(false, &[close])).map(|_| ())
    }

    /// Opens the attempt on any values, and gives the release, or None for a reject.
    pub fn open(
        &mut self,
        e2: &mut Host,
        approval: &mut Approval,
        psi: &[u32],
        psi2: &[u32],
        tag: &Tag,
    ) -> Result<Option<Released>, Abort> {
        let open = Item::at(Kind::Open, 0, self.attempt.open(psi, psi2, tag));
        let reply = e2.party.cosign(approval, &frame::write(false, &[open]))?;
        Ok(released(&frame::read(&reply)[0].message, &self.tops))
    }
}

/// An attempt that the honest E1 has opened to a corrupt E2.
pub struct Opened<'a> {
    /// The batch, as a place in the list of the insider's batches, and the attempt's number in it.
    pub name: (usize, usize),
    /// The attempt.
    pub attempt: Attempt<'a>,
    /// The challenge and the own responses.
    pub at: Challenged,
    /// psi_A.
    pub psi: Vec<u32>,
    /// psi'_A.
    pub psi2: Vec<u32>,
}

/// One call to sign at the honest E1, one attempt at a time, beside a corrupt E2. For each start, answer gives the
/// psi' whose top values go out, and for each open, end gives message 4. It gives E1's signature, or None once E1
/// has no attempt left.
pub fn serve<'a>(
    e2: &'a Insider,
    batches: &[Batch],
    e1: &mut Host,
    message: &[u8],
    mut answer: impl FnMut(&Challenged) -> Vec<u32>,
    mut end: impl FnMut(&mut Opened<'a>) -> Vec<u8>,
) -> Result<Option<Vec<u8>>, Abort> {
    let roles = batches[0].plan.roles;
    let (mut out, mut live, mut starts) = (e1.party.sign(roles, b"", message, 1).map(Signed::Send), None, 0);
    loop {
        let sent = match out {
            Ok(Signed::Send(sent)) => sent,
            Ok(Signed::Signature(sig)) => return Ok(Some(sig)),
            Err(Abort::Used) => return Ok(None),
            Err(why) => return Err(why),
        };
        let mut reply = Vec::new();
        for item in frame::read(&sent) {
            if let Some(sid) = item.sid {
                let (b, t) = (batches.iter().position(|b| b.sid == sid).unwrap(), item.number as usize);
                let mut attempt = e2.attempt(&batches[b], t, &formatted(message));
                let at = attempt.challenged(&item.message);
                reply.push(Item::at(Kind::Answer, starts, attempt.answer(&answer(&at))));
                (live, starts) = (Some(((b, t), attempt, at)), starts + 1);
            } else if item.kind == Kind::Open {
                let (name, mut attempt, at) = live.take().unwrap();
                attempt.took(&item.message);
                let (psi, psi2) = opened(&item.message);
                let message_4 = end(&mut Opened { name, attempt, at, psi, psi2 });
                let kind = if message_4[0] == 1 { Kind::Release } else { Kind::Reject };
                reply.push(Item::at(kind, item.number as usize, message_4));
            }
        }
        out = e1.party.signing(&frame::write(false, &reply));
    }
}
