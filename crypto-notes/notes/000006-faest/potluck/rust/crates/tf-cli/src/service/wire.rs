//! What the coordinator and a party say to each other.

use std::time::Duration;
use tf_net::{Error, Link, Result};
use tf_tcp::{Config, Peer, Profile};
use tf_threshold::potluck::{Order, Ticket};
use tf_threshold::{PartyId, PartySet, Request, Sid};

/// How long either side waits for the other's next message, which can take a whole presigning session.
pub const TIMEOUT: Duration = Duration::from_secs(3600);

/// The longest message to sign.
pub const MAX_MESSAGE: usize = 1 << 20;

/// The longest call.
pub const MAX_CALL: usize = MAX_MESSAGE + 1024;

/// A request from the coordinator, to which a party sends one answer or declines.
#[derive(Clone, Debug)]
pub enum Call<'a> {
    /// Run the MPC with the other parties that get this call. The answer is the presignatures.
    Presign {
        /// Tells this session's connections from those of others.
        name: [u8; 32],
        /// What to make.
        request: Request,
    },
    /// The answer is the party's first share.
    Round1(Order<'a>),
    /// The answer is the party's second share.
    Round2 {
        /// The presignature.
        sid: Sid,
        /// The party's ticket.
        ticket: Ticket,
        /// The message.
        message: &'a [u8],
    },
    /// Erase these presignatures. With none, this only shows whether the party is up.
    Discard(&'a [Sid]),
    /// The answer is the sids of all presignatures that the party holds.
    List,
}

impl<'a> Call<'a> {
    /// The encoding.
    pub fn to_bytes(&self) -> Vec<u8> {
        match self {
            Self::Presign { name, request: Request { committee, signers, count, .. } } => {
                [&[0][..], name, &committee.to_bytes(), &signers.to_bytes(), &(*count as u32).to_le_bytes()]
                    .concat()
            }
            Self::Round1(Order { sid, quorum, message }) => {
                [&[1][..], sid, &quorum.to_bytes(), message].concat()
            }
            Self::Round2 { sid, ticket, message } => [&[2][..], sid, &ticket.to_bytes(), message].concat(),
            Self::Discard(sids) => [&[3], sids.as_flattened()].concat(),
            Self::List => vec![4],
        }
    }

    pub(super) fn from_bytes(mut bytes: &'a [u8]) -> Option<Self> {
        fn take<const N: usize>(bytes: &mut &[u8]) -> Option<[u8; N]> {
            bytes.split_off(..N)?.try_into().ok()
        }
        let rest = &mut bytes;
        let call = match take(rest)? {
            [0] => {
                let name = take(rest)?;
                let [committee, signers] = [take(rest)?, take(rest)?].map(PartySet::from_bytes);
                let count = u32::from_le_bytes(take(rest)?) as usize;
                Self::Presign { name, request: Request::new(committee, signers, count) }
            }
            [1] => Self::Round1(Order {
                sid: take(rest)?,
                quorum: PartySet::from_bytes(take(rest)?),
                message: std::mem::take(rest),
            }),
            [2] => {
                let (sid, ticket) = (take(rest)?, Ticket::from_bytes(rest.split_off(..Ticket::BYTES)?).ok()?);
                Self::Round2 { sid, ticket, message: std::mem::take(rest) }
            }
            [3] => Self::Discard(rest.split_off(..rest.len() / 32 * 32)?.as_chunks().0),
            [4] => Self::List,
            _ => return None,
        };
        rest.is_empty().then_some(call)
    }

    /// The longest answer that the coordinator accepts.
    pub(super) fn answer_limit(&self) -> usize {
        match self {
            Self::Presign { request, .. } => (request.count * (request.signers.len() + 1)) << 20,
            Self::List => 32 * super::party::MAX_STOCK,
            _ => 4096,
        }
    }
}

/// The channel between `party`, as number 0, and the coordinator. `peers` has `None` for this side.
pub fn channel(party: PartyId, peers: [Option<Peer>; 2], profile: Profile) -> Config {
    let context = format!("coordinator of party {party}");
    Config { profile, timeout: TIMEOUT, ..Config::new(peers.into(), context.as_bytes()) }
}

/// Sends a call or an answer, or with `None` declines a call.
pub fn send(link: &mut dyn Link, message: Option<&[u8]>) -> Result<()> {
    link.send(0, &message.map_or(u64::MAX, |message| message.len() as u64).to_le_bytes())?;
    message.map_or(Ok(()), |message| link.send(0, message))
}

/// Inverse of [`send`].
pub fn receive(link: &mut dyn Link, limit: usize) -> Result<Option<Vec<u8>>> {
    let mut length = [0; 8];
    link.recv(&mut length)?;
    let mut message = match u64::from_le_bytes(length) {
        u64::MAX => return Ok(None),
        length if length <= limit as u64 => vec![0; length as usize],
        _ => return Err(Error::Abort("message length")),
    };
    link.recv(&mut message)?;
    Ok(Some(message))
}

#[cfg(test)]
#[test]
fn only_exact_encodings_of_calls_parse() {
    let (mut prg, mut kinds) = (tf_core::Prg::new([1; 32]), [false; 6]);
    for (kind, length) in (0..6).flat_map(|kind| (0..300).map(move |length| (kind, length))) {
        let mut bytes = vec![kind; length];
        prg.fill(&mut bytes[length.min(1)..]);
        if let Some(call) = Call::from_bytes(&bytes) {
            assert_eq!(call.to_bytes(), bytes);
            kinds[usize::from(kind)] = true;
        }
    }
    assert_eq!(kinds, [true, true, true, true, true, false]);
}

#[cfg(test)]
#[test]
fn limits_and_channels_are_as_documented() {
    let request = Request::new(PartySet::all(5), PartySet::all(4), 3);
    let limits = [Call::Presign { name: [0; 32], request }, Call::List, Call::Discard(&[])];
    assert_eq!(limits.map(|call| call.answer_limit()), [15 << 20, 32 << 20, 4096]);
    assert_eq!(MAX_CALL, (1 << 20) + 1024);
    let channel = channel(0, [None, None], Profile::LAN);
    assert_eq!((channel.profile, channel.timeout), (Profile::LAN, TIMEOUT));

    let mut ends = tf_net::memory::mesh(2).into_iter().flatten().flatten();
    let (mut near, mut far) = (ends.next().unwrap(), ends.next().unwrap());
    for (length, accepted) in [(10, true), (11, false)] {
        send(&mut *near, Some(&vec![0; length])).unwrap();
        assert_eq!(receive(&mut *far, 10).is_ok(), accepted);
    }
}
