//! The messages of the side channel.
//!
//! Each message is the first eight bytes of the term's domain, a tag and fields. The eight bytes
//! only sort messages by term: all that matters is bound by hashes and signatures inside.

use chain_core::bytes::{get_digest, get_u64, put_u64};
use chain_core::{DIGEST, Digest, SIGNATURE};

/// Which certificate on a card a message carries.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Form {
    /// The vouches of the signers.
    Vouched = 0,
    /// A quorum of endorsements.
    Endorsed = 1,
    /// The root's signature with a path.
    Rooted = 2,
}

/// A message between members.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Message {
    /// The coordinator asks in its slot number `slot` for a new run, which both name by `serial`. It
    /// keeps the runs `keep`.
    Invite { serial: u64, slot: u64, keep: Vec<u64> },
    /// The coordinator's request number `round` to a run. A Reveal is about `height`.
    Request { serial: u64, round: u64, height: u64, body: Vec<u8> },
    /// A run's reply in `round` (0 for the offer), with a vouch once the key is formed.
    Reply { serial: u64, round: u64, vouch: Option<Vec<u8>>, body: Vec<u8> },
    /// The member has no such run, or does not serve the request.
    Refuse { serial: u64, round: u64 },
    /// A member's reply to the Reveal in `round` of `coordinator`, for the other signers.
    Opening { coordinator: u64, round: u64, body: Vec<u8> },
    /// A step of range keys in the session `serial` of `coordinator`: the bytes from `offset` on, of `total`.
    Piece { coordinator: u64, serial: u64, kind: u64, about: u64, total: u64, offset: u64, body: Vec<u8> },
    /// A card with a certificate.
    Card { form: Form, card: Vec<u8>, certificate: Vec<u8> },
    /// A member's endorsement of the batch of a window.
    Endorse { window: u64, signature: Vec<u8> },
    /// A batch with a quorum of endorsements, which the root is to sign.
    Sealed { window: u64, cards: Vec<Digest>, list: Vec<u8> },
    /// The signature on a final header under the key of a card.
    Signed { height: u64, header: Digest, card: Digest, signature: Vec<u8> },
    /// A request for a card with its vouches.
    Want { card: Digest },
    /// The cards that members are to endorse in a window. An empty batch stands for the turn.
    Batch { window: u64, cards: Vec<Digest> },
    /// The coordinator of a window calls for enrolments in a move of the root key.
    Call { order: u64 },
    /// A member's enrolment, under its vote key.
    Enrol { order: u64, signature: Vec<u8>, body: Vec<u8> },
    /// The root key is to move. Each member's enrolment follows its signature.
    Move { order: u64, enrolments: Vec<(Vec<u8>, Vec<u8>)> },
    /// The new holders of the root key are to show in a window that they hold it.
    Prove { window: u64 },
    /// A request for a lacking share of the root key, or its answer.
    Repair { body: Vec<u8> },
    /// A notice of the root's parts on who holds the key.
    Notice { body: Vec<u8> },
    /// A request of the root's coordinator.
    RootRequest { window: u64, body: Vec<u8> },
    /// A reply to the root's coordinator.
    RootReply { window: u64, body: Vec<u8> },
    /// The root's signature on a batch.
    RootSigned { cards: Vec<Digest>, signature: Vec<u8> },
}

fn put_digests(out: &mut Vec<u8>, digests: &[Digest]) {
    for digest in digests {
        out.extend_from_slice(digest);
    }
}

fn get_digests(input: &[u8]) -> Option<Vec<Digest>> {
    input.len().is_multiple_of(DIGEST).then(|| input.chunks(DIGEST).map(|c| get_digest(c, 0)).collect())
}

fn get_enrolments(mut input: &[u8]) -> Option<Vec<(Vec<u8>, Vec<u8>)>> {
    let mut out = Vec::new();
    while !input.is_empty() {
        let (length, rest) = input.split_at_checked(8)?;
        let (signature, rest) = rest.split_at_checked(SIGNATURE)?;
        let (body, rest) = rest.split_at_checked(usize::try_from(get_u64(length, 0)).ok()?)?;
        out.push((signature.to_vec(), body.to_vec()));
        input = rest;
    }
    Some(out)
}

impl Message {
    /// The encoding under `domain`.
    pub fn encode(&self, domain: &Digest) -> Vec<u8> {
        let mut out = domain[..8].to_vec();
        let mut start = |tag: u8, numbers: &[u64]| {
            out.push(tag);
            for number in numbers {
                put_u64(&mut out, *number);
            }
        };
        match self {
            Self::Invite { serial, slot, keep } => start(0, &[&[*serial, *slot], &keep[..]].concat()),
            Self::Request { serial, round, height, body } => {
                start(1, &[*serial, *round, *height]);
                out.extend_from_slice(body);
            }
            Self::Reply { serial, round, vouch, body } => {
                start(if vouch.is_some() { 3 } else { 2 }, &[*serial, *round]);
                out.extend_from_slice(vouch.as_deref().unwrap_or_default());
                out.extend_from_slice(body);
            }
            Self::Refuse { serial, round } => start(4, &[*serial, *round]),
            Self::Opening { coordinator, round, body } => {
                start(15, &[*coordinator, *round]);
                out.extend_from_slice(body);
            }
            Self::Piece { coordinator, serial, kind, about, total, offset, body } => {
                // Short numbers share a field.
                start(21, &[*serial, *about, coordinator << 56 | kind << 48, total << 32 | offset]);
                out.extend_from_slice(body);
            }
            Self::Card { form, card, certificate } => {
                start(5 + *form as u8, &[card.len() as u64]);
                out.extend_from_slice(card);
                out.extend_from_slice(certificate);
            }
            Self::Endorse { window, signature } => {
                start(8, &[*window]);
                out.extend_from_slice(signature);
            }
            Self::Sealed { window, cards, list } => {
                start(22, &[*window, list.len() as u64]);
                out.extend_from_slice(list);
                put_digests(&mut out, cards);
            }
            Self::Signed { height, header, card, signature } => {
                start(9, &[*height]);
                put_digests(&mut out, &[*header, *card]);
                out.extend_from_slice(signature);
            }
            Self::Want { card } => {
                start(10, &[]);
                out.extend_from_slice(card);
            }
            Self::Batch { window, cards } => {
                start(11, &[*window]);
                put_digests(&mut out, cards);
            }
            Self::Call { order } => start(20, &[*order]),
            Self::Enrol { order, signature, body } => {
                start(16, &[*order]);
                out.extend_from_slice(signature);
                out.extend_from_slice(body);
            }
            Self::Move { order, enrolments } => {
                start(17, &[*order]);
                for (signature, body) in enrolments {
                    put_u64(&mut out, body.len() as u64);
                    out.extend_from_slice(signature);
                    out.extend_from_slice(body);
                }
            }
            Self::Prove { window } => start(18, &[*window]),
            Self::Repair { body } => {
                start(23, &[]);
                out.extend_from_slice(body);
            }
            Self::Notice { body } => {
                start(19, &[]);
                out.extend_from_slice(body);
            }
            Self::RootRequest { window, body } => {
                start(12, &[*window]);
                out.extend_from_slice(body);
            }
            Self::RootReply { window, body } => {
                start(13, &[*window]);
                out.extend_from_slice(body);
            }
            Self::RootSigned { cards, signature } => {
                start(14, &[]);
                out.extend_from_slice(signature);
                put_digests(&mut out, cards);
            }
        }
        out
    }

    /// The message that `input` encodes under `domain`.
    pub fn decode(domain: &Digest, input: &[u8]) -> Option<Self> {
        let (head, rest) = input.split_at_checked(9)?;
        if head[..8] != domain[..8] {
            return None;
        }
        let tag = head[8];
        let count = match tag {
            1 => 3,
            21 => 4,
            0 | 2..=4 | 15 | 22 => 2,
            10 | 14 | 19 | 23 => 0,
            _ => 1,
        };
        let (fields, rest) = rest.split_at_checked(8 * count)?;
        let number = |i: usize| get_u64(fields, 8 * i);
        Some(match tag {
            0 if rest.len().is_multiple_of(8) => {
                let keep = rest.chunks(8).map(|c| get_u64(c, 0)).collect();
                Self::Invite { serial: number(0), slot: number(1), keep }
            }
            1 => {
                Self::Request { serial: number(0), round: number(1), height: number(2), body: rest.to_vec() }
            }
            2 => Self::Reply { serial: number(0), round: number(1), vouch: None, body: rest.to_vec() },
            3 => {
                let (vouch, body) = rest.split_at_checked(SIGNATURE)?;
                let vouch = Some(vouch.to_vec());
                Self::Reply { serial: number(0), round: number(1), vouch, body: body.to_vec() }
            }
            4 if rest.is_empty() => Self::Refuse { serial: number(0), round: number(1) },
            5..=7 => {
                let form = [Form::Vouched, Form::Endorsed, Form::Rooted][usize::from(tag - 5)];
                let (card, certificate) = rest.split_at_checked(usize::try_from(number(0)).ok()?)?;
                Self::Card { form, card: card.to_vec(), certificate: certificate.to_vec() }
            }
            8 if rest.len() == SIGNATURE => Self::Endorse { window: number(0), signature: rest.to_vec() },
            22 => {
                let (list, cards) = rest.split_at_checked(usize::try_from(number(1)).ok()?)?;
                Self::Sealed { window: number(0), cards: get_digests(cards)?, list: list.to_vec() }
            }
            9 if rest.len() == 2 * DIGEST + SIGNATURE => Self::Signed {
                height: number(0),
                header: get_digest(rest, 0),
                card: get_digest(rest, DIGEST),
                signature: rest[2 * DIGEST..].to_vec(),
            },
            10 if rest.len() == DIGEST => Self::Want { card: get_digest(rest, 0) },
            11 => Self::Batch { window: number(0), cards: get_digests(rest)? },
            12 => Self::RootRequest { window: number(0), body: rest.to_vec() },
            13 => Self::RootReply { window: number(0), body: rest.to_vec() },
            14 => {
                let (signature, cards) = rest.split_at_checked(SIGNATURE)?;
                Self::RootSigned { cards: get_digests(cards)?, signature: signature.to_vec() }
            }
            15 => Self::Opening { coordinator: number(0), round: number(1), body: rest.to_vec() },
            16 => {
                let (signature, body) = rest.split_at_checked(SIGNATURE)?;
                Self::Enrol { order: number(0), signature: signature.to_vec(), body: body.to_vec() }
            }
            20 if rest.is_empty() => Self::Call { order: number(0) },
            17 => Self::Move { order: number(0), enrolments: get_enrolments(rest)? },
            18 if rest.is_empty() => Self::Prove { window: number(0) },
            23 => Self::Repair { body: rest.to_vec() },
            19 => Self::Notice { body: rest.to_vec() },
            21 if number(2) << 16 == 0 => Self::Piece {
                coordinator: number(2) >> 56,
                serial: number(0),
                kind: number(2) >> 48 & 0xff,
                about: number(1),
                total: number(3) >> 32,
                offset: number(3) & 0xffff_ffff,
                body: rest.to_vec(),
            },
            _ => return None,
        })
    }
}
