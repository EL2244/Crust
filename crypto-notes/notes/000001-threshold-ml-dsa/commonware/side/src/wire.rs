//! The messages of the side channel.
//!
//! Each message is the first eight bytes of the term's domain, a tag and fields. The eight bytes
//! only sort messages by term: all that matters is bound by hashes and signatures inside.

use chain_core::bytes::{get_digest, get_u64, put_u64, same};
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

impl Form {
    /// The form with this number, below 3.
    pub fn at(number: usize) -> Form {
        match number {
            0 => Form::Vouched,
            1 => Form::Endorsed,
            _ => Form::Rooted,
        }
    }

    /// The number of the form.
    pub fn number(self) -> usize {
        match self {
            Form::Vouched => 0,
            Form::Endorsed => 1,
            Form::Rooted => 2,
        }
    }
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

fn put_numbers(out: &mut Vec<u8>, numbers: &[u64]) {
    for i in 0..numbers.len() {
        put_u64(out, numbers[i]);
    }
}

fn put_digests(out: &mut Vec<u8>, digests: &[Digest]) {
    for i in 0..digests.len() {
        out.extend_from_slice(&digests[i]);
    }
}

fn put_enrolments(out: &mut Vec<u8>, enrolments: &[(Vec<u8>, Vec<u8>)]) {
    for i in 0..enrolments.len() {
        put_u64(out, enrolments[i].1.len() as u64);
        out.extend_from_slice(&enrolments[i].0);
        out.extend_from_slice(&enrolments[i].1);
    }
}

fn get_numbers(input: &[u8]) -> Option<Vec<u64>> {
    if !input.len().is_multiple_of(8) {
        return None;
    }
    let mut out = Vec::new();
    for i in 0..input.len() / 8 {
        out.push(get_u64(input, 8 * i));
    }
    Some(out)
}

fn get_digests(input: &[u8]) -> Option<Vec<Digest>> {
    if !input.len().is_multiple_of(DIGEST) {
        return None;
    }
    let mut out = Vec::new();
    for i in 0..input.len() / DIGEST {
        out.push(get_digest(input, DIGEST * i));
    }
    Some(out)
}

/// The first `length` bytes and the rest.
fn cut(input: &[u8], length: u64) -> Option<(Vec<u8>, Vec<u8>)> {
    if length > input.len() as u64 {
        return None;
    }
    Some((input[..length as usize].to_vec(), input[length as usize..].to_vec()))
}

/// The end of the enrolment that starts at `at`, if it is whole.
fn enrolment_end(input: &[u8], at: usize) -> Option<usize> {
    let left = input.len() - at;
    if left < 8 + SIGNATURE || get_u64(input, at) > (left - 8 - SIGNATURE) as u64 {
        return None;
    }
    Some(at + 8 + SIGNATURE + get_u64(input, at) as usize)
}

fn get_enrolments(input: &[u8]) -> Option<Vec<(Vec<u8>, Vec<u8>)>> {
    let (mut out, mut at, mut whole) = (Vec::new(), 0, true);
    while whole && at < input.len() {
        match enrolment_end(input, at) {
            Some(end) => {
                let body = at + 8 + SIGNATURE;
                out.push((input[at + 8..body].to_vec(), input[body..end].to_vec()));
                at = end;
            }
            None => whole = false,
        }
    }
    if whole { Some(out) } else { None }
}

/// The numbers that follow a tag.
fn fields(tag: u8) -> usize {
    match tag {
        1 => 3,
        21 => 4,
        0 | 2 | 3 | 4 | 15 | 22 => 2,
        10 | 14 | 19 | 23 => 0,
        _ => 1,
    }
}

impl Message {
    fn tag(&self) -> u8 {
        match self {
            Self::Invite { .. } => 0,
            Self::Request { .. } => 1,
            Self::Reply { vouch: None, .. } => 2,
            Self::Reply { .. } => 3,
            Self::Refuse { .. } => 4,
            Self::Card { form, .. } => 5 + form.number() as u8,
            Self::Endorse { .. } => 8,
            Self::Signed { .. } => 9,
            Self::Want { .. } => 10,
            Self::Batch { .. } => 11,
            Self::RootRequest { .. } => 12,
            Self::RootReply { .. } => 13,
            Self::RootSigned { .. } => 14,
            Self::Opening { .. } => 15,
            Self::Enrol { .. } => 16,
            Self::Move { .. } => 17,
            Self::Prove { .. } => 18,
            Self::Notice { .. } => 19,
            Self::Call { .. } => 20,
            Self::Piece { .. } => 21,
            Self::Sealed { .. } => 22,
            Self::Repair { .. } => 23,
        }
    }

    /// The numbers after the tag.
    fn numbers(&self) -> Vec<u64> {
        match self {
            Self::Invite { serial, slot, .. } => vec![*serial, *slot],
            Self::Request { serial, round, height, .. } => vec![*serial, *round, *height],
            Self::Reply { serial, round, .. } | Self::Refuse { serial, round } => vec![*serial, *round],
            Self::Opening { coordinator, round, .. } => vec![*coordinator, *round],
            // Short numbers share a field.
            Self::Piece { coordinator, serial, kind, about, total, offset, .. } => {
                vec![*serial, *about, *coordinator << 56 | *kind << 48, *total << 32 | *offset]
            }
            Self::Card { card, .. } => vec![card.len() as u64],
            Self::Sealed { window, list, .. } => vec![*window, list.len() as u64],
            Self::Signed { height, .. } => vec![*height],
            Self::Endorse { window, .. }
            | Self::Batch { window, .. }
            | Self::Prove { window }
            | Self::RootRequest { window, .. }
            | Self::RootReply { window, .. } => vec![*window],
            Self::Call { order } | Self::Enrol { order, .. } | Self::Move { order, .. } => vec![*order],
            Self::Want { .. } | Self::Repair { .. } | Self::Notice { .. } | Self::RootSigned { .. } => {
                Vec::new()
            }
        }
    }

    /// What follows the numbers.
    fn put_rest(&self, out: &mut Vec<u8>) {
        match self {
            Self::Invite { keep, .. } => put_numbers(out, keep),
            Self::Reply { vouch: Some(first), body: second, .. }
            | Self::Card { card: first, certificate: second, .. }
            | Self::Enrol { signature: first, body: second, .. } => {
                out.extend_from_slice(first);
                out.extend_from_slice(second);
            }
            Self::Request { body, .. }
            | Self::Reply { body, .. }
            | Self::Opening { body, .. }
            | Self::Piece { body, .. }
            | Self::Endorse { signature: body, .. }
            | Self::Repair { body }
            | Self::Notice { body }
            | Self::RootRequest { body, .. }
            | Self::RootReply { body, .. } => out.extend_from_slice(body),
            Self::Sealed { cards, list: first, .. } | Self::RootSigned { cards, signature: first } => {
                out.extend_from_slice(first);
                put_digests(out, cards);
            }
            Self::Signed { header, card, signature, .. } => {
                out.extend_from_slice(header);
                out.extend_from_slice(card);
                out.extend_from_slice(signature);
            }
            Self::Want { card } => out.extend_from_slice(card),
            Self::Batch { cards, .. } => put_digests(out, cards),
            Self::Move { enrolments, .. } => put_enrolments(out, enrolments),
            Self::Refuse { .. } | Self::Call { .. } | Self::Prove { .. } => {}
        }
    }

    /// The encoding under `domain`.
    pub fn encode(&self, domain: &Digest) -> Vec<u8> {
        let mut out = domain[..8].to_vec();
        out.push(self.tag());
        put_numbers(&mut out, &self.numbers());
        self.put_rest(&mut out);
        out
    }

    /// The message that `input` encodes under `domain`.
    pub fn decode(domain: &Digest, input: &[u8]) -> Option<Self> {
        if input.len() < 9 || !same(&input[..8], &domain[..8]) {
            return None;
        }
        let tag = input[8];
        let end = 9 + 8 * fields(tag);
        if input.len() < end {
            return None;
        }
        let (numbers, rest) = (get_numbers(&input[9..end])?, &input[end..]);
        match numbers.len() {
            0 => Self::bare(tag, rest),
            1 => Self::single(tag, numbers[0], rest),
            2 => Self::double(tag, numbers[0], numbers[1], rest),
            3 => Some(Self::Request {
                serial: numbers[0],
                round: numbers[1],
                height: numbers[2],
                body: rest.to_vec(),
            }),
            _ => Self::piece(&numbers, rest),
        }
    }

    /// A message with no number.
    fn bare(tag: u8, rest: &[u8]) -> Option<Self> {
        match tag {
            10 if rest.len() == DIGEST => Some(Self::Want { card: get_digest(rest, 0) }),
            14 => {
                let (signature, cards) = cut(rest, SIGNATURE as u64)?;
                Some(Self::RootSigned { cards: get_digests(&cards)?, signature })
            }
            19 => Some(Self::Notice { body: rest.to_vec() }),
            23 => Some(Self::Repair { body: rest.to_vec() }),
            _ => None,
        }
    }

    /// A message with one number.
    fn single(tag: u8, number: u64, rest: &[u8]) -> Option<Self> {
        match tag {
            5..=7 => {
                let (card, certificate) = cut(rest, number)?;
                Some(Self::Card { form: Form::at(usize::from(tag - 5)), card, certificate })
            }
            8 if rest.len() == SIGNATURE => Some(Self::Endorse { window: number, signature: rest.to_vec() }),
            9 if rest.len() == 2 * DIGEST + SIGNATURE => Some(Self::Signed {
                height: number,
                header: get_digest(rest, 0),
                card: get_digest(rest, DIGEST),
                signature: rest[2 * DIGEST..].to_vec(),
            }),
            11 => Some(Self::Batch { window: number, cards: get_digests(rest)? }),
            12 => Some(Self::RootRequest { window: number, body: rest.to_vec() }),
            13 => Some(Self::RootReply { window: number, body: rest.to_vec() }),
            16 => {
                let (signature, body) = cut(rest, SIGNATURE as u64)?;
                Some(Self::Enrol { order: number, signature, body })
            }
            17 => Some(Self::Move { order: number, enrolments: get_enrolments(rest)? }),
            18 if rest.is_empty() => Some(Self::Prove { window: number }),
            20 if rest.is_empty() => Some(Self::Call { order: number }),
            _ => None,
        }
    }

    /// A message with two numbers.
    fn double(tag: u8, first: u64, second: u64, rest: &[u8]) -> Option<Self> {
        match tag {
            0 => Some(Self::Invite { serial: first, slot: second, keep: get_numbers(rest)? }),
            2 => Some(Self::Reply { serial: first, round: second, vouch: None, body: rest.to_vec() }),
            3 => {
                let (vouch, body) = cut(rest, SIGNATURE as u64)?;
                Some(Self::Reply { serial: first, round: second, vouch: Some(vouch), body })
            }
            4 if rest.is_empty() => Some(Self::Refuse { serial: first, round: second }),
            15 => Some(Self::Opening { coordinator: first, round: second, body: rest.to_vec() }),
            22 => {
                let (list, cards) = cut(rest, second)?;
                Some(Self::Sealed { window: first, cards: get_digests(&cards)?, list })
            }
            _ => None,
        }
    }

    /// A piece, from its four numbers.
    fn piece(numbers: &[u64], rest: &[u8]) -> Option<Self> {
        if numbers[2] << 16 != 0 {
            return None;
        }
        Some(Self::Piece {
            coordinator: numbers[2] >> 56,
            serial: numbers[0],
            kind: numbers[2] >> 48 & 0xff,
            about: numbers[1],
            total: numbers[3] >> 32,
            offset: numbers[3] & 0xffff_ffff,
            body: rest.to_vec(),
        })
    }
}
