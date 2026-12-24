//! The frames of signing (section 6 of the specification), which anyone on the network can read and write.
use nunatak::hash::Sid;

/// The kinds of items.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(missing_docs)]
pub enum Kind {
    Start,
    Open,
    Close,
    Answer,
    Release,
    Reject,
    Skip,
}

const KINDS: [Kind; 7] =
    [Kind::Start, Kind::Open, Kind::Close, Kind::Answer, Kind::Release, Kind::Reject, Kind::Skip];

/// One item of a frame.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Item {
    /// Its kind.
    pub kind: Kind,
    /// The batch that a start names.
    pub sid: Option<Sid>,
    /// The attempt's number in its batch for a start, and else its position in the session.
    pub number: u32,
    /// The message.
    pub message: Vec<u8>,
}

impl Item {
    /// A start.
    pub fn start(sid: Sid, attempt: usize, message: Vec<u8>) -> Item {
        Item { kind: Kind::Start, sid: Some(sid), number: attempt as u32, message }
    }

    /// An item of another kind.
    pub fn at(kind: Kind, position: usize, message: Vec<u8>) -> Item {
        Item { kind, sid: None, number: position as u32, message }
    }
}

/// The bytes of a frame.
pub fn write(begins: bool, items: &[Item]) -> Vec<u8> {
    let mut out = vec![begins as u8];
    out.extend((items.len() as u32).to_le_bytes());
    for item in items {
        out.push(item.kind as u8);
        out.extend(item.sid.iter().flatten());
        out.extend(item.number.to_le_bytes());
        out.extend((item.message.len() as u32).to_le_bytes());
        out.extend(&item.message);
    }
    out
}

/// The items of a frame that an honest party wrote.
pub fn read(frame: &[u8]) -> Vec<Item> {
    let number = |at: usize| u32::from_le_bytes(frame[at..at + 4].try_into().unwrap());
    let (mut items, mut at) = (Vec::new(), 5);
    for _ in 0..number(1) {
        let kind = KINDS[frame[at] as usize];
        let sid = (kind == Kind::Start).then(|| frame[at + 1..at + 65].try_into().unwrap());
        at += if sid.is_some() { 65 } else { 1 };
        let length = number(at + 4) as usize;
        items.push(Item { kind, sid, number: number(at), message: frame[at + 8..at + 8 + length].to_vec() });
        at += 8 + length;
    }
    items
}
