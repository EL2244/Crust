//! What the device shows (V4, V5, V8), and what the owner enters on it.
use crate::account::Kind;
use prime_ledger::check::active;
use prime_ledger::word::{hex, Word};
use std::fmt;

/// A short name, or the full hash that shared accounts compare.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Name {
    Short(u64),
    Full(Word),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Request {
    Address,
    Export,
    Load,
    Approve,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Called {
    Index(u8),
    Shared(u64),
    /// An export under the annex Founding, before the account exists.
    Founding(Word),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Line {
    pub number: u32,
    pub value: u64,
    pub kind: Kind,
    pub fp: Word,
    pub text: Option<Vec<u8>>,
    pub marked: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Shown {
    Heading {
        request: Request,
        network: u32,
        branch: u32,
        firmware: u32,
        suite: String,
        alg: u8,
        account: Called,
    },
    Loaded {
        avk: Word,
        t: u8,
        n: u8,
        seat: Option<u8>,
    },
    Address {
        kind: Kind,
        fp: Word,
        j: Option<u16>,
    },
    Line(Line),
    Name(Name),
    Coins {
        listed: u128,
        foreign: u128,
    },
    Kept {
        sum: u128,
        count: u32,
    },
    Fee(i128),
    Last(Option<u32>),
    Txid(Word),
    Lock(u32),
    /// Annex Joint: a foreign word that the host opened. The opening of a spend shows no value.
    Opened {
        what: &'static str,
        value: Option<u64>,
        word: Word,
    },
    /// Annex Joint: what stands in place of the fee number.
    Joint {
        unopened: u32,
        spent: u128,
        kept: u128,
        feemax: Option<u64>,
        rest: i128,
        message: Word,
    },
}

/// The display and the buttons.
pub trait Panel {
    fn show(&mut self, item: Shown);
    /// The owner's consent to this one request, after its last screen.
    fn consent(&mut self) -> bool;
}

/// What the owner enters for one request. The defaults are the checked suite, the first scheme and index 0.
#[derive(Clone, Copy, Debug, Default)]
pub struct Entered {
    pub suite: usize,
    pub scheme: usize,
    pub index: u8,
    pub shared: bool,
    pub mark_change: bool,
    pub name_all: bool,
    pub founding: bool,
    pub joint: bool,
    pub undated: bool,
    pub keys: bool,
}

/// A text without the zeros that pad it.
fn escape(text: &[u8]) -> String {
    let end = text.iter().rposition(|b| *b != 0).map_or(0, |i| i + 1);
    if active("V4.escape") {
        text[..end].escape_ascii().to_string()
    } else {
        String::from_utf8_lossy(&text[..end]).into_owned()
    }
}

impl fmt::Display for Kind {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Kind::Coin => write!(f, "coin"),
            Kind::Note(kem) => write!(f, "note, {}", kem.name()),
            Kind::Bare => write!(f, "note, bare"),
        }
    }
}

impl fmt::Display for Shown {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Shown::Heading { request, network, branch, firmware, suite, alg, account } => {
                write!(f, "{request:?}: network {network}, branch {branch}, firmware {firmware}, suite {suite}, scheme {alg}, ")?;
                match account {
                    Called::Index(i) => write!(f, "account {i}"),
                    Called::Shared(name) => write!(f, "shared account {name:016x}"),
                    Called::Founding(label) => write!(f, "founding under label {}", hex(label)),
                }
            }
            Shown::Loaded { avk, t, n, seat } => {
                write!(f, "avk {}, {t} of {n}", hex(avk))?;
                seat.map_or(Ok(()), |s| write!(f, ", this device at seat {s}"))
            }
            Shown::Address { kind, fp, j } => {
                write!(f, "address ({kind}) {}", hex(fp))?;
                j.map_or(Ok(()), |j| write!(f, ", index {j}"))
            }
            Shown::Line(l) => {
                write!(f, "{}. pay {} to ({}) {}", l.number, l.value, l.kind, hex(&l.fp))?;
                if let Some(text) = &l.text {
                    write!(f, " \"{}\"", escape(text))?;
                }
                write!(f, "{}", if l.marked { " (change)" } else { "" })
            }
            Shown::Name(Name::Short(n)) => write!(f, "input {n:016x}"),
            Shown::Name(Name::Full(w)) => write!(f, "input {}", hex(w)),
            Shown::Coins { listed, foreign } => write!(f, "coins: own {listed}, foreign {foreign}"),
            Shown::Kept { sum, count } => write!(f, "kept {sum} in {count} notes"),
            Shown::Fee(fee) => write!(f, "fee number {fee:+}"),
            Shown::Last(Some(h)) => write!(f, "last height {h}"),
            Shown::Last(None) => write!(f, "last height none"),
            Shown::Txid(tx) => write!(f, "txid {}", hex(tx)),
            Shown::Lock(lock) => write!(f, "time lock {lock}"),
            Shown::Opened { what, value: Some(v), word } => write!(f, "foreign {what} of {v}: {}", hex(word)),
            Shown::Opened { what, value: None, word } => write!(f, "foreign {what}: {}", hex(word)),
            Shown::Joint { unopened, spent, kept, feemax, rest, message } => {
                let cap = feemax.map_or("not ours".into(), |x| x.to_string());
                write!(
                    f,
                    "unopened {unopened}, spent {spent}, kept {kept}, cap {cap}, rest {rest:+}, M {}",
                    hex(message)
                )
            }
        }
    }
}
