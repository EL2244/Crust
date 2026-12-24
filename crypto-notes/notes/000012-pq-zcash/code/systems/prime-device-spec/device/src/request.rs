//! The requests as a host writes them. The order of the fields lets the device hash everything as it arrives.
//!
//! An approval is: the head; with a bundle, the blinding word of `fcw` and, for checked memos, the memo's head; the
//! inputs; under replay, the ids again in ascending order; the transparent outputs; the memo or its entries; the
//! actions by ascending `rk`; and the fee note. For a shared account the members' copy comes before any request.
use crate::account::Copy;
use prime_ledger::tx::Output;
use prime_ledger::word::{to_bytes, Word};

#[derive(Default)]
pub struct Writer(pub Vec<u8>);

impl Writer {
    pub fn byte(&mut self, b: u8) -> &mut Writer {
        self.raw(&[b])
    }

    pub fn u32(&mut self, n: u32) -> &mut Writer {
        self.raw(&n.to_le_bytes())
    }

    pub fn u64(&mut self, n: u64) -> &mut Writer {
        self.raw(&n.to_le_bytes())
    }

    pub fn words(&mut self, words: &[Word]) -> &mut Writer {
        for w in words {
            self.raw(&to_bytes(w));
        }
        self
    }

    pub fn raw(&mut self, b: &[u8]) -> &mut Writer {
        self.0.extend(b);
        self
    }

    /// A string of at most 65,535 bytes, after its length.
    pub fn blob(&mut self, b: &[u8]) -> &mut Writer {
        self.raw(&(b.len() as u16).to_le_bytes()).raw(b)
    }

    pub fn copy(&mut self, copy: &Copy) -> &mut Writer {
        self.words(&[copy.label]).byte(copy.t).byte(copy.seats.len() as u8);
        for s in &copy.seats {
            self.byte(s.number).blob(&s.key).blob(&s.uw).blob(&s.part).blob(&s.coin);
        }
        self
    }
}

/// No output is marked.
pub const UNMARKED: u32 = u32::MAX;

#[derive(Clone, Debug, Default)]
pub struct Head {
    pub format: u32,
    pub network: u32,
    pub branch: u32,
    pub lock: u32,
    pub expiry: u32,
    pub bundle: u8,
    /// 1 if the device is to chain the ids and have them replayed, 0 if it is to hold them.
    pub replay: u8,
    pub unused: [u8; 2],
    pub inputs: u32,
    pub outputs: u32,
    pub actions: u32,
    pub vbal: i64,
    pub memo_len: u32,
    /// The place of the named input among the listed coins and then the spends.
    pub named: u32,
    pub marked: u32,
}

#[derive(Clone, Debug)]
pub struct Coin {
    pub id: Word,
    pub kind: u8,
    pub amount: u64,
    pub owner: Word,
    pub listed: u8,
    /// The index of the owner word, sent for a listed coin.
    pub j: Word,
}

#[derive(Clone, Debug)]
pub enum Piece {
    Filler(Vec<u8>),
    Payee { a: u32, address: Vec<u8>, v: u64, text: Vec<u8> },
}

#[derive(Clone, Debug)]
pub enum Memo {
    Opaque(Vec<u8>),
    Checked { head: Vec<u8>, pieces: Vec<Piece> },
}

/// How a paid output is tied to what the screen shows.
#[derive(Clone, Debug)]
pub enum Payee {
    /// Opaque memos: the address.
    Address(Vec<u8>),
    /// Checked memos: the fields of the entry's leaf, and its path.
    Entry { pk: Word, fp: Word, text: Vec<u8>, position: u32, path: Vec<Word> },
}

#[derive(Clone, Debug)]
pub enum Opening {
    Spend {
        theta: Word,
        index: Word,
        v: u64,
        rcm: Word,
        psi: Word,
    },
    Own {
        theta: Word,
        k: Word,
        index: Word,
        v: u64,
        rcm: Word,
    },
    Paid {
        theta: Word,
        k: Word,
        v: u64,
        rcm: Word,
        payee: Payee,
    },
    /// A word of another party, unopened.
    Foreign,
    ForeignOutput {
        theta: Word,
        rcm: Word,
        pk: Word,
        v: u64,
        au: Word,
    },
    ForeignSpend {
        theta: Word,
        cm: Word,
        ak: Word,
    },
}

#[derive(Clone, Debug)]
pub struct Action {
    pub rk: Word,
    pub opening: Opening,
}

/// Who gets the fee change, and who approves the fee note.
#[derive(Clone, Copy, Debug)]
pub enum FeeKey {
    Own { index: Word },
    Other { pk: Word },
    Foreign { pk: Word, au: Word },
    Unopened,
}

#[derive(Clone, Debug)]
pub struct Fee {
    pub fcw: Word,
    pub key: FeeKey,
    pub rcm: Word,
    pub w: u64,
    pub feemax: u64,
    pub emax: u64,
}

#[derive(Clone, Debug)]
pub struct Bundle {
    pub k: Word,
    pub memo: Memo,
    pub actions: Vec<Action>,
    pub fee: Fee,
}

#[derive(Clone, Debug, Default)]
pub struct Approval {
    pub head: Head,
    pub coins: Vec<Coin>,
    /// Under replay: all ids in ascending order.
    pub sorted: Vec<Word>,
    pub outputs: Vec<Output>,
    pub bundle: Option<Bundle>,
    pub trailing: Vec<u8>,
    /// Under replay, sent after the owner's consent: each listed id with the link below it, last id first.
    pub links: Vec<(Word, Word)>,
}

impl Approval {
    /// The request, up to the owner's consent.
    pub fn write(&self, w: &mut Writer) {
        let h = &self.head;
        w.u32(h.format).u32(h.network).u32(h.branch).u32(h.lock).u32(h.expiry);
        w.byte(h.bundle).byte(h.replay).raw(&h.unused).u32(h.inputs).u32(h.outputs).u32(h.actions);
        w.u64(h.vbal as u64).u32(h.memo_len).u32(h.named).u32(h.marked);
        if let Some(b) = &self.bundle {
            w.words(&[b.k]);
            if let Memo::Checked { head, .. } = &b.memo {
                w.raw(head);
            }
        }
        for c in &self.coins {
            w.words(&[c.id]).byte(c.kind).u64(c.amount).words(&[c.owner]).byte(c.listed);
            if c.listed != 0 {
                w.words(&[c.j]);
            }
        }
        w.words(&self.sorted);
        for o in &self.outputs {
            w.words(&[o.owner]).u64(o.value);
        }
        if let Some(b) = &self.bundle {
            b.write(w);
        }
        w.raw(&self.trailing);
    }

    pub fn write_links(&self, w: &mut Writer) {
        for (below, id) in &self.links {
            w.words(&[*below, *id]);
        }
    }
}

impl Bundle {
    fn write(&self, w: &mut Writer) {
        match &self.memo {
            Memo::Opaque(bytes) => {
                w.raw(bytes);
            }
            Memo::Checked { pieces, .. } => {
                for p in pieces {
                    match p {
                        Piece::Filler(bytes) => w.byte(0).raw(bytes),
                        Piece::Payee { a, address, v, text } => w.byte(1).u32(*a).blob(address).u64(*v).blob(text),
                    };
                }
            }
        }
        for a in &self.actions {
            w.words(&[a.rk]);
            match &a.opening {
                Opening::Spend { theta, index, v, rcm, psi } => w.byte(0).words(&[*theta, *index, *rcm, *psi]).u64(*v),
                Opening::Own { theta, k, index, v, rcm } => w.byte(1).words(&[*theta, *k, *rcm, *index]).u64(*v),
                Opening::Paid { theta, k, v, rcm, payee } => {
                    w.byte(2).words(&[*theta, *k, *rcm]).u64(*v);
                    match payee {
                        Payee::Address(address) => w.blob(address),
                        Payee::Entry { pk, fp, text, position, path } => {
                            w.words(&[*pk, *fp]).blob(text).u32(*position).words(path)
                        }
                    }
                }
                Opening::Foreign => w.byte(3),
                Opening::ForeignOutput { theta, rcm, pk, v, au } => w.byte(4).words(&[*theta, *rcm, *pk, *au]).u64(*v),
                Opening::ForeignSpend { theta, cm, ak } => w.byte(5).words(&[*theta, *cm, *ak]),
            };
        }
        let f = &self.fee;
        w.words(&[f.fcw]);
        match f.key {
            FeeKey::Own { index } => w.byte(0).words(&[index]),
            FeeKey::Other { pk } => w.byte(1).words(&[pk]),
            FeeKey::Foreign { pk, au } => w.byte(2).words(&[pk, au]),
            FeeKey::Unopened => {
                w.byte(3);
                return;
            }
        };
        w.words(&[f.rcm]).u64(f.w).u64(f.feemax).u64(f.emax);
    }
}

/// A link of the chain of listed ids.
pub fn id_link(below: &Word, id: &Word) -> Word {
    crate::prf::hash("id chain").word(below).word(id).finish()
}
