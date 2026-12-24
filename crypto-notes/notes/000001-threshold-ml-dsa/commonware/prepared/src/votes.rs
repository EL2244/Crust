//! The rules of fields, side certificates, kept seeds and leaders, on bytes and numbers.
// These forms translate to Lean.
#![allow(clippy::manual_map, clippy::manual_unwrap_or_default, clippy::for_kv_map)]

use bytes::Bytes;
use chain_core::committee::quorum;
use std::{collections::BTreeMap, sync::Arc};
use varve::{
    HashedHead, Setup, Table, Voter,
    open::packed,
    setup::{WIDTH, place, set_bytes, set_of},
    wire::KEY,
};
use zeroize::Zeroizing;

/// The bytes of a set of parties.
pub(crate) const SET: usize = 16;
/// Values of views below the newest final block give way while the record holds more than this.
const KEPT: usize = 256;
/// The most views whose opened values are kept.
pub(crate) const MOST: usize = 1 << 16;

/// A seed and a packed tail.
pub type Value = ([u8; 32], Bytes);

/// The table of an epoch, with the committee and plan for which it was made.
pub struct Prepared {
    /// The committee and the plan.
    pub setup: Arc<Setup>,
    /// The table.
    pub table: Table,
}

impl Prepared {
    /// The place of the row that a view reads.
    fn row(&self, view: u64) -> Option<usize> {
        self.table.place_of(&self.setup, view)
    }

    /// The length of party j's field: one key for a dealer, else f + 1 keys with their helpers.
    fn len(&self, j: u16) -> usize {
        match place(&self.table.head.dealers, j) {
            Some(_) => KEY,
            None => SET + KEY * (self.setup.f + 1),
        }
    }

    /// The test of a field that has not left yet.
    fn check(&self, row: usize, view: u64, j: u16, keys: &[u8]) -> bool {
        gave(self.table.rows[row].check(&self.setup, &self.table.head, view, j, keys))
    }

    /// The same under the head that was hashed before, for a field that was sent.
    fn check_hashed(&self, hashed: &HashedHead, row: usize, view: u64, j: u16, keys: &[u8]) -> bool {
        self.table.rows[row].check_hashed(&self.setup, hashed, view, j, keys).is_some()
    }

    fn field(&self, row: usize, view: u64, voter: &Voter) -> Option<Vec<u8>> {
        voter.field(&self.setup, &self.table.head, &self.table.rows[row], view)
    }

    /// The seed and the packed tail that the fields of these T parties give.
    fn open(&self, row: usize, view: u64, voters: &[u16], fields: &[Vec<u8>]) -> Option<Value> {
        let (seed, value) =
            self.table.rows[row].open_seed(&self.setup, &self.table.head, view, voters, fields)?;
        Some((seed, Bytes::from(packed(&value[WIDTH..]))))
    }

    /// The fields of these voters, if they fill the bytes.
    fn cut(&self, voters: &[u16], bytes: &[u8]) -> Option<Vec<Vec<u8>>> {
        let (mut fields, mut at) = (Vec::with_capacity(voters.len()), 0);
        for i in 0..voters.len() {
            let len = self.len(voters[i]);
            if bytes.len() - at < len {
                return None;
            }
            fields.push(bytes[at..at + len].to_vec());
            at += len;
        }
        if at == bytes.len() { Some(fields) } else { None }
    }

    /// The first of these voters with their keys, if each field ends in zeros behind them.
    fn take(&self, held: &BTreeMap<u16, Bytes>, count: usize) -> Option<(Vec<u16>, Vec<Vec<u8>>)> {
        let (mut voters, mut fields, mut padded) = (Vec::new(), Vec::new(), true);
        for (j, field) in held.iter() {
            if voters.len() < count {
                let len = self.len(*j);
                padded = padded && ends_at(field, len);
                voters.push(*j);
                fields.push(if padded { field[8..8 + len].to_vec() } else { Vec::new() });
            }
        }
        if padded { Some((voters, fields)) } else { None }
    }

    /// Whether the table serves this many members, with fields for the keys of `helpers` helpers.
    pub(crate) fn serves(&self, members: usize, helpers: usize) -> bool {
        self.setup.n == members && self.setup.f < helpers && !self.table.rows.is_empty()
    }

    /// Whether the voter's field passes for party j on the first row.
    pub(crate) fn fits(&self, j: u16, voter: &Voter) -> bool {
        ct::wiped!(16384, {
            match self.field(0, 1, voter) {
                Some(field) => self.check(0, 1, j, &Zeroizing::new(field)),
                None => false,
            }
        })
    }
}

/// Whether a field gave a point, which is wiped.
fn gave(point: Option<Vec<u16>>) -> bool {
    match point {
        Some(point) => {
            let _wiped = Zeroizing::new(point);
            true
        }
        None => false,
    }
}

/// Up to 16 bytes as a number, the highest first.
fn number(bytes: &[u8]) -> u128 {
    let mut out = 0;
    for i in 0..bytes.len() {
        out = out * 256 + u128::from(bytes[i]);
    }
    out
}

fn zero(bytes: &[u8]) -> bool {
    let mut all = true;
    for i in 0..bytes.len() {
        all = all && bytes[i] == 0;
    }
    all
}

/// The view in eight bytes, then the keys, then zeros, if this fits `size` bytes. It takes its room at once, so
/// that no copy of the keys is freed.
pub(crate) fn field(size: usize, view: u64, keys: &[u8]) -> Option<Vec<u8>> {
    if 8 + keys.len() > size {
        return None;
    }
    let mut out = Vec::with_capacity(size);
    out.extend_from_slice(&view.to_be_bytes());
    out.extend_from_slice(keys);
    out.resize(size, 0);
    Some(out)
}

/// The view of a field, which has eight bytes or more.
pub(crate) fn view_of(field: &[u8]) -> u64 {
    number(&field[..8]) as u64
}

/// Whether only zeros follow the first `len` bytes after the view.
pub(crate) fn ends_at(field: &[u8], len: usize) -> bool {
    len <= field.len() - 8 && zero(&field[8 + len..])
}

/// What a quorum of fields opens, with the fields. All parts are empty if the view has no seed.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Certificate {
    /// The seed.
    pub seed: Option<[u8; 32]>,
    /// The packed tail, which opens the key of a keyed view.
    pub tail: Bytes,
    /// The voters.
    pub voters: [u8; SET],
    /// Their fields with no padding, in rising order.
    pub fields: Bytes,
}

impl Certificate {
    fn empty() -> Self {
        Certificate { seed: None, tail: Bytes::new(), voters: [0; SET], fields: Bytes::new() }
    }

    fn is_empty(&self) -> bool {
        self.seed.is_none() && self.tail.is_empty() && zero(&self.voters) && self.fields.is_empty()
    }
}

/// The most bytes of the fields of a quorum among n members: f of them may be missing parties.
pub(crate) const fn max_fields(n: usize) -> usize {
    let f = n.saturating_sub(1) / 3;
    KEY * (n - f) + f * (SET + KEY * f)
}

#[derive(Clone)]
pub(crate) enum Reads {
    /// The epoch has no table, so fields and certificates are empty.
    Nothing,
    /// The table, and its head with the digest that each check of a field takes.
    Table(Arc<Prepared>, Arc<HashedHead>),
    /// Stored certificates, which are taken on their lists alone.
    Unchecked,
}

impl Reads {
    /// Reads this table, whose head is hashed once.
    pub fn table(prepared: Arc<Prepared>) -> Reads {
        let hashed = HashedHead::new(prepared.table.head.clone());
        Reads::Table(prepared, Arc::new(hashed))
    }
}

/// Why votes give no certificate.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Refusal {
    Malformed(u32),
    Unknown(u32),
    Twice(u32),
    /// The quorum, and the votes.
    Few(u32, u32),
    Failed,
}

/// The side half of one epoch, among this many members.
#[derive(Clone)]
pub(crate) struct Side {
    pub epoch: u64,
    pub members: usize,
    pub reads: Reads,
}

/// The fields by party, if each is well formed and of another member.
fn by_party(members: usize, votes: &[(u32, Option<Bytes>)]) -> Result<BTreeMap<u16, Bytes>, Refusal> {
    let mut held = BTreeMap::new();
    for i in 0..votes.len() {
        let signer = votes[i].0;
        let Some(field) = &votes[i].1 else { return Err(Refusal::Malformed(signer)) };
        if signer as usize >= members {
            return Err(Refusal::Unknown(signer));
        }
        if held.insert(signer as u16 + 1, field.clone()).is_some() {
            return Err(Refusal::Twice(signer));
        }
    }
    Ok(held)
}

fn joined(fields: &[Vec<u8>]) -> Vec<u8> {
    let mut out = Vec::new();
    for i in 0..fields.len() {
        out.extend_from_slice(&fields[i]);
    }
    out
}

impl Side {
    /// The place of the row of a view, if it has a seed.
    fn row(&self, view: u64) -> Option<usize> {
        match &self.reads {
            Reads::Table(prepared, _) => prepared.row(view),
            _ => None,
        }
    }

    fn checks(&self) -> bool {
        !matches!(&self.reads, Reads::Unchecked)
    }

    /// The voter's keys for a view. They are empty if the view has no seed or the voter finds none.
    fn keys(&self, voter: &Option<Arc<Voter>>, view: u64) -> Vec<u8> {
        let (Reads::Table(prepared, _), Some(row), Some(voter)) = (&self.reads, self.row(view), voter) else {
            return Vec::new();
        };
        match prepared.field(row, view, voter) {
            Some(keys) => keys,
            None => Vec::new(),
        }
    }

    /// The field of `size` bytes for a vote in this round.
    pub fn sign(&self, size: usize, voter: &Option<Arc<Voter>>, epoch: u64, view: u64) -> Option<Vec<u8>> {
        if epoch != self.epoch {
            return None;
        }
        field(size, view, &Zeroizing::new(self.keys(voter, view)))
    }

    /// Whether the field of the member with this index passes in this round.
    pub fn passes(&self, epoch: u64, view: u64, signer: u32, field: &[u8]) -> bool {
        if epoch != self.epoch || view_of(field) != view || signer as usize >= self.members {
            return false;
        }
        let (Reads::Table(prepared, hashed), Some(row)) = (&self.reads, self.row(view)) else {
            return self.checks() && ends_at(field, 0);
        };
        let j = signer as u16 + 1;
        let len = prepared.len(j);
        ends_at(field, len) && prepared.check_hashed(hashed, row, view, j, &field[8..8 + len])
    }

    /// `None` if the certificate fails in this round, and else what it has opened, if the view has a seed.
    pub fn verify(&self, epoch: u64, view: u64, certificate: &Certificate) -> Option<Option<Value>> {
        if epoch != self.epoch {
            return None;
        }
        let (Reads::Table(prepared, _), Some(row)) = (&self.reads, self.row(view)) else {
            return if !self.checks() || certificate.is_empty() { Some(None) } else { None };
        };
        let voters = set_of(&certificate.voters, 0, prepared.setup.n)?;
        let fields = prepared.cut(&voters, &certificate.fields)?;
        let (seed, tail) = prepared.open(row, view, &voters, &fields)?;
        match certificate.seed {
            Some(named) if named == seed && certificate.tail == tail => Some(Some((seed, tail))),
            _ => None,
        }
    }

    /// The certificate of the voters that the list takes, and its view. A vote has its signer's index, and its field
    /// if that is well formed.
    pub fn assemble(&self, votes: &[(u32, Option<Bytes>)]) -> Result<(Certificate, u64), Refusal> {
        let held = by_party(self.members, votes)?;
        let count = quorum(self.members);
        if held.len() < count {
            return Err(Refusal::Few(count as u32, held.len() as u32));
        }
        let Some((_, first)) = held.first_key_value() else { return Err(Refusal::Failed) };
        let view = view_of(first);
        let (Reads::Table(prepared, _), Some(row)) = (&self.reads, self.row(view)) else {
            return if self.checks() { Ok((Certificate::empty(), view)) } else { Err(Refusal::Failed) };
        };
        let Some((voters, fields)) = prepared.take(&held, count) else { return Err(Refusal::Failed) };
        let Some((seed, tail)) = prepared.open(row, view, &voters, &fields) else {
            return Err(Refusal::Failed);
        };
        let (voters, fields) = (set_bytes(&voters), Bytes::from(joined(&fields)));
        Ok((Certificate { seed: Some(seed), tail, voters, fields }, view))
    }
}

/// An epoch and a view.
pub(crate) type At = (u64, u64);

/// What side halves that passed have opened.
#[derive(Default)]
pub(crate) struct Record {
    pub held: BTreeMap<At, Value>,
    /// The round of the newest final block.
    pub floor: At,
    /// The rounds of the parents on which the node last tested a block and built one.
    pub tested: At,
    pub built: At,
}

impl Record {
    /// Whether the oldest value gives way to newer ones.
    fn yields(&self) -> bool {
        match self.held.first_key_value() {
            Some((first, _)) => self.held.len() > KEPT && *first < self.floor,
            None => false,
        }
    }

    /// The oldest round that no later block is known to need.
    fn spare(&self) -> Option<At> {
        for (at, _) in self.held.iter() {
            if *at != self.floor && *at != self.tested && *at != self.built {
                return Some(*at);
            }
        }
        None
    }

    pub fn put(&mut self, at: At, value: Value) {
        self.held.insert(at, value);
        while self.yields() {
            self.held.pop_first();
        }
        if self.held.len() > MOST
            && let Some(spare) = self.spare()
        {
            self.held.remove(&spare);
        }
    }
}

/// The index that a seed names among `n` members.
pub(crate) fn drawn(seed: &[u8; 32], n: u32) -> u32 {
    (number(&seed[..16]) % u128::from(n)) as u32
}

/// The leader of a round: by the seed of the view before, or else in turn.
pub(crate) fn elect(epoch: u64, view: u64, seed: &Option<[u8; 32]>, n: u32) -> u32 {
    match seed {
        Some(seed) => drawn(seed, n),
        None => (epoch.wrapping_add(view) % u64::from(n)) as u32,
    }
}

#[cfg(all(test, feature = "mocks"))]
#[path = "../tests/twin/votes.rs"]
mod twin;
